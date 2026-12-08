import Wasm.TypedOps

/-!
  `Wasm.TypedEval` — Fuel-indexed typed Wasm32 operational semantics over `ByteMem`.

  Handles structured control flow (`block`, `loop`, `if`/`else`, `br`, `br_if`,
  `br_table`, `return`) with proper block result arity and stack unwinding,
  direct `call` and indirect `call_indirect` with explicit `table` and signature
  checks, and delegates numeric/bitwise/memory primitives to `evalTypedPrim`.
-/

namespace Wasm

mutual
  /-- Evaluate a single typed Wasm32 instruction over `ByteMem`. -/
  def typedEvalInstr (env : TypedModuleEnv) : Nat → TInstr → TypedState → TypedEvalResult
    | 0, _, _ => .trap "out of fuel"
    | fuel + 1, instr, st =>
      match evalTypedPrim instr st with
      | some res => res
      | none =>
        match instr with
        | .ret => .ok .ret st
        | .br d => .ok (.br d) st
        | .brIf d =>
          match st.stack with
          | .i32 c :: rest =>
            let st' := { st with stack := rest }
            if c != 0 then .ok (.br d) st' else .ok .normal st'
          | _ => .trap "stack/type error (br_if)"
        | .brTable targets dflt =>
          match st.stack with
          | .i32 idx :: rest =>
            let target := targets.getD idx.toNat dflt
            .ok (.br target) { st with stack := rest }
          | _ => .trap "stack/type error (br_table)"
        | .block bt body =>
          let entryStack := st.stack
          match typedEvalInstrs env fuel body st with
          | .ok .normal st' => .ok .normal st'
          | .ok (.br 0) st' =>
            match takeTypedVals bt.arity st'.stack with
            | some vals => .ok .normal { st' with stack := vals ++ entryStack }
            | none => .trap "stack underflow (block br)"
          | .ok (.br (d + 1)) st' => .ok (.br d) st'
          | .ok .ret st' => .ok .ret st'
          | .trap msg => .trap msg
        | .loop bt body =>
          let entryStack := st.stack
          match typedEvalInstrs env fuel body st with
          | .ok .normal st' => .ok .normal st'
          | .ok (.br 0) st' =>
            typedEvalInstr env fuel (.loop bt body) { st' with stack := entryStack }
          | .ok (.br (d + 1)) st' => .ok (.br d) st'
          | .ok .ret st' => .ok .ret st'
          | .trap msg => .trap msg
        | .ifElse bt thenBody elseBody =>
          match st.stack with
          | .i32 c :: rest =>
            let branch := if c != 0 then thenBody else elseBody
            match typedEvalInstrs env fuel branch { st with stack := rest } with
            | .ok .normal st' => .ok .normal st'
            | .ok (.br 0) st' =>
              match takeTypedVals bt.arity st'.stack with
              | some vals => .ok .normal { st' with stack := vals ++ rest }
              | none => .trap "stack underflow (if br)"
            | .ok (.br (d + 1)) st' => .ok (.br d) st'
            | .ok .ret st' => .ok .ret st'
            | .trap msg => .trap msg
          | _ => .trap "stack/type error (if)"
        | .call funcIdx =>
          match env.funcs funcIdx with
          | none => .trap "unknown function index"
          | some spec =>
            match TypedDecode.decodeTypedBody spec.rawBytes with
            | none => .trap "callee decode failed"
            | some body =>
              match popTypedArgs spec.sig.paramTypes.length st.stack with
              | none => .trap "stack underflow (call)"
              | some (args, callerStack) =>
                if checkValTypes args spec.sig.paramTypes then
                  let calleeSt : TypedState := {
                    locals  := initTypedLocals args body.localTypes
                    globals := st.globals
                    mem     := st.mem
                    stack   := []
                  }
                  match typedEvalInstrs env fuel body.instrs calleeSt with
                  | .ok .normal resSt | .ok .ret resSt =>
                    match takeTypedVals spec.sig.resultTypes.length resSt.stack with
                    | some retVals =>
                      if checkValTypes retVals.reverse spec.sig.resultTypes then
                        .ok .normal {
                          locals  := st.locals
                          globals := resSt.globals
                          mem     := resSt.mem
                          stack   := retVals ++ callerStack
                        }
                      else
                        .trap "callee return type mismatch"
                    | none => .trap "callee missing return value"
                  | .ok (.br _) _ => .trap "unhandled branch out of function"
                  | .trap msg => .trap msg
                else
                  .trap "call argument type mismatch"
        | .callIndirect typeIdx tableIdx =>
          if tableIdx != 0 then .trap "call_indirect: unsupported table index"
          else
            match st.stack with
            | .i32 slot :: stkAfterSlot =>
              match env.table slot.toNat with
              | none => .trap "call_indirect: uninitialized table slot"
              | some funcIdx =>
                match env.funcs funcIdx with
                | none => .trap "call_indirect: unknown target function"
                | some spec =>
                  let sigOk := match env.types typeIdx with
                    | some expectedSig => spec.sig == expectedSig
                    | none => false
                  if !sigOk then .trap "call_indirect: signature mismatch"
                  else
                    match TypedDecode.decodeTypedBody spec.rawBytes with
                    | none => .trap "call_indirect: callee decode failed"
                    | some body =>
                      match popTypedArgs spec.sig.paramTypes.length stkAfterSlot with
                      | none => .trap "stack underflow (call_indirect args)"
                      | some (args, callerStack) =>
                        if checkValTypes args spec.sig.paramTypes then
                          let calleeSt : TypedState := {
                            locals  := initTypedLocals args body.localTypes
                            globals := st.globals
                            mem     := st.mem
                            stack   := []
                          }
                          match typedEvalInstrs env fuel body.instrs calleeSt with
                          | .ok .normal resSt | .ok .ret resSt =>
                            match takeTypedVals spec.sig.resultTypes.length resSt.stack with
                            | some retVals =>
                              if checkValTypes retVals.reverse spec.sig.resultTypes then
                                .ok .normal {
                                  locals  := st.locals
                                  globals := resSt.globals
                                  mem     := resSt.mem
                                  stack   := retVals ++ callerStack
                                }
                              else
                                .trap "call_indirect: callee return type mismatch"
                            | none => .trap "call_indirect: callee missing return value"
                          | .ok (.br _) _ => .trap "unhandled branch out of function"
                          | .trap msg => .trap msg
                        else
                          .trap "call_indirect: argument type mismatch"
            | _ => .trap "stack/type error (call_indirect)"
        | _ => .trap "internal: unhandled instruction"

  /-- Evaluate a list of typed instructions sequentially over `ByteMem`. -/
  def typedEvalInstrs (env : TypedModuleEnv) : Nat → List TInstr → TypedState → TypedEvalResult
    | 0, _, _ => .trap "out of fuel"
    | _, [], st => .ok .normal st
    | fuel + 1, i :: is, st =>
      match typedEvalInstr env fuel i st with
      | .ok .normal st' => typedEvalInstrs env fuel is st'
      | other => other
end

/-- Top-level execution of a raw Wasm32 function body under `TypedEval`. -/
def typedExecRaw (env : TypedModuleEnv) (fuel : Nat) (rawBytes : List UInt8)
    (args : List Val) (globals : Nat → Val) (mem : ByteMem) :
    Option (List Val × (Nat → Val) × ByteMem) :=
  match TypedDecode.decodeTypedBody rawBytes with
  | none => none
  | some body =>
    let st0 : TypedState := {
      locals  := initTypedLocals args body.localTypes
      globals := globals
      mem     := mem
      stack   := []
    }
    match typedEvalInstrs env fuel body.instrs st0 with
    | .ok .normal st' | .ok .ret st' => some (st'.stack, st'.globals, st'.mem)
    | _ => none

/-- Top-level execution of a typed function by index, checking argument and return types. -/
def typedExecFunc (env : TypedModuleEnv) (fuel : Nat) (funcIdx : Nat)
    (args : List Val) (globals : Nat → Val) (mem : ByteMem) :
    Option (List Val × (Nat → Val) × ByteMem) :=
  match env.funcs funcIdx with
  | none => none
  | some spec =>
    if !checkValTypes args spec.sig.paramTypes then none
    else
      match TypedDecode.decodeTypedBody spec.rawBytes with
      | none => none
      | some body =>
        let st0 : TypedState := {
          locals  := initTypedLocals args body.localTypes
          globals := globals
          mem     := mem
          stack   := []
        }
        match typedEvalInstrs env fuel body.instrs st0 with
        | .ok .normal st' | .ok .ret st' =>
          match takeTypedVals spec.sig.resultTypes.length st'.stack with
          | some retVals =>
            if checkValTypes retVals.reverse spec.sig.resultTypes then
              some (retVals, st'.globals, st'.mem)
            else none
          | none => none
        | _ => none

end Wasm
