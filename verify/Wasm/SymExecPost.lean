import Wasm.SymExec
import Wasm.Hoare

/-!
  `Wasm.SymExecPost` — Automated `decide`/`rfl`-Based Symbolic Postcondition &
  Write-Set Verifier for Straight-Line & Bounded-Acyclic Wasm32 Functions over `ByteMem`.
  Uses pure `Nat.rec` (`symExecPair`, zero `mutual` / `WellFounded.fix` / `brecOn`).
  Master Soundness Theorems (zero custom axioms):
  `symExecSpec_pwp_sound`, `symPost_spec_sound`, `symExecFunc_pwp_sound`, `symPost_sound`.
-/

namespace Wasm.SymExecPost
open Wasm Wasm.Hoare

inductive SBinOp where | add | sub | mul | band | bor | bxor | shl | shrU | eq | ne | ltU | leU | gtU | geU deriving Repr, DecidableEq
def evalSBinOp : SBinOp → UInt32 → UInt32 → UInt32
  | .add, a, b => a + b | .sub, a, b => a - b | .mul, a, b => a * b
  | .band, a, b => a &&& b | .bor, a, b => a ||| b | .bxor, a, b => a ^^^ b
  | .shl, a, b => a <<< (b &&& 31) | .shrU, a, b => a >>> (b &&& 31)
  | .eq, a, b => boolToU32 (a == b) | .ne, a, b => boolToU32 (a != b)
  | .ltU, a, b => boolToU32 (a < b) | .leU, a, b => boolToU32 (a ≤ b)
  | .gtU, a, b => boolToU32 (b < a) | .geU, a, b => boolToU32 (b ≤ a)

inductive SVal where
  | const (v : UInt32) | param (idx : Nat) | initGlobal (idx : Nat) | binop (op : SBinOp) (a b : SVal)
  | eqz (a : SVal) | load32 (addr : SVal) (off : UInt32) | load8U (addr : SVal) (off : UInt32) | any
  deriving Repr, DecidableEq
inductive SWrite where | w32 (addr : SVal) (off : UInt32) (val : SVal) | w8 (addr : SVal) (off : UInt32) (val : SVal) deriving Repr, DecidableEq
structure SState where
  locals : List (Nat × SVal)
  globals : List (Nat × SVal)
  writes : List SWrite
  stack : List SVal
  conds : List (SVal × Bool)
  deriving Repr, DecidableEq
structure SOutcome where
  norm : List SState
  rets : List SState
  deriving Repr, DecidableEq
def assocGet (l : List (Nat × SVal)) (dflt : Nat → SVal) (idx : Nat) : SVal := match l.find? (fun p => p.1 == idx) with | some (_, v) => v | none => dflt idx
def assocSet (l : List (Nat × SVal)) (idx : Nat) (v : SVal) : List (Nat × SVal) := (idx, v) :: l.filter (fun p => p.1 != idx)
def SState.getLocal (ss : SState) (i : Nat) : SVal := assocGet ss.locals (fun _ => .const 0) i
def SState.setLocal (ss : SState) (i : Nat) (v : SVal) : SState := { ss with locals := assocSet ss.locals i v }
def SState.getGlobal (ss : SState) (i : Nat) : SVal := assocGet ss.globals .initGlobal i
def SState.setGlobal (ss : SState) (i : Nat) (v : SVal) : SState := { ss with globals := assocSet ss.globals i v }
def enumVals (vs : List SVal) : List (Nat × SVal) := (List.range vs.length).zipWith (fun i v => (i, v)) vs
def SState.initParams (n : Nat) : SState := { locals := enumVals ((List.range n).map .param), globals := [], writes := [], stack := [], conds := [] }
def popSArgs : Nat → List SVal → Option (List SVal × List SVal)
  | 0, stk => some ([], stk) | _ + 1, [] => none
  | n + 1, v :: r => match popSArgs n r with | some (a, rem) => some (a ++ [v], rem) | none => none
def takeSResults : Nat → List SVal → Option (List SVal)
  | 0, _ => some [] | _ + 1, [] => none
  | n + 1, v :: r => match takeSResults n r with | some vs => some (v :: vs) | none => none
def mapOpt {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some [] | a :: as => match f a, mapOpt f as with | some b, some bs => some (b :: bs) | _, _ => none
def symFoldList (f : SState → Option SOutcome) : List SState → Option SOutcome
  | [] => some ⟨[], []⟩ | s :: ss => match f s, symFoldList f ss with | some o1, some o2 => some ⟨o1.norm ++ o2.norm, o1.rets ++ o2.rets⟩ | _, _ => none

def SVal.sat (l0 g0 : Nat → UInt32) (m0 : ByteMem) : SVal → UInt32 → Prop
  | .const v, x => x = v | .param i, x => x = l0 i | .initGlobal i, x => x = g0 i
  | .binop op a b, x => ∃ va vb, a.sat l0 g0 m0 va ∧ b.sat l0 g0 m0 vb ∧ x = evalSBinOp op va vb
  | .eqz a, x => ∃ va, a.sat l0 g0 m0 va ∧ x = boolToU32 (va == 0)
  | .load32 a off, x => ∃ va ea, a.sat l0 g0 m0 va ∧ effectiveAddr va off = some ea ∧ x = m0.read32 ea
  | .load8U a off, x => ∃ va ea, a.sat l0 g0 m0 va ∧ effectiveAddr va off = some ea ∧ x = (m0.read8 ea).toUInt32
  | .any, _ => True

def MemSat (l0 g0 : Nat → UInt32) (m0 : ByteMem) : List SWrite → ByteMem → Prop
  | [], m => m = m0
  | .w32 a off v :: ws, m' => ∃ m1 va vv ea, MemSat l0 g0 m0 ws m1 ∧ a.sat l0 g0 m0 va ∧ v.sat l0 g0 m0 vv ∧ effectiveAddr va off = some ea ∧ m1.store32 ea vv = some m'
  | .w8 a off v :: ws, m' => ∃ m1 va vv ea, MemSat l0 g0 m0 ws m1 ∧ a.sat l0 g0 m0 va ∧ v.sat l0 g0 m0 vv ∧ effectiveAddr va off = some ea ∧ m1.store8 ea vv = some m'

inductive SStackSat (l0 g0 : Nat → UInt32) (m0 : ByteMem) : List SVal → List UInt32 → Prop where
  | nil : SStackSat l0 g0 m0 [] []
  | cons {sv v sstk stk} : sv.sat l0 g0 m0 v → SStackSat l0 g0 m0 sstk stk → SStackSat l0 g0 m0 (sv :: sstk) (v :: stk)

def CondsSat (l0 g0 : Nat → UInt32) (m0 : ByteMem) : List (SVal × Bool) → Prop
  | [] => True | (sv, b) :: rest => (∃ v, sv.sat l0 g0 m0 v ∧ (v != 0) = b) ∧ CondsSat l0 g0 m0 rest

def SState.sat (l0 g0 : Nat → UInt32) (m0 : ByteMem) (ss : SState) (st : ByteState) : Prop :=
  (∀ i, (ss.getLocal i).sat l0 g0 m0 (st.locals i)) ∧ (∀ i, (ss.getGlobal i).sat l0 g0 m0 (st.globals i)) ∧
  MemSat l0 g0 m0 ss.writes st.mem ∧ SStackSat l0 g0 m0 ss.stack st.stack ∧ CondsSat l0 g0 m0 ss.conds
def SOutcome.sat (l0 g0 : Nat → UInt32) (m0 : ByteMem) (out : SOutcome) : Control → ByteState → Prop
  | .normal, st => ∃ ss ∈ out.norm, ss.sat l0 g0 m0 st | .ret, st => ∃ ss ∈ out.rets, ss.sat l0 g0 m0 st | .br _, _ => False
private def symBinOp (op : SBinOp) (ss : SState) : Option SOutcome :=
  match ss.stack with | b :: a :: rest => some ⟨[{ ss with stack := .binop op a b :: rest }], []⟩ | _ => none

/-- Pure `Nat.rec` symbolic executor (zero `mutual` / `WellFounded.fix` / `brecOn`). -/
def symExecPair (env : ModuleEnv) :
    Nat → (Instr → SState → Option SOutcome) × (List Instr → List SState → Option SOutcome)
  | 0 => (fun _ _ => none, fun _ _ => none)
  | sf + 1 =>
    let p := symExecPair env sf
    (fun instr ss => match instr with
      | .nop => some ⟨[ss], []⟩ | .unreachable => some ⟨[], []⟩ | .ret => some ⟨[], [ss]⟩
      | .drop => match ss.stack with | _ :: r => some ⟨[{ ss with stack := r }], []⟩ | [] => none
      | .i32Const v => some ⟨[{ ss with stack := .const v :: ss.stack }], []⟩
      | .localGet i => some ⟨[{ ss with stack := ss.getLocal i :: ss.stack }], []⟩
      | .localSet i => match ss.stack with | v :: r => some ⟨[{ ss.setLocal i v with stack := r }], []⟩ | [] => none
      | .localTee i => match ss.stack with | v :: r => some ⟨[{ ss.setLocal i v with stack := v :: r }], []⟩ | [] => none
      | .globalGet i => some ⟨[{ ss with stack := ss.getGlobal i :: ss.stack }], []⟩
      | .globalSet i => match ss.stack with | v :: r => some ⟨[{ ss.setGlobal i v with stack := r }], []⟩ | [] => none
      | .i32Load _ off => match ss.stack with | a :: r => some ⟨[{ ss with stack := (if ss.writes.isEmpty then .load32 a off else .any) :: r }], []⟩ | [] => none
      | .i32Load8U _ off => match ss.stack with | a :: r => some ⟨[{ ss with stack := (if ss.writes.isEmpty then .load8U a off else .any) :: r }], []⟩ | [] => none
      | .i32Store _ off => match ss.stack with | v :: a :: r => some ⟨[{ ss with writes := .w32 a off v :: ss.writes, stack := r }], []⟩ | _ => none
      | .i32Store8 _ off => match ss.stack with | v :: a :: r => some ⟨[{ ss with writes := .w8 a off v :: ss.writes, stack := r }], []⟩ | _ => none
      | .i32Eqz => match ss.stack with | a :: r => some ⟨[{ ss with stack := .eqz a :: r }], []⟩ | [] => none
      | .i32Add => symBinOp .add ss | .i32Sub => symBinOp .sub ss | .i32Mul => symBinOp .mul ss
      | .i32And => symBinOp .band ss | .i32Or => symBinOp .bor ss | .i32Xor => symBinOp .bxor ss
      | .i32Shl => symBinOp .shl ss | .i32ShrU => symBinOp .shrU ss | .i32Eq => symBinOp .eq ss
      | .i32Ne => symBinOp .ne ss | .i32LtU => symBinOp .ltU ss | .i32LeU => symBinOp .leU ss
      | .i32GtU => symBinOp .gtU ss | .i32GeU => symBinOp .geU ss
      | .i32LtS | .i32GtS | .i32LeS | .i32GeS | .i32ShrS =>
        match ss.stack with | _ :: _ :: r => some ⟨[{ ss with stack := .any :: r }], []⟩ | _ => none
      | .select => match ss.stack with | _ :: _ :: _ :: r => some ⟨[{ ss with stack := .any :: r }], []⟩ | _ => none
      | .ifElse _ tb eb => match ss.stack with
        | c :: r => match p.2 tb [{ ss with stack := r, conds := (c, true) :: ss.conds }],
                          p.2 eb [{ ss with stack := r, conds := (c, false) :: ss.conds }] with
          | some oT, some oE => some ⟨oT.norm ++ oE.norm, oT.rets ++ oE.rets⟩ | _, _ => none
        | [] => none
      | .call fidx => match env fidx with
        | none => none
        | some spec => match Decode.decodeBody spec.rawBytes, popSArgs spec.numParams ss.stack with
          | some body, some (sargs, callerStk) =>
            match p.2 body.instrs [{ locals := enumVals sargs, globals := ss.globals, writes := ss.writes, stack := [], conds := ss.conds }] with
            | none => none
            | some outC => match mapOpt (fun cs => match takeSResults spec.numResults cs.stack with
                  | none => none | some srets => some { cs with locals := ss.locals, stack := srets ++ callerStk }) (outC.norm ++ outC.rets) with
              | none => none | some norm' => some ⟨norm', []⟩
          | _, _ => none
      | _ => none,
     fun is states => match is with
      | [] => some ⟨states, []⟩
      | i :: is => match symFoldList (p.1 i) states with
        | none => none
        | some o1 => match p.2 is o1.norm with
          | none => none | some o2 => some ⟨o2.norm, o1.rets ++ o2.rets⟩)

def symExecInstr (env : ModuleEnv) (sf : Nat) : Instr → SState → Option SOutcome := (symExecPair env sf).1
def symExecInstrs (env : ModuleEnv) (sf : Nat) : List Instr → List SState → Option SOutcome := (symExecPair env sf).2
def symExecSpec (subEnv : ModuleEnv) (sf : Nat) (spec : FuncSpec) : Option (List SState) :=
  match Decode.decodeBody spec.rawBytes with
  | none => none
  | some body => match symExecInstrs subEnv sf body.instrs [SState.initParams spec.numParams] with
    | none => none | some o => some (o.norm ++ o.rets)
def symExecFunc (env : ModuleEnv) (sf : Nat) (fidx : Nat) : Option (List SState) :=
  match env fidx with | none => none | some spec => symExecSpec env sf spec
private theorem assocGet_assocSet (l : List (Nat × SVal)) (dflt : Nat → SVal) (idx i : Nat) (v : SVal) :
    assocGet (assocSet l idx v) dflt i = if i == idx then v else assocGet l dflt i := by
  unfold assocGet assocSet; simp only [List.find?]; by_cases h : idx = i
  · subst h; simp
  · have h1 : (idx == i) = false := beq_false_of_ne h
    simp only [h1, beq_false_of_ne (Ne.symm h), Bool.false_eq_true, ite_false]
    induction l with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.filter]; by_cases hp : p.1 = idx
      · subst hp; simp only [bne_self_eq_false, List.find?, h1]; exact ih
      · simp only [bne_iff_ne.mpr hp, List.find?]; cases (p.1 == i) with | false => exact ih | true => rfl
private theorem sat_setAt {l0 g0 m0 l dflt map idx sv v}
    (h : ∀ i, (assocGet l dflt i).sat l0 g0 m0 (map i)) (hv : sv.sat l0 g0 m0 v) :
    ∀ i, (assocGet (assocSet l idx sv) dflt i).sat l0 g0 m0 (setAt map idx v i) := fun i => by
  rw [assocGet_assocSet]; simp only [setAt]; cases (i == idx) <;> simp [hv, h i]
private theorem sstack_append {l0 g0 m0} :
    ∀ {s1 s2 v1 v2}, SStackSat l0 g0 m0 s1 v1 → SStackSat l0 g0 m0 s2 v2 → SStackSat l0 g0 m0 (s1 ++ s2) (v1 ++ v2)
  | [], _, [], _, .nil, h2 => h2 | _ :: _, _, _ :: _, _, .cons ha hr, h2 => .cons ha (sstack_append hr h2)
private theorem popSArgs_sound {l0 g0 m0} :
    ∀ {n sstk sargs srem stk cargs crem}, SStackSat l0 g0 m0 sstk stk →
      popSArgs n sstk = some (sargs, srem) → popArgs n stk = some (cargs, crem) →
      SStackSat l0 g0 m0 sargs cargs ∧ SStackSat l0 g0 m0 srem crem
  | 0, _, _, _, _, _, _, hs, hps, hpc => by simp [popSArgs, popArgs] at hps hpc; rcases hps with ⟨rfl, rfl⟩; rcases hpc with ⟨rfl, rfl⟩; exact ⟨.nil, hs⟩
  | _ + 1, [], _, _, _, _, _, _, hps, _ => by simp [popSArgs] at hps
  | _ + 1, _ :: _, _, _, [], _, _, hs, _, _ => by cases hs
  | n + 1, _ :: sr, _, _, _ :: cr, _, _, .cons hv hrest, hps, hpc => by
    simp only [popSArgs] at hps; cases hps2 : popSArgs n sr <;> simp [hps2] at hps; rcases hps with ⟨rfl, rfl⟩
    simp only [popArgs] at hpc; cases hpc2 : popArgs n cr <;> simp [hpc2] at hpc; rcases hpc with ⟨rfl, rfl⟩
    have ⟨ha, hr⟩ := popSArgs_sound hrest hps2 hpc2; exact ⟨sstack_append ha (.cons hv .nil), hr⟩
private theorem takeSResults_sound {l0 g0 m0} :
    ∀ {n sstk srets stk crets}, SStackSat l0 g0 m0 sstk stk →
      takeSResults n sstk = some srets → takeResults n stk = some crets → SStackSat l0 g0 m0 srets crets
  | 0, _, _, _, _, _, hts, htc => by simp [takeSResults, takeResults] at hts htc; subst hts; subst htc; exact .nil
  | _ + 1, [], _, _, _, _, hts, _ => by simp [takeSResults] at hts
  | _ + 1, _ :: _, _, [], _, hs, _, _ => by cases hs
  | n + 1, _ :: sr, _, _ :: cr, _, .cons hv hrest, hts, htc => by
    simp only [takeSResults] at hts; cases hts2 : takeSResults n sr <;> simp [hts2] at hts; subst hts
    simp only [takeResults] at htc; cases htc2 : takeResults n cr <;> simp [htc2] at htc; subst htc; exact .cons hv (takeSResults_sound hrest hts2 htc2)
private theorem find?_zipWith_range {α : Type} :
    ∀ (k : Nat) (vs : List α) (i : Nat),
      ((List.range' k vs.length).zipWith (fun j v => (j, v)) vs).find? (fun p => p.1 == i) =
      if h : k ≤ i ∧ i - k < vs.length then some (i, vs[i - k]'(h.2)) else none
  | _, [], _ => by simp
  | k, _ :: vs, i => by
    simp only [List.length_cons, List.range'_succ, List.zipWith_cons_cons, List.find?]; by_cases hki : k = i
    · subst hki; simp
    · simp only [beq_false_of_ne hki, find?_zipWith_range (k + 1) vs i]
      by_cases hlt : k + 1 ≤ i ∧ i - (k + 1) < vs.length
      · simp [hlt, show k ≤ i ∧ i - k < vs.length + 1 by omega, show i - k = (i - (k + 1)) + 1 by omega]
      · simp [hlt, show ¬(k ≤ i ∧ i - k < vs.length + 1) by omega]
private theorem sstack_len {l0 g0 m0} : ∀ {ss vs}, SStackSat l0 g0 m0 ss vs → ss.length = vs.length
  | [], [], .nil => rfl | _ :: _, _ :: _, .cons _ hr => congrArg Nat.succ (sstack_len hr)
private theorem sstack_get {l0 g0 m0} :
    ∀ {ss vs} (h : SStackSat l0 g0 m0 ss vs) (i : Nat) (hi : i < ss.length), (ss[i]'hi).sat l0 g0 m0 (vs[i]'(sstack_len h ▸ hi))
  | _ :: _, _ :: _, .cons ha _, 0, _ => ha | _ :: _, _ :: _, .cons _ hr, i + 1, hi => sstack_get hr i (Nat.lt_of_succ_lt_succ hi)
private theorem sat_enumVals {l0 g0 m0 sargs cargs} (hs : SStackSat l0 g0 m0 sargs cargs) :
    ∀ i, (assocGet (enumVals sargs) (fun _ => .const 0) i).sat l0 g0 m0 (initLocals cargs i) := fun i => by
  unfold assocGet enumVals initLocals; rw [List.range_eq_range', find?_zipWith_range 0 sargs i]; have hlen := sstack_len hs
  by_cases hi : i < sargs.length
  · simp [hi, List.getElem?_eq_getElem (hlen ▸ hi)]; exact sstack_get hs i hi
  · simp [hi, List.getElem?_eq_none (show cargs.length ≤ i by omega), SVal.sat]
private theorem sat_initParams (n : Nat) (args : List UInt32) (hlen : args.length ≤ n) (g0 : Nat → UInt32) (m0 : ByteMem) :
    (SState.initParams n).sat (initLocals args) g0 m0 { locals := initLocals args, globals := g0, mem := m0, stack := [] } := by
  refine ⟨fun i => ?_, fun _ => rfl, rfl, .nil, trivial⟩
  simp only [SState.initParams, SState.getLocal, assocGet, enumVals, List.range_eq_range']; rw [find?_zipWith_range 0 _ i]
  by_cases hi : i < n
  · simp [hi, SVal.sat]
  · simp [hi, SVal.sat, initLocals, List.getElem?_eq_none (show args.length ≤ i by omega)]
private theorem mapOpt_mem {α β : Type} {f : α → Option β} {xs : List α} {ys : List β} {x : α}
    (hm : mapOpt f xs = some ys) (hx : x ∈ xs) : ∃ y ∈ ys, f x = some y := by
  induction xs generalizing ys with
  | nil => cases hx
  | cons a as ih =>
    simp only [mapOpt] at hm; cases hfa : f a <;> simp [hfa] at hm; cases hrest : mapOpt f as <;> simp [hrest] at hm; subst hm
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact ⟨_, List.mem_cons_self, hfa⟩
    · obtain ⟨y, hy, hfy⟩ := ih hrest hmem; exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩
private theorem symFoldList_mem {f : SState → Option SOutcome} {l : List SState} {oL : SOutcome} {x : SState}
    (hL : symFoldList f l = some oL) (hx : x ∈ l) :
    ∃ ox, f x = some ox ∧ (∀ s ∈ ox.norm, s ∈ oL.norm) ∧ (∀ s ∈ ox.rets, s ∈ oL.rets) := by
  induction l generalizing oL with
  | nil => cases hx
  | cons hd tl ih =>
    simp only [symFoldList] at hL; cases h1 : f hd <;> simp [h1] at hL; cases h2 : symFoldList f tl <;> simp [h2] at hL; subst hL
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact ⟨_, h1, fun _ h => List.mem_append_left _ h, fun _ h => List.mem_append_left _ h⟩
    · obtain ⟨ox, hfx, hn, hr⟩ := ih h2 hmem; exact ⟨ox, hfx, fun s h => List.mem_append_right _ (hn s h), fun s h => List.mem_append_right _ (hr s h)⟩
private theorem symBinOp_sound {l0 g0 m0 op ss out st va vb rest}
    (hsat : SState.sat l0 g0 m0 ss st) (hstk : st.stack = vb :: va :: rest) (hsym : symBinOp op ss = some out) :
    out.sat l0 g0 m0 Control.normal { st with stack := evalSBinOp op va vb :: rest } := by
  unfold symBinOp at hsym; rcases hss : ss.stack with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp [hss] at hsym; subst hsym
  have hstks := hsat.2.2.2.1; rw [hss, hstk] at hstks; cases hstks with | cons hvb h1 => cases h1 with | cons hva h2 =>
    exact ⟨_, List.mem_cons_self, hsat.1, hsat.2.1, hsat.2.2.1, .cons ⟨va, vb, hva, hvb, rfl⟩ h2, hsat.2.2.2.2⟩

theorem symExec_sound (subEnv env : ModuleEnv) (hSub : ∀ f s, subEnv f = some s → env f = some s)
    (l0 g0 : Nat → UInt32) (m0 : ByteMem) :
    ∀ fuel,
      (∀ sf instr ss out st ctrl st', ss.sat l0 g0 m0 st → symExecInstr subEnv sf instr ss = some out →
        byteEvalInstr env fuel instr st = .ok ctrl st' → out.sat l0 g0 m0 ctrl st') ∧
      (∀ sf is states out st ctrl st', (∃ ss ∈ states, ss.sat l0 g0 m0 st) →
        symExecInstrs subEnv sf is states = some out →
        byteEvalInstrs env fuel is st = .ok ctrl st' → out.sat l0 g0 m0 ctrl st') := by
  intro fuel; induction fuel with
  | zero => exact ⟨fun _ _ _ _ _ _ _ _ _ h => (by cases h), fun _ _ _ _ _ _ _ _ _ h => (by cases h)⟩
  | succ fuel ih =>
    refine ⟨?_, ?_⟩
    · intro sf instr ss out st ctrl st' hsat hsym hev
      cases sf with | zero => simp [symExecInstr, symExecPair] at hsym | succ sf =>
        simp only [symExecInstr, symExecPair] at hsym
        cases instr with
        | nop | ret | i32Const _ | localGet _ | globalGet _ =>
          simp only [Option.some.injEq] at hsym; subst hsym; simp only [byteEvalInstr, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
          first | exact ⟨ss, List.mem_cons_self, hsat⟩
                | exact ⟨_, List.mem_cons_self, hsat.1, hsat.2.1, hsat.2.2.1, .cons rfl hsat.2.2.2.1, hsat.2.2.2.2⟩
                | exact ⟨_, List.mem_cons_self, hsat.1, hsat.2.1, hsat.2.2.1, .cons (hsat.1 _) hsat.2.2.2.1, hsat.2.2.2.2⟩
                | exact ⟨_, List.mem_cons_self, hsat.1, hsat.2.1, hsat.2.2.1, .cons (hsat.2.1 _) hsat.2.2.2.1, hsat.2.2.2.2⟩
        | unreachable => simp [byteEvalInstr] at hev
        | drop | localSet _ | localTee _ | globalSet _ | i32Eqz =>
          simp only [byteEvalInstr] at hev; cases hss : ss.stack <;> simp [hss] at hsym; subst hsym
          cases hstk : st.stack <;> simp [hstk] at hev; rcases hev with ⟨rfl, rfl⟩
          have hstks := hsat.2.2.2.1; rw [hss, hstk] at hstks; cases hstks with | cons hv hr =>
            first | exact ⟨_, List.mem_cons_self, hsat.1, hsat.2.1, hsat.2.2.1, hr, hsat.2.2.2.2⟩
                  | exact ⟨_, List.mem_cons_self, sat_setAt hsat.1 hv, hsat.2.1, hsat.2.2.1, hr, hsat.2.2.2.2⟩
                  | exact ⟨_, List.mem_cons_self, sat_setAt hsat.1 hv, hsat.2.1, hsat.2.2.1, .cons hv hr, hsat.2.2.2.2⟩
                  | exact ⟨_, List.mem_cons_self, hsat.1, sat_setAt hsat.2.1 hv, hsat.2.2.1, hr, hsat.2.2.2.2⟩
                  | exact ⟨_, List.mem_cons_self, hsat.1, hsat.2.1, hsat.2.2.1, .cons ⟨_, hv, rfl⟩ hr, hsat.2.2.2.2⟩
        | i32Load _ off | i32Load8U _ off =>
          simp only [byteEvalInstr] at hev; cases hss : ss.stack <;> simp [hss] at hsym; subst hsym
          cases hstk : st.stack <;> simp [hstk] at hev; rename_i _ _ base _
          cases hea : effectiveAddr base off <;> simp [hea] at hev; rename_i ea; split at hev <;> simp at hev; rename_i v hld; rcases hev with ⟨rfl, rfl⟩
          have hstks := hsat.2.2.2.1; rw [hss, hstk] at hstks; cases hstks with | cons hva hr =>
            refine ⟨_, List.mem_cons_self, hsat.1, hsat.2.1, hsat.2.2.1, .cons ?_ hr, hsat.2.2.2.2⟩
            cases hw : ss.writes with | cons _ _ => simp [SVal.sat] | nil =>
              have hm : st.mem = m0 := by have := hsat.2.2.1; rw [hw] at this; exact this
              first | (simp only [ByteMem.load32, hm] at hld; split at hld <;> simp at hld; subst hld; exact ⟨base, ea, hva, hea, rfl⟩)
                    | (simp only [ByteMem.load8U, hm] at hld; split at hld <;> simp at hld; subst hld; exact ⟨base, ea, hva, hea, rfl⟩)
        | i32Store _ off | i32Store8 _ off =>
          simp only [byteEvalInstr] at hev; rcases hss : ss.stack with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp [hss] at hsym; subst hsym
          rcases hstk : st.stack with _ | ⟨val, _ | ⟨base, _⟩⟩ <;> simp [hstk] at hev
          cases hea : effectiveAddr base off <;> simp [hea] at hev; rename_i ea; split at hev <;> simp at hev; rename_i mem' hst; rcases hev with ⟨rfl, rfl⟩
          have hstks := hsat.2.2.2.1; rw [hss, hstk] at hstks; cases hstks with | cons hv h1 => cases h1 with | cons ha hr =>
            exact ⟨_, List.mem_cons_self, hsat.1, hsat.2.1, ⟨st.mem, base, val, ea, hsat.2.2.1, ha, hv, hea, hst⟩, hr, hsat.2.2.2.2⟩
        | i32Add | i32Sub | i32Mul | i32And | i32Or | i32Xor | i32Shl | i32ShrU | i32Eq | i32Ne | i32LtU | i32LeU | i32GtU | i32GeU =>
          simp only [byteEvalInstr] at hev; rcases hstk : st.stack with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp [hstk] at hev; rcases hev with ⟨rfl, rfl⟩; exact symBinOp_sound hsat hstk hsym
        | i32LtS | i32GtS | i32LeS | i32GeS | i32ShrS =>
          simp only [byteEvalInstr] at hev; rcases hss : ss.stack with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp [hss] at hsym; subst hsym
          rcases hstk : st.stack with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp [hstk] at hev; rcases hev with ⟨rfl, rfl⟩
          have hstks := hsat.2.2.2.1; rw [hss, hstk] at hstks; cases hstks with | cons _ h1 => cases h1 with | cons _ hr =>
            exact ⟨_, List.mem_cons_self, hsat.1, hsat.2.1, hsat.2.2.1, .cons trivial hr, hsat.2.2.2.2⟩
        | select =>
          simp only [byteEvalInstr] at hev; rcases hss : ss.stack with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> simp [hss] at hsym; subst hsym
          rcases hstk : st.stack with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> simp [hstk] at hev; rcases hev with ⟨rfl, rfl⟩
          have hstks := hsat.2.2.2.1; rw [hss, hstk] at hstks; cases hstks with | cons _ h1 => cases h1 with | cons _ h2 => cases h2 with | cons _ hr =>
            exact ⟨_, List.mem_cons_self, hsat.1, hsat.2.1, hsat.2.2.1, .cons trivial hr, hsat.2.2.2.2⟩
        | ifElse _ tb eb =>
          simp only [byteEvalInstr] at hev; cases hss : ss.stack <;> simp [hss] at hsym; rename_i sc srest
          cases hct : symExecInstrs subEnv sf tb [{ ss with stack := srest, conds := (sc, true) :: ss.conds }] <;> simp [symExecInstrs] at hct <;> simp [hct] at hsym; rename_i outT
          cases hce : symExecInstrs subEnv sf eb [{ ss with stack := srest, conds := (sc, false) :: ss.conds }] <;> simp [symExecInstrs] at hce <;> simp [hce] at hsym; subst hsym; rename_i outE
          cases hstk : st.stack <;> simp [hstk] at hev; rename_i c rest
          have hstks := hsat.2.2.2.1; rw [hss, hstk] at hstks; cases hstks with | cons hc hr =>
            by_cases hcz : c = 0
            · simp only [hcz, ite_true] at hev; cases hb : byteEvalInstrs env fuel eb { st with stack := rest } <;> simp [hb] at hev
              rename_i cb sb; have ho := ih.2 sf eb [{ ss with stack := srest, conds := (sc, false) :: ss.conds }] outE { st with stack := rest } cb sb ⟨_, List.mem_cons_self, ⟨hsat.1, hsat.2.1, hsat.2.2.1, hr, ⟨⟨c, hc, by simp [hcz]⟩, hsat.2.2.2.2⟩⟩⟩ hce hb
              cases cb with | normal | ret => rcases hev with ⟨rfl, rfl⟩; obtain ⟨s', hm, hs'⟩ := ho; exact ⟨s', List.mem_append_right _ hm, hs'⟩ | br _ => exact False.elim ho
            · simp only [hcz, ite_false] at hev; cases hb : byteEvalInstrs env fuel tb { st with stack := rest } <;> simp [hb] at hev
              rename_i cb sb; have ho := ih.2 sf tb [{ ss with stack := srest, conds := (sc, true) :: ss.conds }] outT { st with stack := rest } cb sb ⟨_, List.mem_cons_self, ⟨hsat.1, hsat.2.1, hsat.2.2.1, hr, ⟨⟨c, hc, bne_iff_ne.mpr hcz⟩, hsat.2.2.2.2⟩⟩⟩ hct hb
              cases cb with | normal | ret => rcases hev with ⟨rfl, rfl⟩; obtain ⟨s', hm, hs'⟩ := ho; exact ⟨s', List.mem_append_left _ hm, hs'⟩ | br _ => exact False.elim ho
        | call fidx =>
          simp only [byteEvalInstr] at hev; cases henv : subEnv fidx <;> simp [henv] at hsym; rename_i spec; have henv' := hSub fidx spec henv; simp only [henv'] at hev
          cases hdec : Decode.decodeBody spec.rawBytes <;> simp [hdec] at hsym; simp only [hdec] at hev; rename_i body
          cases hps : popSArgs spec.numParams ss.stack <;> simp [hps] at hsym; rename_i sp; rcases sp with ⟨sargs, callerSStk⟩
          cases hsc : (symExecPair subEnv sf).2 body.instrs [{ locals := enumVals sargs, globals := ss.globals, writes := ss.writes, stack := [], conds := ss.conds }] <;> simp [hsc] at hsym; rename_i outC
          cases hmap : mapOpt (fun cs => match takeSResults spec.numResults cs.stack with | none => none | some srets => some { cs with locals := ss.locals, stack := srets ++ callerSStk }) (outC.norm ++ outC.rets) <;> simp [hmap] at hsym; subst hsym; rename_i norm'
          cases hpc : popArgs spec.numParams st.stack <;> simp [hpc] at hev; rename_i cp; rcases cp with ⟨cargs, callerStk⟩
          have ⟨hargsSat, hcallerSat⟩ := popSArgs_sound hsat.2.2.2.1 hps hpc
          cases hevB : byteEvalInstrs env fuel body.instrs { locals := initLocals cargs, globals := st.globals, mem := st.mem, stack := [] } <;> simp [hevB] at hev
          rename_i cc resSt; have hoC := ih.2 sf body.instrs [{ locals := enumVals sargs, globals := ss.globals, writes := ss.writes, stack := [], conds := ss.conds }] outC { locals := initLocals cargs, globals := st.globals, mem := st.mem, stack := [] } cc resSt ⟨_, List.mem_cons_self, ⟨sat_enumVals hargsSat, hsat.2.1, hsat.2.2.1, .nil, hsat.2.2.2.2⟩⟩ hsc hevB
          cases cc with | br _ => exact False.elim hoC | normal | ret =>
            cases htr : takeResults spec.numResults resSt.stack <;> simp [htr] at hev; rcases hev with ⟨rfl, rfl⟩
            have ⟨cs, hmAll, hcsSat⟩ : ∃ cs ∈ outC.norm ++ outC.rets, cs.sat l0 g0 m0 resSt := by
              obtain ⟨cs, hm, hcs⟩ := hoC; first | exact ⟨cs, List.mem_append_left _ hm, hcs⟩ | exact ⟨cs, List.mem_append_right _ hm, hcs⟩
            obtain ⟨s', hmNorm', hfcs⟩ := mapOpt_mem hmap hmAll; cases hts : takeSResults spec.numResults cs.stack <;> simp [hts] at hfcs; subst hfcs
            exact ⟨_, hmNorm', hsat.1, hcsSat.2.1, hcsSat.2.2.1, sstack_append (takeSResults_sound hcsSat.2.2.2.1 hts htr) hcallerSat, hcsSat.2.2.2.2⟩
        | block _ _ | loop _ _ | br _ | brIf _ | callIndirect _ _ | i64Const _ | i64Load _ _ | i64Store _ _ | i64Eq | i64Ne | i64Or | i64Shl | i64ExtendI32U | memoryCopy | memoryFill => simp at hsym
    · intro sf is states out st ctrl st' ⟨ss, hmem, hsat⟩ hsym hev
      cases sf with | zero => simp [symExecInstrs, symExecPair] at hsym | succ sf =>
        simp only [symExecInstrs, symExecPair] at hsym; cases is with
        | nil => simp only [Option.some.injEq] at hsym; subst hsym; simp only [byteEvalInstrs, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩; exact ⟨ss, hmem, hsat⟩
        | cons i is =>
          cases hs1 : symFoldList ((symExecPair subEnv sf).1 i) states <;> simp [hs1] at hsym; rename_i o1
          cases hs2 : (symExecPair subEnv sf).2 is o1.norm <;> simp [hs2] at hsym; subst hsym; rename_i o2
          obtain ⟨oi, hfi, hin, hir⟩ := symFoldList_mem hs1 hmem; simp only [byteEvalInstrs] at hev
          cases he1 : byteEvalInstr env fuel i st with | trap _ => rw [he1] at hev; cases hev | ok c1 s1 =>
            rw [he1] at hev; have ho1 := ih.1 sf i ss oi st c1 s1 hsat hfi he1
            cases c1 with
            | br _ => exact False.elim ho1
            | ret => simp only [ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩; obtain ⟨s', hm, hs'⟩ := ho1; exact ⟨s', List.mem_append_left _ (hir s' hm), hs'⟩
            | normal =>
              obtain ⟨ss1, hm1, hsat1⟩ := ho1; have hres := ih.2 sf is o1.norm o2 s1 ctrl st' ⟨ss1, hin ss1 hm1, hsat1⟩ hs2 hev
              cases ctrl with | normal => exact hres | ret => obtain ⟨x, hx, hsx⟩ := hres; exact ⟨x, List.mem_append_right _ hx, hsx⟩ | br _ => exact False.elim hres

theorem symExecSpec_pwp_sound {subEnv env : ModuleEnv} (hSub : ∀ f s, subEnv f = some s → env f = some s)
    {sf : Nat} {spec : FuncSpec} {branches : List SState} (hSym : symExecSpec subEnv sf spec = some branches) :
    ∃ body, Decode.decodeBody spec.rawBytes = some body ∧
      ∀ (args : List UInt32) (g0 : Nat → UInt32) (m0 : ByteMem), args.length ≤ spec.numParams →
        PWP env body.instrs { locals := initLocals args, globals := g0, mem := m0, stack := [] }
          (FuncPost (fun st' => ∃ ss ∈ branches, ss.sat (initLocals args) g0 m0 st')) := by
  unfold symExecSpec at hSym; cases hdec : Decode.decodeBody spec.rawBytes <;> simp [hdec] at hSym; rename_i body
  cases hout : symExecInstrs subEnv sf body.instrs [SState.initParams spec.numParams] <;> simp [hout] at hSym; subst hSym; rename_i out
  refine ⟨body, rfl, fun args g0 m0 hlen fuel c st' hev => ?_⟩
  have ho := (symExec_sound subEnv env hSub (initLocals args) g0 m0 fuel).2 sf body.instrs _ out _ c st'
    ⟨_, List.mem_cons_self, sat_initParams spec.numParams args hlen g0 m0⟩ hout hev
  cases c with
  | normal => obtain ⟨ss, hm, hs⟩ := ho; exact ⟨Or.inl rfl, ss, List.mem_append_left _ hm, hs⟩
  | ret => obtain ⟨ss, hm, hs⟩ := ho; exact ⟨Or.inr rfl, ss, List.mem_append_right _ hm, hs⟩
  | br _ => exact False.elim ho

theorem symPost_spec_sound {subEnv env : ModuleEnv} (hSub : ∀ f s, subEnv f = some s → env f = some s)
    {sf : Nat} {spec : FuncSpec} {branches : List SState} (hSym : symExecSpec subEnv sf spec = some branches) :
    ∀ fuel args g0 m0 res g' m', args.length ≤ spec.numParams →
      byteExecRaw env fuel spec.rawBytes args g0 m0 = some (res, g', m') →
      ∃ ss ∈ branches, ∃ l', ss.sat (initLocals args) g0 m0 { locals := l', globals := g', mem := m', stack := res } := by
  obtain ⟨body, hdec, hpwp⟩ := symExecSpec_pwp_sound hSub hSym; intro fuel args g0 m0 res g' m' hlen hexec
  obtain ⟨st', hstk, hg, hm, ss, hmem, hsat⟩ := byteExecRaw_partial_of_pwp hdec (hpwp args g0 m0 hlen) hexec
  exact ⟨ss, hmem, st'.locals, by rwa [← hstk, ← hg, ← hm]⟩

theorem symExecFunc_pwp_sound {env : ModuleEnv} {sf fidx : Nat} {branches : List SState}
    (hSym : symExecFunc env sf fidx = some branches) :
    ∃ spec body, env fidx = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      ∀ (args : List UInt32) (g0 : Nat → UInt32) (m0 : ByteMem), args.length ≤ spec.numParams →
        PWP env body.instrs { locals := initLocals args, globals := g0, mem := m0, stack := [] }
          (FuncPost (fun st' => ∃ ss ∈ branches, ss.sat (initLocals args) g0 m0 st')) := by
  unfold symExecFunc at hSym; cases henv : env fidx <;> simp [henv] at hSym
  obtain ⟨body, hdec, hpwp⟩ := symExecSpec_pwp_sound (fun _ _ h => h) hSym; exact ⟨_, body, rfl, hdec, hpwp⟩

theorem symPost_sound {env : ModuleEnv} {sf fidx : Nat} {branches : List SState}
    (hSym : symExecFunc env sf fidx = some branches) :
    ∃ spec, env fidx = some spec ∧
      ∀ fuel args g0 m0 res g' m', args.length ≤ spec.numParams →
        byteExecRaw env fuel spec.rawBytes args g0 m0 = some (res, g', m') →
        ∃ ss ∈ branches, ∃ l', ss.sat (initLocals args) g0 m0 { locals := l', globals := g', mem := m', stack := res } := by
  obtain ⟨spec, body, henv, hdec, hpwp⟩ := symExecFunc_pwp_sound hSym
  refine ⟨spec, henv, fun fuel args g0 m0 res g' m' hlen hexec => ?_⟩
  obtain ⟨st', hstk, hg, hm, ss, hmem, hsat⟩ := byteExecRaw_partial_of_pwp hdec (hpwp args g0 m0 hlen) hexec
  exact ⟨ss, hmem, st'.locals, by rwa [← hstk, ← hg, ← hm]⟩

end Wasm.SymExecPost
