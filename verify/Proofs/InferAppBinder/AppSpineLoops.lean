import Proofs.InferAppBinder.AppOps

/-!
  `Proofs.InferAppBinder.AppSpineLoops` — Real-Bytecode `PWP` Proofs for the
  Spine-Walk Loop and In-Place Reversal Loop of `$chk_infer_app` (func 234).

  - `chk_infer_app_spine_loop_pwp`: walks `App` chain pushing `chk_expr_b` onto Work Stack B
    with optional early cache hit via `chk_infer_cache_get`.
  - `chk_infer_app_rev_pwp`: reverses `[spArgs, spArgs + argc * 4)` in-place so `ArgsValid`
    matches left-to-right `mkAppSpine head args`.
-/

namespace Proofs.InferAppBinder

open Wasm Wasm.Hoare Wasm.VCG Spec Generated.All Generated.Vertical
open Proofs.VerticalCore Proofs.SubstRec

/-- Helper: `mkAppSpine (denote cur) argsRev.reverse` steps cleanly when `denote cur = .app fn arg`. -/
theorem mkAppSpine_rev_snoc (fn arg : VExpr) (argsRev : List VExpr) :
    mkAppSpine fn (argsRev ++ [arg]).reverse = mkAppSpine (.app fn arg) argsRev.reverse := by
  simp [mkAppSpine]

/-- Helper: `wsB_slot_addr` shifted form `spArgs + (argc <<< (2 &&& 31))`. -/
theorem wsB_shl2_toNat {spArgs argc : UInt32}
    (hHi : spArgs.toNat + argc.toNat * 4 ≤ 0x3C000000) :
    (spArgs + (argc <<< (2 &&& 31))).toNat = spArgs.toNat + argc.toNat * 4 := by
  have hsh : (argc <<< (2 &&& 31)).toNat = argc.toNat * 4 := by
    rw [UInt32.toNat_shiftLeft]
    have h2 : ((2 : UInt32) &&& 31).toNat % 32 = 2 := by decide
    rw [h2, Nat.shiftLeft_eq]; omega
  rw [UInt32.toNat_add, hsh]; omega

/-- Helper: `UInt32` equality from `toNat` equality. -/
theorem u32_eq_of_toNat {a b : UInt32} (h : a.toNat = b.toNat) : a = b := by
  rw [← @UInt32.ofNat_toNat a, ← @UInt32.ofNat_toNat b, h]

/-- Helper: `(spArgs + (argc <<< (2 &&& 31))) + 4 = spArgs + ((argc + 1) <<< (2 &&& 31))`. -/
theorem wsB_shl2_succ {spArgs argc : UInt32}
    (hHi : spArgs.toNat + argc.toNat * 4 + 4 ≤ 0x3C000000) :
    spArgs + (argc <<< ((2 : UInt32) &&& 31)) + (4 : UInt32) =
    spArgs + ((argc + (1 : UInt32)) <<< ((2 : UInt32) &&& 31)) := by
  apply u32_eq_of_toNat
  have h1 := wsB_shl2_toNat (spArgs := spArgs) (argc := argc) (by omega)
  have hargc1 : (argc + 1).toNat = argc.toNat + 1 := by
    rw [UInt32.toNat_add]; have h1' : (1 : UInt32).toNat = 1 := rfl; rw [h1']; omega
  have h2 := wsB_shl2_toNat (spArgs := spArgs) (argc := argc + 1) (by omega)
  rw [UInt32.toNat_add, h1, h2, hargc1]
  have h4 : (4 : UInt32).toNat = 4 := rfl; rw [h4]; omega

/-- Helper: `effectiveAddr base 0 = some base`. -/
theorem effectiveAddr_zero (base : UInt32) : effectiveAddr base 0 = some base := by
  unfold effectiveAddr
  have h := base.toNat_lt
  simp [h]

/-- Helper: calling `chk_expr_tag/a/b/c` via `pwp_call` + `exprField_pwp`. -/
theorem pwp_call_exprField {env : ModuleEnv} {m g envV lctx} (A : ArenaValid m g envV lctx)
    {fidx : Nat} {spec : FuncSpec} {off : UInt32} {e : UInt32} {is locals rest Q}
    (henv : env fidx = some spec)
    (hdec : Decode.decodeBody spec.rawBytes = some ⟨0,
      [.i32Const ((0x06800000 : UInt32) + off), .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩)
    (hp : spec.numParams = 1) (hr : spec.numResults = 1)
    (heV : A.exprValid e) (hoff : off.toNat ≤ 28)
    (hcont : PWP env is ⟨locals, g, m, m.read32 (exprAddr e + off) :: rest⟩ Q) :
    PWP env (.call fidx :: is) ⟨locals, g, m, e :: rest⟩ Q := by
  refine pwp_call (args := [e]) (rest := rest) henv hdec (by simp [popArgs, hp]) ?_
  exact exprField_pwp A heV off hoff (fun _ res hres => by
    simp only [hr, takeResults] at hres; cases hres; exact hcont)

/-- Exact spine-walk block of `$chk_infer_app` (lines 135–153 of `chkInferAppInstrs`). -/
def chkInferAppSpineBlock : Instr :=
  .block .empty
    [.loop .empty
      [.localGet 3, .call FuncId.chk_expr_tag, .i32Const 4, .i32Ne, .brIf 1,
       .localGet 3, .localGet 0, .i32Ne,
       .ifElse .empty
         [.localGet 3, .call FuncId.r2_ctx_for, .localSet 14,
          .localGet 3, .localGet 14, .call FuncId.chk_infer_cache_get, .localSet 10,
          .localGet 10,
          .ifElse .empty [.i32Const 40, .call FuncId.stat_inc, .br 3] []] [],
       .globalGet 10, .i32Const 1006632944, .i32GeU,
       .ifElse .empty
         [.localGet 1, .globalSet 10,
          .i32Const 13, .localGet 3, .i32Const 0, .call FuncId.set_error,
          .i32Const 0, .ret] [],
       .globalGet 10, .localGet 3, .call FuncId.chk_expr_b, .i32Store 2 0,
       .globalGet 10, .i32Const 4, .i32Add, .globalSet 10,
       .localGet 4, .i32Const 1, .i32Add, .localSet 4,
       .localGet 3, .call FuncId.chk_expr_a, .localSet 3,
       .br 0]]

/-- Loop invariant for `chkInferAppSpineBlock` (while `loc 10 = 0`). -/
def AppSpineInv {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    (O : AppOps env envV lctx) {m0 g0} (A0 : ArenaValid m0 g0 envV lctx)
    (origRoot spBase curRoot spArgs : UInt32) (frames : List AppFrame) : StatePred := fun s =>
  s.stack = [] ∧
  s.locals 0 = curRoot ∧ s.locals 1 = spBase ∧ s.locals 2 = spArgs ∧ s.locals 10 = 0 ∧
  s.globals 6 = g0 6 ∧ s.globals 41 = 0 ∧
  0x3B000000 ≤ spArgs.toNat ∧
  spArgs.toNat + (s.locals 4).toNat * 4 ≤ 0x3C000000 ∧
  s.globals 10 = spArgs + (s.locals 4 <<< (2 &&& 31)) ∧
  ∃ (A : ArenaValid s.mem s.globals envV lctx) (argsRev : List VExpr),
    ArenaMono A0 A ∧ O.inv A ∧
    FramesValid A origRoot spBase frames spArgs curRoot ∧
    A.exprValid curRoot ∧ A.exprValid (s.locals 3) ∧
    (A.denoteExpr (s.locals 3)).looseBVarRange = 0 ∧
    sizeOf (A.denoteExpr (s.locals 3)) < 2 ^ 31 ∧
    mkAppSpine (A.denoteExpr (s.locals 3)) argsRev.reverse = A.denoteExpr curRoot ∧
    ArgsValid A spArgs (s.locals 4).toNat argsRev ∧
    (∀ x ∈ argsRev, x.looseBVarRange = 0)

/-- Postcondition upon exiting `chkInferAppSpineBlock` (either `loc 10 = 0` or cache hit `loc 10 ≠ 0`). -/
def AppSpinePost {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    (O : AppOps env envV lctx) {m0 g0} (A0 : ArenaValid m0 g0 envV lctx)
    (origRoot spBase curRoot spArgs : UInt32) (frames : List AppFrame) : StatePred := fun s =>
  s.stack = [] ∧
  s.locals 0 = curRoot ∧ s.locals 1 = spBase ∧ s.locals 2 = spArgs ∧
  s.globals 6 = g0 6 ∧ s.globals 41 = 0 ∧
  0x3B000000 ≤ spArgs.toNat ∧
  spArgs.toNat + (s.locals 4).toNat * 4 ≤ 0x3C000000 ∧
  s.globals 10 = spArgs + (s.locals 4 <<< (2 &&& 31)) ∧
  ∃ (A : ArenaValid s.mem s.globals envV lctx) (argsRev : List VExpr),
    ArenaMono A0 A ∧ O.inv A ∧
    FramesValid A origRoot spBase frames spArgs curRoot ∧
    A.exprValid curRoot ∧ A.exprValid (s.locals 3) ∧
    (A.denoteExpr (s.locals 3)).looseBVarRange = 0 ∧
    sizeOf (A.denoteExpr (s.locals 3)) < 2 ^ 31 ∧
    mkAppSpine (A.denoteExpr (s.locals 3)) argsRev.reverse = A.denoteExpr curRoot ∧
    ArgsValid A spArgs (s.locals 4).toNat argsRev ∧
    (∀ x ∈ argsRev, x.looseBVarRange = 0) ∧
    (s.locals 10 ≠ 0 →
      A.exprValid (s.locals 10) ∧
      sizeOf (A.denoteExpr (s.locals 10)) < 2 ^ 31 ∧
      HasType envV lctx (A.denoteExpr (s.locals 3)) (A.denoteExpr (s.locals 10)))

/-- Real-bytecode `PWP` for `chkInferAppSpineBlock` (lines 135–153 of `spec_234`). -/
theorem chk_infer_app_spine_loop_pwp {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    (O : AppOps env envV lctx) {m0 g0} (A0 : ArenaValid m0 g0 envV lctx)
    {origRoot spBase curRoot spArgs : UInt32} {frames : List AppFrame} {s0 : ByteState}
    {is : List Instr} {Q : CtrlPred}
    (hInit : AppSpineInv O A0 origRoot spBase curRoot spArgs frames s0)
    (hCont : ∀ s1, AppSpinePost O A0 origRoot spBase curRoot spArgs frames s1 → PWP env is s1 Q)
    (hRet0 : ∀ st, takeResults 1 st.stack = some [0] → Q .ret st) :
    PWP env (chkInferAppSpineBlock :: is) s0 Q := by
  let Inv := AppSpineInv O A0 origRoot spBase curRoot spArgs frames
  let Post := AppSpinePost O A0 origRoot spBase curRoot spArgs frames
  apply pwp_block
  refine pwp_loop Inv hInit ?_
  intro s hI
  cases s with | mk locals globals mem stack =>
  dsimp only [Inv, AppSpineInv] at hI
  rcases hI with ⟨hSt, hL0, hL1, hL2, hL10, hG6, hG41, hSpLo, hSpHi, hG10,
    A, argsRev, hMono, hInv, hFr, hRtV, hCurV, hCurCl, hCurSz, hSpine, hArgs, hArgsCl⟩
  subst hSt
  -- Step 1: `chk_expr_tag(loc 3) != 4` then `brIf 1`
  apply pwp_localGet
  refine pwp_call_exprField A O.hEnv206 decode_spec_206 rfl rfl hCurV (by decide) ?_
  apply pwp_i32Const; apply pwp_i32Ne
  apply pwp_brIf
  · -- `tag != 4` -> `br 1` exits `.loop` and `.block` with `Post`
    intro _
    exact hCont _ ⟨rfl, hL0, hL1, hL2, hG6, hG41, hSpLo, hSpHi, hG10,
      A, argsRev, hMono, hInv, hFr, hRtV, hCurV, hCurCl, hCurSz, hSpine, hArgs, hArgsCl,
      fun h => absurd hL10 h⟩
  · -- `tag == 4`: extract `App fn arg`
    intro hTagEq
    have hTag4 : mem.read32 (exprAddr (locals 3)) = 4 := by
      rw [show exprAddr (locals 3) + 0 = exprAddr (locals 3) by simp] at hTagEq
      simp only [boolToU32] at hTagEq
      by_cases h : (mem.read32 (exprAddr (locals 3)) != 4) = true
      · simp [h] at hTagEq
      · exact beq_iff_eq.mp (by simpa using h)
    have hSpec := A.expr_node_spec (locals 3) hCurV
    have hAppEx : ∃ fn arg, A.denoteExpr (locals 3) = .app fn arg ∧
        A.exprValid (mem.read32 (exprAddr (locals 3) + 4)) ∧
        A.denoteExpr (mem.read32 (exprAddr (locals 3) + 4)) = fn ∧
        A.exprValid (mem.read32 (exprAddr (locals 3) + 8)) ∧
        A.denoteExpr (mem.read32 (exprAddr (locals 3) + 8)) = arg := by
      cases hd : A.denoteExpr (locals 3) with
      | app fn arg =>
        simp only [hd] at hSpec
        rcases hSpec with ⟨_, hvA, hdA, hvB, hdB⟩
        exact ⟨fn, arg, rfl, hvA, hdA, hvB, hdB⟩
      | bvar _ | fvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
      | letE _ _ _ _ | litNat _ _ _ | litStr _ | proj _ _ _ | mdata _ =>
        simp only [hd] at hSpec
        rcases hSpec with ⟨ht, _⟩
        rw [hTag4] at ht; cases ht
    rcases hAppEx with ⟨fn, arg, hApp, _, _, hCurB, hDenB⟩
    have hFnCl : fn.looseBVarRange = 0 := by
      rw [hApp] at hCurCl; simp only [VExpr.looseBVarRange, Nat.max_eq_zero_iff] at hCurCl; exact hCurCl.1
    have hArgCl : arg.looseBVarRange = 0 := by
      rw [hApp] at hCurCl; simp only [VExpr.looseBVarRange, Nat.max_eq_zero_iff] at hCurCl; exact hCurCl.2
    have hFnSz : sizeOf fn < 2 ^ 31 := by
      rw [hApp] at hCurSz
      have : sizeOf fn < sizeOf (VExpr.app fn arg) := by simp [VExpr.app.sizeOf_spec]; omega
      omega
    -- Continuation after cache check (with arbitrary `locals'` agreeing with `locals` on `0,1,2,3,4,10`)
    have hAfterCache : ∀ (locals' : Nat → UInt32),
        locals' 0 = curRoot → locals' 1 = spBase → locals' 2 = spArgs →
        locals' 3 = locals 3 → locals' 4 = locals 4 → locals' 10 = 0 →
        PWP env
          [.globalGet 10, .i32Const 1006632944, .i32GeU,
           .ifElse .empty
             [.localGet 1, .globalSet 10,
              .i32Const 13, .localGet 3, .i32Const 0, .call FuncId.set_error,
              .i32Const 0, .ret] [],
           .globalGet 10, .localGet 3, .call FuncId.chk_expr_b, .i32Store 2 0,
           .globalGet 10, .i32Const 4, .i32Add, .globalSet 10,
           .localGet 4, .i32Const 1, .i32Add, .localSet 4,
           .localGet 3, .call FuncId.chk_expr_a, .localSet 3,
           .br 0]
          ⟨locals', globals, mem, []⟩
          (fun c s' => match c with
            | .normal => PWP env [] s' (fun c1 s1 => match c1 with
                | .normal => PWP env is s1 Q | .br 0 => PWP env is s1 Q
                | .br (d + 1) => Q (.br d) s1 | .ret => Q .ret s1)
            | .br 0 => Inv s'
            | .br (d + 1) => match Control.br d with
                | .normal => PWP env is s' Q | .br 0 => PWP env is s' Q
                | .br (d' + 1) => Q (.br d') s' | .ret => Q .ret s'
            | .ret => match Control.ret with
                | .normal => PWP env is s' Q | .br 0 => PWP env is s' Q
                | .br (d' + 1) => Q (.br d') s' | .ret => Q .ret s') := by
      intro locals' h0' h1' h2' h3' h4' h10'
      apply pwp_globalGet; apply pwp_i32Const; apply pwp_i32GeU
      apply pwp_ifElse
      · -- Overflow: `globals 10 >= 1006632944` -> set_error + return 0
        intro _
        apply pwp_localGet; apply pwp_globalSet
        apply pwp_i32Const; apply pwp_localGet; apply pwp_i32Const
        obtain ⟨spE, bE, hspE, hbE, hpE, hrE, hPwpE⟩ :=
          O.setError_pwp mem (setAt globals 10 (locals' 1)) 13 (locals' 3) 0
        refine pwp_call (args := [13, locals' 3, 0]) (rest := []) hspE hbE (by simp [popArgs, hpE]) ?_
        refine hPwpE.weaken (fun c1 st1 h1 hcc res hres => ?_)
        have _ := h1 hcc
        simp only [hrE, takeResults] at hres; cases hres
        apply pwp_i32Const; apply pwp_ret
        exact hRet0 _ (by simp [takeResults])
      · -- Not overflow: store `arg`, bump `g 10`, `loc 4`, step `loc 3 := fn`, `br 0`
        intro hNoOv
        apply pwp_nil
        have hG10Nat : (globals 10).toNat = spArgs.toNat + (locals 4).toNat * 4 := by
          rw [hG10]; exact wsB_shl2_toNat hSpHi
        have hG10Lt : (globals 10).toNat < 1006632944 := by
          simp only [boolToU32] at hNoOv
          by_cases h : globals 10 ≥ 1006632944
          · simp [h] at hNoOv
          · have : ¬ (1006632944 ≤ (globals 10).toNat) := fun h' => h (UInt32.le_iff_toNat_le.mpr h')
            omega
        apply pwp_globalGet; apply pwp_localGet
        rw [h3']
        refine pwp_call_exprField A O.hEnv208 decode_spec_208 rfl rfl hCurV (by decide) ?_
        apply pwp_i32Store
        intro addr heff hBnd
        rw [effectiveAddr_zero] at heff; cases heff
        let m' := write32Raw mem (globals 10) (mem.read32 (exprAddr (locals 3) + 8))
        have hStoreEq : mem.store32 (globals 10) (mem.read32 (exprAddr (locals 3) + 8)) = some m' :=
          store32_eq_some_write32Raw hBnd
        have hSz' : m'.sizeBytes = mem.sizeBytes := ByteMem.store32_sizeBytes hStoreEq
        have hMemOut : ∀ x : UInt32, (x.toNat < 0x3B000000 ∨ 0x3C000000 ≤ x.toNat) →
            m'.read8 x = mem.read8 x := fun x hx =>
          ByteMem.read8_store32_disjoint hStoreEq (by omega) (by omega)
        let g' := setAt globals 10 (globals 10 + 4)
        have hGOut : ∀ k, k ≠ 10 → g' k = globals k := fun k hk => by simp [g', setAt, hk]
        let A' : ArenaValid m' g' envV lctx := ArenaValid.of_workStackB_mod A hSz' hGOut hMemOut
        have hMonoStep : ArenaMono A A' := ⟨fun _ hv => ⟨hv, rfl⟩, fun _ hv => ⟨hv, rfl⟩⟩
        have hInv' : O.inv A' := O.inv_wsB A hSz' hGOut hMemOut hInv
        apply pwp_globalGet; apply pwp_i32Const; apply pwp_i32Add; apply pwp_globalSet
        apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Add; apply pwp_localSet
        apply pwp_localGet
        have hloc3' : setAt locals' 4 (locals' 4 + 1) 3 = locals 3 := by simp [setAt, h3']
        rw [hloc3']
        refine pwp_call_exprField A' O.hEnv207 decode_spec_207 rfl rfl (hMonoStep.1 _ hCurV).1 (by decide) ?_
        apply pwp_localSet; apply pwp_br
        -- Extract validity and denotation of `m'.read32 (exprAddr (locals 3) + 4)` directly from `A'.expr_node_spec`!
        have hSpec' := A'.expr_node_spec (locals 3) (hMonoStep.1 _ hCurV).1
        have hApp' : A'.denoteExpr (locals 3) = .app fn arg := (hMonoStep.1 _ hCurV).2.trans hApp
        simp only [hApp'] at hSpec'
        rcases hSpec' with ⟨_, hCurA', hDenA', _, _⟩
        have hArgc1 : (locals 4 + 1).toNat = (locals 4).toNat + 1 := by
          rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; rw [this]; omega
        have hSliceFr : memSliceAgree mem m' spBase.toNat spArgs.toNat := fun x hx1 hx2 =>
          ByteMem.read8_store32_disjoint hStoreEq (by omega) (by omega)
        have hFr' : FramesValid A' origRoot spBase frames spArgs curRoot :=
          hFr.of_mono_slice hMonoStep hSliceFr
        have hArgs' : ArgsValid A' spArgs (locals 4 + 1).toNat (argsRev ++ [arg]) := by
          rw [hArgc1]
          have hSlotEq : spArgs + UInt32.ofNat ((locals 4).toNat * 4) = globals 10 := by
            apply u32_eq_of_toNat
            rw [UInt32.toNat_add, ofNat_toNat_lt (by omega), hG10Nat]; omega
          refine ⟨by simp [hArgs.1], by omega, by unfold Kernel.memSizeBytes; omega, fun k hk => ?_⟩
          by_cases hkl : k < argsRev.length
          · have hget : (argsRev ++ [arg])[k]'hk = argsRev[k]'hkl := List.getElem_append_left hkl
            rw [hget]
            have hkLt : k < (locals 4).toNat := by rw [← hArgs.1]; exact hkl
            have hSlotK : (spArgs + UInt32.ofNat (k * 4)).toNat = spArgs.toNat + k * 4 := by
              rw [UInt32.toNat_add, ofNat_toNat_lt (by omega)]; omega
            rw [ByteMem.read32_store32_disjoint hStoreEq (by omega) (by omega) (by omega)]
            have ⟨hv, hd⟩ := hArgs.2.2.2 k hkl
            exact ⟨(hMonoStep.1 _ hv).1, (hMonoStep.1 _ hv).2.trans hd⟩
          · have hkeq : k = (locals 4).toNat := by
              have hlen : (argsRev ++ [arg]).length = argsRev.length + 1 := by simp
              have := hArgs.1
              omega
            subst hkeq
            have hget : (argsRev ++ [arg])[(locals 4).toNat]'hk = arg := by simp [hArgs.1]
            rw [hget, hSlotEq, ByteMem.read32_store32_same hStoreEq (by omega)]
            exact ⟨(hMonoStep.1 _ hCurB).1, (hMonoStep.1 _ hCurB).2.trans hDenB⟩
        refine ⟨rfl, by simp [setAt, h0'], by simp [setAt, h1'], by simp [setAt, h2'],
          by simp [setAt, h10'], by simp [g', setAt, hG6], by simp [g', setAt, hG41], hSpLo, ?_, ?_,
          A', argsRev ++ [arg], ArenaMono.trans hMono hMonoStep, hInv', hFr',
          (hMonoStep.1 _ hRtV).1, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [setAt, show (4 == 3) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, h4']
          omega
        · simp only [g', setAt, show (4 == 3) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, h4', hG10]
          exact wsB_shl2_succ (by omega)
        · simp only [setAt, beq_self_eq_true, ↓reduceIte]; exact hCurA'
        · simp only [setAt, beq_self_eq_true, ↓reduceIte]; rw [hDenA']; exact hFnCl
        · simp only [setAt, beq_self_eq_true, ↓reduceIte]; rw [hDenA']; exact hFnSz
        · simp only [setAt, beq_self_eq_true, ↓reduceIte]
          rw [hDenA', (hMonoStep.1 _ hRtV).2, mkAppSpine_rev_snoc, ← hApp]; exact hSpine
        · simp only [setAt, show (4 == 3) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, h4']
          exact hArgs'
        · intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hArgsCl x hx
          · exact hArgCl
    -- Step 2: `if (cur != curRoot)` check cache
    apply pwp_localGet; apply pwp_localGet; apply pwp_i32Ne
    apply pwp_ifElse
    · intro _
      apply pwp_localGet
      obtain ⟨spC, bC, hspC, hbC, hpC, hrC, hPwpC⟩ := O.r2CtxFor_pwp mem globals (locals 3)
      refine pwp_call (args := [locals 3]) (rest := []) hspC hbC (by simp [popArgs, hpC]) ?_
      refine hPwpC.weaken (fun c1 st1 h1 hcc res hres => ?_)
      obtain ⟨ctxKey, rfl⟩ := takeResults_one_eq (by simpa [hrC] using hres)
      obtain ⟨hMemC, hGlobC⟩ := h1 hcc ctxKey (by simpa [hrC] using hres)
      rw [hMemC, hGlobC]
      apply pwp_localSet; apply pwp_localGet; apply pwp_localGet
      simp only [setAt, show (3 == 14) = false by decide, beq_self_eq_true, ↓reduceIte]
      obtain ⟨spG, bG, hspG, hbG, hpG, hrG, hPwpG⟩ := O.cacheGet_pwp A hInv (locals 3) ctxKey hCurV
      refine pwp_call (args := [locals 3, ctxKey]) (rest := []) hspG hbG (by simp [popArgs, hpG]) ?_
      refine hPwpG.weaken (fun c2 st2 h2 hcc2 res2 hres2 => ?_)
      obtain ⟨tyHit, rfl⟩ := takeResults_one_eq (by simpa [hrG] using hres2)
      obtain ⟨hMemG, hGlobG, hHit⟩ := h2 hcc2 tyHit (by simpa [hrG] using hres2)
      rw [hMemG, hGlobG]
      apply pwp_localSet; apply pwp_localGet
      apply pwp_ifElse
      · -- Cache hit (`tyHit != 0`): `stat_inc 40`, then `br 3` exits `.block`!
        intro hHitNe
        have hNe0 : tyHit ≠ 0 := by
          simp only [setAt, beq_self_eq_true, ↓reduceIte] at hHitNe
          exact fun h => by simp [h] at hHitNe
        apply pwp_i32Const
        obtain ⟨spS, bS, hspS, hbS, hpS, hrS, hPwpS⟩ := O.statInc_pwp A hInv 40 (by decide)
        refine pwp_call (args := [40]) (rest := []) hspS hbS (by simp [popArgs, hpS]) ?_
        refine hPwpS.weaken (fun c3 st3 h3 hcc3 res3 hres3 => ?_)
        obtain ⟨_, hGlobS, _, hMemOutS, A1, hMono1, hInv1⟩ := h3 hcc3
        simp only [hrS, takeResults] at hres3; cases hres3
        have hWsBS : memSliceAgree mem st3.mem 0x3B000000 0x3C000000 :=
          fun x hx1 _ => hMemOutS x (Or.inr (by have h40 : (40 : UInt32).toNat = 40 := rfl; omega))
        have hFr1 : FramesValid A1 origRoot spBase frames spArgs curRoot :=
          hFr.of_mono_wsB hMono1 hWsBS
        have hArgs1 : ArgsValid A1 spArgs (locals 4).toNat argsRev := by
          refine ⟨hArgs.1, hArgs.2.1, hArgs.2.2.1, fun k hk => ?_⟩
          have hkLt : k < (locals 4).toNat := by rw [← hArgs.1]; exact hk
          have hSlot : (spArgs + UInt32.ofNat (k * 4)).toNat = spArgs.toNat + k * 4 := by
            rw [UInt32.toNat_add, ofNat_toNat_lt (by omega)]; omega
          rw [read32_eq_of_memSliceAgree hWsBS (by omega) (by omega) (by omega)]
          have ⟨hv, hd⟩ := hArgs.2.2.2 k hk
          exact ⟨(hMono1.1 _ hv).1, (hMono1.1 _ hv).2.trans hd⟩
        have hHit1 := hHit hNe0
        apply pwp_br
        refine hCont _ ⟨rfl, by simp [setAt, hL0], by simp [setAt, hL1], by simp [setAt, hL2],
          by rw [hGlobS]; exact hG6, by rw [hGlobS]; exact hG41, hSpLo, hSpHi,
          by rw [hGlobS]; exact hG10,
          A1, argsRev, ArenaMono.trans hMono hMono1, hInv1, hFr1,
          (hMono1.1 _ hRtV).1,
          by simp [setAt]; exact (hMono1.1 _ hCurV).1,
          by simp [setAt]; rw [(hMono1.1 _ hCurV).2]; exact hCurCl,
          by simp [setAt]; rw [(hMono1.1 _ hCurV).2]; exact hCurSz,
          by simp [setAt]; rw [(hMono1.1 _ hRtV).2, (hMono1.1 _ hCurV).2]; exact hSpine,
          by simp [setAt]; exact hArgs1, hArgsCl,
          fun _ => by
            simp only [setAt, beq_self_eq_true, show (3 == 10) = false by decide,
              show (3 == 14) = false by decide, Bool.false_eq_true, ↓reduceIte]
            exact ⟨(hMono1.1 _ hHit1.1).1,
              by rw [(hMono1.1 _ hHit1.1).2]; exact hHit1.2.1,
              by rw [(hMono1.1 _ hCurV).2, (hMono1.1 _ hHit1.1).2]; exact hHit1.2.2⟩⟩
      · -- Cache miss (`tyHit == 0`): continue to `hAfterCache`
        intro hHitEq
        have hEq0 : tyHit = 0 := by
          simp only [setAt, beq_self_eq_true, ↓reduceIte] at hHitEq
          exact beq_iff_eq.mp (by simpa using hHitEq)
        exact pwp_nil (pwp_nil (hAfterCache _ (by simp [setAt, hL0]) (by simp [setAt, hL1]) (by simp [setAt, hL2])
          (by simp [setAt]) (by simp [setAt]) (by simp [setAt, hEq0])))
    · intro _
      exact pwp_nil (hAfterCache _ hL0 hL1 hL2 rfl rfl hL10)

end Proofs.InferAppBinder
