import Proofs.InferAppBinder.BinderUpLoops

/-!
  `Proofs.InferAppBinder.BinderDownHelpers` — Helper Lemmas for the `$chk_infer_binder` Down-Loop:
  - `argsValid_of_mono_wsB`: preserves `ArgsValid` across `ArenaMono` + `workStackBAgree`
  - `argsValid_snoc_store`: extends `ArgsValid` when storing a new fvar at `spBase + i*4`
  - `spineLctx_step`: one-step unfolding of `spineLctx`
  - `BinderDownInv`: loop invariant predicate for the `$down` loop (lines 44–70 of `spec_240`)
  - `chk_infer_binder_down_push_pwp`: real-bytecode `PWP` for the push tail (lines 61–70 of `spec_240`)
-/

namespace Proofs.InferAppBinder

open Wasm Wasm.Hoare Wasm.VCG Spec Generated.All Generated.Vertical
open Proofs.VerticalCore Proofs.SubstRec Proofs.SubstAbstract

/-- Helper: `ArgsValid` is preserved by `ArenaMono` + `workStackBAgree` when the buffer is in Work Stack B. -/
theorem argsValid_of_mono_wsB {m m' : ByteMem} {g g' : Nat → UInt32} {envV : VEnv} {lctx lctx' : VLctx}
    {A : ArenaValid m g envV lctx} {A' : ArenaValid m' g' envV lctx'}
    (hMono : ArenaMono A A') (hws : workStackBAgree m m')
    {spBase : UInt32} {k : Nat} {args : List VExpr}
    (hLo : 0x3B000000 ≤ spBase.toNat) (hHi : spBase.toNat + k * 4 ≤ 0x3C000000)
    (hV : ArgsValid A spBase k args) :
    ArgsValid A' spBase k args := by
  refine ⟨hV.1, hV.2.1, hV.2.2.1, fun j hj => ?_⟩
  have hjLt : j < k := by rw [← hV.1]; exact hj
  have ⟨hv, hd⟩ := hV.2.2.2 j hj
  have hadd : (spBase + UInt32.ofNat (j * 4)).toNat = spBase.toNat + j * 4 := by
    rw [UInt32.toNat_add, ofNat_toNat_lt (by omega)]; omega
  have hread := read32_eq_of_workStackBAgree hws (a := spBase + UInt32.ofNat (j * 4))
    (by omega) (by omega)
  rw [hread]
  exact ⟨(hMono.1 _ hv).1, (hMono.1 _ hv).2.trans hd⟩

/-- Helper: storing `fId` at `spBase + k*4` extends `ArgsValid` from `k` to `k + 1`. -/
theorem argsValid_snoc_store {m m' : ByteMem} {g : Nat → UInt32} {envV : VEnv} {lctx : VLctx}
    {A : ArenaValid m g envV lctx} {A' : ArenaValid m' g envV lctx}
    (hMono : ArenaMono A A')
    {spBase idx fId : UInt32} {args : List VExpr} {eNew : VExpr}
    (hLo : 0x3B000000 ≤ spBase.toNat) (hHi : spBase.toNat + (idx.toNat + 1) * 4 ≤ 0x3C000000)
    (hMemBnd : spBase.toNat + (idx.toNat + 1) * 4 ≤ Kernel.memSizeBytes)
    (hStore : m.store32 (spBase + (idx <<< (2 &&& 31))) fId = some m')
    (hV : ArgsValid A spBase idx.toNat args)
    (hfV : A'.exprValid fId) (hfD : A'.denoteExpr fId = eNew) :
    ArgsValid A' spBase (idx.toNat + 1) (args ++ [eNew]) := by
  have ⟨hAddr, _, _⟩ := wsB_slot_addr (base := spBase) (idx := idx) hLo hHi
  refine ⟨by simp [hV.1], by omega, hMemBnd, fun j hj => ?_⟩
  have hjLt : j < idx.toNat + 1 := by simp [hV.1] at hj; omega
  have hSlot : (spBase + UInt32.ofNat (j * 4)).toNat = spBase.toNat + j * 4 := by
    rw [UInt32.toNat_add, ofNat_toNat_lt (by omega)]; omega
  by_cases hjeq : j = idx.toNat
  · subst hjeq
    have hEqAddr : spBase + UInt32.ofNat (idx.toNat * 4) = spBase + (idx <<< (2 &&& 31)) :=
      UInt32.toNat_inj.mp (by rw [hSlot, hAddr])
    rw [hEqAddr, ByteMem.read32_store32_same hStore (by omega)]
    simp only [List.getElem_append_right (by rw [hV.1]; exact Nat.le_refl _), hV.1, Nat.sub_self,
      List.getElem_cons_zero]
    exact ⟨hfV, hfD⟩
  · have hjStrict : j < idx.toNat := by omega
    have hDisj : (spBase + (idx <<< (2 &&& 31))).toNat + 4 ≤ (spBase + UInt32.ofNat (j * 4)).toNat ∨
        (spBase + UInt32.ofNat (j * 4)).toNat + 4 ≤ (spBase + (idx <<< (2 &&& 31))).toNat := Or.inr (by omega)
    rw [ByteMem.read32_store32_disjoint hStore (by omega) (by omega) hDisj]
    have ⟨hv, hd⟩ := hV.2.2.2 j (by rw [hV.1]; exact hjStrict)
    simp only [List.getElem_append_left (show j < args.length by rw [hV.1]; exact hjStrict)]
    exact ⟨(hMono.1 _ hv).1, (hMono.1 _ hv).2.trans hd⟩

/-- Helper: `spineLctx` step when `i < bs.length`. -/
theorem spineLctx_step (lctx : VLctx) (fvarBase : Nat) (bs : List (VName × VExpr × UInt32))
    (i : Nat) (hi : i < bs.length) :
    spineLctx lctx fvarBase bs (i + 1) =
      { fvarId := UInt32.ofNat (fvarBase + 1 + i),
        type := VExpr.instantiateRevClosed
          ((List.range i).map (fun j => VExpr.fvar (UInt32.ofNat (fvarBase + 1 + j)))) 0 (bs[i]'hi).2.1,
        val? := none } :: spineLctx lctx fvarBase bs i := by
  unfold spineLctx
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [hi, ↓reduceDIte]

/-- Loop invariant for the `$down` loop (lines 44–70 of `spec_240`). -/
def BinderDownInv {env : ModuleEnv} {envV : VEnv} {lctx0 : VLctx}
    (O : BinderOps env envV) {m g} (A : ArenaValid m g envV lctx0)
    (loc : Nat → UInt32) (root isForall spBase spAux lctxBase n : UInt32)
    (bs : List (VName × VExpr × UInt32)) (bodyExpr : VExpr)
    (hbsLen : bs.length = n.toNat) : StatePred := fun s =>
  s.stack = [] ∧ s.globals 10 = g 10 ∧ s.globals 41 = g 41 ∧
  (∀ k, k ≠ 5 → k ≠ 7 → k ≠ 9 → k ≠ 10 → k ≠ 12 → s.locals k = loc k) ∧
  ∃ hiLe : (s.locals 7).toNat ≤ n.toNat,
  s.globals 6 = UInt32.ofNat (lctxBase.toNat + (s.locals 7).toNat) ∧
  ∃ A1 : ArenaValid s.mem s.globals envV (spineLctx lctx0 lctxBase.toNat bs (s.locals 7).toNat),
    ArenaMono A A1 ∧ O.inv A1 ∧
    A1.exprValid (s.locals 5) ∧
    sizeOf (A1.denoteExpr (s.locals 5)) ≤ sizeOf (A.denoteExpr root) ∧
    A1.denoteExpr (s.locals 5) =
      (if isForall != 0 then wrapForall (bs.drop (s.locals 7).toNat) bodyExpr
       else wrapLam (bs.drop (s.locals 7).toNat) bodyExpr) ∧
    ArgsValid A1 spBase (s.locals 7).toNat
      ((List.range (s.locals 7).toNat).map (fun j => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)))) ∧
    (∀ (j : Nat) (hj : j < (s.locals 7).toNat),
      let fid := UInt32.ofNat (lctxBase.toNat + 1 + j)
      let fvs := (List.range j).map (fun k => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + k)))
      VLctx.find? (spineLctx lctx0 lctxBase.toNat bs j) fid = none ∧
      ∃ u : VLevel, HasType envV (spineLctx lctx0 lctxBase.toNat bs j)
        (VExpr.instantiateRevClosed fvs 0 (bs[j]'(by omega)).2.1) (.sort u)) ∧
    ((isForall != 0) = true → ∃ us : List VLevel, ∃ husL : us.length = (s.locals 7).toNat,
      (∀ (j : Nat) (hj : j < (s.locals 7).toNat),
        let uId := s.mem.read32 (spAux + (UInt32.ofNat j <<< (2 &&& 31)))
        A1.lvlValid uId ∧ A1.denoteLevel uId = us[j]'(by omega)) ∧
      (∀ (j : Nat) (hj : j < (s.locals 7).toNat),
        let fid := UInt32.ofNat (lctxBase.toNat + 1 + j)
        let fvs := (List.range j).map (fun k => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + k)))
        VLctx.find? (spineLctx lctx0 lctxBase.toNat bs j) fid = none ∧
        HasType envV (spineLctx lctx0 lctxBase.toNat bs j)
          (VExpr.instantiateRevClosed fvs 0 (bs[j]'(by omega)).2.1) (.sort (us[j]'(by omega))))) ∧
    (isForall = 0 → ∀ (j : Nat) (hj : j < (s.locals 7).toNat),
      let bId := s.mem.read32 (spAux + (UInt32.ofNat j <<< (2 &&& 31)))
      A1.exprValid bId ∧
      ∃ bd, A1.denoteExpr bId = .lam (bs[j]'(by omega)).1 (bs[j]'(by omega)).2.1 bd (bs[j]'(by omega)).2.2)

/-- Real-bytecode `PWP` for the push-and-advance tail of the `$down` loop (lines 61–70 of `spec_240`). -/
theorem chk_infer_binder_down_push_pwp
    {env : ModuleEnv} {envV : VEnv} {lctx0 : VLctx}
    (O : BinderOps env envV) {m g} (A : ArenaValid m g envV lctx0)
    (loc : Nat → UInt32) (root isForall spBase spAux lctxBase n : UInt32)
    (bs : List (VName × VExpr × UInt32)) (bodyExpr : VExpr)
    (hbsLen : bs.length = n.toNat)
    (hl2 : loc 2 = spBase)
    (hBaseLo : 0x3B000000 ≤ spBase.toNat)
    (hAuxEq : spAux.toNat = spBase.toNat + n.toNat * 4)
    (hAuxHi : spAux.toNat + n.toNat * 4 ≤ 0x3C000000)
    (hLctxBnd : lctxBase.toNat + n.toNat < 2 ^ 32)
    {tail : List Instr} {Q : CtrlPred}
    (hFail : ∀ s : ByteState, s.stack = [] → Kernel.memSizeBytes ≤ s.mem.sizeBytes → Q (.br 0) s)
    {m3 g3} {cur i domId : UInt32} (hiStrict : i.toNat < n.toNat)
    (A3 : ArenaValid m3 g3 envV (spineLctx lctx0 lctxBase.toNat bs i.toNat))
    (loc3 : Nat → UInt32)
    (hExt03 : ArenaMono A A3) (hInv3 : O.inv A3)
    (hg63 : g3 6 = UInt32.ofNat (lctxBase.toNat + i.toNat))
    (hg103 : g3 10 = g 10) (hg413 : g3 41 = g 41)
    (hloc3K : ∀ k, k ≠ 5 → k ≠ 7 → k ≠ 9 → k ≠ 10 → k ≠ 12 → loc3 k = loc k)
    (hloc35 : loc3 5 = cur) (hloc37 : loc3 7 = i) (hloc39 : loc3 9 = domId)
    (hcurV3 : A3.exprValid cur)
    (hcurSz : sizeOf (A3.denoteExpr cur) ≤ sizeOf (A.denoteExpr root))
    (hcurD3 : A3.denoteExpr cur =
      if isForall != 0 then wrapForall (bs.drop i.toNat) bodyExpr else wrapLam (bs.drop i.toNat) bodyExpr)
    (hdomV3 : A3.exprValid domId)
    (hdomD3 : A3.denoteExpr domId = VExpr.instantiateRevClosed
      ((List.range i.toNat).map (fun j => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)))) 0
      (bs[i.toNat]'(by omega)).2.1)
    (hArgs3 : ArgsValid A3 spBase i.toNat
      ((List.range i.toNat).map (fun j => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)))))
    (hDomsOld : ∀ (j : Nat) (hj : j < i.toNat),
      let fid := UInt32.ofNat (lctxBase.toNat + 1 + j)
      let fvs := (List.range j).map (fun k => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + k)))
      VLctx.find? (spineLctx lctx0 lctxBase.toNat bs j) fid = none ∧
      ∃ u : VLevel, HasType envV (spineLctx lctx0 lctxBase.toNat bs j)
        (VExpr.instantiateRevClosed fvs 0 (bs[j]'(by omega)).2.1) (.sort u))
    (hDomSort : ∃ u : VLevel, HasType envV (spineLctx lctx0 lctxBase.toNat bs i.toNat)
      (VExpr.instantiateRevClosed
        ((List.range i.toNat).map (fun j => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)))) 0
        (bs[i.toNat]'(by omega)).2.1) (.sort u))
    (hForall3 : (isForall != 0) = true → ∃ us : List VLevel, ∃ husL : us.length = i.toNat + 1,
      (∀ (j : Nat) (hj : j < i.toNat + 1),
        let uId := m3.read32 (spAux + (UInt32.ofNat j <<< (2 &&& 31)))
        A3.lvlValid uId ∧ A3.denoteLevel uId = us[j]'(by omega)) ∧
      (∀ (j : Nat) (hj : j < i.toNat + 1),
        let fid := UInt32.ofNat (lctxBase.toNat + 1 + j)
        let fvs := (List.range j).map (fun k => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + k)))
        (j < i.toNat → VLctx.find? (spineLctx lctx0 lctxBase.toNat bs j) fid = none) ∧
        HasType envV (spineLctx lctx0 lctxBase.toNat bs j)
          (VExpr.instantiateRevClosed fvs 0 (bs[j]'(by omega)).2.1) (.sort (us[j]'(by omega)))))
    (hLam3 : isForall = 0 → ∀ (j : Nat) (hj : j < i.toNat + 1),
      let bId := m3.read32 (spAux + (UInt32.ofNat j <<< (2 &&& 31)))
      A3.exprValid bId ∧
      ∃ bd, A3.denoteExpr bId = .lam (bs[j]'(by omega)).1 (bs[j]'(by omega)).2.1 bd (bs[j]'(by omega)).2.2) :
    PWP env
      [.localGet 5, .call FuncId.chk_expr_a, .localGet 9, .i32Const 0,
       .localGet 5, .call FuncId.chk_expr_d, .call FuncId.r2_lctx_push, .localSet 12,
       .localGet 12, .i32Eqz, .brIf 2,
       .localGet 2, .localGet 7, .i32Const 2, .i32Shl, .i32Add,
       .localGet 12, .call FuncId.expr_mk_fvar, .i32Store 2 0,
       .localGet 5, .call FuncId.chk_expr_c, .localSet 5,
       .localGet 7, .i32Const 1, .i32Add, .localSet 7, .br 0]
      ⟨loc3, g3, m3, []⟩
      (fun c s' => match c with
        | .normal => PWP env [] s' (fun c st1 => match c with
            | .normal => PWP env tail st1 Q | .br 0 => PWP env tail st1 Q
            | .br (.succ d) => Q (.br d) st1 | .ret => Q .ret st1)
        | .br 0 => BinderDownInv O A loc root isForall spBase spAux lctxBase n bs bodyExpr hbsLen s'
        | .br (.succ d) => match Control.br d with
            | .normal => PWP env tail s' Q | .br 0 => PWP env tail s' Q
            | .br (.succ d') => Q (.br d') s' | .ret => Q .ret s'
        | .ret => Q .ret s') := by
  have hDrop : bs.drop i.toNat = bs[i.toNat]'(by omega) :: bs.drop (i.toNat + 1) :=
    List.drop_eq_getElem_cons (by omega)
  have hbodySz : sizeOf (if isForall != 0 then wrapForall (bs.drop (i.toNat + 1)) bodyExpr
      else wrapLam (bs.drop (i.toNat + 1)) bodyExpr) ≤ sizeOf (A3.denoteExpr cur) := by
    by_cases hF : (isForall != 0) = true
    · simp only [hF, ↓reduceIte] at hcurD3 ⊢; rw [hDrop, wrapForall] at hcurD3; rw [hcurD3]; simp; omega
    · simp only [hF, Bool.false_eq_true, ↓reduceIte] at hcurD3 ⊢; rw [hDrop, wrapLam] at hcurD3; rw [hcurD3]; simp; omega
  apply pwp_localGet
  refine pwp_call O.hEnv207 decode_spec_207 rfl ?_
  simp only [hloc35, List.nil_append]
  refine exprField_pwp A3 hcurV3 4 (by decide) ?_
  intro _ resA htrA
  obtain ⟨aVal, rfl⟩ := takeResults_one_eq htrA
  change takeResults 1 [m3.read32 (exprAddr cur + 4)] = some [aVal] at htrA
  simp [takeResults] at htrA; subst htrA
  simp only [List.cons_append, List.nil_append]
  apply pwp_localGet; apply pwp_i32Const; apply pwp_localGet
  refine pwp_call O.hEnv210 decode_spec_210 rfl ?_
  simp only [hloc35, List.nil_append]
  refine exprField_pwp A3 hcurV3 16 (by decide) ?_
  intro _ resD htrD
  obtain ⟨dVal, rfl⟩ := takeResults_one_eq htrD
  change takeResults 1 [m3.read32 (exprAddr cur + 16)] = some [dVal] at htrD
  simp [takeResults] at htrD; subst htrD
  simp only [List.cons_append, List.nil_append, hloc39]
  obtain ⟨spP, bdP, hEP, hDP, hPP, hRP, hPwpP⟩ :=
    O.lctxPush_pwp A3 hInv3 (m3.read32 (exprAddr cur + 4)) domId 0
      (m3.read32 (exprAddr cur + 16)) hdomV3 rfl
  refine pwp_call hEP hDP (by rw [hPP]; rfl) ?_
  simp only [List.nil_append]
  refine hPwpP.weaken ?_
  intro cP stP hP hokP resP htrP
  rw [hRP] at htrP
  obtain ⟨fid, rfl⟩ := takeResults_one_eq htrP
  obtain ⟨hszP, hwsP, hg10P, hg41P, hPOk⟩ := hP hokP fid htrP
  simp only [List.cons_append, List.nil_append]
  apply pwp_localSet; apply pwp_localGet; apply pwp_i32Eqz
  apply pwp_brIf
  · intro _; exact hFail _ rfl (by rw [hszP]; exact A3.mem_size)
  · intro hfidNz
    have hfidNe0 : fid ≠ 0 := by intro h; subst h; simp [setAt, Wasm.boolToU32] at hfidNz
    obtain ⟨hfidEq, hg6P, _, hFreshI, A4, hExt34, hInv4⟩ := hPOk hfidNe0
    have hfidVal : fid = UInt32.ofNat (lctxBase.toNat + 1 + i.toNat) := by
      rw [hfidEq, hg63]; apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_add, ofNat_toNat_lt (by omega), ofNat_toNat_lt (by omega)]
      have h1 : (1 : UInt32).toNat = 1 := rfl; rw [h1, Nat.mod_eq_of_lt (by omega)]; omega
    have hLctxStep : ({ fvarId := fid, type := A3.denoteExpr domId, val? := none } ::
        spineLctx lctx0 lctxBase.toNat bs i.toNat) = spineLctx lctx0 lctxBase.toNat bs (i.toNat + 1) := by
      rw [spineLctx_step lctx0 lctxBase.toNat bs i.toNat (by omega), hfidVal, hdomD3]
    have hA4' : ∃ A4' : ArenaValid stP.mem stP.globals envV (spineLctx lctx0 lctxBase.toNat bs (i.toNat + 1)),
        ArenaMono A3 A4' ∧ O.inv A4' := by
      rw [← hLctxStep]; exact ⟨A4, hExt34, hInv4⟩
    obtain ⟨A4', hExt34', hInv4'⟩ := hA4'
    have hloc32 : loc3 2 = spBase := by rw [hloc3K 2 (by decide) (by decide) (by decide) (by decide) (by decide), hl2]
    apply pwp_localGet; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Add
    apply pwp_localGet
    obtain ⟨spF, bdF, hEF, hDF, hPF, hRF, hPwpF⟩ := O.mkFVar_pwp A4' hInv4' fid
    refine pwp_call hEF hDF (by rw [hPF]; rfl) ?_
    simp only [setAt, beq_self_eq_true, ↓reduceIte, List.nil_append]
    refine hPwpF.weaken ?_
    intro cF stF hF hokF resF htrF
    rw [hRF] at htrF
    obtain ⟨fvarId, rfl⟩ := takeResults_one_eq htrF
    obtain ⟨hszF, hwsF, hg6F, hg10F, hg41F, A5, hExt45, hInv5, hfvarV, hfvarD⟩ := hF hokF fvarId htrF
    simp only [List.cons_append, List.nil_append]
    apply pwp_i32Store
    intro addrF heffF hBndF
    simp only [show (2 == 12) = false by decide, show (7 == 12) = false by decide,
      Bool.false_eq_true, ↓reduceIte, hloc32, hloc37] at heffF
    have ⟨hAddrF, hAddrFLo, hAddrFHi⟩ := wsB_slot_addr (base := spBase) (idx := i) hBaseLo (by omega)
    have h0F : effectiveAddr (spBase + (i <<< (2 &&& 31))) 0 = some (spBase + (i <<< (2 &&& 31))) := by
      unfold effectiveAddr; simp; omega
    rw [h0F] at heffF; cases heffF
    let mF := write32Raw stF.mem (spBase + (i <<< (2 &&& 31))) fvarId
    have hStoreF : stF.mem.store32 (spBase + (i <<< (2 &&& 31))) fvarId = some mF :=
      store32_eq_some_write32Raw hBndF
    have hszMF : mF.sizeBytes = stF.mem.sizeBytes := ByteMem.store32_sizeBytes hStoreF
    have hOutMF : ∀ x : UInt32, (x.toNat < 0x3B000000 ∨ 0x3C000000 ≤ x.toNat) → mF.read8 x = stF.mem.read8 x := by
      intro x hx; exact ByteMem.read8_store32_disjoint hStoreF (by omega) (by omega)
    let A6 := Proofs.InferAppBinder.ArenaValid.of_workStackB_mod A5 hszMF (fun _ _ => rfl) hOutMF
    have hInv6 : O.inv A6 := O.inv_wsB A5 hszMF (fun _ _ => rfl) hOutMF hInv5
    have hExt56 : ArenaMono A5 A6 := ⟨fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩⟩
    have hExt36 : ArenaMono A3 A6 := ArenaMono.trans hExt34' (ArenaMono.trans hExt45 hExt56)
    have hcurV6 : A6.exprValid cur := (hExt36.1 _ hcurV3).1
    apply pwp_localGet
    refine pwp_call O.hEnv209 decode_spec_209 rfl ?_
    simp only [setAt, show (5 == 12) = false by decide, Bool.false_eq_true, ↓reduceIte, hloc35, List.nil_append]
    refine exprField_pwp A6 hcurV6 12 (by decide) ?_
    intro _ resC htrC
    obtain ⟨cVal, rfl⟩ := takeResults_one_eq htrC
    change takeResults 1 [mF.read32 (exprAddr cur + 12)] = some [cVal] at htrC
    simp [takeResults] at htrC; subst htrC
    simp only [List.cons_append, List.nil_append]
    apply pwp_localSet; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Add; apply pwp_localSet; apply pwp_br
    have hi1Nat : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt32.toNat_add]; have h1 : (1 : UInt32).toNat = 1 := rfl; rw [h1, Nat.mod_eq_of_lt (by omega)]
    have hArgs5 : ArgsValid A5 spBase i.toNat
        ((List.range i.toNat).map (fun j => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)))) :=
      argsValid_of_mono_wsB (ArenaMono.trans hExt34' hExt45) (workStackBAgree_trans hwsP hwsF)
        hBaseLo (by omega) hArgs3
    have hArgs6 : ArgsValid A6 spBase (i.toNat + 1)
        ((List.range (i.toNat + 1)).map (fun j => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)))) := by
      rw [fvarRange_succ]
      exact argsValid_snoc_store hExt56 hBaseLo (by omega) (by unfold Kernel.memSizeBytes; omega)
        hStoreF hArgs5 hfvarV (by change A5.denoteExpr fvarId = _; rw [hfvarD, hfidVal])
    have hAuxLo : 0x3B000000 ≤ spAux.toNat := by omega
    have hReadAux : ∀ j : Nat, j < i.toNat + 1 →
        mF.read32 (spAux + (UInt32.ofNat j <<< (2 &&& 31))) =
        m3.read32 (spAux + (UInt32.ofNat j <<< (2 &&& 31))) := by
      intro j hj
      have ⟨hAuxJ, hAuxJLo, hAuxJHi⟩ := wsB_slot_addr (base := spAux) (idx := UInt32.ofNat j) hAuxLo (by
        rw [ofNat_toNat_lt (by omega)]; omega)
      rw [ByteMem.read32_store32_disjoint hStoreF (by omega) (by omega) (Or.inl (by omega))]
      exact read32_eq_of_workStackBAgree (workStackBAgree_trans hwsP hwsF) hAuxJLo hAuxJHi
    have hNextCur : A6.exprValid (mF.read32 (exprAddr cur + 12)) ∧
        A6.denoteExpr (mF.read32 (exprAddr cur + 12)) =
          (if isForall != 0 then wrapForall (bs.drop (i.toNat + 1)) bodyExpr
           else wrapLam (bs.drop (i.toNat + 1)) bodyExpr) := by
      have hns6 := A6.expr_node_spec cur hcurV6
      rw [(hExt36.1 _ hcurV3).2] at hns6
      by_cases hF : (isForall != 0) = true
      · simp only [hF, ↓reduceIte] at hcurD3 ⊢; rw [hDrop, wrapForall] at hcurD3
        rw [hcurD3] at hns6; exact ⟨hns6.2.2.2.2.1, hns6.2.2.2.2.2.1⟩
      · simp only [hF, Bool.false_eq_true, ↓reduceIte] at hcurD3 ⊢; rw [hDrop, wrapLam] at hcurD3
        rw [hcurD3] at hns6; exact ⟨hns6.2.2.2.2.1, hns6.2.2.2.2.2.1⟩
    unfold BinderDownInv
    refine ⟨rfl, hg10F.trans (hg10P.trans hg103), hg41F.trans (hg41P.trans hg413),
      fun k hk5 hk7 hk9 hk10 hk12 => by simp [setAt, hk5, hk7, hk12, hloc3K k hk5 hk7 hk9 hk10 hk12],
      by dsimp only; simp only [setAt, show (7 == 5) = false by decide, show (7 == 12) = false by decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hloc37, hi1Nat]; omega,
      by dsimp only; simp only [setAt, show (7 == 5) = false by decide, show (7 == 12) = false by decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hloc37, hi1Nat]; rw [hg6F, hg6P, hfidVal]; congr 1; omega, ?_⟩
    dsimp only
    have hloc7End : (setAt (setAt (setAt loc3 12 fid) 5 (mF.read32 (exprAddr cur + 12))) 7
        (setAt (setAt loc3 12 fid) 5 (mF.read32 (exprAddr cur + 12)) 7 + 1) 7).toNat = i.toNat + 1 := by
      simp only [setAt, show (7 == 5) = false by decide, show (7 == 12) = false by decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hloc37, hi1Nat]
    have hloc5End : setAt (setAt (setAt loc3 12 fid) 5 (mF.read32 (exprAddr cur + 12))) 7
        (setAt (setAt loc3 12 fid) 5 (mF.read32 (exprAddr cur + 12)) 7 + 1) 5 =
        mF.read32 (exprAddr cur + 12) := by
      simp only [setAt, show (5 == 7) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    have hPack : ∀ (k : Nat) (c5 : UInt32) (hk : k = i.toNat + 1) (_hc5 : c5 = mF.read32 (exprAddr cur + 12)),
        ∃ A1 : ArenaValid mF stF.globals envV (spineLctx lctx0 lctxBase.toNat bs k),
          ArenaMono A A1 ∧ O.inv A1 ∧ A1.exprValid c5 ∧
          sizeOf (A1.denoteExpr c5) ≤ sizeOf (A.denoteExpr root) ∧
          A1.denoteExpr c5 = (if isForall != 0 then wrapForall (bs.drop k) bodyExpr else wrapLam (bs.drop k) bodyExpr) ∧
          ArgsValid A1 spBase k ((List.range k).map (fun j => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)))) ∧
          (∀ (j : Nat) (hj : j < k),
            let fid := UInt32.ofNat (lctxBase.toNat + 1 + j)
            let fvs := (List.range j).map (fun k => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + k)))
            VLctx.find? (spineLctx lctx0 lctxBase.toNat bs j) fid = none ∧
            ∃ u : VLevel, HasType envV (spineLctx lctx0 lctxBase.toNat bs j)
              (VExpr.instantiateRevClosed fvs 0 (bs[j]'(by omega)).2.1) (.sort u)) ∧
          ((isForall != 0) = true → ∃ us : List VLevel, ∃ husL : us.length = k,
            (∀ (j : Nat) (hj : j < k),
              let uId := mF.read32 (spAux + (UInt32.ofNat j <<< (2 &&& 31)))
              A1.lvlValid uId ∧ A1.denoteLevel uId = us[j]'(by omega)) ∧
            (∀ (j : Nat) (hj : j < k),
              let fid := UInt32.ofNat (lctxBase.toNat + 1 + j)
              let fvs := (List.range j).map (fun k => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + k)))
              VLctx.find? (spineLctx lctx0 lctxBase.toNat bs j) fid = none ∧
              HasType envV (spineLctx lctx0 lctxBase.toNat bs j)
                (VExpr.instantiateRevClosed fvs 0 (bs[j]'(by omega)).2.1) (.sort (us[j]'(by omega))))) ∧
          (isForall = 0 → ∀ (j : Nat) (hj : j < k),
            let bId := mF.read32 (spAux + (UInt32.ofNat j <<< (2 &&& 31)))
            A1.exprValid bId ∧
            ∃ bd, A1.denoteExpr bId = .lam (bs[j]'(by omega)).1 (bs[j]'(by omega)).2.1 bd (bs[j]'(by omega)).2.2) := by
      rintro _ _ rfl rfl
      refine ⟨A6, ArenaMono.trans hExt03 hExt36, hInv6, hNextCur.1,
        by rw [hNextCur.2]; exact Nat.le_trans hbodySz hcurSz,
        hNextCur.2, hArgs6, ?_, ?_, ?_⟩
      · intro j hj
        by_cases hji : j < i.toNat
        · exact hDomsOld j hji
        · have hjeq : j = i.toNat := by omega
          subst hjeq; rw [← hfidVal]; exact ⟨hFreshI, hDomSort⟩
      · intro hF
        obtain ⟨us, husL, hAuxU, hDomU⟩ := hForall3 hF
        refine ⟨us, husL, fun j hj => ?_, fun j hj => ?_⟩
        · rw [hReadAux j hj]
          have ⟨hv, hd⟩ := hAuxU j hj
          exact ⟨(hExt36.2 _ hv).1, (hExt36.2 _ hv).2.trans hd⟩
        · have ⟨hf, ht⟩ := hDomU j hj
          by_cases hji : j < i.toNat
          · exact ⟨hf hji, ht⟩
          · have hjeq : j = i.toNat := by omega
            subst hjeq; rw [← hfidVal]; exact ⟨hFreshI, ht⟩
      · intro hF j hj
        rw [hReadAux j hj]
        obtain ⟨hbV, bd, hbD⟩ := hLam3 hF j hj
        exact ⟨(hExt36.1 _ hbV).1, bd, (hExt36.1 _ hbV).2.trans hbD⟩
    exact hPack _ _ hloc7End hloc5End

end Proofs.InferAppBinder
