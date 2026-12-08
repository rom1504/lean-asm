import Proofs.ParAcyclicity.LoopHelpers

namespace Proofs.ParAcyclicity

open Wasm Kernel Generated Generated.Deep Proofs.LevelOrder

/-- Tag 8 (`LitNat`) body handler for `$par_expr_decls_lt`. -/
private theorem par_loop_tag8_body {env : ModuleEnv} {E : ExprGraph} (H : ParEnv env E)
    {root maxDecl spBase e : UInt32} {S : UInt32 → Prop}
    {locs gls locs3 : Nat → UInt32} {mem mem2 : ByteMem} {f20 : Nat} {cb : Control} {stb : ByteState}
    (hinv : ParLoopInv E root maxDecl spBase S { locals := locs, globals := gls, mem := mem, stack := [] })
    (hltSp : spBase.toNat < (gls Deep.GlobalId.g_sp_b).toNat)
    (hsp4 : (gls Deep.GlobalId.g_sp_b - 4).toNat = (gls Deep.GlobalId.g_sp_b).toNat - 4)
    (hl1 : locs3 1 = maxDecl) (hl2 : locs3 2 = spBase)
    (hexpr2 : MemMatchesExprGraph E mem2)
    (hstkSeg0 : ∀ y, OnStack spBase (gls Deep.GlobalId.g_sp_b - 4) mem2 y → y.toNat < 0x015FFFF0)
    (hl9 : locs3 9 ≠ 0xFFFFFFFF → locs3 9 = E.envFind E.natName)
    (hl10 : locs3 10 ≠ 0xFFFFFFFF → locs3 10 = E.envFind E.strName)
    (hcache2 : CacheInv E maxDecl (fun z => S z ∨ z = e) mem2)
    (hpop2 : ∀ y, OnStack spBase (gls Deep.GlobalId.g_sp_b) mem y →
        OnStack spBase (gls Deep.GlobalId.g_sp_b - 4) mem2 y ∨ y = e)
    (htag8 : E.tag e = 8)
    (hb : byteEvalInstrs env f20 [
      .localGet 9, .i32Const 0xFFFFFFFF, .i32Eq,
      .ifElse .empty [
        .i32Const 0, .i32Const 0x0074614E, .i32Const 0, .i32Const 3,
        .call Deep.FuncId.chk_mk_name_u32x2, .localSet 7,
        .localGet 7, .call Deep.FuncId.env_find, .localSet 9
      ] [],
      .localGet 9, .i32Eqz, .localGet 9, .localGet 1, .i32GeU, .i32Or,
      .ifElse .empty [.i32Const 2, .localGet 3, .localGet 1, .call Generated.FuncId.set_error, .br 4] [],
      .br 1
    ] { locals := locs3, globals := setAt gls Deep.GlobalId.g_sp_b (gls Deep.GlobalId.g_sp_b - 4),
        mem := mem2, stack := [] } = .ok cb stb) :
    cb = .br 3 ∨ (cb = .br 1 ∧ ParLoopInv E root maxDecl spBase (fun z => S z ∨ z = e) stb) := by
  have hspBaseLe := hinv.spBase_le; have hspLim := hinv.sp_le_lim
  have hspAl := hinv.sp_align; have hspBaseGe := hinv.spBase_ge; have hspBaseAl := hinv.spBase_al
  dsimp only at hspBaseLe hspLim hspAl
  let sp := gls Deep.GlobalId.g_sp_b
  have hspEqG : sp = gls Deep.GlobalId.g_sp_b := rfl
  rw [← hspEqG] at hspBaseLe hspLim hspAl hltSp hsp4 hpop2 hstkSeg0 hb
  let gls1 := setAt gls Deep.GlobalId.g_sp_b (sp - 4)
  have hpreN : byteEvalInstrs env 10 [.localGet 9, .i32Const 0xFFFFFFFF, .i32Eq]
      { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
      .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [boolToU32 (locs3 9 == 0xFFFFFFFF)] } := by
    simp [byteEvalInstrs, byteEvalInstr]
  obtain ⟨fa1, _, ha1⟩ := byteEvalInstrs_det_prefix hpreN hb
  have hafterNat : ∀ {fK} {stK : ByteState},
      stK.stack = [] →
      stK.globals Deep.GlobalId.g_sp_b = sp - 4 →
      stK.locals 1 = maxDecl → stK.locals 2 = spBase →
      stK.locals 9 = E.envFind E.natName →
      (stK.locals 10 ≠ 0xFFFFFFFF → stK.locals 10 = E.envFind E.strName) →
      MemAgreeCacheAndStack mem2 stK.mem →
      byteEvalInstrs env fK [
        .localGet 9, .i32Eqz, .localGet 9, .localGet 1, .i32GeU, .i32Or,
        .ifElse .empty [.i32Const 2, .localGet 3, .localGet 1, .call Generated.FuncId.set_error, .br 4] [],
        .br 1
      ] stK = .ok cb stb →
      cb = .br 3 ∨ (cb = .br 1 ∧ ParLoopInv E root maxDecl spBase (fun z => S z ∨ z = e) stb) := by
    intro fK stK hsk hgk hl1k hl2k hl9k hl10k hag hchk
    rcases parCheckDeclLt_elim (dIdx := 9) (errIdx := 3) hsk hchk with rfl | ⟨hpos, hlt, fK2, _, hbr1⟩
    · exact Or.inl rfl
    · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_br_elim hbr1
      rw [hl9k] at hpos hlt; rw [hl1k] at hlt
      right; refine ⟨rfl, ?_⟩
      exact mk_next_inv hinv
        (fun y hy => by
          rcases hpop2 y hy with hy1 | rfl
          · exact Or.inl (by rw [hgk]; exact onStack_of_memAgree hspBaseGe (by omega) hag hy1)
          · exact Or.inr rfl)
        (by rw [hgk]; omega) (by rw [hgk]; omega) (by rw [hgk]; omega)
        hl1k hl2k (fun _ => hl9k) hl10k hsk (memMatchesExprGraph_of_memAgree hag hexpr2)
        (fun y hy => hstkSeg0 y (onStack_of_memAgree hspBaseGe (by omega) hag.symm (by rwa [hgk] at hy)))
        (cacheInv_of_memAgree hag hcache2)
        ⟨(fun ht => by rw [htag8] at ht; cases ht), fun _ => ⟨hpos, hlt⟩,
         (fun ht => by rw [htag8] at ht; cases ht), (fun ht => by rw [htag8] at ht; cases ht)⟩
        (fun y hxy => by unfold ExprChild at hxy; simp [htag8] at hxy)
  rcases byteEvalInstrs_ifEmpty_elim ha1 with ⟨hinit, fa2, _, hmk⟩ | ⟨hnoinit, fa2, _, hskip⟩
  · have hpreMk : byteEvalInstrs env 12 [.i32Const 0, .i32Const 0x0074614E, .i32Const 0, .i32Const 3]
        { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
        .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [3, 0, 0x0074614E, 0] } := rfl
    have hmkRun : ∀ {cm stm},
        byteEvalInstrs env fa2 [
          .i32Const 0, .i32Const 0x0074614E, .i32Const 0, .i32Const 3,
          .call Deep.FuncId.chk_mk_name_u32x2, .localSet 7,
          .localGet 7, .call Deep.FuncId.env_find, .localSet 9
        ] { locals := locs3, globals := gls1, mem := mem2, stack := [] } = .ok cm stm →
        cm = .normal ∧ stm.stack = [] ∧ stm.globals Deep.GlobalId.g_sp_b = sp - 4 ∧
        stm.locals 1 = maxDecl ∧ stm.locals 2 = spBase ∧
        stm.locals 9 = E.envFind E.natName ∧
        (stm.locals 10 ≠ 0xFFFFFFFF → stm.locals 10 = E.envFind E.strName) ∧
        MemAgreeCacheAndStack mem2 stm.mem := by
      intro cm stm hm
      obtain ⟨fm1, _, hm1⟩ := byteEvalInstrs_det_prefix hpreMk hm
      obtain ⟨fm2, stNm, _, hcNm, hm2⟩ := byteEvalInstrs_call_cons_elim hm1
      obtain ⟨_, hlnm, hsnm, hgnm, hagnm⟩ := H.h_mk_name_nat fm2 locs3 gls1 mem2 [] .normal stNm hcNm
      let locs4 := setAt locs3 7 E.natName
      have hpreEnv : byteEvalInstrs env 10 [.localSet 7, .localGet 7] stNm =
          .ok .normal { stNm with locals := locs4, stack := [E.natName] } := by
        rcases stNm with ⟨ln, gn, mn, sn⟩; dsimp only at hlnm hsnm; subst hlnm; subst hsnm
        simp [byteEvalInstrs, byteEvalInstr, locs4, setAt]
      obtain ⟨fm3, _, hm3⟩ := byteEvalInstrs_det_prefix hpreEnv hm2
      obtain ⟨fm4, stEnv, _, hcEnv, hm4⟩ := byteEvalInstrs_call_cons_elim hm3
      obtain ⟨_, rfl⟩ := H.h_env_find fm4 locs4 stNm.globals stNm.mem E.natName [] .normal stEnv hcEnv
      have hdet9 : byteEvalInstrs env 5 [.localSet 9]
          { locals := locs4, globals := stNm.globals, mem := stNm.mem, stack := [E.envFind E.natName] } =
          .ok .normal { locals := setAt locs4 9 (E.envFind E.natName), globals := stNm.globals,
                        mem := stNm.mem, stack := [] } := rfl
      obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hm4 hdet9
      refine ⟨rfl, rfl, by rw [hgnm]; simp [gls1, setAt],
        by simp [locs4, setAt, hl1],
        by simp [locs4, setAt, hl2],
        by simp [setAt],
        by simp [locs4, setAt]; exact hl10, hagnm⟩
    rcases hmk with ⟨stm, hm | hm, hrest⟩ | ⟨rfl, hm⟩ | ⟨_, rfl, hm⟩
    · obtain ⟨_, hsk, hgk, hl1k, hl2k, hl9k, hl10k, hag⟩ := hmkRun hm
      exact hafterNat hsk hgk hl1k hl2k hl9k hl10k hag hrest
    · obtain ⟨hc, _⟩ := hmkRun hm; cases hc
    · obtain ⟨hc, _⟩ := hmkRun hm; cases hc
    · obtain ⟨hc, _⟩ := hmkRun hm; cases hc
  · have hneFF : locs3 9 ≠ 0xFFFFFFFF := beq_eq_false_iff_ne.mp (by
      cases hb' : (locs3 9 == 0xFFFFFFFF) <;> simp [hb', boolToU32] at hnoinit; rfl)
    have hnatEq : locs3 9 = E.envFind E.natName := hl9 hneFF
    exact hafterNat (stK := { locals := locs3, globals := gls1, mem := mem2, stack := [] })
      rfl (by simp [gls1, setAt]) hl1 hl2 hnatEq hl10
      (MemAgreeCacheAndStack.refl mem2) hskip

/-- Tag 9 (`LitStr`) body handler for `$par_expr_decls_lt`. -/
private theorem par_loop_tag9_body {env : ModuleEnv} {E : ExprGraph} (H : ParEnv env E)
    {root maxDecl spBase e : UInt32} {S : UInt32 → Prop}
    {locs gls locs3 : Nat → UInt32} {mem mem2 : ByteMem} {f22 : Nat} {cb : Control} {stb : ByteState}
    (hinv : ParLoopInv E root maxDecl spBase S { locals := locs, globals := gls, mem := mem, stack := [] })
    (hltSp : spBase.toNat < (gls Deep.GlobalId.g_sp_b).toNat)
    (hsp4 : (gls Deep.GlobalId.g_sp_b - 4).toNat = (gls Deep.GlobalId.g_sp_b).toNat - 4)
    (hl1 : locs3 1 = maxDecl) (hl2 : locs3 2 = spBase)
    (hexpr2 : MemMatchesExprGraph E mem2)
    (hstkSeg0 : ∀ y, OnStack spBase (gls Deep.GlobalId.g_sp_b - 4) mem2 y → y.toNat < 0x015FFFF0)
    (hl9 : locs3 9 ≠ 0xFFFFFFFF → locs3 9 = E.envFind E.natName)
    (hl10 : locs3 10 ≠ 0xFFFFFFFF → locs3 10 = E.envFind E.strName)
    (hcache2 : CacheInv E maxDecl (fun z => S z ∨ z = e) mem2)
    (hpop2 : ∀ y, OnStack spBase (gls Deep.GlobalId.g_sp_b) mem y →
        OnStack spBase (gls Deep.GlobalId.g_sp_b - 4) mem2 y ∨ y = e)
    (htag9 : E.tag e = 9)
    (hb : byteEvalInstrs env f22 [
      .localGet 10, .i32Const 0xFFFFFFFF, .i32Eq,
      .ifElse .empty [
        .i32Const 0, .i32Const 0x69727453, .i32Const 0x0000676E, .i32Const 6,
        .call Deep.FuncId.chk_mk_name_u32x2, .localSet 7,
        .localGet 7, .call Deep.FuncId.env_find, .localSet 10
      ] [],
      .localGet 10, .i32Eqz, .localGet 10, .localGet 1, .i32GeU, .i32Or,
      .ifElse .empty [.i32Const 2, .localGet 3, .localGet 1, .call Generated.FuncId.set_error, .br 4] [],
      .br 1
    ] { locals := locs3, globals := setAt gls Deep.GlobalId.g_sp_b (gls Deep.GlobalId.g_sp_b - 4),
        mem := mem2, stack := [] } = .ok cb stb) :
    cb = .br 3 ∨ (cb = .br 1 ∧ ParLoopInv E root maxDecl spBase (fun z => S z ∨ z = e) stb) := by
  have hspBaseLe := hinv.spBase_le; have hspLim := hinv.sp_le_lim
  have hspAl := hinv.sp_align; have hspBaseGe := hinv.spBase_ge; have hspBaseAl := hinv.spBase_al
  dsimp only at hspBaseLe hspLim hspAl
  let sp := gls Deep.GlobalId.g_sp_b
  have hspEqG : sp = gls Deep.GlobalId.g_sp_b := rfl
  rw [← hspEqG] at hspBaseLe hspLim hspAl hltSp hsp4 hpop2 hstkSeg0 hb
  let gls1 := setAt gls Deep.GlobalId.g_sp_b (sp - 4)
  have hpreS : byteEvalInstrs env 10 [.localGet 10, .i32Const 0xFFFFFFFF, .i32Eq]
      { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
      .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [boolToU32 (locs3 10 == 0xFFFFFFFF)] } := by
    simp [byteEvalInstrs, byteEvalInstr]
  obtain ⟨fa1, _, ha1⟩ := byteEvalInstrs_det_prefix hpreS hb
  have hafterStr : ∀ {fK} {stK : ByteState},
      stK.stack = [] →
      stK.globals Deep.GlobalId.g_sp_b = sp - 4 →
      stK.locals 1 = maxDecl → stK.locals 2 = spBase →
      (stK.locals 9 ≠ 0xFFFFFFFF → stK.locals 9 = E.envFind E.natName) →
      stK.locals 10 = E.envFind E.strName →
      MemAgreeCacheAndStack mem2 stK.mem →
      byteEvalInstrs env fK [
        .localGet 10, .i32Eqz, .localGet 10, .localGet 1, .i32GeU, .i32Or,
        .ifElse .empty [.i32Const 2, .localGet 3, .localGet 1, .call Generated.FuncId.set_error, .br 4] [],
        .br 1
      ] stK = .ok cb stb →
      cb = .br 3 ∨ (cb = .br 1 ∧ ParLoopInv E root maxDecl spBase (fun z => S z ∨ z = e) stb) := by
    intro fK stK hsk hgk hl1k hl2k hl9k hl10k hag hchk
    rcases parCheckDeclLt_elim (dIdx := 10) (errIdx := 3) hsk hchk with rfl | ⟨hpos, hlt, fK2, _, hbr1⟩
    · exact Or.inl rfl
    · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_br_elim hbr1
      rw [hl10k] at hpos hlt; rw [hl1k] at hlt
      right; refine ⟨rfl, ?_⟩
      exact mk_next_inv hinv
        (fun y hy => by
          rcases hpop2 y hy with hy1 | rfl
          · exact Or.inl (by rw [hgk]; exact onStack_of_memAgree hspBaseGe (by omega) hag hy1)
          · exact Or.inr rfl)
        (by rw [hgk]; omega) (by rw [hgk]; omega) (by rw [hgk]; omega)
        hl1k hl2k hl9k (fun _ => hl10k) hsk (memMatchesExprGraph_of_memAgree hag hexpr2)
        (fun y hy => hstkSeg0 y (onStack_of_memAgree hspBaseGe (by omega) hag.symm (by rwa [hgk] at hy)))
        (cacheInv_of_memAgree hag hcache2)
        ⟨(fun ht => by rw [htag9] at ht; cases ht), (fun ht => by rw [htag9] at ht; cases ht),
         fun _ => ⟨hpos, hlt⟩, (fun ht => by rw [htag9] at ht; cases ht)⟩
        (fun y hxy => by unfold ExprChild at hxy; simp [htag9] at hxy)
  rcases byteEvalInstrs_ifEmpty_elim ha1 with ⟨hinit, fa2, _, hmk⟩ | ⟨hnoinit, fa2, _, hskip⟩
  · have hpreMk : byteEvalInstrs env 12 [.i32Const 0, .i32Const 0x69727453, .i32Const 0x0000676E, .i32Const 6]
        { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
        .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [6, 0x0000676E, 0x69727453, 0] } := rfl
    have hmkRun : ∀ {cm stm},
        byteEvalInstrs env fa2 [
          .i32Const 0, .i32Const 0x69727453, .i32Const 0x0000676E, .i32Const 6,
          .call Deep.FuncId.chk_mk_name_u32x2, .localSet 7,
          .localGet 7, .call Deep.FuncId.env_find, .localSet 10
        ] { locals := locs3, globals := gls1, mem := mem2, stack := [] } = .ok cm stm →
        cm = .normal ∧ stm.stack = [] ∧ stm.globals Deep.GlobalId.g_sp_b = sp - 4 ∧
        stm.locals 1 = maxDecl ∧ stm.locals 2 = spBase ∧
        (stm.locals 9 ≠ 0xFFFFFFFF → stm.locals 9 = E.envFind E.natName) ∧
        stm.locals 10 = E.envFind E.strName ∧
        MemAgreeCacheAndStack mem2 stm.mem := by
      intro cm stm hm
      obtain ⟨fm1, _, hm1⟩ := byteEvalInstrs_det_prefix hpreMk hm
      obtain ⟨fm2, stNm, _, hcNm, hm2⟩ := byteEvalInstrs_call_cons_elim hm1
      obtain ⟨_, hlnm, hsnm, hgnm, hagnm⟩ := H.h_mk_name_str fm2 locs3 gls1 mem2 [] .normal stNm hcNm
      let locs4 := setAt locs3 7 E.strName
      have hpreEnv : byteEvalInstrs env 10 [.localSet 7, .localGet 7] stNm =
          .ok .normal { stNm with locals := locs4, stack := [E.strName] } := by
        rcases stNm with ⟨ln, gn, mn, sn⟩; dsimp only at hlnm hsnm; subst hlnm; subst hsnm
        simp [byteEvalInstrs, byteEvalInstr, locs4, setAt]
      obtain ⟨fm3, _, hm3⟩ := byteEvalInstrs_det_prefix hpreEnv hm2
      obtain ⟨fm4, stEnv, _, hcEnv, hm4⟩ := byteEvalInstrs_call_cons_elim hm3
      obtain ⟨_, rfl⟩ := H.h_env_find fm4 locs4 stNm.globals stNm.mem E.strName [] .normal stEnv hcEnv
      have hdet10 : byteEvalInstrs env 5 [.localSet 10]
          { locals := locs4, globals := stNm.globals, mem := stNm.mem, stack := [E.envFind E.strName] } =
          .ok .normal { locals := setAt locs4 10 (E.envFind E.strName), globals := stNm.globals,
                        mem := stNm.mem, stack := [] } := rfl
      obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hm4 hdet10
      refine ⟨rfl, rfl, by rw [hgnm]; simp [gls1, setAt],
        by simp [locs4, setAt, hl1],
        by simp [locs4, setAt, hl2],
        by simp [locs4, setAt]; exact hl9,
        by simp [setAt], hagnm⟩
    rcases hmk with ⟨stm, hm | hm, hrest⟩ | ⟨rfl, hm⟩ | ⟨_, rfl, hm⟩
    · obtain ⟨_, hsk, hgk, hl1k, hl2k, hl9k, hl10k, hag⟩ := hmkRun hm
      exact hafterStr hsk hgk hl1k hl2k hl9k hl10k hag hrest
    · obtain ⟨hc, _⟩ := hmkRun hm; cases hc
    · obtain ⟨hc, _⟩ := hmkRun hm; cases hc
    · obtain ⟨hc, _⟩ := hmkRun hm; cases hc
  · have hneFF : locs3 10 ≠ 0xFFFFFFFF := beq_eq_false_iff_ne.mp (by
      cases hb' : (locs3 10 == 0xFFFFFFFF) <;> simp [hb', boolToU32] at hnoinit; rfl)
    have hstrEq : locs3 10 = E.envFind E.strName := hl10 hneFF
    exact hafterStr (stK := { locals := locs3, globals := gls1, mem := mem2, stack := [] })
      rfl (by simp [gls1, setAt]) hl1 hl2 hl9 hstrEq
      (MemAgreeCacheAndStack.refl mem2) hskip

/-- Tag 10 (`Proj`) body handler for `$par_expr_decls_lt`. -/
private theorem par_loop_tag10_body {env : ModuleEnv} {E : ExprGraph} (H : ParEnv env E)
    {root maxDecl spBase e : UInt32} {S : UInt32 → Prop}
    {locs gls locs3 : Nat → UInt32} {mem mem2 : ByteMem} {f24 : Nat} {cb : Control} {stb : ByteState}
    (hinv : ParLoopInv E root maxDecl spBase S { locals := locs, globals := gls, mem := mem, stack := [] })
    (hltSp : spBase.toNat < (gls Deep.GlobalId.g_sp_b).toNat)
    (hsp4 : (gls Deep.GlobalId.g_sp_b - 4).toNat = (gls Deep.GlobalId.g_sp_b).toNat - 4)
    (hl1 : locs3 1 = maxDecl) (hl2 : locs3 2 = spBase) (hl3 : locs3 3 = e)
    (he0 : e ≠ 0) (heSeg0 : e.toNat < 0x015FFFF0)
    (hexpr2 : MemMatchesExprGraph E mem2)
    (hstkSeg0 : ∀ y, OnStack spBase (gls Deep.GlobalId.g_sp_b - 4) mem2 y → y.toNat < 0x015FFFF0)
    (hl9 : locs3 9 ≠ 0xFFFFFFFF → locs3 9 = E.envFind E.natName)
    (hl10 : locs3 10 ≠ 0xFFFFFFFF → locs3 10 = E.envFind E.strName)
    (hcache2 : CacheInv E maxDecl (fun z => S z ∨ z = e) mem2)
    (hpop2 : ∀ y, OnStack spBase (gls Deep.GlobalId.g_sp_b) mem y →
        OnStack spBase (gls Deep.GlobalId.g_sp_b - 4) mem2 y ∨ y = e)
    (htag10 : E.tag e = 10)
    (hb : byteEvalInstrs env f24 [
      .localGet 3, .call Deep.FuncId.chk_expr_a, .localSet 7,
      .localGet 7, .call Deep.FuncId.env_find, .localSet 8,
      .localGet 8, .i32Eqz, .localGet 8, .localGet 1, .i32GeU, .i32Or,
      .ifElse .empty [.i32Const 2, .localGet 7, .localGet 1, .call Generated.FuncId.set_error, .br 4] [],
      .localGet 3, .call Deep.FuncId.chk_expr_c, .call Deep.FuncId.chk_spb_push, .i32Eqz,
      .ifElse .empty [.br 4] [], .br 1
    ] { locals := locs3, globals := setAt gls Deep.GlobalId.g_sp_b (gls Deep.GlobalId.g_sp_b - 4),
        mem := mem2, stack := [] } = .ok cb stb) :
    cb = .br 3 ∨ (cb = .br 1 ∧ ParLoopInv E root maxDecl spBase (fun z => S z ∨ z = e) stb) := by
  have hspBaseLe := hinv.spBase_le; have hspLim := hinv.sp_le_lim
  have hspAl := hinv.sp_align; have hspBaseGe := hinv.spBase_ge; have hspBaseAl := hinv.spBase_al
  dsimp only at hspBaseLe hspLim hspAl
  let sp := gls Deep.GlobalId.g_sp_b
  have hspEqG : sp = gls Deep.GlobalId.g_sp_b := rfl
  rw [← hspEqG] at hspBaseLe hspLim hspAl hltSp hsp4 hpop2 hstkSeg0 hb
  let gls1 := setAt gls Deep.GlobalId.g_sp_b (sp - 4)
  have hsA : ∀ f, byteEvalInstr env (f + 1) (.localGet 3) { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
      .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [e] } := by
    intro f; simp [byteEvalInstr, hl3]
  obtain ⟨fa1, _, ha1⟩ := byteEvalInstrs_step hsA hb
  obtain ⟨fa2, stA, _, hcA, ha2⟩ := byteEvalInstrs_call_cons_elim ha1
  obtain ⟨_, rfl⟩ := H.eval_chk_expr_a hexpr2 heSeg0 hcA
  let locs4 := setAt locs3 7 (E.a e)
  have hpreF : byteEvalInstrs env 10 [.localSet 7, .localGet 7]
      { locals := locs3, globals := gls1, mem := mem2, stack := [E.a e] } =
      .ok .normal { locals := locs4, globals := gls1, mem := mem2, stack := [E.a e] } := by
    simp [byteEvalInstrs, byteEvalInstr, locs4, setAt]
  obtain ⟨fa3, _, ha3⟩ := byteEvalInstrs_det_prefix hpreF ha2
  obtain ⟨fa4, stD, _, hcD, ha4⟩ := byteEvalInstrs_call_cons_elim ha3
  obtain ⟨_, rfl⟩ := H.h_env_find fa4 locs4 gls1 mem2 (E.a e) [] .normal stD hcD
  let locs5 := setAt locs4 8 (E.envFind (E.a e))
  have hs8 : ∀ f, byteEvalInstr env (f + 1) (.localSet 8)
      { locals := locs4, globals := gls1, mem := mem2, stack := [E.envFind (E.a e)] } =
      .ok .normal { locals := locs5, globals := gls1, mem := mem2, stack := [] } := fun _ => rfl
  obtain ⟨fa5, _, ha5⟩ := byteEvalInstrs_step hs8 ha4
  rcases parCheckDeclLt_elim (dIdx := 8) (errIdx := 7) rfl ha5 with rfl | ⟨hpos, hlt, fa6, _, hpushC⟩
  · exact Or.inl rfl
  · rcases parPushChild_elim H (childVal := E.c e) (fun _ _ _ hc => by
        dsimp only at hc; rw [show locs5 3 = e by simp [locs5, locs4, setAt, hl3]] at hc
        exact H.eval_chk_expr_c hexpr2 heSeg0 hc) rfl hpushC with rfl | ⟨fa7, memA, _, hltA, hstA, hbr1⟩
    · exact Or.inl rfl
    · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_br_elim hbr1
      right; refine ⟨rfl, ?_⟩
      have hl8 : locs5 8 = E.envFind (E.a e) := by simp [locs5, setAt]
      have hl1' : locs5 1 = maxDecl := by simp [locs5, locs4, setAt, hl1]
      dsimp only at hpos hlt; rw [hl8] at hpos hlt; rw [hl1'] at hlt
      have hle1 : spBase.toNat ≤ (sp - 4).toNat := by omega
      have hglA : gls1 Deep.GlobalId.g_sp_b = sp - 4 := by simp [gls1, setAt]
      dsimp only at hltA hstA; rw [hglA] at hltA hstA
      have hsp1_4 : ((sp - 4) + 4).toNat = (sp - 4).toNat + 4 := by
        rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
        rw [h4, Nat.mod_eq_of_lt (by omega)]
      have hcacheA := cacheInv_of_store_spb (by omega) hltA hstA hcache2
      exact mk_next_inv hinv
        (fun y hy => by
          rcases hpop2 y hy with hy1 | rfl
          · left; simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte]
            exact onStack_push_old hle1 hltA (by omega) hstA hy1
          · exact Or.inr rfl)
        (by simp [gls1, setAt]; omega) (by simp [gls1, setAt]; omega)
        (by simp [gls1, setAt]; omega)
        hl1' (by simp [locs5, locs4, setAt, hl2])
        (by simp [locs5, locs4, setAt]; exact hl9)
        (by simp [locs5, locs4, setAt]; exact hl10)
        rfl (memMatchesExprGraph_of_store_spb (by omega) hltA hstA hexpr2)
        (by simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte]
            exact onStack_push_seg0 hle1 hltA (by omega) hstA hstkSeg0
              (hinv.seg0_closed e (E.c e) heSeg0 ⟨he0, Or.inr (Or.inr (Or.inr (Or.inl ⟨htag10, rfl⟩)))⟩))
        hcacheA
        ⟨(fun ht => by rw [htag10] at ht; cases ht), (fun ht => by rw [htag10] at ht; cases ht),
         (fun ht => by rw [htag10] at ht; cases ht), fun _ => ⟨hpos, hlt⟩⟩
        (fun y hxy => by
          simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte]
          rcases hxy with ⟨_, ⟨h4, _⟩ | ⟨h56, _⟩ | ⟨h7, _⟩ | ⟨_, rfl⟩ | ⟨h11, _⟩⟩
          · rw [htag10] at h4; cases h4
          · rcases h56 with h | h <;> rw [htag10] at h <;> cases h
          · rw [htag10] at h7; cases h7
          · exact onStack_push_new hle1 hltA (by omega) hstA
          · rw [htag10] at h11; cases h11)

/-- Tag 11 (`MData`) body handler for `$par_expr_decls_lt`. -/
private theorem par_loop_tag11_body {env : ModuleEnv} {E : ExprGraph} (H : ParEnv env E)
    {root maxDecl spBase e : UInt32} {S : UInt32 → Prop}
    {locs gls locs3 : Nat → UInt32} {mem mem2 : ByteMem} {f26 : Nat} {cb : Control} {stb : ByteState}
    (hinv : ParLoopInv E root maxDecl spBase S { locals := locs, globals := gls, mem := mem, stack := [] })
    (hltSp : spBase.toNat < (gls Deep.GlobalId.g_sp_b).toNat)
    (hsp4 : (gls Deep.GlobalId.g_sp_b - 4).toNat = (gls Deep.GlobalId.g_sp_b).toNat - 4)
    (hl1 : locs3 1 = maxDecl) (hl2 : locs3 2 = spBase) (hl3 : locs3 3 = e)
    (he0 : e ≠ 0) (heSeg0 : e.toNat < 0x015FFFF0)
    (hexpr2 : MemMatchesExprGraph E mem2)
    (hstkSeg0 : ∀ y, OnStack spBase (gls Deep.GlobalId.g_sp_b - 4) mem2 y → y.toNat < 0x015FFFF0)
    (hl9 : locs3 9 ≠ 0xFFFFFFFF → locs3 9 = E.envFind E.natName)
    (hl10 : locs3 10 ≠ 0xFFFFFFFF → locs3 10 = E.envFind E.strName)
    (hcache2 : CacheInv E maxDecl (fun z => S z ∨ z = e) mem2)
    (hpop2 : ∀ y, OnStack spBase (gls Deep.GlobalId.g_sp_b) mem y →
        OnStack spBase (gls Deep.GlobalId.g_sp_b - 4) mem2 y ∨ y = e)
    (htag11 : E.tag e = 11)
    (hb : byteEvalInstrs env f26 [
      .localGet 3, .call Deep.FuncId.chk_expr_a, .call Deep.FuncId.chk_spb_push, .i32Eqz,
      .ifElse .empty [.br 4] [], .br 1
    ] { locals := locs3, globals := setAt gls Deep.GlobalId.g_sp_b (gls Deep.GlobalId.g_sp_b - 4),
        mem := mem2, stack := [] } = .ok cb stb) :
    cb = .br 3 ∨ (cb = .br 1 ∧ ParLoopInv E root maxDecl spBase (fun z => S z ∨ z = e) stb) := by
  have hspBaseLe := hinv.spBase_le; have hspLim := hinv.sp_le_lim
  have hspAl := hinv.sp_align; have hspBaseGe := hinv.spBase_ge; have hspBaseAl := hinv.spBase_al
  dsimp only at hspBaseLe hspLim hspAl
  let sp := gls Deep.GlobalId.g_sp_b
  have hspEqG : sp = gls Deep.GlobalId.g_sp_b := rfl
  rw [← hspEqG] at hspBaseLe hspLim hspAl hltSp hsp4 hpop2 hstkSeg0 hb
  let gls1 := setAt gls Deep.GlobalId.g_sp_b (sp - 4)
  change byteEvalInstrs env f26 [
      .localGet 3, .call Deep.FuncId.chk_expr_a, .call Deep.FuncId.chk_spb_push, .i32Eqz,
      .ifElse .empty [.br 4] [], .br 1
    ] { locals := locs3, globals := gls1, mem := mem2, stack := [] } = .ok cb stb at hb
  rcases parPushChild_elim H (childVal := E.a e) (fun _ _ _ hc => by
      dsimp only at hc; rw [hl3] at hc; exact H.eval_chk_expr_a hexpr2 heSeg0 hc) rfl hb with rfl | ⟨fa1, memA, _, hltA, hstA, hbr1⟩
  · exact Or.inl rfl
  · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_br_elim hbr1
    right; refine ⟨rfl, ?_⟩
    have hle1 : spBase.toNat ≤ (sp - 4).toNat := by omega
    have hglA : gls1 Deep.GlobalId.g_sp_b = sp - 4 := by simp [gls1, setAt]
    dsimp only at hltA hstA; rw [hglA] at hltA hstA
    have hsp1_4 : ((sp - 4) + 4).toNat = (sp - 4).toNat + 4 := by
      rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
      rw [h4, Nat.mod_eq_of_lt (by omega)]
    have hcacheA := cacheInv_of_store_spb (by omega) hltA hstA hcache2
    exact mk_next_inv hinv
      (fun y hy => by
        rcases hpop2 y hy with hy1 | rfl
        · left; simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte]
          exact onStack_push_old hle1 hltA (by omega) hstA hy1
        · exact Or.inr rfl)
      (by simp [gls1, setAt]; omega) (by simp [gls1, setAt]; omega)
      (by simp [gls1, setAt]; omega)
      hl1 hl2 hl9 hl10
      rfl (memMatchesExprGraph_of_store_spb (by omega) hltA hstA hexpr2)
      (by simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte]
          exact onStack_push_seg0 hle1 hltA (by omega) hstA hstkSeg0
            (hinv.seg0_closed e (E.a e) heSeg0 ⟨he0, Or.inr (Or.inr (Or.inr (Or.inr ⟨htag11, rfl⟩)))⟩))
      hcacheA
      ⟨(fun ht => by rw [htag11] at ht; cases ht), (fun ht => by rw [htag11] at ht; cases ht),
       (fun ht => by rw [htag11] at ht; cases ht), (fun ht => by rw [htag11] at ht; cases ht)⟩
      (fun y hxy => by
        simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte]
        rcases hxy with ⟨_, ⟨h4, _⟩ | ⟨h56, _⟩ | ⟨h7, _⟩ | ⟨h10, _⟩ | ⟨_, rfl⟩⟩
        · rw [htag11] at h4; cases h4
        · rcases h56 with h | h <;> rw [htag11] at h <;> cases h
        · rw [htag11] at h7; cases h7
        · rw [htag11] at h10; cases h10
        · exact onStack_push_new hle1 hltA (by omega) hstA)

/-- Dispatcher for tags 8–11 (`LitNat`, `LitStr`, `Proj`, `MData`) + fallback `.br 0`. -/
theorem par_loop_tags_8_11 {env : ModuleEnv} {E : ExprGraph} (H : ParEnv env E)
    {root maxDecl spBase e : UInt32} {S : UInt32 → Prop}
    {locs gls locs3 : Nat → UInt32} {mem mem2 : ByteMem} {f : Nat} {ctrl : Control} {st' : ByteState}
    (hinv : ParLoopInv E root maxDecl spBase S { locals := locs, globals := gls, mem := mem, stack := [] })
    (hltSp : spBase.toNat < (gls Deep.GlobalId.g_sp_b).toNat)
    (hsp4 : (gls Deep.GlobalId.g_sp_b - 4).toNat = (gls Deep.GlobalId.g_sp_b).toNat - 4)
    (hl1 : locs3 1 = maxDecl) (hl2 : locs3 2 = spBase)
    (hl3 : locs3 3 = e) (hl6 : locs3 6 = E.tag e)
    (he0 : e ≠ 0) (heSeg0 : e.toNat < 0x015FFFF0)
    (hexpr2 : MemMatchesExprGraph E mem2)
    (hstkSeg0 : ∀ y, OnStack spBase (gls Deep.GlobalId.g_sp_b - 4) mem2 y → y.toNat < 0x015FFFF0)
    (hl9 : locs3 9 ≠ 0xFFFFFFFF → locs3 9 = E.envFind E.natName)
    (hl10 : locs3 10 ≠ 0xFFFFFFFF → locs3 10 = E.envFind E.strName)
    (hcache2 : CacheInv E maxDecl (fun z => S z ∨ z = e) mem2)
    (hpop2 : ∀ y, OnStack spBase (gls Deep.GlobalId.g_sp_b) mem y →
        OnStack spBase (gls Deep.GlobalId.g_sp_b - 4) mem2 y ∨ y = e)
    (hnt3' : E.tag e ≠ 3) (hnt4' : E.tag e ≠ 4)
    (hnt56' : E.tag e ≠ 5 ∧ E.tag e ≠ 6) (hnt7' : E.tag e ≠ 7)
    (helse7 : byteEvalInstrs env f
      ((((parLoopTagLitNat ++ parLoopTagLitStr) ++ parLoopTagProj) ++ parLoopTagMData) ++ [.br 0])
      { locals := locs3, globals := setAt gls Deep.GlobalId.g_sp_b (gls Deep.GlobalId.g_sp_b - 4),
        mem := mem2, stack := [] } = .ok ctrl st') :
    (ctrl = .br 1 ∧ AllDeclsLt E maxDecl root ∧ CacheValid E st'.mem ∧
      st'.locals 2 = spBase ∧ st'.stack = []) ∨
    (ctrl = .br 0 ∧ ∃ S', ParLoopInv E root maxDecl spBase S' st') ∨
    ctrl = .br 2 := by
  have hspBaseLe := hinv.spBase_le; have hspLim := hinv.sp_le_lim
  have hspAl := hinv.sp_align; have hspBaseGe := hinv.spBase_ge; have hspBaseAl := hinv.spBase_al
  dsimp only at hspBaseLe hspLim hspAl
  let sp := gls Deep.GlobalId.g_sp_b
  have hspEqG : sp = gls Deep.GlobalId.g_sp_b := rfl
  rw [← hspEqG] at hspBaseLe hspLim hspAl hltSp hsp4 hpop2 hstkSeg0 helse7
  let gls1 := setAt gls Deep.GlobalId.g_sp_b (sp - 4)
  let tag := E.tag e
  change byteEvalInstrs env f
    ((((parLoopTagLitNat ++ parLoopTagLitStr) ++ parLoopTagProj) ++ parLoopTagMData) ++ [.br 0])
    { locals := locs3, globals := gls1, mem := mem2, stack := [] } = .ok ctrl st' at helse7
  have hpreT8 : byteEvalInstrs env 10 [.localGet 6, .i32Const 8, .i32Eq]
      { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
      .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [boolToU32 (tag == 8)] } := by
    simp [byteEvalInstrs, byteEvalInstr, hl6, tag]
  obtain ⟨f19, _, h19⟩ := byteEvalInstrs_det_prefix hpreT8 helse7
  rcases byteEvalInstrs_ifEmpty_elim h19 with ⟨ht8, f20, _, hthen8⟩ | ⟨hnt8, f20, _, helse8⟩
  · have htag8 : E.tag e = 8 := beq_iff_eq.mp (by cases hb : (tag == 8) <;> simp [hb, boolToU32] at ht8; rfl)
    have hbody8 := @par_loop_tag8_body env E H root maxDecl spBase e S locs gls locs3 mem mem2 f20
    rcases hthen8 with ⟨_, hb | hb, _⟩ | ⟨rfl, hb⟩ | ⟨d, rfl, hb⟩
    · rcases hbody8 hinv hltSp hsp4 hl1 hl2 hexpr2 hstkSeg0 hl9 hl10 hcache2 hpop2 htag8 hb with hc | ⟨hc, _⟩ <;> cases hc
    · rcases hbody8 hinv hltSp hsp4 hl1 hl2 hexpr2 hstkSeg0 hl9 hl10 hcache2 hpop2 htag8 hb with hc | ⟨hc, _⟩ <;> cases hc
    · rcases hbody8 hinv hltSp hsp4 hl1 hl2 hexpr2 hstkSeg0 hl9 hl10 hcache2 hpop2 htag8 hb with hc | ⟨hc, _⟩ <;> cases hc
    · rcases hbody8 hinv hltSp hsp4 hl1 hl2 hexpr2 hstkSeg0 hl9 hl10 hcache2 hpop2 htag8 hb with hc | ⟨hc, hinv'⟩
      · cases hc; exact Or.inr (Or.inr rfl)
      · cases hc; exact Or.inr (Or.inl ⟨rfl, _, hinv'⟩)
  · have hnt8' : E.tag e ≠ 8 := beq_eq_false_iff_ne.mp (by cases hb : (tag == 8) <;> simp [hb, boolToU32] at hnt8; rfl)
    have hpreT9 : byteEvalInstrs env 10 [.localGet 6, .i32Const 9, .i32Eq]
        { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
        .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [boolToU32 (tag == 9)] } := by
      simp [byteEvalInstrs, byteEvalInstr, hl6, tag]
    obtain ⟨f21, _, h21⟩ := byteEvalInstrs_det_prefix hpreT9 helse8
    rcases byteEvalInstrs_ifEmpty_elim h21 with ⟨ht9, f22, _, hthen9⟩ | ⟨hnt9, f22, _, helse9⟩
    · have htag9 : E.tag e = 9 := beq_iff_eq.mp (by cases hb : (tag == 9) <;> simp [hb, boolToU32] at ht9; rfl)
      have hbody9 := @par_loop_tag9_body env E H root maxDecl spBase e S locs gls locs3 mem mem2 f22
      rcases hthen9 with ⟨_, hb | hb, _⟩ | ⟨rfl, hb⟩ | ⟨d, rfl, hb⟩
      · rcases hbody9 hinv hltSp hsp4 hl1 hl2 hexpr2 hstkSeg0 hl9 hl10 hcache2 hpop2 htag9 hb with hc | ⟨hc, _⟩ <;> cases hc
      · rcases hbody9 hinv hltSp hsp4 hl1 hl2 hexpr2 hstkSeg0 hl9 hl10 hcache2 hpop2 htag9 hb with hc | ⟨hc, _⟩ <;> cases hc
      · rcases hbody9 hinv hltSp hsp4 hl1 hl2 hexpr2 hstkSeg0 hl9 hl10 hcache2 hpop2 htag9 hb with hc | ⟨hc, _⟩ <;> cases hc
      · rcases hbody9 hinv hltSp hsp4 hl1 hl2 hexpr2 hstkSeg0 hl9 hl10 hcache2 hpop2 htag9 hb with hc | ⟨hc, hinv'⟩
        · cases hc; exact Or.inr (Or.inr rfl)
        · cases hc; exact Or.inr (Or.inl ⟨rfl, _, hinv'⟩)
    · have hnt9' : E.tag e ≠ 9 := beq_eq_false_iff_ne.mp (by cases hb : (tag == 9) <;> simp [hb, boolToU32] at hnt9; rfl)
      have hpreT10 : byteEvalInstrs env 10 [.localGet 6, .i32Const 10, .i32Eq]
          { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
          .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [boolToU32 (tag == 10)] } := by
        simp [byteEvalInstrs, byteEvalInstr, hl6, tag]
      obtain ⟨f23, _, h23⟩ := byteEvalInstrs_det_prefix hpreT10 helse9
      rcases byteEvalInstrs_ifEmpty_elim h23 with ⟨ht10, f24, _, hthen10⟩ | ⟨hnt10, f24, _, helse10⟩
      · have htag10 : E.tag e = 10 := beq_iff_eq.mp (by cases hb : (tag == 10) <;> simp [hb, boolToU32] at ht10; rfl)
        have hbody10 := @par_loop_tag10_body env E H root maxDecl spBase e S locs gls locs3 mem mem2 f24
        rcases hthen10 with ⟨_, hb | hb, _⟩ | ⟨rfl, hb⟩ | ⟨d, rfl, hb⟩
        · rcases hbody10 hinv hltSp hsp4 hl1 hl2 hl3 he0 heSeg0 hexpr2 hstkSeg0 hl9 hl10 hcache2 hpop2 htag10 hb with hc | ⟨hc, _⟩ <;> cases hc
        · rcases hbody10 hinv hltSp hsp4 hl1 hl2 hl3 he0 heSeg0 hexpr2 hstkSeg0 hl9 hl10 hcache2 hpop2 htag10 hb with hc | ⟨hc, _⟩ <;> cases hc
        · rcases hbody10 hinv hltSp hsp4 hl1 hl2 hl3 he0 heSeg0 hexpr2 hstkSeg0 hl9 hl10 hcache2 hpop2 htag10 hb with hc | ⟨hc, _⟩ <;> cases hc
        · rcases hbody10 hinv hltSp hsp4 hl1 hl2 hl3 he0 heSeg0 hexpr2 hstkSeg0 hl9 hl10 hcache2 hpop2 htag10 hb with hc | ⟨hc, hinv'⟩
          · cases hc; exact Or.inr (Or.inr rfl)
          · cases hc; exact Or.inr (Or.inl ⟨rfl, _, hinv'⟩)
      · have hnt10' : E.tag e ≠ 10 := beq_eq_false_iff_ne.mp (by cases hb : (tag == 10) <;> simp [hb, boolToU32] at hnt10; rfl)
        have hpreT11 : byteEvalInstrs env 10 [.localGet 6, .i32Const 11, .i32Eq]
            { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
            .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [boolToU32 (tag == 11)] } := by
          simp [byteEvalInstrs, byteEvalInstr, hl6, tag]
        obtain ⟨f25, _, h25⟩ := byteEvalInstrs_det_prefix hpreT11 helse10
        rcases byteEvalInstrs_ifEmpty_elim h25 with ⟨ht11, f26, _, hthen11⟩ | ⟨hnt11, f26, _, helse11⟩
        · have htag11 : E.tag e = 11 := beq_iff_eq.mp (by cases hb : (tag == 11) <;> simp [hb, boolToU32] at ht11; rfl)
          have hbody11 := @par_loop_tag11_body env E H root maxDecl spBase e S locs gls locs3 mem mem2 f26
          rcases hthen11 with ⟨_, hb | hb, _⟩ | ⟨rfl, hb⟩ | ⟨d, rfl, hb⟩
          · rcases hbody11 hinv hltSp hsp4 hl1 hl2 hl3 he0 heSeg0 hexpr2 hstkSeg0 hl9 hl10 hcache2 hpop2 htag11 hb with hc | ⟨hc, _⟩ <;> cases hc
          · rcases hbody11 hinv hltSp hsp4 hl1 hl2 hl3 he0 heSeg0 hexpr2 hstkSeg0 hl9 hl10 hcache2 hpop2 htag11 hb with hc | ⟨hc, _⟩ <;> cases hc
          · rcases hbody11 hinv hltSp hsp4 hl1 hl2 hl3 he0 heSeg0 hexpr2 hstkSeg0 hl9 hl10 hcache2 hpop2 htag11 hb with hc | ⟨hc, _⟩ <;> cases hc
          · rcases hbody11 hinv hltSp hsp4 hl1 hl2 hl3 he0 heSeg0 hexpr2 hstkSeg0 hl9 hl10 hcache2 hpop2 htag11 hb with hc | ⟨hc, hinv'⟩
            · cases hc; exact Or.inr (Or.inr rfl)
            · cases hc; exact Or.inr (Or.inl ⟨rfl, _, hinv'⟩)
        · have hnt11' : E.tag e ≠ 11 := beq_eq_false_iff_ne.mp (by cases hb : (tag == 11) <;> simp [hb, boolToU32] at hnt11; rfl)
          obtain ⟨rfl, rfl⟩ := byteEvalInstrs_br_elim helse11
          right; left; refine ⟨rfl, fun z => S z ∨ z = e, ?_⟩
          exact mk_next_inv hinv (by simp [gls1, setAt]; exact hpop2)
            (by simp [gls1, setAt]; omega) (by simp [gls1, setAt]; omega)
            (by simp [gls1, setAt]; omega)
            hl1 hl2 hl9 hl10
            rfl hexpr2 (by simpa [gls1, setAt] using hstkSeg0) hcache2
            ⟨fun ht => absurd ht hnt3', fun ht => absurd ht hnt8',
             fun ht => absurd ht hnt9', fun ht => absurd ht hnt10'⟩
            (fun y hxy => by
              rcases hxy with ⟨_, ⟨h4, _⟩ | ⟨h56, _⟩ | ⟨h7, _⟩ | ⟨h10, _⟩ | ⟨h11, _⟩⟩
              · exact absurd h4 hnt4'
              · rcases h56 with h5 | h6
                · exact absurd h5 hnt56'.1
                · exact absurd h6 hnt56'.2
              · exact absurd h7 hnt7'
              · exact absurd h10 hnt10'
              · exact absurd h11 hnt11')

end Proofs.ParAcyclicity
