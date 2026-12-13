import Proofs.Completeness.CoreTypingComplete
import Proofs.VerticalF3Split.AddDeclInsert

/-!
  `Proofs.Completeness.DeclStep` — Core DTT Declaration Fragment, Monotone
  `ArenaMono` + `ArenaBudget` Typing Completeness Contracts, and Total-Correctness
  `WasmTriple` for `$chk_add_decl` (func 257).
-/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.DeclAlloc Proofs.ArenaAlloc

-- =============================================================================
-- 1. Size-Indexed Monotone `ArenaMono` + `ArenaBudget` Typing Contracts
-- =============================================================================

/-- Per-declaration typing level budget from expression-indexed `lStep : VExpr → Nat`. -/
def declTypingLvlNeed (lStep : VExpr → Nat) (d : VDecl) : Nat :=
  match d.val? with | none => 2 * lStep d.type | some v => lStep d.type + lStep v

/-- Per-declaration typing expr budget from expression-indexed `eStep : VExpr → Nat`. -/
def declTypingExprNeed (eStep : VExpr → Nat) (d : VDecl) : Nat :=
  match d.val? with | none => 2 * eStep d.type | some v => eStep d.type + eStep v

/-- Total typing level budget across a declaration list. -/
def declsTypingLvlNeed (lStep : VExpr → Nat) : List VDecl → Nat
  | [] => 0 | d :: ds => declTypingLvlNeed lStep d + declsTypingLvlNeed lStep ds

/-- Total typing expr budget across a declaration list. -/
def declsTypingExprNeed (eStep : VExpr → Nat) : List VDecl → Nat
  | [] => 0 | d :: ds => declTypingExprNeed eStep d + declsTypingExprNeed eStep ds

@[simp] theorem declTypingLvlNeed_zero (d : VDecl) : declTypingLvlNeed (fun _ => 0) d = 0 := by unfold declTypingLvlNeed; cases d.val? <;> simp
@[simp] theorem declTypingExprNeed_zero (d : VDecl) : declTypingExprNeed (fun _ => 0) d = 0 := by unfold declTypingExprNeed; cases d.val? <;> simp
@[simp] theorem declsTypingLvlNeed_zero : ∀ ds : List VDecl, declsTypingLvlNeed (fun _ => 0) ds = 0 | [] => rfl | d :: ds => by simp [declsTypingLvlNeed, declsTypingLvlNeed_zero ds]
@[simp] theorem declsTypingExprNeed_zero : ∀ ds : List VDecl, declsTypingExprNeed (fun _ => 0) ds = 0 | [] => rfl | d :: ds => by simp [declsTypingExprNeed, declsTypingExprNeed_zero ds]

/-- Size-indexed monotone typing sub-checker completeness interface for Step 6 of
    `$chk_add_decl` over `ArenaMono` + `ArenaBudget`: each typing call may allocate up to
    `lStep e` levels and `eStep e` expressions (for the expression `e` being checked). -/
structure TypingCompletenessContractsMono (envM : ModuleEnv) (lStep eStep : VExpr → Nat) : Prop where
  declAllocSpec :
    envM FuncId.chk_decl_alloc = some { numParams := 0, numResults := 1, rawBytes := rawBody_chk_decl_alloc }
  inferTypeComplete :
    ∀ {m g env lRem eRem dRem} (S : CompleteState m g env) {typeE : UInt32} {u : VLevel},
      S.f3.arena.exprValid typeE → Spec.HasType env [] (S.f3.arena.denoteExpr typeE) (.sort u) →
      ArenaBudget m g (lStep (S.f3.arena.denoteExpr typeE) + lRem) (eStep (S.f3.arena.denoteExpr typeE) + eRem) dRem →
      ∃ ty : UInt32, ty ≠ 0 ∧ ∃ body : FuncBody, Decode.decodeBody rawBody_infer_type = some body ∧
        WasmTriple envM (fun st => st = ⟨initLocals [typeE], g, m, []⟩) body.instrs
          (FuncPost (fun st' => st'.stack = [ty] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
            ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena ∧
              S1.f3.arena.exprValid ty ∧
              Spec.HasType env [] (S.f3.arena.denoteExpr typeE) (S1.f3.arena.denoteExpr ty)))
  ensureSortComplete :
    ∀ {m g env lRem eRem dRem} (S : CompleteState m g env) {ty : UInt32} {e : VExpr} {u : VLevel},
      S.f3.arena.exprValid ty →
      Spec.HasType env [] e (S.f3.arena.denoteExpr ty) → Spec.HasType env [] e (.sort u) →
      ArenaBudget m g (lStep e + lRem) (eStep e + eRem) dRem →
      WasmTriple envM (fun st => st = ⟨initLocals [ty], g, m, []⟩) ensureSortInstrs
        (FuncPost (fun st' => ∃ lvl : UInt32, st'.stack = [lvl] ∧ ¬(toInt32 lvl < 0) ∧
          ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
          ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena))
  verifyPairComplete :
    ∀ {m g env lRem eRem dRem} (S : CompleteState m g env) {valE typeE reqProp : UInt32} {u : VLevel},
      S.f3.arena.exprValid typeE → S.f3.arena.exprValid valE →
      Spec.HasType env [] (S.f3.arena.denoteExpr typeE) (.sort u) →
      (reqProp = 1 → u = .zero) →
      Spec.HasType env [] (S.f3.arena.denoteExpr valE) (S.f3.arena.denoteExpr typeE) →
      ArenaBudget m g (lStep (S.f3.arena.denoteExpr typeE) + lStep (S.f3.arena.denoteExpr valE) + lRem)
        (eStep (S.f3.arena.denoteExpr typeE) + eStep (S.f3.arena.denoteExpr valE) + eRem) dRem →
      ∃ body : FuncBody, Decode.decodeBody rawBody_chk_verify_decl_pair = some body ∧
        WasmTriple envM (fun st => st = ⟨initLocals [valE, typeE, reqProp], g, m, []⟩) body.instrs
          (FuncPost (fun st' => st'.stack = [1] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
            ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena))

/-- Legacy no-allocation typing completeness contracts (preserved for downstream
    compatibility with `QuotProjInduct` & `NdjsonComplete`; strictly stronger than
    `TypingCompletenessContractsMono envM 0 0` via `toMono`). -/
structure TypingCompletenessContracts (envM : ModuleEnv) : Prop where
  declAllocSpec :
    envM FuncId.chk_decl_alloc = some { numParams := 0, numResults := 1, rawBytes := rawBody_chk_decl_alloc }
  inferTypeComplete :
    ∀ {m g env} (S : CompleteState m g env) {typeE : UInt32} {u : VLevel},
      S.f3.arena.exprValid typeE → Spec.HasType env [] (S.f3.arena.denoteExpr typeE) (.sort u) →
      ∃ ty : UInt32, ty ≠ 0 ∧ ∃ body : FuncBody, Decode.decodeBody rawBody_infer_type = some body ∧
        WasmTriple envM (fun st => st = ⟨initLocals [typeE], g, m, []⟩) body.instrs
          (FuncPost (fun st' => st'.stack = [ty] ∧ st'.globals = g ∧
            memAgreeOn m st'.mem 0x2C 0x35000000 ∧ st'.mem.sizeBytes = m.sizeBytes ∧
            ∃ S1 : CompleteState st'.mem g env,
              S1.f3.arena.exprValid = S.f3.arena.exprValid ∧ S1.f3.arena.denoteExpr = S.f3.arena.denoteExpr ∧
              S1.f3.arena.lvlValid = S.f3.arena.lvlValid ∧ S1.f3.arena.denoteLevel = S.f3.arena.denoteLevel ∧
              S1.f3.arena.exprValid ty ∧ Spec.HasType env [] (S.f3.arena.denoteExpr typeE) (S1.f3.arena.denoteExpr ty)))
  ensureSortComplete :
    ∀ {m g env} (S : CompleteState m g env) {ty : UInt32} {u : VLevel},
      S.f3.arena.exprValid ty →
      (∃ e, Spec.HasType env [] e (S.f3.arena.denoteExpr ty) ∧ Spec.HasType env [] e (.sort u)) →
      WasmTriple envM (fun st => st = ⟨initLocals [ty], g, m, []⟩) ensureSortInstrs
        (FuncPost (fun st' => ∃ lvl : UInt32, st'.stack = [lvl] ∧ ¬(toInt32 lvl < 0) ∧
          st'.globals = g ∧ memAgreeOn m st'.mem 0x2C 0x35000000 ∧ st'.mem.sizeBytes = m.sizeBytes ∧
          ∃ S1 : CompleteState st'.mem g env,
            S1.f3.arena.exprValid = S.f3.arena.exprValid ∧ S1.f3.arena.denoteExpr = S.f3.arena.denoteExpr ∧
            S1.f3.arena.lvlValid = S.f3.arena.lvlValid ∧ S1.f3.arena.denoteLevel = S.f3.arena.denoteLevel))
  verifyPairComplete :
    ∀ {m g env} (S : CompleteState m g env) {valE typeE reqProp : UInt32} {u : VLevel},
      S.f3.arena.exprValid typeE → S.f3.arena.exprValid valE →
      Spec.HasType env [] (S.f3.arena.denoteExpr typeE) (.sort u) →
      (reqProp = 1 → u = .zero) →
      Spec.HasType env [] (S.f3.arena.denoteExpr valE) (S.f3.arena.denoteExpr typeE) →
      ∃ body : FuncBody, Decode.decodeBody rawBody_chk_verify_decl_pair = some body ∧
        WasmTriple envM (fun st => st = ⟨initLocals [valE, typeE, reqProp], g, m, []⟩) body.instrs
          (FuncPost (fun st' => st'.stack = [1] ∧ st'.globals = g ∧
            memAgreeOn m st'.mem 0x2C 0x35000000 ∧ st'.mem.sizeBytes = m.sizeBytes ∧
            ∃ S1 : CompleteState st'.mem g env,
              S1.f3.arena.exprValid = S.f3.arena.exprValid ∧ S1.f3.arena.denoteExpr = S.f3.arena.denoteExpr ∧
              S1.f3.arena.lvlValid = S.f3.arena.lvlValid ∧ S1.f3.arena.denoteLevel = S.f3.arena.denoteLevel))

private theorem budget_of_same_globals {m m' : ByteMem} {g : Nat → UInt32} {l e d : Nat}
    (B : ArenaBudget m g (0 + l) (0 + e) d) (hsz : m'.sizeBytes = m.sizeBytes) (h60 : m'.read32 60 = 0) :
    ArenaBudget m' g l e d :=
  { memSize := by rw [hsz]; exact B.memSize, lvlCap := by simpa using B.lvlCap,
    lvlNoRehash := by simpa using B.lvlNoRehash, lvlMaskLe := B.lvlMaskLe,
    exprCap := by simpa using B.exprCap, exprNoRehash := by simpa using B.exprNoRehash,
    exprMaskLe := B.exprMaskLe, declCap := B.declCap, declNoGrow := B.declNoGrow,
    envMaskLe := B.envMaskLe, persistent := B.persistent, lctxEmpty := B.lctxEmpty,
    clean60 := h60, g5Pos := B.g5Pos, gInit := B.gInit }

/-- Legacy no-allocation contracts embed into `TypingCompletenessContractsMono envM (fun _ => 0) (fun _ => 0)`. -/
theorem TypingCompletenessContracts.toMono {envM : ModuleEnv}
    (htc : TypingCompletenessContracts envM) : TypingCompletenessContractsMono envM (fun _ => 0) (fun _ => 0) where
  declAllocSpec := htc.declAllocSpec
  inferTypeComplete := by
    intro _ _ _ _ _ _ S _ _ htV hSort B
    obtain ⟨ty, hty0, body, hdec, htr⟩ := htc.inferTypeComplete S htV hSort
    refine ⟨ty, hty0, body, hdec, fun st hst => wp_conseq (htr st hst) ?_⟩
    rintro c st' ⟨hc, hstk, hg, _, hsz, S1, heV, heD, hlV, hlD, htyV, hTyp⟩
    refine ⟨hc, hstk, by rw [hg]; exact budget_of_same_globals B hsz S1.f3.hclean60, by
      rw [hg]; exact ⟨S1, ⟨fun e he => ⟨by rw [heV]; exact he, by rw [heD]⟩,
       fun l hl => ⟨by rw [hlV]; exact hl, by rw [hlD]⟩⟩, htyV, hTyp⟩⟩
  ensureSortComplete := by
    intro _ _ _ _ _ _ S _ e _ htyV hT1 hT2 B st hst
    refine wp_conseq (htc.ensureSortComplete S htyV ⟨e, hT1, hT2⟩ st hst) ?_
    rintro c st' ⟨hc, lvl, hstk, hnn, hg, _, hsz, S1, heV, heD, hlV, hlD⟩
    refine ⟨hc, lvl, hstk, hnn, by rw [hg]; exact budget_of_same_globals B hsz S1.f3.hclean60, by
      rw [hg]; exact ⟨S1, ⟨fun e he => ⟨by rw [heV]; exact he, by rw [heD]⟩,
       fun l hl => ⟨by rw [hlV]; exact hl, by rw [hlD]⟩⟩⟩⟩
  verifyPairComplete := by
    intro _ _ _ _ _ _ S _ _ _ _ htV hvV hTyS hReq hValT B
    obtain ⟨body, hdec, htr⟩ := htc.verifyPairComplete S htV hvV hTyS hReq hValT
    refine ⟨body, hdec, fun st hst => wp_conseq (htr st hst) ?_⟩
    rintro c st' ⟨hc, hstk, hg, _, hsz, S1, heV, heD, hlV, hlD⟩
    refine ⟨hc, hstk, by rw [hg]; exact budget_of_same_globals (by simpa using B) hsz S1.f3.hclean60, by
      rw [hg]; exact ⟨S1, ⟨fun e he => ⟨by rw [heV]; exact he, by rw [heD]⟩,
       fun l hl => ⟨by rw [hlV]; exact hl, by rw [hlD]⟩⟩⟩⟩

-- =============================================================================
-- 2. `Decl[did]` 7-Word Store WP & Relaxed `$chk_add_decl` Postcondition
-- =============================================================================

/-- Direct `$chk_expr_lparams_ok` no-lp fast-path triple over `SubVerticalNonTyping`. -/
private theorem chk_expr_lparams_ok_no_lp_sub {envM : ModuleEnv} (hsub : SubVerticalNonTyping envM)
    {m : ByteMem} {g : Nat → UInt32} {e off len : UInt32} {rest : List Instr}
    (hsize : Kernel.memSizeBytes ≤ m.sizeBytes) (heLt : e.toNat < exprMaxEntries)
    (heNe0 : e ≠ 0) (hnoLp : exprHasLpBit m e = false) :
    WasmTriple envM
      (fun st => st = ⟨initLocals [e, off, len], g, m, []⟩)
      ([.localGet 0, .i32Eqz, .ifElse .empty [.i32Const 1, .ret] [],
        .localGet 0, .call FuncId.expr_get_has_lp, .i32Eqz, .ifElse .empty [.i32Const 1, .ret] []] ++ rest)
      (FuncPost (fun st' => st'.stack = [1] ∧ st'.globals = g ∧ st'.mem = m)) := by
  have henv49 : envM FuncId.expr_get_has_lp = some { numParams := 1, numResults := 1, rawBytes := rawBody_expr_get_has_lp } :=
    hsub.get (by decide) rfl
  have htr49 : WasmTriple envM (fun st => st = ⟨initLocals [e], g, m, []⟩)
      [.localGet 0, .i32Const 3, .i32ShrU, .i32Load8U 0 0x62000000,
       .localGet 0, .i32Const 7, .i32And, .i32ShrU, .i32Const 1, .i32And]
      (FuncPost (fun st' => st'.stack = [0] ∧ st'.globals = g ∧ st'.mem = m)) := by
    rintro _ rfl; unfold FuncPost
    have hms : Kernel.memSizeBytes = 2147483648 := rfl
    have hmax : exprMaxEntries = 20971519 := rfl
    have hbit0 : ((m.read8 ((0x62000000 : UInt32) + (e >>> 3))).toUInt32 >>> (e &&& 7) &&& 1) = 0 := by
      unfold exprHasLpBit at hnoLp; simp only [bne_eq_false_iff_eq] at hnoLp; exact hnoLp
    have h3 : (3 : UInt32) &&& 31 = 3 := by decide
    have hsh : (e >>> (3 &&& 31)).toNat = e.toNat / 8 := by
      rw [h3, UInt32.toNat_shiftRight]; have : (3 : UInt32).toNat % 32 = 3 := by decide
      rw [this, Nat.shiftRight_eq_div_pow]
    have hbase : (0x62000000 : UInt32).toNat = 1644167168 := rfl
    apply wp_localGet; apply wp_i32Const; apply wp_i32ShrU; wasm_norm
    apply wp_i32Load8U_add (by omega) (by omega)
    apply wp_localGet; apply wp_i32Const; apply wp_i32And; apply wp_i32ShrU
    apply wp_i32Const; apply wp_i32And; apply wp_nil; wasm_norm
    have h31 : (e &&& 7) &&& 31 = e &&& 7 := by
      apply u32_eq_of_toNat
      have hle : (e &&& 7).toNat ≤ 7 := by rw [UInt32.toNat_and]; exact Nat.and_le_right
      rw [UInt32.toNat_and]; have : (31 : UInt32).toNat = 2 ^ 5 - 1 := rfl
      rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
    exact ⟨Or.inl trivial, by rw [h3, UInt32.add_comm (e >>> 3) 0x62000000, h31, hbit0], trivial, trivial⟩
  rintro _ rfl; unfold FuncPost; simp only [List.cons_append, List.nil_append]
  apply wp_localGet; apply wp_i32Eqz; wasm_norm
  apply wp_ifElse_false (by rw [beq_false_of_ne heNe0]; rfl); apply wp_nil
  apply wp_localGet; wasm_norm
  refine wp_call henv49 decode_expr_get_has_lp (by rfl) (htr49 _ rfl) ?_
  rintro st1 ⟨hstk1, hg1, hm1⟩; refine ⟨[0], by simp [hstk1, takeResults], ?_⟩; rw [hg1, hm1]
  apply wp_i32Eqz; apply wp_ifElse_true (by decide); apply wp_i32Const; apply wp_ret
  exact ⟨Or.inr rfl, rfl, rfl, rfl⟩

/-- Helper: 7 consecutive `i32.store`s into `Decl[did]` (`+0..+24`). -/
theorem decl_store7_wp {envM : ModuleEnv} {m : ByteMem} {g : Nat → UInt32}
    {loc : Nat → UInt32} {did : UInt32} {rest : List Instr} {Q : CtrlPred}
    (hdidLt : did.toNat < declMaxEntries) (hsize : Kernel.memSizeBytes ≤ m.sizeBytes)
    (hl10 : loc 10 = declAddr did)
    (hcont : ∀ m7 : ByteMem, m7.sizeBytes = m.sizeBytes →
      (∀ x : UInt32, x.toNat < (declAddr did).toNat ∨ (declAddr did).toNat + 64 ≤ x.toNat → m7.read8 x = m.read8 x) →
      m7.read32 (declAddr did + 4) = loc 1 → m7.read32 (declAddr did + 8) = loc 2 →
      m7.read32 (declAddr did + 12) = loc 3 → m7.read32 (declAddr did + 16) = loc 4 →
      WasmWP envM rest ⟨loc, g, m7, []⟩ Q) :
    WasmWP envM
      ([.localGet 10, .localGet 0, .i32Store 2 0, .localGet 10, .localGet 1, .i32Store 2 4,
        .localGet 10, .localGet 2, .i32Store 2 8, .localGet 10, .localGet 3, .i32Store 2 12,
        .localGet 10, .localGet 4, .i32Store 2 16, .localGet 10, .localGet 5, .i32Store 2 20,
        .localGet 10, .localGet 6, .i32Store 2 24] ++ rest)
      ⟨loc, g, m, []⟩ Q := by
  have hda := declAddr_toNat did hdidLt; have hltN : did.toNat < 524287 := hdidLt
  have hms : Kernel.memSizeBytes = 2147483648 := rfl
  have hbd : ∀ off : UInt32, off.toNat ≤ 24 →
      (declAddr did).toNat + off.toNat < 2 ^ 32 ∧ (declAddr did).toNat + off.toNat + 4 ≤ m.sizeBytes :=
    fun off hoff => ⟨by omega, by omega⟩
  simp only [List.cons_append, List.nil_append]
  apply wp_localGet; apply wp_localGet; rw [hl10]; apply wp_i32Store0 (by omega); intro m1 hm1; have hs1 := ByteMem.store32_sizeBytes hm1
  apply wp_localGet; apply wp_localGet; rw [hl10]; apply wp_i32Store_add (hbd 4 (by decide)).1 (by rw [hs1]; exact (hbd 4 (by decide)).2); intro m2 hm2; have hs2 := ByteMem.store32_sizeBytes hm2
  apply wp_localGet; apply wp_localGet; rw [hl10]; apply wp_i32Store_add (hbd 8 (by decide)).1 (by rw [hs2, hs1]; exact (hbd 8 (by decide)).2); intro m3 hm3; have hs3 := ByteMem.store32_sizeBytes hm3
  apply wp_localGet; apply wp_localGet; rw [hl10]; apply wp_i32Store_add (hbd 12 (by decide)).1 (by rw [hs3, hs2, hs1]; exact (hbd 12 (by decide)).2); intro m4 hm4; have hs4 := ByteMem.store32_sizeBytes hm4
  apply wp_localGet; apply wp_localGet; rw [hl10]; apply wp_i32Store_add (hbd 16 (by decide)).1 (by rw [hs4, hs3, hs2, hs1]; exact (hbd 16 (by decide)).2); intro m5 hm5; have hs5 := ByteMem.store32_sizeBytes hm5
  apply wp_localGet; apply wp_localGet; rw [hl10]; apply wp_i32Store_add (hbd 20 (by decide)).1 (by rw [hs5, hs4, hs3, hs2, hs1]; exact (hbd 20 (by decide)).2); intro m6 hm6; have hs6 := ByteMem.store32_sizeBytes hm6
  apply wp_localGet; apply wp_localGet; rw [hl10]; apply wp_i32Store_add (hbd 24 (by decide)).1 (by rw [hs6, hs5, hs4, hs3, hs2, hs1]; exact (hbd 24 (by decide)).2); intro m7 hm7; have hs7 := ByteMem.store32_sizeBytes hm7
  have hadd : ∀ off : UInt32, off.toNat ≤ 24 → (declAddr did + off).toNat = 0x32800000 + did.toNat * 64 + off.toNat :=
    fun off hoff => by rw [UInt32.toNat_add, hda, Nat.mod_eq_of_lt (by omega)]
  have h4 := hadd 4 (by decide); have h8 := hadd 8 (by decide); have h12 := hadd 12 (by decide)
  have h16 := hadd 16 (by decide); have h20 := hadd 20 (by decide); have h24 := hadd 24 (by decide)
  simp only [UInt32.toNat_ofNat] at h4 h8 h12 h16 h20 h24
  have hag : ∀ x : UInt32, x.toNat < (declAddr did).toNat ∨ (declAddr did).toNat + 64 ≤ x.toNat → m7.read8 x = m.read8 x := fun x hx => by
    rw [ByteMem.read8_store32_disjoint hm7 (by omega) (by omega), ByteMem.read8_store32_disjoint hm6 (by omega) (by omega),
        ByteMem.read8_store32_disjoint hm5 (by omega) (by omega), ByteMem.read8_store32_disjoint hm4 (by omega) (by omega),
        ByteMem.read8_store32_disjoint hm3 (by omega) (by omega), ByteMem.read8_store32_disjoint hm2 (by omega) (by omega),
        ByteMem.read8_store32_disjoint hm1 (by omega) (by omega)]
  have hdisjW : ∀ {ma mb : ByteMem} {a1 a2 v : UInt32}, ma.store32 a1 v = some mb →
      a1.toNat + 4 ≤ 2 ^ 32 → a2.toNat + 4 ≤ 2 ^ 32 → (a2.toNat + 4 ≤ a1.toNat ∨ a1.toNat + 4 ≤ a2.toNat) → mb.read32 a2 = ma.read32 a2 := by
    intro ma mb a1 a2 v hst h1 h2 hdisj
    have hr : ∀ k : UInt32, k.toNat < 4 → mb.read8 (a2 + k) = ma.read8 (a2 + k) := fun k hk =>
      ByteMem.read8_store32_disjoint hst h1 (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)
    unfold ByteMem.read32; have h0 := hr 0 (by decide); simp only [UInt32.add_zero] at h0
    rw [h0, hr 1 (by decide), hr 2 (by decide), hr 3 (by decide)]
  exact hcont m7 (by rw [hs7, hs6, hs5, hs4, hs3, hs2, hs1]) hag
    (by rw [hdisjW hm7 (by omega) (by omega) (by omega), hdisjW hm6 (by omega) (by omega) (by omega), hdisjW hm5 (by omega) (by omega) (by omega), hdisjW hm4 (by omega) (by omega) (by omega), hdisjW hm3 (by omega) (by omega) (by omega), read32_store32_self' hm2 (by omega)])
    (by rw [hdisjW hm7 (by omega) (by omega) (by omega), hdisjW hm6 (by omega) (by omega) (by omega), hdisjW hm5 (by omega) (by omega) (by omega), hdisjW hm4 (by omega) (by omega) (by omega), read32_store32_self' hm3 (by omega)])
    (by rw [hdisjW hm7 (by omega) (by omega) (by omega), hdisjW hm6 (by omega) (by omega) (by omega), hdisjW hm5 (by omega) (by omega) (by omega), read32_store32_self' hm4 (by omega)])
    (by rw [hdisjW hm7 (by omega) (by omega) (by omega), hdisjW hm6 (by omega) (by omega) (by omega), read32_store32_self' hm5 (by omega)])

/-- Postcondition of `$chk_add_decl` completeness triple over monotone `ArenaMono` +
    `ArenaBudget`, capturing the post-typing state `(m6, g6, S6, B6)` and post-store
    `mS6` needed by `eval_chk_add_decl_insert_finish_f3` (evaluated in `verticalEnv`). -/
def AddDeclPost {m g env} (S : CompleteState m g env)
    (lRem eRem dRem : Nat) (d : VDecl) (typeE : UInt32) (st' : ByteState) : Prop :=
  st'.stack = [1] ∧ st'.mem.read32 60 = 0 ∧
  ∃ (m6 mS6 : ByteMem) (g6 : Nat → UInt32) (S6 : CompleteState m6 g6 env) (slot : UInt32),
    ArenaBudget m6 g6 lRem eRem (dRem + 1) ∧
    st'.globals = setAt g6 5 (g6 5 + 1) ∧ st'.mem.sizeBytes = m6.sizeBytes ∧
    ArenaMono S.f3.arena S6.f3.arena ∧ mS6.sizeBytes = m6.sizeBytes ∧
    (∀ x : UInt32, x.toNat < (declAddr (g6 5)).toNat ∨ (declAddr (g6 5)).toNat + 64 ≤ x.toNat → mS6.read8 x = m6.read8 x) ∧
    mS6.read32 (declAddr (g6 5) + 4) = d.name ∧ mS6.read32 (declAddr (g6 5) + 8) = 0 ∧
    mS6.read32 (declAddr (g6 5) + 12) = 0 ∧ mS6.read32 (declAddr (g6 5) + 16) = typeE ∧
    slot.toNat ≤ (g6 40).toNat ∧ mS6.store32 (envHtAddr slot) (g6 5) = some st'.mem ∧
    envHtOccupied st'.mem (g6 40) ≤ envHtOccupied m6 (g6 40) + 1 ∧
    ∃ (f8 : Nat) (loc6 : Nat → UInt32) (c8 : Control),
      byteEvalInstrs verticalEnv f8 chkAddDeclInsertTailInstrs
        ⟨setAt (setAt loc6 9 (g6 5)) 10 (declAddr (g6 5)), setAt g6 5 (g6 5 + 1), mS6, []⟩ = .ok c8 st'

/-- Total-correctness `WasmTriple` for `$chk_add_decl` (func 257) returning `[1]`
    over size-indexed `ArenaMono` + `ArenaBudget` and `SubVerticalNonTyping envM`. -/
theorem chk_add_decl_complete_triple
    {envM : ModuleEnv} {lStep eStep : VExpr → Nat}
    (hsub : SubVerticalNonTyping envM) (htc : TypingCompletenessContractsMono envM lStep eStep)
    {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lRem eRem dRem : Nat}
    (S : CompleteState m g env) {d : VDecl}
    (B : ArenaBudget m g (declTypingLvlNeed lStep d + lRem) (declTypingExprNeed eStep d + eRem) (dRem + 1))
    (hCore : CoreDttDecl d) (hValid : Spec.ValidDecl env d)
    {typeE valE : UInt32}
    (htV : S.f3.arena.exprValid typeE) (htD : S.f3.arena.denoteExpr typeE = d.type)
    (hvInfo : declKind d ≠ 1 → S.f3.arena.exprValid valE ∧
      ∀ v, d.val? = some v → S.f3.arena.denoteExpr valE = v) :
    WasmTriple envM
      (fun st => st = ⟨initLocals [declKind d, d.name, 0, 0, typeE, valE, declHints d, declReqProp d], g, m, []⟩)
      chkAddDeclInstrs (FuncPost (AddDeclPost S lRem eRem dRem d typeE)) := by
  have hnameLt : d.name.toNat < 2097151 := by cases d <;> simp [CoreDttDecl] at hCore ⊢ <;> exact hCore.2.1
  have hfresh : VEnv.find? env d.name = none := by cases d <;> simp [CoreDttDecl] at hCore <;> simp [Spec.ValidDecl] at hValid <;> exact hValid.1
  have htyClosed : d.type.isClosed := by cases d <;> simp [CoreDttDecl] at hCore <;> simp [Spec.ValidDecl] at hValid <;> exact hValid.2.2.1
  have htyLpOk : d.type.lparamsOk [] := by
    cases d <;> simp [CoreDttDecl] at hCore <;> simp [Spec.ValidDecl] at hValid
    · rw [← hCore.1]; exact hValid.2.2.2.1
    · rw [← hCore.1]; exact hValid.2.2.2.2.1
    · rw [← hCore.1]; exact hValid.2.2.2.2.1
  have htyNoLp : exprHasLpBit m typeE = false := by
    rw [S.f3.arena.expr_lp_sound typeE htV, htD]; exact VExpr.no_lp_of_lparamsOk_nil d.type htyLpOk
  have henvFind : envM FuncId.env_find = some { numParams := 1, numResults := 1, rawBytes := rawBody_env_find } := hsub.get (by decide) rfl
  have henvClosed : envM FuncId.chk_is_closed = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_is_closed } := hsub.get (by decide) rfl
  have henvLpU : envM FuncId.chk_lparams_unique = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_lparams_unique } := hsub.get (by decide) rfl
  have henvLpOk : envM FuncId.chk_expr_lparams_ok = some { numParams := 3, numResults := 1, rawBytes := rawBody_chk_expr_lparams_ok } := hsub.get (by decide) rfl
  have henvInf : envM FuncId.infer_type = some { numParams := 1, numResults := 1, rawBytes := rawBody_infer_type } := hsub.get (by decide) rfl
  have henvSort : envM FuncId.ensure_sort = some { numParams := 1, numResults := 1, rawBytes := rawBody_ensure_sort } := hsub.get (by decide) rfl
  have henvPair : envM FuncId.chk_verify_decl_pair = some { numParams := 3, numResults := 1, rawBytes := rawBody_chk_verify_decl_pair } := hsub.get (by decide) rfl
  have henvAlloc := htc.declAllocSpec
  have henv4 : envM FuncId.set_error = some { numParams := 3, numResults := 0, rawBytes := rawBody_set_error } := hsub.get (by decide) rfl
  have henvAddr : envM FuncId.chk_decl_addr = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_decl_addr } := hsub.get (by decide) rfl
  have henvInsV : verticalEnv FuncId.env_insert = some { numParams := 1, numResults := 1, rawBytes := rawBody_env_insert } := rfl
  rintro _ rfl; unfold chkAddDeclInstrs FuncPost
  apply wp_localGet; wasm_norm
  refine wp_call henvFind decode_env_find (by rfl)
    (WasmTriple.mono_declPhase hsub (by rfl) (env_find_miss_triple extendsVerticalEnv_vertical S.f3.arena hnameLt S.f3.hgInit hfresh) _ rfl) ?_
  rintro st1 ⟨hstk1, hg1, hm1⟩; refine ⟨[0], by simp [hstk1, takeResults], ?_⟩; rw [hg1, hm1]
  apply wp_ifElse_false (by decide); apply wp_nil
  apply wp_localGet; wasm_norm
  refine wp_call henvClosed Proofs.VerticalLeaf.decode_chk_is_closed (by rfl)
    (WasmTriple.mono_declPhase hsub (by rfl) (chk_is_closed_true_triple extendsVerticalEnv_vertical S.f3.arena htV (by rw [htD]; exact htyClosed)) _ rfl) ?_
  rintro st2 ⟨hstk2, hg2, hm2⟩; refine ⟨[1], by simp [hstk2, takeResults], ?_⟩; rw [hg2, hm2]
  apply wp_i32Eqz; apply wp_ifElse_false (by decide); apply wp_nil
  apply wp_localGet; apply wp_i32Const; apply wp_i32Ne; wasm_norm
  have hStep4 : WasmWP envM
      ([.localGet 2, .localGet 3, .call FuncId.chk_lparams_unique, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 4, .localGet 2, .localGet 3, .call FuncId.chk_expr_lparams_ok, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 0, .i32Const 1, .i32Eq,
        .ifElse .empty
          [.localGet 4, .call FuncId.infer_type, .localSet 8,
           .localGet 8, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
           .localGet 8, .call FuncId.ensure_sort, .i32Const 0, .i32LtS, .ifElse .empty [.i32Const 0, .ret] []]
          [.localGet 5, .localGet 2, .localGet 3, .call FuncId.chk_expr_lparams_ok, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
           .localGet 5, .localGet 4, .localGet 7, .call FuncId.chk_verify_decl_pair, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] []]] ++
        chkAddDeclAllocStoreInstrs)
      ⟨initLocals [declKind d, d.name, 0, 0, typeE, valE, declHints d, declReqProp d], g, m, []⟩
      (FuncPost (AddDeclPost S lRem eRem dRem d typeE)) := by
    simp only [List.cons_append, List.nil_append]
    apply wp_localGet; apply wp_localGet; wasm_norm
    refine wp_call henvLpU decode_chk_lparams_unique (by rfl) (chk_lparams_unique_nil_triple 0 _ rfl) ?_
    rintro st4 ⟨hstk4, hg4, hm4⟩; refine ⟨[1], by simp [hstk4, takeResults], ?_⟩; rw [hg4, hm4]
    apply wp_i32Eqz; apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; apply wp_localGet; apply wp_localGet; wasm_norm
    obtain ⟨restLp, hdecLp⟩ := decode_chk_expr_lparams_ok_prefix
    refine wp_call henvLpOk hdecLp (by rfl)
      (chk_expr_lparams_ok_no_lp_sub hsub S.f3.arena.mem_size
        (S.f3.arena.expr_valid_lt typeE htV) (S.f3.arena.expr_valid_ne0 typeE htV) htyNoLp _ rfl) ?_
    rintro st5 ⟨hstk5, hg5, hm5⟩; refine ⟨[1], by simp [hstk5, takeResults], ?_⟩; rw [hg5, hm5]
    apply wp_i32Eqz; apply wp_ifElse_false (by decide); apply wp_nil
    have hStep7 : ∀ (loc6 : Nat → UInt32) (m6 : ByteMem) (g6 : Nat → UInt32)
        (S6 : CompleteState m6 g6 env) (B6 : ArenaBudget m6 g6 lRem eRem (dRem + 1)),
        (∀ i < 8, loc6 i = initLocals [declKind d, d.name, 0, 0, typeE, valE, declHints d, declReqProp d] i) →
        ArenaMono S.f3.arena S6.f3.arena →
        WasmWP envM chkAddDeclAllocStoreInstrs ⟨loc6, g6, m6, []⟩ (FuncPost (AddDeclPost S lRem eRem dRem d typeE)) := by
      intro loc6 m6 g6 S6 B6 hloc6 hMono6
      obtain ⟨hgCntGt1, _, hnoGrow⟩ := B6.declStepBounds
      have hdidLt : (g6 5).toNat < declMaxEntries := by have := B6.declCap; omega
      have hdidNe0 : g6 5 ≠ 0 := fun h0 => by have := B6.g5Pos; rw [h0] at this; simp at this
      have hmem6 : Kernel.memSizeBytes ≤ m6.sizeBytes := S6.f3.arena.mem_size
      unfold chkAddDeclAllocStoreInstrs
      refine wp_call henvAlloc Proofs.DeclAlloc.decode_chk_decl_alloc (by rfl)
        (chk_decl_alloc_triple henv4 henvAddr g6 m6 S6.f3.arena.mem_size S6.f3.hgInit _ rfl) ?_
      rintro st7 ⟨did, hstk7, ⟨rfl, hge⟩ | ⟨rfl, _, hg7, hm7sz, hm7ag⟩⟩
      · omega
      refine ⟨[g6 5], by simp [hstk7, takeResults], ?_⟩; rw [hg7]
      apply wp_localSet; apply wp_localGet; apply wp_i32Eqz; wasm_norm
      apply wp_ifElse_false (by rw [beq_false_of_ne hdidNe0]; rfl); apply wp_nil
      apply wp_localGet; wasm_norm
      refine wp_call henvAddr Proofs.DeclAlloc.decode_chk_decl_addr (by rfl)
        (chk_decl_addr_triple envM (g6 5) (setAt g6 5 (g6 5 + 1)) st7.mem _ rfl) ?_
      rintro st8 ⟨hstk8, hg8, hm8⟩; refine ⟨[declAddr (g6 5)], by simp [hstk8, takeResults], ?_⟩; rw [hg8, hm8]
      apply wp_localSet
      refine decl_store7_wp hdidLt (by rw [hm7sz]; exact hmem6) (by simp [setAt]) ?_
      intro mS6 hmS6sz hmS6ag hdName hdLpOff hdLpLen hdTy
      have hloc1 : setAt (setAt loc6 9 (g6 5)) 10 (declAddr (g6 5)) 1 = d.name := by simp [setAt, hloc6 1 (by decide), initLocals]
      have hloc2 : setAt (setAt loc6 9 (g6 5)) 10 (declAddr (g6 5)) 2 = 0 := by simp [setAt, hloc6 2 (by decide), initLocals]
      have hloc3 : setAt (setAt loc6 9 (g6 5)) 10 (declAddr (g6 5)) 3 = 0 := by simp [setAt, hloc6 3 (by decide), initLocals]
      have hloc4 : setAt (setAt loc6 9 (g6 5)) 10 (declAddr (g6 5)) 4 = typeE := by simp [setAt, hloc6 4 (by decide), initLocals]
      rw [hloc1] at hdName; rw [hloc2] at hdLpOff; rw [hloc3] at hdLpLen; rw [hloc4] at hdTy
      have hms6Agree6 : ∀ x : UInt32, x.toNat < (declAddr (g6 5)).toNat ∨ (declAddr (g6 5)).toNat + 64 ≤ x.toNat →
          mS6.read8 x = m6.read8 x := fun x hx => by rw [hmS6ag x hx]; exact hm7ag x hx
      have hda := declAddr_toNat (g6 5) hdidLt; have hltN : (g6 5).toNat < 524287 := hdidLt
      have hhtEq6 : ∀ slot : UInt32, slot.toNat ≤ (g6 40).toNat → mS6.read32 (envHtAddr slot) = m6.read32 (envHtAddr slot) := by
        intro slot hs; have hml := B6.envMaskLe; have ha := envHtAddr_toNat slot (by omega)
        have hr : ∀ k : UInt32, k.toNat < 4 → mS6.read8 (envHtAddr slot + k) = m6.read8 (envHtAddr slot + k) :=
          fun k hk => hms6Agree6 _ (Or.inr (by rw [UInt32.toNat_add, ha, Nat.mod_eq_of_lt (by omega)]; omega))
        unfold ByteMem.read32; have h0 := hr 0 (by decide); simp only [UInt32.add_zero] at h0
        rw [h0, hr 1 (by decide), hr 2 (by decide), hr 3 (by decide)]
      have hoccS6 : envHtOccupied mS6 (g6 40) = envHtOccupied m6 (g6 40) := by
        unfold envHtOccupied; apply List.countP_congr; intro i hi; rw [List.mem_range] at hi
        have hml := B6.envMaskLe; have hiu : (UInt32.ofNat i).toNat = i := by change i % 2 ^ 32 = i; exact Nat.mod_eq_of_lt (by omega)
        rw [hhtEq6 (UInt32.ofNat i) (by omega)]
      have hoccLt : envHtOccupied mS6 (g6 40) < (g6 40).toNat + 1 := by
        rw [hoccS6]; have := S6.henvOcc; have := B6.declNoGrow; have := B6.envMaskLe
        by_cases h40lt : g6 40 < 0xFFFFF
        · have hge : ¬((g6 40 >>> 1).toNat < (g6 5).toNat + (dRem + 1)) := fun h => B6.declNoGrow ⟨h40lt, h⟩
          have hsh : (g6 40 >>> 1).toNat = (g6 40).toNat / 2 := by
            rw [UInt32.toNat_shiftRight]; have : (1 : UInt32).toNat % 32 = 1 := by decide
            rw [this, Nat.shiftRight_eq_div_pow]
          omega
        · have hge : 0xFFFFF ≤ (g6 40).toNat := by
            rw [UInt32.lt_iff_toNat_lt] at h40lt; have : (0xFFFFF : UInt32).toNat = 0xFFFFF := rfl; omega
          have := B6.declCap; omega
      have hNoDupS6 : ∀ slot : UInt32, slot.toNat ≤ (g6 40).toNat →
          let cur := mS6.read32 (envHtAddr slot)
          cur ≠ 0 → cur.toNat < declMaxEntries ∧ mS6.read32 (declAddr cur + 4) ≠ d.name := by
        intro slot hs; dsimp only; rw [hhtEq6 slot hs]; intro hne
        obtain ⟨hcurLt, d', hfind', _, _⟩ := S6.f3.arena.env_ht_sound slot hs hne
        have hlt5 := S6.f3.hdidLtCnt slot hs; have hca := declAddr_toNat _ hcurLt; have hcurLtN : (m6.read32 (envHtAddr slot)).toNat < 524287 := hcurLt
        have h4eq : mS6.read32 (declAddr (m6.read32 (envHtAddr slot)) + 4) = m6.read32 (declAddr (m6.read32 (envHtAddr slot)) + 4) := by
          generalize hcur6 : m6.read32 (envHtAddr slot) = cur6
          have hr : ∀ k : UInt32, k.toNat < 4 → mS6.read8 (declAddr cur6 + 4 + k) = m6.read8 (declAddr cur6 + 4 + k) := fun k hk =>
            hms6Agree6 _ (Or.inl (by rw [UInt32.toNat_add, UInt32.toNat_add, ← hcur6, hca]; have : (4 : UInt32).toNat = 4 := rfl; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega))
          unfold ByteMem.read32; have h0 := hr 0 (by decide); simp only [UInt32.add_zero] at h0
          rw [h0, hr 1 (by decide), hr 2 (by decide), hr 3 (by decide)]
        refine ⟨hcurLt, fun hEq => ?_⟩; rw [h4eq] at hEq; rw [hEq, hfresh] at hfind'; cases hfind'
      have hTailWP : WasmWP verticalEnv chkAddDeclInsertTailInstrs
          ⟨setAt (setAt loc6 9 (g6 5)) 10 (declAddr (g6 5)), setAt g6 5 (g6 5 + 1), mS6, []⟩
          (FuncPost (fun st' =>
            st'.stack = [1] ∧ st'.globals = setAt g6 5 (g6 5 + 1) ∧
            st'.mem.sizeBytes = m6.sizeBytes ∧ st'.mem.read32 60 = 0 ∧
            ∃ slot : UInt32, slot.toNat ≤ (g6 40).toNat ∧
              mS6.store32 (envHtAddr slot) (g6 5) = some st'.mem ∧
              envHtOccupied st'.mem (g6 40) ≤ envHtOccupied m6 (g6 40) + 1)) := by
        unfold chkAddDeclInsertTailInstrs FuncPost
        apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
        refine wp_call henvInsV decode_env_insert (by rfl)
          (env_insert_complete_triple extendsVerticalEnv_vertical (g := setAt g6 5 (g6 5 + 1))
            (by rw [hmS6sz, hm7sz]; exact hmem6) hdidLt hdName hnameLt
            (by simp only [setAt, beq_self_eq_true, ↓reduceIte]; exact hgCntGt1)
            (by simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hnoGrow)
            (by simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact B6.envMaskLe)
            (by simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact S6.hg40Pow2)
            (by simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hoccLt)
            (by simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hNoDupS6) _ rfl) ?_
        rintro st9 ⟨hstk9, hg9, hm9sz, hocc9, slot, hslotLe, hm9st⟩
        simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hslotLe
        refine ⟨[1], by simp [hstk9, takeResults], ?_⟩; rw [hg9]
        apply wp_i32Eqz; apply wp_ifElse_false (by decide); apply wp_nil
        have hms : Kernel.memSizeBytes = 2147483648 := rfl
        have h60bd : (60 : UInt32).toNat + 4 ≤ st9.mem.sizeBytes := by
          rw [hm9sz, hmS6sz, hm7sz]; have := S6.f3.arena.mem_size; have : (60 : UInt32).toNat = 60 := rfl; omega
        have h60eq : st9.mem.read32 60 = 0 := by
          have hml := B6.envMaskLe; have ha := envHtAddr_toNat slot (by omega)
          have hr : ∀ k : UInt32, k.toNat < 4 → st9.mem.read8 (60 + k) = m6.read8 (60 + k) := fun k hk => by
            have h60k : (60 + k).toNat = 60 + k.toNat := by rw [UInt32.toNat_add]; have : (60 : UInt32).toNat = 60 := rfl; omega
            rw [ByteMem.read8_store32_disjoint hm9st (by rw [ha]; omega) (by rw [ha, h60k]; omega)]
            exact hms6Agree6 (60 + k) (Or.inl (by omega))
          have h32 : st9.mem.read32 60 = m6.read32 60 := by
            unfold ByteMem.read32; have h0 := hr 0 (by decide); simp only [UInt32.add_zero] at h0
            rw [h0, hr 1 (by decide), hr 2 (by decide), hr 3 (by decide)]
          rw [h32, S6.f3.hclean60]
        apply wp_i32Const; apply wp_i32Load0 h60bd; rw [h60eq]
        apply wp_ifElse_false (by decide); apply wp_nil; apply wp_i32Const; apply wp_nil
        refine ⟨Or.inl rfl, rfl, rfl, by rw [hm9sz, hmS6sz, hm7sz], h60eq, slot, hslotLe, hm9st, ?_⟩
        simpa [setAt, hoccS6] using hocc9
      obtain ⟨F8, hF8⟩ := hTailWP
      refine ⟨F8, fun fuel hfuel => ?_⟩
      obtain ⟨c8, st', hev8, hc8, hstk', hg', hsz', h60', slot, hslotLe, hmst', hocc'⟩ := hF8 fuel hfuel
      exact ⟨c8, st', byteEvalInstrs_subEnvOn (declPhaseOk_sub hsub) declPhaseOk_closed fuel _ _ c8 st' (by rfl) hev8,
        hc8, hstk', h60', m6, mS6, g6, S6, slot, B6, hg', hsz', hMono6,
        by rw [hmS6sz, hm7sz], hms6Agree6, hdName, hdLpOff, hdLpLen, hdTy, hslotLe, hmst', hocc', fuel, loc6, c8, hev8⟩
    apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; wasm_norm
    have hDefThm : ∀ (hNotAx : declKind d ≠ 1) (u : VLevel) (hTySort : Spec.HasType env [] d.type (.sort u))
        (hReqP : declReqProp d = 1 → u = .zero) (v : VExpr) (hvSome : d.val? = some v)
        (hvalLpOk : v.lparamsOk []) (hValTyp : Spec.HasType env [] v d.type),
        WasmWP envM
          ([.ifElse .empty
              [.localGet 4, .call FuncId.infer_type, .localSet 8,
               .localGet 8, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
               .localGet 8, .call FuncId.ensure_sort, .i32Const 0, .i32LtS, .ifElse .empty [.i32Const 0, .ret] []]
              [.localGet 5, .localGet 2, .localGet 3, .call FuncId.chk_expr_lparams_ok, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
               .localGet 5, .localGet 4, .localGet 7, .call FuncId.chk_verify_decl_pair, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] []]] ++
            chkAddDeclAllocStoreInstrs)
          ⟨initLocals [declKind d, d.name, 0, 0, typeE, valE, declHints d, declReqProp d], g, m, [boolToU32 (declKind d == 1)]⟩
          (FuncPost (AddDeclPost S lRem eRem dRem d typeE)) := by
      intro hNotAx u hTySort hReqP v hvSome hvalLpOk hValTyp
      obtain ⟨hvV, hvDfn⟩ := hvInfo hNotAx; have hvD := hvDfn v hvSome
      have hvNoLp : exprHasLpBit m valE = false := by
        rw [S.f3.arena.expr_lp_sound valE hvV, hvD]; exact VExpr.no_lp_of_lparamsOk_nil v hvalLpOk
      simp only [List.cons_append, List.nil_append]
      apply wp_ifElse_false (by rw [beq_false_of_ne hNotAx]; rfl)
      apply wp_localGet; apply wp_localGet; apply wp_localGet; wasm_norm
      refine wp_call henvLpOk hdecLp (by rfl)
        (chk_expr_lparams_ok_no_lp_sub hsub S.f3.arena.mem_size
          (S.f3.arena.expr_valid_lt valE hvV) (S.f3.arena.expr_valid_ne0 valE hvV) hvNoLp _ rfl) ?_
      rintro stLpV ⟨hstkLpV, hgLpV, hmLpV⟩; refine ⟨[1], by simp [hstkLpV, takeResults], ?_⟩; rw [hgLpV, hmLpV]
      apply wp_i32Eqz; apply wp_ifElse_false (by decide); apply wp_nil
      apply wp_localGet; apply wp_localGet; apply wp_localGet; wasm_norm
      have Bp : ArenaBudget m g (lStep (S.f3.arena.denoteExpr typeE) + lStep (S.f3.arena.denoteExpr valE) + lRem)
          (eStep (S.f3.arena.denoteExpr typeE) + eStep (S.f3.arena.denoteExpr valE) + eRem) (dRem + 1) :=
        B.mono (by simp [declTypingLvlNeed, hvSome, htD, hvD]) (by simp [declTypingExprNeed, hvSome, htD, hvD]) (Nat.le_refl _)
      obtain ⟨bodyP, hdecP, htrP⟩ :=
        htc.verifyPairComplete S htV hvV (by rw [htD]; exact hTySort) hReqP (by rw [hvD, htD]; exact hValTyp) Bp
      refine wp_call henvPair hdecP (by rfl) (htrP _ rfl) ?_
      rintro stP ⟨hstkP, BP, SP, hMonoP⟩; refine ⟨[1], by simp [hstkP, takeResults], ?_⟩
      apply wp_i32Eqz; apply wp_ifElse_false (by decide); apply wp_nil; apply wp_nil
      exact hStep7 _ stP.mem stP.globals SP BP (fun _ _ => rfl) hMonoP
    cases d with
    | «axiom» n lps ty =>
      simp [CoreDttDecl] at hCore; simp [Spec.ValidDecl] at hValid; obtain ⟨_, _, _, _, u, hTySort⟩ := hValid
      apply wp_ifElse_true (by simp [declKind, boolToU32]); apply wp_localGet; wasm_norm
      have Bi : ArenaBudget m g (lStep (S.f3.arena.denoteExpr typeE) + (lStep ty + lRem))
          (eStep (S.f3.arena.denoteExpr typeE) + (eStep ty + eRem)) (dRem + 1) :=
        B.mono (by simp [declTypingLvlNeed, VDecl.val?, VDecl.type, htD]; omega)
               (by simp [declTypingExprNeed, VDecl.val?, VDecl.type, htD]; omega) (Nat.le_refl _)
      obtain ⟨tyId, htyNe0, bodyInf, hdecInf, htrInf⟩ := htc.inferTypeComplete S htV (by rw [htD]; exact hTySort) Bi
      refine wp_call henvInf hdecInf (by rfl) (htrInf _ rfl) ?_
      rintro stI ⟨hstkI, BI, SI, hMonoI, htyIdV, hTypI⟩; refine ⟨[tyId], by simp [hstkI, takeResults], ?_⟩
      apply wp_localSet; apply wp_localGet; apply wp_i32Eqz; wasm_norm
      apply wp_ifElse_false (by rw [beq_false_of_ne htyNe0]; rfl); apply wp_nil
      apply wp_localGet; wasm_norm
      have hTypI' : Spec.HasType env [] ty (SI.f3.arena.denoteExpr tyId) := by rw [htD] at hTypI; exact hTypI
      refine wp_call henvSort decode_ensure_sort (by rfl) (htc.ensureSortComplete SI htyIdV hTypI' hTySort BI _ rfl) ?_
      rintro stS ⟨lvl, hstkS, hnonneg, BS, SS, hMonoS⟩; refine ⟨[lvl], by simp [hstkS, takeResults], ?_⟩
      apply wp_i32Const; apply wp_i32LtS
      have hltF : (boolToU32 (decide (toInt32 lvl < toInt32 0)) != 0) = false := by
        have : toInt32 0 = 0 := rfl; rw [this]; simp [hnonneg, boolToU32]
      apply wp_ifElse_false hltF; apply wp_nil; apply wp_nil
      exact hStep7 _ stS.mem stS.globals SS BS (fun i hi => by simp [setAt, beq_false_of_ne (by omega : i ≠ 8)]) (hMonoI.trans hMonoS)
    | defn n lps ty val hints =>
      have hlps : lps = [] := hCore.1; subst hlps; obtain ⟨_, _, _, _, _, hvalLpOk, ⟨u, hTySort⟩, hValTyp⟩ := hValid
      exact hDefThm (by simp [declKind]) u hTySort (by simp [declReqProp]) val rfl hvalLpOk hValTyp
    | thm n lps ty val =>
      have hlps : lps = [] := hCore.1; subst hlps; obtain ⟨_, _, _, _, _, hvalLpOk, hTySort, hValTyp⟩ := hValid
      exact hDefThm (by simp [declKind]) .zero hTySort (fun _ => rfl) val rfl hvalLpOk hValTyp
    | _ => simp [CoreDttDecl] at hCore
  by_cases hk1 : declKind d = 1
  · apply wp_ifElse_false (by rw [hk1]; decide); apply wp_nil; exact hStep4
  · obtain ⟨hvV, hvDfn⟩ := hvInfo hk1
    have hvClosed : (S.f3.arena.denoteExpr valE).isClosed := by
      cases d with
      | «axiom» _ _ _ => exact absurd rfl hk1
      | defn _ _ _ val _ => rw [hvDfn val rfl]; exact hValid.2.2.2.1
      | thm _ _ _ val => rw [hvDfn val rfl]; exact hValid.2.2.2.1
      | _ => simp [CoreDttDecl] at hCore
    apply wp_ifElse_true (by simp [bne_iff_ne, hk1, boolToU32]); apply wp_localGet; wasm_norm
    refine wp_call henvClosed Proofs.VerticalLeaf.decode_chk_is_closed (by rfl)
      (WasmTriple.mono_declPhase hsub (by rfl) (chk_is_closed_true_triple extendsVerticalEnv_vertical S.f3.arena hvV hvClosed) _ rfl) ?_
    rintro st3 ⟨hstk3, hg3, hm3⟩; refine ⟨[1], by simp [hstk3, takeResults], ?_⟩; rw [hg3, hm3]
    apply wp_i32Eqz; apply wp_ifElse_false (by decide); apply wp_nil; apply wp_nil; exact hStep4

end Proofs.Completeness
