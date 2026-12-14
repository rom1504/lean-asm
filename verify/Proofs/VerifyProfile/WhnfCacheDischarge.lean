import Proofs.VerifyProfile.WhnfAuxDischarge

/-!
  `Proofs.VerifyProfile.WhnfCacheDischarge` — Wave 29 Track A2:
  Real-bytecode `PWP` discharge for `$r2_whnf_cache_store` (`spec_171`) on ANY `envM`
  (works on BOTH `Generated.All.allKernelEnv` and `GeneratedVerify.verifyKernelEnv`!).

  Proves directly from decoded `spec_171` bytecode that `$r2_whnf_cache_store(e, res, ctx_key)`:
  - Modifies ZERO globals (`st1.globals = g`)
  - Preserves `st1.mem.sizeBytes = m.sizeBytes`
  - Only writes inside `WhnfCacheStoreRegion` = L1 WHNF cache `[0x35000000, 0x35040000)` ∪
    L2 WHNF cache `[0x36400000, 0x36C00000)`!
-/

namespace Proofs.VerifyProfile

open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc Proofs.VerticalF2 Proofs.SubstRec Proofs.VerticalF3
open Proofs.CoreDttSound Proofs.WhnfDefEqSound

/-- Combined L1 (`[0x35000000, 0x35040000)`) and L2 (`[0x36400000, 0x36C00000)`) WHNF cache write region. -/
def WhnfCacheStoreRegion : ByteRegion := fun a =>
  (0x35000000 ≤ a ∧ a < 0x35040000) ∨ (0x36400000 ≤ a ∧ a < 0x36C00000)

/-- Bytecode environment for `$r2_whnf_cache_store` (`spec_171`) and its 3 read-only callees. -/
structure WhnfCacheStoreEnv (envM : ModuleEnv) : Prop where
  h12  : envM FuncId.cache_epoch_for = some spec_12
  h13  : envM FuncId.cache_epoch_valid = some spec_13
  h123 : envM FuncId.r2_expr_tag = some spec_123
  h171 : envM FuncId.r2_whnf_cache_store = some spec_171

set_option maxRecDepth 8192 in
theorem allKernelEnv_whnfCacheStoreEnv : WhnfCacheStoreEnv allKernelEnv where
  h12 := rfl; h13 := rfl; h123 := rfl; h171 := rfl

set_option maxRecDepth 8192 in
theorem verifyKernelEnv_whnfCacheStoreEnv : WhnfCacheStoreEnv GeneratedVerify.verifyKernelEnv where
  h12 := rfl; h13 := rfl; h123 := rfl; h171 := rfl

private theorem spec12_raw_wc : spec_12 = { numParams := 2, numResults := 1, rawBytes := rawBody_cache_epoch_for } := rfl
private theorem spec13_raw_wc : spec_13 = { numParams := 1, numResults := 1, rawBytes := rawBody_cache_epoch_valid } := rfl
private theorem dec_123_wc : Decode.decodeBody spec_123.rawBytes =
    some ⟨0, [.i32Const 0x06800000, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl

/-- `read8` disjointness for `ByteMem.store64`. -/
private theorem read8_store64_disjoint {m m' : ByteMem} {ea a : UInt32} {v : UInt64}
    (h : m.store64 ea v = some m') (hnw : ea.toNat + 8 ≤ 2 ^ 32)
    (hdisj : a.toNat < ea.toNat ∨ ea.toNat + 8 ≤ a.toNat) : m'.read8 a = m.read8 a := by
  unfold ByteMem.store64 at h; split at h
  · cases h; dsimp only
    have hne : ∀ k : UInt32, k.toNat < 8 → (a == ea + k) = false := fun k hk => by
      have hkNat : (ea + k).toNat = ea.toNat + k.toNat := by rw [UInt32.toNat_add]; omega
      exact beq_false_of_ne (fun heq => by have := congrArg UInt32.toNat heq; omega)
    have h0 : (a == ea) = false := beq_false_of_ne (fun heq => by have := congrArg UInt32.toNat heq; omega)
    simp only [h0, hne 1 (by decide), hne 2 (by decide), hne 3 (by decide),
      hne 4 (by decide), hne 5 (by decide), hne 6 (by decide), hne 7 (by decide), Bool.false_eq_true, ↓reduceIte]
  · cases h

-- =============================================================================
-- Decoded AST of `$r2_whnf_cache_store` (`spec_171`)
-- =============================================================================

def whnfCacheStoreL2Body : List Instr :=
  [.i32Const 0x36400000, .localGet 4, .localGet 4, .i32Const 18, .i32ShrU, .i32Xor,
   .i32Const 0x3FFFF, .i32And, .i32Const 5, .i32Shl, .i32Add, .localSet 5,
   .localGet 5, .i32Const 16, .i32Add, .localSet 6,
   .localGet 5, .i32Load 2 8, .call FuncId.cache_epoch_valid, .i32Eqz,
   .ifElse .empty [.localGet 5, .localSet 7]
     [.localGet 5, .i32Load 2 0, .localGet 0, .i32Eq,
      .ifElse .empty [.localGet 5, .localSet 7]
        [.localGet 6, .i32Load 2 8, .call FuncId.cache_epoch_valid, .i32Eqz,
         .localGet 6, .i32Load 2 0, .localGet 0, .i32Eq, .i32Or,
         .ifElse .empty [.localGet 6, .localSet 7]
           [.localGet 6, .localGet 5, .i64Load 3 0, .i64Store 3 0,
            .localGet 6, .localGet 5, .i64Load 3 8, .i64Store 3 8,
            .localGet 5, .localSet 7]]],
   .localGet 7, .localGet 0, .i32Store 2 0,
   .localGet 7, .localGet 1, .i32Store 2 4,
   .localGet 7, .localGet 3, .i32Store 2 8,
   .localGet 7, .localGet 2, .i32Store 2 12]

def whnfCacheStoreInstrs : List Instr :=
  [.i32Const 0x38, .i32Load 2 0, .i32Const 1, .i32Eq, .ifElse .empty [.ret] [],
   .localGet 0, .localGet 1, .call FuncId.cache_epoch_for, .localSet 3,
   .localGet 0, .i32Const 0x9E3779B1, .i32Mul, .localGet 2, .i32Const 0x85EBCA6B, .i32Mul, .i32Xor, .localSet 4,
   .i32Const 0x35000000, .localGet 4, .localGet 4, .i32Const 16, .i32ShrU, .i32Xor,
   .i32Const 0x1FFF, .i32And, .i32Const 5, .i32Shl, .i32Add, .localSet 5,
   .localGet 5, .i32Const 16, .i32Add, .localSet 6,
   .globalGet 22, .i32Const 0x7FFF, .i32GtU, .localSet 8,
   .localGet 5, .i32Load 2 8, .call FuncId.cache_epoch_valid, .i32Eqz,
   .ifElse .empty [.localGet 5, .localSet 7]
     [.localGet 8,
      .ifElse .empty
        [.localGet 5, .i32Load 2 0, .call FuncId.r2_expr_tag, .i32Const 3, .i32Eq,
         .localGet 5, .i32Load 2 0, .localGet 5, .i32Load 2 4, .i32Ne, .i32And,
         .localGet 0, .call FuncId.r2_expr_tag, .i32Const 3, .i32Ne,
         .localGet 0, .localGet 1, .i32Eq, .i32Or, .i32And,
         .ifElse .empty [.localGet 6, .localSet 7]
           [.localGet 6, .i32Load 2 8, .call FuncId.cache_epoch_valid, .i32Eqz,
            .localGet 0, .call FuncId.r2_expr_tag, .i32Const 3, .i32Ne,
            .localGet 0, .localGet 1, .i32Eq, .i32Or, .i32And,
            .ifElse .empty [.localGet 6, .localSet 7]
              [.localGet 6, .localGet 5, .i64Load 3 0, .i64Store 3 0,
               .localGet 6, .localGet 5, .i64Load 3 8, .i64Store 3 8,
               .localGet 5, .localSet 7]]]
        [.localGet 6, .i32Load 2 8, .call FuncId.cache_epoch_valid, .i32Eqz,
         .ifElse .empty [.localGet 6, .localSet 7]
           [.localGet 6, .localGet 5, .i64Load 3 0, .i64Store 3 0,
            .localGet 6, .localGet 5, .i64Load 3 8, .i64Store 3 8,
            .localGet 5, .localSet 7]]],
   .localGet 7, .localGet 0, .i32Store 2 0,
   .localGet 7, .localGet 1, .i32Store 2 4,
   .localGet 7, .localGet 3, .i32Store 2 8,
   .localGet 7, .localGet 2, .i32Store 2 12,
   .localGet 8, .i32Eqz, .ifElse .empty [.ret] [],
   .localGet 0, .localGet 1, .i32Ne, .ifElse .empty whnfCacheStoreL2Body []]

set_option maxRecDepth 8192 in
theorem dec_171_wc :
    Decode.decodeBody spec_171.rawBytes = some ⟨6, whnfCacheStoreInstrs⟩ := rfl

private theorem call_12_wc {envM} (H : WhnfCacheStoreEnv envM) {m g a b locs rest is Q}
    (hk : PWP envM is ⟨locs, g, m, cacheEpochFor g a b :: rest⟩ Q) :
    PWP envM (.call FuncId.cache_epoch_for :: is) ⟨locs, g, m, b :: a :: rest⟩ Q := by
  have h : envM FuncId.cache_epoch_for = some { numParams := 2, numResults := 1, rawBytes := rawBody_cache_epoch_for } := by
    rw [H.h12, spec12_raw_wc]
  refine pwp_call h decode_cache_epoch_for rfl ((cache_epoch_for_triple envM a b g m _ rfl).toPWP) ?_
  rintro st' ⟨hstk, hg, hm⟩ rv hrv
  rw [hstk] at hrv; simp only [takeResults, Option.some.injEq] at hrv; subst hrv; rw [hg, hm]; exact hk

private theorem call_13_wc {envM} (H : WhnfCacheStoreEnv envM) {m g ep locs rest is Q}
    (hk : PWP envM is ⟨locs, g, m, boolToU32 (cacheEpochValid g ep) :: rest⟩ Q) :
    PWP envM (.call FuncId.cache_epoch_valid :: is) ⟨locs, g, m, ep :: rest⟩ Q := by
  have h : envM FuncId.cache_epoch_valid = some { numParams := 1, numResults := 1, rawBytes := rawBody_cache_epoch_valid } := by
    rw [H.h13, spec13_raw_wc]
  refine pwp_call h decode_cache_epoch_valid rfl ((cache_epoch_valid_triple envM ep g m _ rfl).toPWP) ?_
  rintro st' ⟨hstk, hg, hm⟩ rv hrv
  rw [hstk] at hrv; simp only [takeResults, Option.some.injEq] at hrv; subst hrv; rw [hg, hm]; exact hk

private theorem call_123_wc {envM} (H : WhnfCacheStoreEnv envM) {m g e locs rest is Q}
    (hk : ∀ r : UInt32, PWP envM is ⟨locs, g, m, r :: rest⟩ Q) :
    PWP envM (.call FuncId.r2_expr_tag :: is) ⟨locs, g, m, e :: rest⟩ Q := by
  have hBody : PWP envM [.i32Const 0x06800000, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]
      ⟨initLocals [e], g, m, []⟩ (fun cc st1 => (cc = .normal ∨ cc = .ret) → st1.mem = m ∧ st1.globals = g ∧ ∃ r, st1.stack = [r]) := by
    apply pwp_i32Const; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Add
    apply pwp_i32Load; intro ea _ _; apply pwp_nil; exact fun _ => ⟨rfl, rfl, m.read32 ea, rfl⟩
  refine pwp_call_raw H.h123 dec_123_wc rfl (hBody.weaken fun cb st' hPost hcb rv hrv => ?_)
  obtain ⟨hm, hg, r, hstk⟩ := hPost hcb
  rw [hstk, show spec_123.numResults = 1 from rfl] at hrv
  simp only [takeResults, Option.some.injEq] at hrv; subst hrv; rw [hm, hg]; exact hk r

private theorem write4_slot_wc {envM} {m0 m : ByteMem} {g : Nat → UInt32} {locs : Nat → UInt32} {is Q}
    (hReg : (0x35000000 ≤ (locs 7).toNat ∧ (locs 7).toNat + 16 ≤ 0x35040000) ∨
            (0x36400000 ≤ (locs 7).toNat ∧ (locs 7).toNat + 16 ≤ 0x36C00000))
    (hsz0 : m.sizeBytes = m0.sizeBytes)
    (hdisj0 : ∀ a : UInt32, ¬ WhnfCacheStoreRegion a.toNat → m.read8 a = m0.read8 a)
    (hk : ∀ m' : ByteMem, m'.sizeBytes = m0.sizeBytes →
      (∀ a : UInt32, ¬ WhnfCacheStoreRegion a.toNat → m'.read8 a = m0.read8 a) →
      PWP envM is ⟨locs, g, m', []⟩ Q) :
    PWP envM (.localGet 7 :: .localGet 0 :: .i32Store 2 0 ::
              .localGet 7 :: .localGet 1 :: .i32Store 2 4 ::
              .localGet 7 :: .localGet 3 :: .i32Store 2 8 ::
              .localGet 7 :: .localGet 2 :: .i32Store 2 12 :: is) ⟨locs, g, m, []⟩ Q := by
  have hEff : ∀ {ea base off : UInt32}, effectiveAddr base off = some ea → ea.toNat = base.toNat + off.toNat := by
    intro ea base off h; unfold effectiveAddr at h; split at h
    · cases h; rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
    · cases h
  apply pwp_localGet; apply pwp_localGet; apply pwp_i32Store; intro ea0 hea0 _ m1 hm1
  apply pwp_localGet; apply pwp_localGet; apply pwp_i32Store; intro ea4 hea4 _ m2 hm2
  apply pwp_localGet; apply pwp_localGet; apply pwp_i32Store; intro ea8 hea8 _ m3 hm3
  apply pwp_localGet; apply pwp_localGet; apply pwp_i32Store; intro ea12 hea12 _ m4 hm4
  have h0 := hEff hea0; have h4 := hEff hea4; have h8 := hEff hea8; have h12 := hEff hea12
  simp only [show (0 : UInt32).toNat = 0 from rfl, show (4 : UInt32).toNat = 4 from rfl,
    show (8 : UInt32).toNat = 8 from rfl, show (12 : UInt32).toNat = 12 from rfl] at h0 h4 h8 h12
  refine hk m4 ((ByteMem.store32_sizeBytes hm4).trans ((ByteMem.store32_sizeBytes hm3).trans
    ((ByteMem.store32_sizeBytes hm2).trans ((ByteMem.store32_sizeBytes hm1).trans hsz0)))) fun a ha => ?_
  unfold WhnfCacheStoreRegion at ha
  have d4 := ByteMem.read8_store32_disjoint hm4 (a := a) (by rcases hReg with ⟨_, _⟩ | ⟨_, _⟩ <;> omega) (by rcases hReg with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
  have d3 := ByteMem.read8_store32_disjoint hm3 (a := a) (by rcases hReg with ⟨_, _⟩ | ⟨_, _⟩ <;> omega) (by rcases hReg with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
  have d2 := ByteMem.read8_store32_disjoint hm2 (a := a) (by rcases hReg with ⟨_, _⟩ | ⟨_, _⟩ <;> omega) (by rcases hReg with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
  have d1 := ByteMem.read8_store32_disjoint hm1 (a := a) (by rcases hReg with ⟨_, _⟩ | ⟨_, _⟩ <;> omega) (by rcases hReg with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
  exact d4.trans (d3.trans (d2.trans (d1.trans (hdisj0 a ha))))

private theorem copy16_slot_wc {envM} {m0 m : ByteMem} {g : Nat → UInt32} {locs : Nat → UInt32} {is Q}
    (hReg : (0x35000000 ≤ (locs 6).toNat ∧ (locs 6).toNat + 16 ≤ 0x35040000) ∨
            (0x36400000 ≤ (locs 6).toNat ∧ (locs 6).toNat + 16 ≤ 0x36C00000))
    (hsz0 : m.sizeBytes = m0.sizeBytes)
    (hdisj0 : ∀ a : UInt32, ¬ WhnfCacheStoreRegion a.toNat → m.read8 a = m0.read8 a)
    (hk : ∀ m' : ByteMem, m'.sizeBytes = m0.sizeBytes →
      (∀ a : UInt32, ¬ WhnfCacheStoreRegion a.toNat → m'.read8 a = m0.read8 a) →
      PWP envM is ⟨locs, g, m', []⟩ Q) :
    PWP envM (.localGet 6 :: .localGet 5 :: .i64Load 3 0 :: .i64Store 3 0 ::
              .localGet 6 :: .localGet 5 :: .i64Load 3 8 :: .i64Store 3 8 :: is) ⟨locs, g, m, []⟩ Q := by
  have hEff : ∀ {ea base off : UInt32}, effectiveAddr base off = some ea → ea.toNat = base.toNat + off.toNat := by
    intro ea base off h; unfold effectiveAddr at h; split at h
    · cases h; rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
    · cases h
  apply pwp_localGet; apply pwp_localGet; apply pwp_i64Load; intro _ _ _
  apply pwp_i64Store; intro ea0 hea0 _ m1 hm1
  apply pwp_localGet; apply pwp_localGet; apply pwp_i64Load; intro _ _ _
  apply pwp_i64Store; intro ea8 hea8 _ m2 hm2
  have h0 := hEff hea0; have h8 := hEff hea8
  simp only [show (0 : UInt32).toNat = 0 from rfl, show (8 : UInt32).toNat = 8 from rfl] at h0 h8
  refine hk m2 ((ByteMem.store64_sizeBytes hm2).trans ((ByteMem.store64_sizeBytes hm1).trans hsz0)) fun a ha => ?_
  unfold WhnfCacheStoreRegion at ha
  have d2 := read8_store64_disjoint hm2 (a := a) (by rcases hReg with ⟨_, _⟩ | ⟨_, _⟩ <;> omega) (by rcases hReg with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
  have d1 := read8_store64_disjoint hm1 (a := a) (by rcases hReg with ⟨_, _⟩ | ⟨_, _⟩ <;> omega) (by rcases hReg with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
  exact d2.trans (d1.trans (hdisj0 a ha))

/-- **Real-bytecode `PWP` for `$r2_whnf_cache_store` (`spec_171`)** on ANY `WhnfCacheStoreEnv envM`
    (BOTH `allKernelEnv` and `GeneratedVerify.verifyKernelEnv`!). -/
theorem cacheStore_pwp_discharged {envM : ModuleEnv} {env : VEnv} {Inv : KnotInv env}
    (H : WhnfCacheStoreEnv envM)
    (hCacheStoreMod : ∀ {m m' : ByteMem} {g : Nat → UInt32} {lctx} (A : ArenaValid m g env lctx), Inv A →
      m'.sizeBytes = m.sizeBytes →
      (∀ x : UInt32, ¬ WhnfCacheStoreRegion x.toNat → m'.read8 x = m.read8 x) →
      ∃ A' : ArenaValid m' g env lctx, KnotFrame A A' ∧ Inv A') :
    ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
      ∀ (orig res ctx : UInt32), A.exprValid orig → A.exprValid res →
      Spec.IsDefEq env lctx (A.denoteExpr orig) (A.denoteExpr res) →
      ∃ spec body, envM FuncId.r2_whnf_cache_store = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 3 ∧ spec.numResults = 0 ∧
        PWP envM body.instrs ⟨initLocals [orig, res, ctx], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → st1.stack = [] ∧
            ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1) := by
  intro m g lctx A hI orig res ctx _ _ _
  refine ⟨spec_171, ⟨6, whnfCacheStoreInstrs⟩, H.h171, dec_171_wc, rfl, rfl, ?_⟩
  let Post : CtrlPred := fun cc st1 => (cc = .normal ∨ cc = .ret) → st1.stack = [] ∧
    ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1
  have hDone : ∀ {m' : ByteMem}, m'.sizeBytes = m.sizeBytes →
      (∀ a : UInt32, ¬ WhnfCacheStoreRegion a.toNat → m'.read8 a = m.read8 a) →
      ∀ {locs}, Post .normal ⟨locs, g, m', []⟩ ∧ Post .ret ⟨locs, g, m', []⟩ := by
    intro m' hsz hdisj locs
    obtain ⟨A', hKF, hI'⟩ := hCacheStoreMod A hI hsz hdisj
    exact ⟨fun _ => ⟨rfl, A', hKF, hI'⟩, fun _ => ⟨rfl, A', hKF, hI'⟩⟩
  have hAfterL1 : ∀ {m1 : ByteMem} {locs : Nat → UInt32}, m1.sizeBytes = m.sizeBytes →
      (∀ a : UInt32, ¬ WhnfCacheStoreRegion a.toNat → m1.read8 a = m.read8 a) →
      (0x35000000 ≤ (locs 7).toNat ∧ (locs 7).toNat + 16 ≤ 0x35040000) →
      PWP envM (.localGet 7 :: .localGet 0 :: .i32Store 2 0 ::
                .localGet 7 :: .localGet 1 :: .i32Store 2 4 ::
                .localGet 7 :: .localGet 3 :: .i32Store 2 8 ::
                .localGet 7 :: .localGet 2 :: .i32Store 2 12 ::
                .localGet 8 :: .i32Eqz :: .ifElse .empty [.ret] [] ::
                .localGet 0 :: .localGet 1 :: .i32Ne :: .ifElse .empty whnfCacheStoreL2Body [] :: [])
        ⟨locs, g, m1, []⟩ Post := by
    intro m1 locs hsz1 hdisj1 hReg7
    refine write4_slot_wc (Or.inl hReg7) hsz1 hdisj1 fun m2 hsz2 hdisj2 => ?_
    apply pwp_localGet; apply pwp_i32Eqz; apply pwp_ifElse
    · intro _; apply pwp_ret; exact (hDone hsz2 hdisj2).2
    · intro _; apply pwp_nil; apply pwp_localGet; apply pwp_localGet; apply pwp_i32Ne; apply pwp_ifElse
      · intro _; unfold whnfCacheStoreL2Body
        apply pwp_i32Const; apply pwp_localGet; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32ShrU; apply pwp_i32Xor
        apply pwp_i32Const; apply pwp_i32And; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Add; apply pwp_localSet
        apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Add; apply pwp_localSet
        let s2 : UInt32 := (0x36400000 : UInt32) + ((((locs 4 ^^^ (locs 4 >>> (18 &&& 31))) &&& 0x3FFFF) <<< (5 &&& 31)))
        have hs2Bnd : 0x36400000 ≤ s2.toNat ∧ s2.toNat + 32 ≤ 0x36C00000 := by
          have hmask : (((locs 4 ^^^ (locs 4 >>> (18 &&& 31))) &&& (0x3FFFF : UInt32))).toNat ≤ 0x3FFFF :=
            Nat.le_trans (Nat.and_le_right) (by decide)
          have hsh : ((((locs 4 ^^^ (locs 4 >>> (18 &&& 31))) &&& (0x3FFFF : UInt32))) <<< ((5 : UInt32) &&& 31)).toNat =
              (((locs 4 ^^^ (locs 4 >>> (18 &&& 31))) &&& (0x3FFFF : UInt32))).toNat * 32 := by
            rw [UInt32.toNat_shiftLeft, show ((5 : UInt32) &&& 31).toNat % 32 = 5 by decide, Nat.shiftLeft_eq]; omega
          dsimp only [s2]; rw [UInt32.toNat_add, hsh, show (0x36400000 : UInt32).toNat = 0x36400000 from rfl]; omega
        have hs2p16 : (s2 + 16).toNat = s2.toNat + 16 := by
          rw [UInt32.toNat_add, show (16 : UInt32).toNat = 16 from rfl]; omega
        have hRegS2 : 0x36400000 ≤ s2.toNat ∧ s2.toNat + 16 ≤ 0x36C00000 := ⟨hs2Bnd.1, by omega⟩
        have hRegS2p : 0x36400000 ≤ (s2 + 16).toNat ∧ (s2 + 16).toNat + 16 ≤ 0x36C00000 := ⟨by omega, by omega⟩
        have hL2Write : ∀ {m3 : ByteMem} {locs3 : Nat → UInt32}, m3.sizeBytes = m.sizeBytes →
            (∀ a : UInt32, ¬ WhnfCacheStoreRegion a.toNat → m3.read8 a = m.read8 a) →
            (0x36400000 ≤ (locs3 7).toNat ∧ (locs3 7).toNat + 16 ≤ 0x36C00000) →
            PWP envM [.localGet 7, .localGet 0, .i32Store 2 0, .localGet 7, .localGet 1, .i32Store 2 4,
                      .localGet 7, .localGet 3, .i32Store 2 8, .localGet 7, .localGet 2, .i32Store 2 12] ⟨locs3, g, m3, []⟩
              (fun c s => match c with | .normal | .br 0 => PWP envM [] s Post | .br (d + 1) => Post (.br d) s | .ret => Post .ret s) := by
          intro m3 locs3 hsz3 hdisj3 hRegL2
          refine write4_slot_wc (Or.inr hRegL2) hsz3 hdisj3 fun m4 hsz4 hdisj4 => ?_
          apply pwp_nil; apply pwp_nil; exact (hDone hsz4 hdisj4).1
        apply pwp_localGet; apply pwp_i32Load; intro _ _ _; refine call_13_wc H ?_; apply pwp_i32Eqz; apply pwp_ifElse
        · intro _; apply pwp_localGet; apply pwp_localSet; apply pwp_nil
          refine hL2Write hsz2 hdisj2 ?_; exact hRegS2
        · intro _; apply pwp_localGet; apply pwp_i32Load; intro _ _ _; apply pwp_localGet; apply pwp_i32Eq; apply pwp_ifElse
          · intro _; apply pwp_localGet; apply pwp_localSet; apply pwp_nil; apply pwp_nil
            refine hL2Write hsz2 hdisj2 ?_; exact hRegS2
          · intro _
            apply pwp_localGet; apply pwp_i32Load; intro _ _ _; refine call_13_wc H ?_; apply pwp_i32Eqz
            apply pwp_localGet; apply pwp_i32Load; intro _ _ _; apply pwp_localGet; apply pwp_i32Eq; apply pwp_i32Or; apply pwp_ifElse
            · intro _; apply pwp_localGet; apply pwp_localSet; apply pwp_nil; apply pwp_nil; apply pwp_nil
              refine hL2Write hsz2 hdisj2 ?_; exact hRegS2p
            · intro _
              refine copy16_slot_wc (Or.inr hRegS2p) hsz2 hdisj2 fun m3 hsz3 hdisj3 => ?_
              apply pwp_localGet; apply pwp_localSet; apply pwp_nil; apply pwp_nil; apply pwp_nil
              refine hL2Write hsz3 hdisj3 ?_; exact hRegS2
      · intro _; apply pwp_nil; apply pwp_nil; exact (hDone hsz2 hdisj2).1
  unfold whnfCacheStoreInstrs
  apply pwp_i32Const; apply pwp_i32Load; intro _ _ _; apply pwp_i32Const; apply pwp_i32Eq; apply pwp_ifElse
  · intro _; apply pwp_ret; exact (hDone rfl (fun _ _ => rfl)).2
  · intro _; apply pwp_nil
    apply pwp_localGet; apply pwp_localGet; refine call_12_wc H ?_; apply pwp_localSet
    apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Mul; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Mul; apply pwp_i32Xor; apply pwp_localSet
    apply pwp_i32Const; apply pwp_localGet; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32ShrU; apply pwp_i32Xor
    apply pwp_i32Const; apply pwp_i32And; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Add; apply pwp_localSet
    apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Add; apply pwp_localSet
    apply pwp_globalGet; apply pwp_i32Const; apply pwp_i32GtU; apply pwp_localSet
    let hVal : UInt32 := orig * 0x9E3779B1 ^^^ ctx * 0x85EBCA6B
    let s1 : UInt32 := (0x35000000 : UInt32) + (((hVal ^^^ (hVal >>> (16 &&& 31))) &&& 0x1FFF) <<< (5 &&& 31))
    have hs1Bnd : 0x35000000 ≤ s1.toNat ∧ s1.toNat + 32 ≤ 0x35040000 := by
      have hmask : ((hVal ^^^ (hVal >>> (16 &&& 31))) &&& (0x1FFF : UInt32)).toNat ≤ 0x1FFF :=
        Nat.le_trans (Nat.and_le_right) (by decide)
      have hsh : (((hVal ^^^ (hVal >>> (16 &&& 31))) &&& (0x1FFF : UInt32)) <<< ((5 : UInt32) &&& 31)).toNat =
          ((hVal ^^^ (hVal >>> (16 &&& 31))) &&& (0x1FFF : UInt32)).toNat * 32 := by
        rw [UInt32.toNat_shiftLeft, show ((5 : UInt32) &&& 31).toNat % 32 = 5 by decide, Nat.shiftLeft_eq]; omega
      dsimp only [s1]; rw [UInt32.toNat_add, hsh, show (0x35000000 : UInt32).toNat = 0x35000000 from rfl]; omega
    have hs1p16 : (s1 + 16).toNat = s1.toNat + 16 := by
      rw [UInt32.toNat_add, show (16 : UInt32).toNat = 16 from rfl]; omega
    have hRegS1 : 0x35000000 ≤ s1.toNat ∧ s1.toNat + 16 ≤ 0x35040000 := ⟨hs1Bnd.1, by omega⟩
    have hRegS1p : 0x35000000 ≤ (s1 + 16).toNat ∧ (s1 + 16).toNat + 16 ≤ 0x35040000 := ⟨by omega, by omega⟩
    apply pwp_localGet; apply pwp_i32Load; intro _ _ _; refine call_13_wc H ?_; apply pwp_i32Eqz; apply pwp_ifElse
    · intro _; apply pwp_localGet; apply pwp_localSet; apply pwp_nil
      exact hAfterL1 rfl (fun _ _ => rfl) (by dsimp only [setAt, initLocals, List.getD]; exact hRegS1)
    · intro _; apply pwp_localGet; apply pwp_ifElse
      · intro _
        apply pwp_localGet; apply pwp_i32Load; intro _ _ _; refine call_123_wc H fun _ => ?_; apply pwp_i32Const; apply pwp_i32Eq
        apply pwp_localGet; apply pwp_i32Load; intro _ _ _; apply pwp_localGet; apply pwp_i32Load; intro _ _ _; apply pwp_i32Ne; apply pwp_i32And
        apply pwp_localGet; refine call_123_wc H fun _ => ?_; apply pwp_i32Const; apply pwp_i32Ne
        apply pwp_localGet; apply pwp_localGet; apply pwp_i32Eq; apply pwp_i32Or; apply pwp_i32And; apply pwp_ifElse
        · intro _; apply pwp_localGet; apply pwp_localSet; apply pwp_nil; apply pwp_nil; apply pwp_nil
          exact hAfterL1 rfl (fun _ _ => rfl) (by dsimp only [setAt, initLocals, List.getD]; exact hRegS1p)
        · intro _
          apply pwp_localGet; apply pwp_i32Load; intro _ _ _; refine call_13_wc H ?_; apply pwp_i32Eqz
          apply pwp_localGet; refine call_123_wc H fun _ => ?_; apply pwp_i32Const; apply pwp_i32Ne
          apply pwp_localGet; apply pwp_localGet; apply pwp_i32Eq; apply pwp_i32Or; apply pwp_i32And; apply pwp_ifElse
          · intro _; apply pwp_localGet; apply pwp_localSet; apply pwp_nil; apply pwp_nil; apply pwp_nil; apply pwp_nil
            exact hAfterL1 rfl (fun _ _ => rfl) (by dsimp only [setAt, initLocals, List.getD]; exact hRegS1p)
          · intro _
            refine copy16_slot_wc (Or.inl (by dsimp only [setAt, initLocals, List.getD]; exact hRegS1p)) rfl (fun _ _ => rfl) fun m1 hsz1 hdisj1 => ?_
            apply pwp_localGet; apply pwp_localSet; apply pwp_nil; apply pwp_nil; apply pwp_nil; apply pwp_nil
            exact hAfterL1 hsz1 hdisj1 (by dsimp only [setAt, initLocals, List.getD]; exact hRegS1)
      · intro _
        apply pwp_localGet; apply pwp_i32Load; intro _ _ _; refine call_13_wc H ?_; apply pwp_i32Eqz; apply pwp_ifElse
        · intro _; apply pwp_localGet; apply pwp_localSet; apply pwp_nil; apply pwp_nil; apply pwp_nil
          exact hAfterL1 rfl (fun _ _ => rfl) (by dsimp only [setAt, initLocals, List.getD]; exact hRegS1p)
        · intro _
          refine copy16_slot_wc (Or.inl (by dsimp only [setAt, initLocals, List.getD]; exact hRegS1p)) rfl (fun _ _ => rfl) fun m1 hsz1 hdisj1 => ?_
          apply pwp_localGet; apply pwp_localSet; apply pwp_nil; apply pwp_nil; apply pwp_nil
          exact hAfterL1 hsz1 hdisj1 (by dsimp only [setAt, initLocals, List.getD]; exact hRegS1)

end Proofs.VerifyProfile
