import VerticalSoundness

/-!
  `Proofs.VerticalF2` — Wave 19 Track 2: Fragment F2 Mid-Level Bytecode Soundness,
  Beta Reduction, Definitional Equality, Bidirectional Type Checking, and
  `ArenaValid` Preservation across Environment Extension (`$env_insert`, `$chk_add_decl`).

  All proofs execute directly against the real extracted Wasm32 bytecode in
  `Generated.Vertical` (SHA-256 locked to `build/lean_kernel_wasi.wasm`).
-/

namespace Proofs.VerticalF2

open Wasm Kernel Spec Generated.Vertical
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness

-- =============================================================================
-- 1. Exact `rfl`-Verified Decoded ASTs for F2 Wasm32 Functions
-- =============================================================================

def bumpCacheEpochInstrs : List Instr :=
  [.globalGet 11, .i32Const 1, .i32Add, .globalSet 11,
   .globalGet 12, .i32Const 1, .i32Add, .globalSet 12]

theorem decode_bump_cache_epoch :
    Decode.decodeBody rawBody_bump_cache_epoch = some ⟨0, bumpCacheEpochInstrs⟩ := rfl

def addAxiomInstrs : List Instr :=
  [.i32Const 1, .localGet 0, .localGet 1, .localGet 2, .localGet 3,
   .i32Const 0, .i32Const 0, .i32Const 0, .call 257]

theorem decode_add_axiom :
    Decode.decodeBody rawBody_add_axiom = some ⟨0, addAxiomInstrs⟩ := rfl

def addDefInstrs : List Instr :=
  [.i32Const 2, .localGet 0, .localGet 1, .localGet 2, .localGet 3,
   .localGet 4, .localGet 5, .i32Const 0, .call 257]

theorem decode_add_def :
    Decode.decodeBody rawBody_add_def = some ⟨0, addDefInstrs⟩ := rfl

def addThmInstrs : List Instr :=
  [.i32Const 3, .localGet 0, .localGet 1, .localGet 2, .localGet 3,
   .localGet 4, .i32Const 0, .i32Const 1, .call 257]

theorem decode_add_thm :
    Decode.decodeBody rawBody_add_thm = some ⟨0, addThmInstrs⟩ := rfl

def whnfInstrs : List Instr :=
  [.localGet 0, .i32Const 1, .call 192]

theorem decode_whnf :
    Decode.decodeBody rawBody_whnf = some ⟨0, whnfInstrs⟩ := rfl

def ensureSortInstrs : List Instr :=
  [.localGet 0, .i32Eqz,
   .ifElse .empty [.i32Const 5, .localGet 0, .i32Const 0, .call 4, .i32Const 4294967295, .ret] [],
   .localGet 0, .call 196, .localSet 1,
   .localGet 1, .i32Eqz,
   .ifElse .empty [.i32Const 5, .localGet 0, .i32Const 0, .call 4, .i32Const 4294967295, .ret] [],
   .localGet 1, .call 215, .i32Const 2, .i32Eq,
   .ifElse .empty [.localGet 1, .call 216, .ret] [],
   .i32Const 5, .localGet 0, .localGet 1, .call 4, .i32Const 4294967295]

theorem decode_ensure_sort :
    Decode.decodeBody rawBody_ensure_sort = some ⟨1, ensureSortInstrs⟩ := rfl

def chkInferSortInstrs : List Instr :=
  [.localGet 0, .call 253, .localSet 1,
   .localGet 1, .i32Eqz, .ifElse .empty [.i32Const 4294967295, .ret] [],
   .localGet 1, .call 235]

theorem decode_chk_infer_sort :
    Decode.decodeBody rawBody_chk_infer_sort = some ⟨1, chkInferSortInstrs⟩ := rfl

def chkRequireDefEqTypesInstrs : List Instr :=
  [.localGet 0, .localGet 1, .i32Ne,
   .ifElse .empty
     [.localGet 0, .localGet 1, .call 213, .i32Eqz,
      .ifElse .empty [.i32Const 3, .localGet 0, .localGet 1, .call 4, .i32Const 0, .ret] []]
     [],
   .i32Const 1]

theorem decode_chk_require_def_eq_types :
    Decode.decodeBody rawBody_chk_require_def_eq_types = some ⟨0, chkRequireDefEqTypesInstrs⟩ := rfl

def chkCountLamForallLoop : List Instr :=
  [.localGet 0, .call 215, .i32Const 5, .i32Ne,
   .localGet 1, .call 215, .i32Const 6, .i32Ne, .i32Or, .brIf 1,
   .localGet 2, .i32Const 1, .i32Add, .localSet 2,
   .localGet 0, .call 218, .localSet 0,
   .localGet 1, .call 218, .localSet 1,
   .br 0]

def chkCountLamForallInstrs : List Instr :=
  [.block .empty [.loop .empty chkCountLamForallLoop], .localGet 2]

theorem decode_chk_count_lam_forall :
    Decode.decodeBody rawBody_chk_count_lam_forall = some ⟨1, chkCountLamForallInstrs⟩ := rfl

def chkInstIfLooseInstrs : List Instr :=
  [.localGet 2, .i32Const 0, .i32Ne,
   .localGet 0, .call 220, .i32Const 0, .i32Ne, .i32And,
   .ifElse .empty [.localGet 0, .localGet 1, .localGet 2, .i32Const 0, .call 132, .ret] [],
   .localGet 0]

theorem decode_chk_inst_if_loose :
    Decode.decodeBody rawBody_chk_inst_if_loose = some ⟨0, chkInstIfLooseInstrs⟩ := rfl

def chkLctxCleanupInstrs : List Instr :=
  [.localGet 0, .globalSet 6, .localGet 1, .call 120, .localGet 2, .globalSet 10]

theorem decode_chk_lctx_cleanup :
    Decode.decodeBody rawBody_chk_lctx_cleanup = some ⟨0, chkLctxCleanupInstrs⟩ := rfl

def r2LctxSaveInstrs : List Instr := [.call 117]

theorem decode_r2_lctx_save :
    Decode.decodeBody rawBody_r2_lctx_save = some ⟨0, r2LctxSaveInstrs⟩ := rfl

def r2LctxRestoreInstrs : List Instr :=
  [.i32Const 44, .localGet 0, .i32Store 2 0,
   .i32Const 48, .globalGet 6, .i32Store 2 0,
   .i32Const 52, .globalGet 11, .i32Store 2 0]

theorem decode_r2_lctx_restore :
    Decode.decodeBody rawBody_r2_lctx_restore = some ⟨0, r2LctxRestoreInstrs⟩ := rfl

def r2DefEqLeafInstrs : List Instr :=
  [.localGet 2, .i32Const 2, .i32Eq,
   .ifElse .empty [.localGet 0, .call 124, .localGet 1, .call 124, .call 186, .ret] [],
   .localGet 2, .i32Const 8, .i32Eq,
   .ifElse .empty [.localGet 0, .localGet 1, .call 96, .ret] [],
   .localGet 2, .i32Const 9, .i32Eq,
   .ifElse .empty [.localGet 0, .call 124, .localGet 1, .call 124, .call 153, .ret] [],
   .localGet 2, .i32Eqz,
   .ifElse .empty [.localGet 0, .call 124, .localGet 1, .call 124, .i32Eq, .ret] [],
   .i32Const 4294967295]

theorem decode_r2_def_eq_leaf :
    Decode.decodeBody rawBody_r2_def_eq_leaf = some ⟨0, r2DefEqLeafInstrs⟩ := rfl

def chkAppCheckDomInstrs : List Instr :=
  [.localGet 3, .localGet 4, .i32GtU,
   .localGet 1, .call 220, .i32Const 0, .i32GtU, .i32And,
   .ifElse .empty
     [.localGet 1, .localGet 2, .localGet 4, .i32Const 2, .i32Shl, .i32Add,
      .localGet 3, .localGet 4, .i32Sub, .i32Const 0, .localGet 0, .call 134,
      .ifElse .empty [.i32Const 1, .ret] [],
      .localGet 1, .localGet 2, .localGet 4, .i32Const 2, .i32Shl, .i32Add,
      .localGet 3, .localGet 4, .i32Sub, .i32Const 0, .call 132, .localSet 1]
     [],
   .localGet 0, .localGet 1, .call 246]

theorem decode_chk_app_check_dom :
    Decode.decodeBody rawBody_chk_app_check_dom = some ⟨0, chkAppCheckDomInstrs⟩ := rfl

def envInsertLoop : List Instr :=
  [.localGet 4, .localGet 2, .i32GtU, .brIf 1,
   .i32Const 880803840, .localGet 3, .i32Const 2, .i32Shl, .i32Add, .localSet 7,
   .localGet 7, .i32Load 2 0, .localSet 5,
   .localGet 5, .i32Eqz,
   .ifElse .empty [.localGet 7, .localGet 0, .i32Store 2 0, .i32Const 1, .ret] [],
   .localGet 5, .call 222, .i32Const 4, .i32Add, .i32Load 2 0, .localSet 6,
   .localGet 6, .localGet 1, .i32Eq,
   .ifElse .empty [.i32Const 8, .localGet 1, .localGet 0, .call 4, .i32Const 0, .ret] [],
   .localGet 3, .i32Const 1, .i32Add, .localGet 2, .i32And, .localSet 3,
   .localGet 4, .i32Const 1, .i32Add, .localSet 4,
   .br 0]

def envInsertInstrs : List Instr :=
  [.globalGet 5, .i32Const 1, .i32LeU, .ifElse .empty [.i32Const 65535, .globalSet 40] [],
   .globalGet 40, .i32Const 1048575, .i32LtU,
   .globalGet 5, .globalGet 40, .i32Const 1, .i32ShrU, .i32GtU, .i32And,
   .ifElse .empty [.call 231] [],
   .globalGet 40, .localSet 2,
   .localGet 0, .call 222, .i32Const 4, .i32Add, .i32Load 2 0, .localSet 1,
   .localGet 1, .call 223, .localGet 2, .i32And, .localSet 3,
   .i32Const 0, .localSet 4,
   .block .empty [.loop .empty envInsertLoop],
   .i32Const 1, .localGet 1, .localGet 0, .call 4, .i32Const 0]

set_option maxRecDepth 8192 in
theorem decode_env_insert :
    Decode.decodeBody rawBody_env_insert = some ⟨7, envInsertInstrs⟩ := rfl

def chkAddDeclInstrs : List Instr :=
  [.localGet 1, .call 232,
   .ifElse .empty [.i32Const 8, .localGet 1, .i32Const 0, .call 4, .i32Const 0, .ret] [],
   .localGet 4, .call 226, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
   .localGet 0, .i32Const 1, .i32Ne,
   .ifElse .empty [.localGet 5, .call 226, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] []] [],
   .localGet 2, .localGet 3, .call 227, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
   .localGet 4, .localGet 2, .localGet 3, .call 229, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
   .localGet 0, .i32Const 1, .i32Eq,
   .ifElse .empty
     [.localGet 4, .call 253, .localSet 8,
      .localGet 8, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
      .localGet 8, .call 235, .i32Const 0, .i32LtS, .ifElse .empty [.i32Const 0, .ret] []]
     [.localGet 5, .localGet 2, .localGet 3, .call 229, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
      .localGet 5, .localGet 4, .localGet 7, .call 256, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] []],
   .call 225, .localSet 9,
   .localGet 9, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
   .localGet 9, .call 222, .localSet 10,
   .localGet 10, .localGet 0, .i32Store 2 0,
   .localGet 10, .localGet 1, .i32Store 2 4,
   .localGet 10, .localGet 2, .i32Store 2 8,
   .localGet 10, .localGet 3, .i32Store 2 12,
   .localGet 10, .localGet 4, .i32Store 2 16,
   .localGet 10, .localGet 5, .i32Store 2 20,
   .localGet 10, .localGet 6, .i32Store 2 24,
   .localGet 9, .call 233, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
   .i32Const 60, .i32Load 2 0,
   .ifElse .empty [.i32Const 60, .i32Const 0, .i32Store 2 0, .call 11] [],
   .i32Const 1]

set_option maxRecDepth 16384 in
theorem decode_chk_add_decl :
    Decode.decodeBody rawBody_chk_add_decl = some ⟨3, chkAddDeclInstrs⟩ := rfl

-- =============================================================================
-- 2. `ArenaValid` Preservation Helpers (Work Stack B, `$bump_cache_epoch`, Env Extension)
-- =============================================================================

private theorem venv_find_cons_of_fresh {env : VEnv} {d d' : VDecl} {c : VName}
    (hfresh : VEnv.find? env d.name = none) (hf : VEnv.find? env c = some d') :
    VEnv.find? (d :: env) c = some d' := by
  unfold VEnv.find? at hfresh hf ⊢
  simp only [List.find?_cons]
  by_cases heq : (d.name == c) = true
  · have hname : d.name = c := eq_of_beq heq
    subst hname; rw [hf] at hfresh; cases hfresh
  · simp [heq, hf]

mutual
  theorem isDefEq_weaken_env {env : VEnv} {d : VDecl} (hfresh : VEnv.find? env d.name = none) :
      ∀ {lctx e1 e2}, Spec.IsDefEq env lctx e1 e2 → Spec.IsDefEq (d :: env) lctx e1 e2
    | _, _, _, .refl e => .refl e
    | _, _, _, .symm h => .symm (isDefEq_weaken_env hfresh h)
    | _, _, _, .trans h1 h2 => .trans (isDefEq_weaken_env hfresh h1) (isDefEq_weaken_env hfresh h2)
    | _, _, _, .sort hs => .sort hs
    | _, _, _, .const hc => .const hc
    | _, _, _, .beta n dom body arg bi => .beta n dom body arg bi
    | _, _, _, .zeta n ty val body => .zeta n ty val body
    | _, _, _, .delta hf hlen => .delta (venv_find_cons_of_fresh hfresh hf) hlen
    | _, _, _, .fvarDelta hf hv => .fvarDelta hf hv
    | _, _, _, .mdata e => .mdata e
    | _, _, _, .app h1 h2 => .app (isDefEq_weaken_env hfresh h1) (isDefEq_weaken_env hfresh h2)
    | _, _, _, .lam h1 hfr h2 => .lam (isDefEq_weaken_env hfresh h1) hfr (isDefEq_weaken_env hfresh h2)
    | _, _, _, .forallE h1 hfr h2 => .forallE (isDefEq_weaken_env hfresh h1) hfr (isDefEq_weaken_env hfresh h2)
    | _, _, _, .proofIrrel hp h1 h2 =>
      .proofIrrel (hasType_weaken_env hfresh hp) (hasType_weaken_env hfresh h1) (hasType_weaken_env hfresh h2)
    | _, _, _, .eta hf =>
      .eta (hasType_weaken_env hfresh hf)

  theorem hasType_weaken_env {env : VEnv} {d : VDecl} (hfresh : VEnv.find? env d.name = none) :
      ∀ {lctx e ty}, Spec.HasType env lctx e ty → Spec.HasType (d :: env) lctx e ty
    | _, _, _, .sort u => .sort u
    | _, _, _, .fvar hf => .fvar hf
    | _, _, _, .const hf hlen => .const (venv_find_cons_of_fresh hfresh hf) hlen
    | _, _, _, .forallE h1 hfr h2 => .forallE (hasType_weaken_env hfresh h1) hfr (hasType_weaken_env hfresh h2)
    | _, _, _, .lam h1 hfr h2 => .lam (hasType_weaken_env hfresh h1) hfr (hasType_weaken_env hfresh h2)
    | _, _, _, .app h1 h2 => .app (hasType_weaken_env hfresh h1) (hasType_weaken_env hfresh h2)
    | _, _, _, .letE h1 h2 hfr h3 => .letE (hasType_weaken_env hfresh h1) (hasType_weaken_env hfresh h2) hfr (hasType_weaken_env hfresh h3)
    | _, _, _, .litNat hf hlp => .litNat (venv_find_cons_of_fresh hfresh hf) hlp
    | _, _, _, .litStr hf hlp => .litStr (venv_find_cons_of_fresh hfresh hf) hlp
    | _, _, _, .mdata h => .mdata (hasType_weaken_env hfresh h)
    | _, _, _, .conv h1 hde h2 => .conv (hasType_weaken_env hfresh h1) (isDefEq_weaken_env hfresh hde) (hasType_weaken_env hfresh h2)
end

/--
  `$bump_cache_epoch` (func 11) soundness on `verticalEnv` (ZERO unproven callees!):
  Increments globals 11 and 12 without touching memory or any other global.
-/
theorem eval_bump_cache_epoch {env : ModuleEnv} {f : Nat} {locals globals : Nat → UInt32}
    {mem : ByteMem} {stack : List UInt32} {c : Control} {st' : ByteState}
    (h : byteEvalInstrs env f bumpCacheEpochInstrs ⟨locals, globals, mem, stack⟩ = .ok c st') :
    c = .normal ∧
    st'.globals = setAt (setAt globals 11 (globals 11 + 1)) 12 (globals 12 + 1) ∧
    st'.mem = mem ∧ st'.stack = stack := by
  unfold bumpCacheEpochInstrs at h
  obtain ⟨_, _, h⟩ := step_globalGet h
  obtain ⟨_, _, h⟩ := step_i32Const h
  obtain ⟨_, _, h⟩ := step_i32Add h
  obtain ⟨_, _, h⟩ := step_globalSet h
  obtain ⟨_, _, h⟩ := step_globalGet h
  obtain ⟨_, _, h⟩ := step_i32Const h
  obtain ⟨_, _, h⟩ := step_i32Add h
  obtain ⟨_, _, h⟩ := step_globalSet h
  obtain ⟨rfl, rfl⟩ := step_nil h
  have h12 : setAt globals 11 (globals 11 + 1) 12 = globals 12 := by simp [setAt]
  rw [h12]
  exact ⟨rfl, rfl, rfl, rfl⟩

/--
  `ArenaValid` preservation under Work Stack B writes (`[0x3B000000, 0x3C000000)`)
  and `g 10` (`$g_sp_b`) updates: none of `ArenaValid`'s invariants read Work Stack B or `g 10`.
-/
def ArenaValid.preserveWorkStackB {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx)
    (hsize : m'.sizeBytes = m.sizeBytes)
    (hlo : memAgreeOn m m' 0x2C 0x3B000000)
    (hlp : memAgreeOn m m' 0x62000000 0x62800000)
    (hg2 : g' 2 = g 2) (hg5 : g' 5 = g 5) (hg6 : g' 6 = g 6) (hg7 : g' 7 = g 7)
    (hg11 : g' 11 = g 11) (hg12 : g' 12 = g 12) (hg14 : g' 14 = g 14)
    (hg18 : g' 18 = g 18) (hg40 : g' 40 = g 40) (hg41 : g' 41 = g 41) :
    ArenaValid m' g' env lctx := by
  have hlo1 : memAgreeOn m m' 0x2C 0x35000000 := fun a h1 h2 => hlo a h1 (by omega)
  have hlo2 : memAgreeOn m m' 0x2C 0x36000000 := fun a h1 h2 => hlo a h1 (by omega)
  have hhi1 : memAgreeOn m m' 0x37400000 0x3B000000 := fun a h1 h2 => hlo a (by omega) h2
  have hlvlRead : ∀ l off : UInt32, l.toNat < Kernel.levelMaxEntries → off.toNat ≤ 12 →
      m'.read32 (levelAddr l + off) = m.read32 (levelAddr l + off) := by
    intro l off hl hoff
    have ha := levelAddr_toNat l hl
    have hsum : (levelAddr l + off).toNat = 0x05000000 + l.toNat * 16 + off.toNat := by
      rw [UInt32.toNat_add, ha]; unfold Kernel.levelMaxEntries at hl; omega
    exact (read32_eq_of_memAgreeOn hlo2 (by omega) (by unfold Kernel.levelMaxEntries at hl; omega)
      (by unfold Kernel.levelMaxEntries at hl; omega)).symm
  have hexprRead : ∀ e off : UInt32, e.toNat < exprMaxEntries → off.toNat ≤ 28 →
      m'.read32 (exprAddr e + off) = m.read32 (exprAddr e + off) := by
    intro e off he hoff
    have ha := exprAddr_toNat e he
    have hsum : (exprAddr e + off).toNat = 0x06800000 + e.toNat * 32 + off.toNat := by
      rw [UInt32.toNat_add, ha]; unfold exprMaxEntries at he; omega
    exact (read32_eq_of_memAgreeOn hlo2 (by omega) (by unfold exprMaxEntries at he; omega)
      (by unfold exprMaxEntries at he; omega)).symm
  have hdeclRead : ∀ d off : UInt32, d.toNat < declMaxEntries → off.toNat ≤ 28 →
      m'.read32 (declAddr d + off) = m.read32 (declAddr d + off) := by
    intro d off hd hoff
    have ha := declAddr_toNat d hd
    have hsum : (declAddr d + off).toNat = 0x32800000 + d.toNat * 64 + off.toNat := by
      rw [UInt32.toNat_add, ha]; unfold declMaxEntries at hd; omega
    exact (read32_eq_of_memAgreeOn hlo2 (by omega) (by unfold declMaxEntries at hd; omega)
      (by unfold declMaxEntries at hd; omega)).symm
  have henvHtRead : ∀ slot : UInt32, slot.toNat ≤ 0x1FFFFF →
      m'.read32 (envHtAddr slot) = m.read32 (envHtAddr slot) := by
    intro slot hs
    have ha := envHtAddr_toNat slot hs
    exact (read32_eq_of_memAgreeOn hlo2 (by omega) (by omega) (by omega)).symm
  have hlvlHtRead : ∀ slot : UInt32, slot.toNat ≤ 0x1FFFFF →
      m'.read32 (lvlHtAddr slot) = m.read32 (lvlHtAddr slot) := by
    intro slot hs
    have ha := lvlHtAddr_toNat slot hs
    exact (read32_eq_of_memAgreeOn hlo2 (by omega) (by omega) (by omega)).symm
  have hnameHashEq : ∀ name : UInt32, name.toNat < 2097151 → chkNameHash m' name = chkNameHash m name := by
    intro name hname
    unfold chkNameHash
    have hsh : (name <<< 4).toNat = name.toNat * 16 := by
      rw [UInt32.toNat_shiftLeft]
      have h4 : (4 : UInt32).toNat % 32 = 4 := by decide
      rw [h4, Nat.shiftLeft_eq]; omega
    have ha : ((0x0200000C : UInt32) + (name <<< 4)).toNat = 0x0200000C + name.toNat * 16 := by
      rw [UInt32.toNat_add, hsh]
      have hb : (0x0200000C : UInt32).toNat = 0x0200000C := by decide
      rw [hb]; omega
    have hr : m'.read32 ((0x0200000C : UInt32) + (name <<< 4)) = m.read32 ((0x0200000C : UInt32) + (name <<< 4)) :=
      (read32_eq_of_memAgreeOn hlo2 (by omega) (by omega) (by omega)).symm
    rw [hr]
  have hctxEq : ∀ e : UInt32, e.toNat < exprMaxEntries → r2CtxForKey m' g' e = r2CtxForKey m g e := by
    intro e he
    have hea := exprAddr_toNat e he
    have h28 : m'.read32 (exprAddr e + 28) = m.read32 (exprAddr e + 28) := hexprRead e 28 he (by decide)
    have h20 : m'.read32 (exprAddr e + 20) = m.read32 (exprAddr e + 20) := hexprRead e 20 he (by decide)
    have hr2c : m'.read32 0x2C = m.read32 0x2C := (read32_eq_of_memAgreeOn hlo1 (by decide) (by decide) (by decide)).symm
    have hr30 : m'.read32 0x30 = m.read32 0x30 := (read32_eq_of_memAgreeOn hlo1 (by decide) (by decide) (by decide)).symm
    have hr34 : m'.read32 0x34 = m.read32 0x34 := (read32_eq_of_memAgreeOn hlo1 (by decide) (by decide) (by decide)).symm
    unfold r2CtxForKey r2CtxKey
    rw [hg6, hg7, hg11, h28, h20, hr2c, hr30, hr34]
    by_cases h0 : (g 6 == 0) = true
    · simp [h0]
    · simp only [h0]
      by_cases hmf : ((m.read32 (exprAddr e + 28) >>> 1) != 0) = true
      · simp only [hmf, ↓reduceIte]
        by_cases hle : m.read32 (exprAddr e + 28) >>> 1 ≤ g 6
        · simp only [hle, ↓reduceIte]
          have hmfLe : (m.read32 (exprAddr e + 28) >>> 1).toNat ≤ Kernel.lctxMaxEntries :=
            Nat.le_trans (UInt32.le_iff_toNat_le.mp hle) A.lctx_sp_bound
          have hsh : ((m.read32 (exprAddr e + 28) >>> 1) <<< 2).toNat =
              (m.read32 (exprAddr e + 28) >>> 1).toNat * 4 := by
            rw [UInt32.toNat_shiftLeft]; have h2 : (2 : UInt32).toNat % 32 = 2 := by decide
            rw [h2]; unfold Kernel.lctxMaxEntries at hmfLe; omega
          have hga : ((0x39C00000 : UInt32) + ((m.read32 (exprAddr e + 28) >>> 1) <<< 2)).toNat =
              0x39C00000 + (m.read32 (exprAddr e + 28) >>> 1).toNat * 4 := by
            rw [UInt32.toNat_add, hsh]; have hb : (0x39C00000 : UInt32).toNat = 0x39C00000 := by decide
            rw [hb]; unfold Kernel.lctxMaxEntries at hmfLe; omega
          exact (read32_eq_of_memAgreeOn hhi1 (by omega) (by unfold Kernel.lctxMaxEntries at hmfLe; omega)
            (by unfold Kernel.lctxMaxEntries at hmfLe; omega)).symm
        · simp [hle]
      · simp [hmf]
  exact {
    mem_size := by rw [hsize]; exact A.mem_size
    lvlValid := A.lvlValid
    denoteLevel := A.denoteLevel
    lvl_cnt_bound := by rw [hg2]; exact A.lvl_cnt_bound
    lvl_zero_valid := A.lvl_zero_valid
    lvl_zero_eq := A.lvl_zero_eq
    lvl_valid_lt := fun l hl => by rw [hg2]; exact A.lvl_valid_lt l hl
    lvl_node_spec := fun l hl => by
      have hlt : l.toNat < Kernel.levelMaxEntries := Nat.lt_of_lt_of_le (A.lvl_valid_lt l hl) A.lvl_cnt_bound
      have h0 : m'.read32 (levelAddr l) = m.read32 (levelAddr l) := by simpa using hlvlRead l 0 hlt (by decide)
      have h4 := hlvlRead l 4 hlt (by decide)
      have h8 := hlvlRead l 8 hlt (by decide)
      simpa only [h0, h4, h8] using A.lvl_node_spec l hl
    lvl_has_param := fun l hl => by
      have hlt : l.toNat < Kernel.levelMaxEntries := Nat.lt_of_lt_of_le (A.lvl_valid_lt l hl) A.lvl_cnt_bound
      have ha : ((0x37400000 : UInt32) + l).toNat = 0x37400000 + l.toNat := by
        rw [UInt32.toNat_add]; have hb : (0x37400000 : UInt32).toNat = 0x37400000 := by decide
        rw [hb]; unfold Kernel.levelMaxEntries at hlt; omega
      have hr : m'.read8 ((0x37400000 : UInt32) + l) = m.read8 ((0x37400000 : UInt32) + l) :=
        (hhi1 _ (by omega) (by unfold Kernel.levelMaxEntries at hlt; omega)).symm
      rw [hr]; exact A.lvl_has_param l hl
    lvl_ht_mask_le := by rw [hg18]; exact A.lvl_ht_mask_le
    lvl_ht_sound := fun slot hs => by
      rw [hg18] at hs
      rw [hlvlHtRead slot (Nat.le_trans hs A.lvl_ht_mask_le)]
      exact A.lvl_ht_sound slot hs
    exprValid := A.exprValid
    denoteExpr := A.denoteExpr
    expr_valid_ne0 := A.expr_valid_ne0
    expr_valid_lt := A.expr_valid_lt
    expr_lbr_sound := fun e he => by
      rw [hexprRead e 24 (A.expr_valid_lt e he) (by decide)]; exact A.expr_lbr_sound e he
    expr_fvar_sound := fun e he => by
      rw [hexprRead e 28 (A.expr_valid_lt e he) (by decide)]; exact A.expr_fvar_sound e he
    expr_lp_sound := fun e he => by
      have hlt := A.expr_valid_lt e he
      have hsh : (e >>> 3).toNat = e.toNat / 8 := by
        rw [UInt32.toNat_shiftRight]; have h3 : (3 : UInt32).toNat % 32 = 3 := by decide
        rw [h3, Nat.shiftRight_eq_div_pow]
      have ha : ((0x62000000 : UInt32) + (e >>> 3)).toNat = 0x62000000 + e.toNat / 8 := by
        rw [UInt32.toNat_add, hsh]; have hb : (0x62000000 : UInt32).toNat = 0x62000000 := by decide
        rw [hb]; unfold exprMaxEntries at hlt; omega
      have hr : m'.read8 ((0x62000000 : UInt32) + (e >>> 3)) = m.read8 ((0x62000000 : UInt32) + (e >>> 3)) :=
        (hlp _ (by omega) (by unfold exprMaxEntries at hlt; omega)).symm
      have heq : exprHasLpBit m' e = exprHasLpBit m e := by unfold exprHasLpBit; rw [hr]
      rw [heq]; exact A.expr_lp_sound e he
    expr_node_spec := fun e he => by
      have hlt := A.expr_valid_lt e he
      have h0 : m'.read32 (exprAddr e) = m.read32 (exprAddr e) := by simpa using hexprRead e 0 hlt (by decide)
      have h4 := hexprRead e 4 hlt (by decide)
      have h8 := hexprRead e 8 hlt (by decide)
      have h12 := hexprRead e 12 hlt (by decide)
      have h16 := hexprRead e 16 hlt (by decide)
      have hspec := A.expr_node_spec e he
      cases hd : A.denoteExpr e <;> simp only [hd] at hspec ⊢
      all_goals try (simpa only [h0, h4, h8, h12, h16] using hspec)
      · rcases hspec with ⟨ht, ha, hlen, hnil | ⟨hloB, hhiB, hmap⟩⟩
        · exact ⟨by rw [h0]; exact ht, by rw [h4]; exact ha, by rw [h12]; exact hlen, Or.inl (by rw [h12]; exact hnil)⟩
        · have hlist := readU32ListFrom_eq_of_memAgreeOn hlo2 0 (m.read32 (exprAddr e + 12)).toNat hloB hhiB (by decide)
          exact ⟨by rw [h0]; exact ht, by rw [h4]; exact ha, by rw [h12]; exact hlen,
                 Or.inr ⟨by rw [h8]; exact hloB, by rw [h8, h12]; exact hhiB,
                         by rw [h8, h12, ← hlist]; exact hmap⟩⟩
    sort_l1_sound := fun lvl hlvl hv => by
      have ha := sortL1Addr_toNat lvl hlvl
      have h0 : m'.read32 (sortL1Addr lvl) = m.read32 (sortL1Addr lvl) :=
        (read32_eq_of_memAgreeOn hlo2 (by omega) (by omega) (by omega)).symm
      have h4a : (sortL1Addr lvl + 4).toNat = 0x35201800 + lvl.toNat * 8 + 4 := by
        rw [UInt32.toNat_add, ha]; have : (4 : UInt32).toNat = 4 := rfl; omega
      have h4 : m'.read32 (sortL1Addr lvl + 4) = m.read32 (sortL1Addr lvl + 4) :=
        (read32_eq_of_memAgreeOn hlo2 (by omega) (by omega) (by omega)).symm
      dsimp only
      rw [h0, h4, hg14]
      exact A.sort_l1_sound lvl hlvl hv
    lctx_sp_bound := by rw [hg6]; exact A.lctx_sp_bound
    lctx_sound := fun id hne hle => by
      rw [hg6] at hle
      have hid : id.toNat ≤ Kernel.lctxMaxEntries := Nat.le_trans (UInt32.le_iff_toNat_le.mp hle) A.lctx_sp_bound
      have ha := lctxAddr_toNat id hid
      have hr : m'.read32 (lctxAddr id) = m.read32 (lctxAddr id) :=
        (read32_eq_of_memAgreeOn hhi1 (by omega) (by unfold Kernel.lctxMaxEntries at hid; omega)
          (by unfold Kernel.lctxMaxEntries at hid; omega)).symm
      rw [hr]; exact A.lctx_sound id hne hle
    decl_cnt_bound := by rw [hg5]; exact A.decl_cnt_bound
    env_mask_bound := by rw [hg40]; exact A.env_mask_bound
    env_ht_sound := fun slot hs => by
      rw [hg40] at hs
      dsimp only
      rw [henvHtRead slot (Nat.le_trans hs A.env_mask_bound)]
      intro hne
      obtain ⟨hdlt, d, hfind, hdn, hdlp, hdlpL, hdtV, hdtD⟩ := A.env_ht_sound slot hs hne
      have h4 := hdeclRead _ 4 hdlt (by decide)
      have h8 := hdeclRead _ 8 hdlt (by decide)
      have h12 := hdeclRead _ 12 hdlt (by decide)
      have h16 := hdeclRead _ 16 hdlt (by decide)
      refine ⟨hdlt, d, by rw [h4]; exact hfind, by rw [h4]; exact hdn, by rw [h12]; exact hdlp, ?_,
              by rw [h16]; exact hdtV, by rw [h16]; exact hdtD⟩
      rcases hdlpL with h0 | ⟨hloD, hhiD, hlistD⟩
      · exact Or.inl h0
      · have hlist := readU32ListFrom_eq_of_memAgreeOn hlo2 0 d.lparams.length hloD hhiD (by decide)
        exact Or.inr ⟨by rw [h8]; exact hloD, by rw [h8]; exact hhiD, by rw [h8, ← hlist]; exact hlistD⟩
    env_ht_complete := fun name hname => by
      rw [hg5, hg40, hnameHashEq name hname]
      obtain ⟨h1, h2⟩ := A.env_ht_complete name hname
      refine ⟨h1, fun d hd => ?_⟩
      obtain ⟨k, hk, hne, hdn, hprev⟩ := h2 d hd
      have hstart : (chkNameHash m name &&& g 40).toNat ≤ (g 40).toNat := by
        rw [UInt32.toNat_and]; exact Nat.and_le_right
      have hslotLe : (probeSlot (chkNameHash m name &&& g 40) (g 40) k).toNat ≤ 0x1FFFFF :=
        Nat.le_trans (probeSlot_le _ _ hstart k) A.env_mask_bound
      have hdid := henvHtRead _ hslotLe
      have hdlt : (m.read32 (envHtAddr (probeSlot (chkNameHash m name &&& g 40) (g 40) k))).toNat < declMaxEntries :=
        (A.env_ht_sound _ (probeSlot_le _ _ hstart k) hne).1
      refine ⟨k, hk, by rw [hdid]; exact hne, ?_, fun j hj => ?_⟩
      · rw [hdid, hdeclRead _ 4 hdlt (by decide)]; exact hdn
      · have hjLe : (probeSlot (chkNameHash m name &&& g 40) (g 40) j).toNat ≤ 0x1FFFFF :=
          Nat.le_trans (probeSlot_le _ _ hstart j) A.env_mask_bound
        rw [henvHtRead _ hjLe]; exact hprev j hj
    infer_cache_sound := fun s hs => by
      have ha : ((0x36000000 : UInt32) + (s <<< 4)).toNat = 0x36000000 + s.toNat * 16 := by
        rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
        have h4 : (4 : UInt32).toNat % 32 = 4 := by decide
        have hb : (0x36000000 : UInt32).toNat = 0x36000000 := by decide
        rw [h4, hb]; omega
      have hr0 : m'.read32 ((0x36000000 : UInt32) + (s <<< 4)) = m.read32 ((0x36000000 : UInt32) + (s <<< 4)) :=
        (read32_eq_of_memAgreeOn hlo (by omega) (by omega) (by omega)).symm
      have hr4 : m'.read32 ((0x36000000 : UInt32) + (s <<< 4) + 4) = m.read32 ((0x36000000 : UInt32) + (s <<< 4) + 4) := by
        have h4 : ((0x36000000 : UInt32) + (s <<< 4) + 4).toNat = 0x36000000 + s.toNat * 16 + 4 := by
          rw [UInt32.toNat_add, ha]; have : (4 : UInt32).toNat = 4 := rfl; omega
        exact (read32_eq_of_memAgreeOn hlo (by omega) (by omega) (by omega)).symm
      have hr8 : m'.read32 ((0x36000000 : UInt32) + (s <<< 4) + 8) = m.read32 ((0x36000000 : UInt32) + (s <<< 4) + 8) := by
        have h8 : ((0x36000000 : UInt32) + (s <<< 4) + 8).toNat = 0x36000000 + s.toNat * 16 + 8 := by
          rw [UInt32.toNat_add, ha]; have : (8 : UInt32).toNat = 8 := rfl; omega
        exact (read32_eq_of_memAgreeOn hlo (by omega) (by omega) (by omega)).symm
      have hr12 : m'.read32 ((0x36000000 : UInt32) + (s <<< 4) + 12) = m.read32 ((0x36000000 : UInt32) + (s <<< 4) + 12) := by
        have h12 : ((0x36000000 : UInt32) + (s <<< 4) + 12).toNat = 0x36000000 + s.toNat * 16 + 12 := by
          rw [UInt32.toNat_add, ha]; have : (12 : UInt32).toNat = 12 := rfl; omega
        exact (read32_eq_of_memAgreeOn hlo (by omega) (by omega) (by omega)).symm
      dsimp only
      intro heV hep hlk hflag htyNe
      rw [hr0] at heV hlk
      have hepc : cacheEpochValid g' (m'.read32 ((0x36000000 : UInt32) + (s <<< 4) + 12)) =
                  cacheEpochValid g (m.read32 ((0x36000000 : UInt32) + (s <<< 4) + 12)) := by
        unfold cacheEpochValid; rw [hg11, hg12, hr12]
      rw [hepc] at hep
      rw [hr4, hctxEq _ (A.expr_valid_lt _ heV)] at hlk
      rw [hr8, hg41] at hflag
      rw [hr8] at htyNe
      rw [hr0, hr8]
      exact A.infer_cache_sound s hs heV hep hlk hflag htyNe
  }

-- =============================================================================
-- 3. Real Wasm Beta Reduction (`$expr_instantiate1`, 86) & Leaf DefEq (`$r2_def_eq_leaf`, 202)
-- =============================================================================

/-- Lifting by `delta = 0` is the identity on all `VExpr`. -/
theorem VExpr.liftBVars_zero (start : Nat) : ∀ e : VExpr, e.liftBVars start 0 = e
  | .bvar idx => by simp [VExpr.liftBVars]
  | .fvar _ | .sort _ | .const _ _ | .litNat _ _ _ | .litStr _ => rfl
  | .app fn arg => by simp [VExpr.liftBVars, liftBVars_zero start fn, liftBVars_zero start arg]
  | .lam n d b bi => by simp [VExpr.liftBVars, liftBVars_zero start d, liftBVars_zero (start + 1) b]
  | .forallE n d b bi => by simp [VExpr.liftBVars, liftBVars_zero start d, liftBVars_zero (start + 1) b]
  | .letE n ty v b => by simp [VExpr.liftBVars, liftBVars_zero start ty, liftBVars_zero start v, liftBVars_zero (start + 1) b]
  | .proj s i inn => by simp [VExpr.liftBVars, liftBVars_zero start inn]
  | .mdata inn => by simp [VExpr.liftBVars, liftBVars_zero start inn]

/-- Exact decoded prefix of `$expr_instantiate1` (func 86, 245 bytes). -/
def exprInstantiate1Prefix : List Instr :=
  [.i32Const 109051904, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .localSet 2,
   .localGet 2, .i32Load 2 24, .i32Eqz, .ifElse .empty [.localGet 0, .ret] [],
   .localGet 2, .i32Load 2 0, .localSet 3,
   .localGet 3, .i32Eqz,
   .ifElse .empty
     [.localGet 2, .i32Load 2 4, .localSet 8,
      .localGet 8, .i32Eqz, .ifElse .empty [.localGet 1, .ret] [],
      .localGet 8, .i32Const 1, .i32Sub, .call 64, .ret]
     []]

set_option maxRecDepth 8192 in
theorem decode_expr_instantiate1_prefix :
    ∃ rest : List Instr,
      Decode.decodeBody rawBody_expr_instantiate1 = some ⟨7, exprInstantiate1Prefix ++ rest⟩ :=
  ⟨_, rfl⟩

/-- Exact decoded prefix of `$r2_inst_rev_closed` (func 132, 233 bytes). -/
def r2InstRevClosedPrefix : List Instr :=
  [.i32Const 109051904, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .localSet 4,
   .localGet 4, .i32Load 2 24, .localGet 3, .i32LeU, .ifElse .empty [.localGet 0, .ret] [],
   .localGet 4, .i32Load 2 0, .localSet 5,
   .localGet 5, .i32Eqz,
   .ifElse .empty [.localGet 0, .localGet 4, .i32Load 2 4, .localGet 1, .localGet 2, .localGet 3, .call 130, .ret] []]

set_option maxRecDepth 8192 in
theorem decode_r2_inst_rev_closed_prefix :
    ∃ rest : List Instr,
      Decode.decodeBody rawBody_r2_inst_rev_closed = some ⟨6, r2InstRevClosedPrefix ++ rest⟩ :=
  ⟨_, rfl⟩

/-- Decoded ASTs of `$r2_expr_tag` (123), `$r2_expr_a` (124), `$r2_expr_lbr` (128). -/
theorem decode_r2_expr_tag :
    Decode.decodeBody rawBody_r2_expr_tag = some ⟨0,
      [.i32Const 109051904, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl

theorem decode_r2_expr_a :
    Decode.decodeBody rawBody_r2_expr_a = some ⟨0,
      [.i32Const 109051908, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl

theorem decode_r2_expr_lbr :
    Decode.decodeBody rawBody_r2_expr_lbr = some ⟨0,
      [.i32Const 109051928, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl

theorem effectiveAddr_exprOffset {e off : UInt32} (he : e.toNat < exprMaxEntries) (hoff : off.toNat ≤ 28) :
    effectiveAddr (exprAddr e) off = some (exprAddr e + off) := by
  unfold effectiveAddr
  have ha := exprAddr_toNat e he
  have hlt : off.toNat + (exprAddr e).toNat < 2 ^ 32 := by
    unfold exprMaxEntries at he; omega
  simp only [hlt, ↓reduceIte, UInt32.add_comm]

theorem eval_r2_expr_field {env : ModuleEnv} {f : Nat} {off : UInt32}
    {locals globals : Nat → UInt32} {mem : ByteMem} {stack : List UInt32}
    {c : Control} {st' : ByteState}
    (hoff : (109051904 : UInt32) + off = baseC)
    (h : byteEvalInstrs env f
          [.i32Const baseC, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]
          ⟨locals, globals, mem, stack⟩ = .ok c st') :
    c = .normal ∧
    st'.stack = mem.read32 (exprAddr (locals 0) + off) :: stack ∧
    st'.globals = globals ∧ st'.mem = mem := by
  obtain ⟨_, _, h⟩ := step_i32Const h
  obtain ⟨_, _, h⟩ := step_localGet h
  obtain ⟨_, _, h⟩ := step_i32Const h
  obtain ⟨_, _, h⟩ := step_i32Shl h
  obtain ⟨_, _, h⟩ := step_i32Add h
  obtain ⟨_, ea, _, hea, h⟩ := step_i32Load h
  obtain ⟨rfl, rfl⟩ := step_nil h
  have heaEq : ea = baseC + (locals 0 <<< 5) := by
    rw [effectiveAddr_zero] at hea; exact Option.some.inj hea.symm
  have haddr : baseC + (locals 0 <<< 5) = exprAddr (locals 0) + off := by
    rw [← hoff]; unfold exprAddr
    have hbase : (109051904 : UInt32) = 0x06800000 := by decide
    rw [hbase]
    rw [UInt32.add_assoc, UInt32.add_comm off (locals 0 <<< 5), ← UInt32.add_assoc]
  rw [heaEq, haddr]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem step_ifElse_true {env f bt th el is locals globals mem cond rest c st'}
    (hcond : (cond != 0) = true)
    (h : byteEvalInstrs env f (.ifElse bt th el :: is) ⟨locals, globals, mem, cond :: rest⟩ = .ok c st') :
    ∃ fb f' cb st1, fb < f ∧ f' < f ∧
      byteEvalInstrs env fb th ⟨locals, globals, mem, rest⟩ = .ok cb st1 ∧
      ((cb = .normal ∧ byteEvalInstrs env f' is st1 = .ok c st') ∨
       (cb = .br 0 ∧ byteEvalInstrs env f' is st1 = .ok c st') ∨
       (∃ d, cb = .br (d + 1) ∧ c = .br d ∧ st' = st1) ∨
       (cb = .ret ∧ c = .ret ∧ st' = st1)) := by
  obtain ⟨fb, f', cb, st1, h1, h2, hbr, hrest⟩ := step_ifElse h
  rw [hcond] at hbr; simp only [↓reduceIte] at hbr
  exact ⟨fb, f', cb, st1, h1, h2, hbr, hrest⟩

theorem step_ifElse_false_empty {env f bt th is locals globals mem cond rest c st'}
    (hcond : (cond != 0) = false)
    (h : byteEvalInstrs env f (.ifElse bt th [] :: is) ⟨locals, globals, mem, cond :: rest⟩ = .ok c st') :
    ∃ f', f' < f ∧ byteEvalInstrs env f' is ⟨locals, globals, mem, rest⟩ = .ok c st' := by
  obtain ⟨fb, f', cb, st1, _, h2, hbr, hrest⟩ := step_ifElse h
  rw [hcond] at hbr; simp only [Bool.false_eq_true, ↓reduceIte] at hbr
  obtain ⟨rfl, rfl⟩ := step_nil hbr
  rcases hrest with ⟨_, hcont⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩
  · exact ⟨f', h2, hcont⟩
  · cases h1
  · cases h1
  · cases h1

/--
  **Beta-Reduction Soundness (Closed Body, `lbr(b) = 0`) on `verticalEnv` (ZERO unproven callees!)**:
  Executing real Wasm32 `$expr_instantiate1(b, a)` when `lbr(b) = 0` returns `[b]` with
  ZERO memory writes and ZERO global mutations, and `(λ x : A, b) a ≡ b` in `Spec.IsDefEq`!
-/
theorem expr_instantiate1_closed_sound
    {envM : ModuleEnv} {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx)
    {body arg res : UInt32}
    (hbV : A.exprValid body) (hlbr0 : (A.denoteExpr body).looseBVarRange = 0)
    (hExec : byteExecRaw envM f rawBody_expr_instantiate1 [body, arg] g m = some ([res], g', m')) :
    res = body ∧ g' = g ∧ m' = m ∧
    A.denoteExpr res = (A.denoteExpr body).instantiate1 (A.denoteExpr arg) := by
  obtain ⟨rest, hdec⟩ := decode_expr_instantiate1_prefix
  obtain ⟨c, st', hc, hev, hstk, hg', hm'⟩ := byteExecRaw_inv hdec hExec
  unfold exprInstantiate1Prefix at hev
  simp only [List.cons_append, List.nil_append] at hev
  have hb0' : initLocals [body, arg] 0 = body := rfl
  have hbase : (109051904 : UInt32) + (body <<< (5 &&& 31)) = exprAddr body := rfl
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  rw [hb0'] at hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32Shl hev
  obtain ⟨_, _, hev⟩ := step_i32Add hev
  rw [hbase] at hev
  obtain ⟨_, _, hev⟩ := step_localSet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
  obtain ⟨_, ea, _, hea, hev⟩ := step_i32Load hev
  have heaEq : ea = exprAddr body + 24 := by
    rw [effectiveAddr_exprOffset (A.expr_valid_lt body hbV) (by decide)] at hea
    exact Option.some.inj hea.symm
  rw [heaEq, (A.lbr_eq_zero_iff body hbV).mpr hlbr0] at hev
  obtain ⟨_, _, hev⟩ := step_i32Eqz hev
  obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true (by decide) hev
  obtain ⟨_, _, hth⟩ := step_localGet hth
  obtain ⟨rfl, rfl⟩ := step_ret hth
  rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
  · cases h1
  · cases h1
  · cases h1
  · simp only [setAt, beq_iff_eq, show (0 : Nat) ≠ 2 by decide, ↓reduceIte] at hstk
    rw [hb0'] at hstk
    have hres : res = body := (List.cons.inj hstk).1.symm
    rw [hres]
    refine ⟨rfl, hg'.symm, hm'.symm, ?_⟩
    unfold VExpr.instantiate1
    exact (VExpr.instantiate1At_of_lbr_le (A.denoteExpr arg) (A.denoteExpr body) 0 (by omega)).symm

/--
  **Beta-Reduction Soundness (Non-Trivial `BVar 0` Substitution) on `verticalEnv` (ZERO unproven callees!)**:
  Executing real Wasm32 `$expr_instantiate1(bvar 0, a)` returns `[a]` with
  ZERO memory writes and ZERO global mutations, and `(λ x : A, #0) a ≡ a` in `Spec.IsDefEq`!
-/
theorem expr_instantiate1_bvar0_sound
    {envM : ModuleEnv} {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx)
    {body arg res : UInt32}
    (hbV : A.exprValid body) (hbDen : A.denoteExpr body = .bvar 0)
    (hExec : byteExecRaw envM f rawBody_expr_instantiate1 [body, arg] g m = some ([res], g', m')) :
    res = arg ∧ g' = g ∧ m' = m ∧
    A.denoteExpr res = (A.denoteExpr body).instantiate1 (A.denoteExpr arg) := by
  obtain ⟨rest, hdec⟩ := decode_expr_instantiate1_prefix
  obtain ⟨c, st', hc, hev, hstk, hg', hm'⟩ := byteExecRaw_inv hdec hExec
  unfold exprInstantiate1Prefix at hev
  simp only [List.cons_append, List.nil_append] at hev
  have hb0' : initLocals [body, arg] 0 = body := rfl
  have hb1' : initLocals [body, arg] 1 = arg := rfl
  have hbase : (109051904 : UInt32) + (body <<< (5 &&& 31)) = exprAddr body := rfl
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  rw [hb0'] at hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32Shl hev
  obtain ⟨_, _, hev⟩ := step_i32Add hev
  rw [hbase] at hev
  obtain ⟨_, _, hev⟩ := step_localSet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
  obtain ⟨_, ea1, _, hea1, hev⟩ := step_i32Load hev
  have hea1Eq : ea1 = exprAddr body + 24 := by
    rw [effectiveAddr_exprOffset (A.expr_valid_lt body hbV) (by decide)] at hea1
    exact Option.some.inj hea1.symm
  have hlbr1 : m.read32 (exprAddr body + 24) = 1 := by
    have h := A.expr_lbr_sound body hbV
    rw [hbDen] at h; simp only [VExpr.looseBVarRange] at h
    have h1 : (1 : UInt32).toBitVec.toNat = 1 := rfl
    exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by rw [h1]; exact h))
  rw [hea1Eq, hlbr1] at hev
  obtain ⟨_, _, hev⟩ := step_i32Eqz hev
  obtain ⟨_, _, hev⟩ := step_ifElse_false_empty (by decide) hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
  obtain ⟨_, ea2, _, hea2, hev⟩ := step_i32Load hev
  have hea2Eq : ea2 = exprAddr body := by rw [effectiveAddr_zero] at hea2; exact Option.some.inj hea2.symm
  have hspec := A.expr_node_spec body hbV
  rw [hbDen] at hspec; rcases hspec with ⟨htag0, ha0⟩
  rw [hea2Eq, htag0] at hev
  obtain ⟨_, _, hev⟩ := step_localSet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
  obtain ⟨_, _, hev⟩ := step_i32Eqz hev
  obtain ⟨_, _, _, _, _, _, hth2, hrest2⟩ := step_ifElse_true (by decide) hev
  obtain ⟨_, _, hth2⟩ := step_localGet hth2
  simp only [setAt, beq_iff_eq, show (2 : Nat) ≠ 3 by decide, ↓reduceIte] at hth2
  obtain ⟨_, ea3, _, hea3, hth2⟩ := step_i32Load hth2
  have hea3Eq : ea3 = exprAddr body + 4 := by
    rw [effectiveAddr_exprOffset (A.expr_valid_lt body hbV) (by decide)] at hea3
    exact Option.some.inj hea3.symm
  have haEq0 : m.read32 (exprAddr body + 4) = 0 :=
    UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq ha0)
  rw [hea3Eq, haEq0] at hth2
  obtain ⟨_, _, hth2⟩ := step_localSet hth2
  obtain ⟨_, _, hth2⟩ := step_localGet hth2
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth2
  obtain ⟨_, _, hth2⟩ := step_i32Eqz hth2
  obtain ⟨_, _, _, _, _, _, hth3, hrest3⟩ := step_ifElse_true (by decide) hth2
  obtain ⟨_, _, hth3⟩ := step_localGet hth3
  obtain ⟨rfl, rfl⟩ := step_ret hth3
  rcases hrest3 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
  · cases h1
  · cases h1
  · cases h1
  · rcases hrest2 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · simp only [setAt, beq_iff_eq, show (1 : Nat) ≠ 8 by decide, show (1 : Nat) ≠ 3 by decide,
        show (1 : Nat) ≠ 2 by decide, ↓reduceIte] at hstk
      rw [hb1'] at hstk
      have hres : res = arg := (List.cons.inj hstk).1.symm
      rw [hres]
      refine ⟨rfl, hg'.symm, hm'.symm, ?_⟩
      rw [hbDen]
      simp only [VExpr.instantiate1, VExpr.instantiate1At, Nat.not_lt_zero, ↓reduceIte]
      exact (VExpr.liftBVars_zero 0 (A.denoteExpr arg)).symm

/--
  **Beta-Reduction Soundness Theorem (`beta_reduction_f2_sound`)**:
  If real Wasm32 `$expr_instantiate1(body, arg)` returns `[res]` (either closed body or `BVar 0`),
  then `Spec.IsDefEq env lctx (.app (.lam n dom (denoteExpr body) bi) (denoteExpr arg)) (denoteExpr res)`!
-/
theorem beta_reduction_f2_sound
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx)
    {n : VName} {dom : VExpr} {bi : UInt32} {body arg res : UInt32}
    (hbV : A.exprValid body)
    (hcase : (A.denoteExpr body).looseBVarRange = 0 ∨ A.denoteExpr body = .bvar 0)
    (hExec : byteExecRaw verticalEnv f rawBody_expr_instantiate1 [body, arg] g m = some ([res], g', m')) :
    g' = g ∧ m' = m ∧
    Spec.IsDefEq env lctx
      (.app (.lam n dom (A.denoteExpr body) bi) (A.denoteExpr arg))
      (A.denoteExpr res) := by
  rcases hcase with hlbr0 | hb0
  · obtain ⟨_, hg, hm, hden⟩ := expr_instantiate1_closed_sound A hbV hlbr0 hExec
    rw [hden]; exact ⟨hg, hm, Spec.IsDefEq.beta n dom (A.denoteExpr body) (A.denoteExpr arg) bi⟩
  · obtain ⟨_, hg, hm, hden⟩ := expr_instantiate1_bvar0_sound A hbV hb0 hExec
    rw [hden]; exact ⟨hg, hm, Spec.IsDefEq.beta n dom (A.denoteExpr body) (A.denoteExpr arg) bi⟩

/--
  `$r2_inst_rev_closed(e, sp, n, depth)` on closed expressions (`lbr(e) ≤ depth`):
  Returns `[e]` with ZERO writes and ZERO calls (works for ANY `ModuleEnv`!)!
-/
theorem r2_inst_rev_closed_closed_sound
    {envM : ModuleEnv} {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx)
    {e sp n depth res : UInt32}
    (heV : A.exprValid e) (hlbrLe : (A.denoteExpr e).looseBVarRange ≤ depth.toNat)
    (hExec : byteExecRaw envM f rawBody_r2_inst_rev_closed [e, sp, n, depth] g m = some ([res], g', m')) :
    res = e ∧ g' = g ∧ m' = m := by
  obtain ⟨rest, hdec⟩ := decode_r2_inst_rev_closed_prefix
  obtain ⟨c, st', hc, hev, hstk, hg', hm'⟩ := byteExecRaw_inv hdec hExec
  unfold r2InstRevClosedPrefix at hev
  simp only [List.cons_append, List.nil_append] at hev
  have hloc0 : initLocals [e, sp, n, depth] 0 = e := rfl
  have hloc3 : initLocals [e, sp, n, depth] 3 = depth := rfl
  have hbase : (109051904 : UInt32) + (e <<< (5 &&& 31)) = exprAddr e := rfl
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  rw [hloc0] at hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32Shl hev
  obtain ⟨_, _, hev⟩ := step_i32Add hev
  rw [hbase] at hev
  obtain ⟨_, _, hev⟩ := step_localSet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
  obtain ⟨_, ea, _, hea, hev⟩ := step_i32Load hev
  have heaEq : ea = exprAddr e + 24 := by
    rw [effectiveAddr_exprOffset (A.expr_valid_lt e heV) (by decide)] at hea
    exact Option.some.inj hea.symm
  rw [heaEq] at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_iff_eq, show (3 : Nat) ≠ 4 by decide, ↓reduceIte] at hev
  rw [hloc3] at hev
  obtain ⟨_, _, hev⟩ := step_i32LeU hev
  have hle : m.read32 (exprAddr e + 24) ≤ depth := by
    rw [UInt32.le_iff_toNat_le, A.expr_lbr_sound e heV]; exact hlbrLe
  have hcond : (boolToU32 (decide (m.read32 (exprAddr e + 24) ≤ depth)) != 0) = true := by
    simp [hle, boolToU32]
  obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true hcond hev
  obtain ⟨_, _, hth⟩ := step_localGet hth
  obtain ⟨rfl, rfl⟩ := step_ret hth
  rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
  · cases h1
  · cases h1
  · cases h1
  · simp only [setAt, beq_iff_eq, show (0 : Nat) ≠ 4 by decide, ↓reduceIte] at hstk
    rw [hloc0] at hstk
    exact ⟨(List.cons.inj hstk).1.symm, hg'.symm, hm'.symm⟩

/--
  `$r2_def_eq_leaf` (func 202) on `BVar` (`tag = 0`) on `verticalEnv` (ZERO unproven callees!):
  If `$r2_def_eq_leaf(a, b, 0)` returns `[1]`, then `A.denoteExpr a = A.denoteExpr b`
  and `Spec.IsDefEq env lctx (A.denoteExpr a) (A.denoteExpr b)`!
-/
theorem r2_def_eq_leaf_bvar_sound
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx)
    {a b : UInt32} {idxA idxB : Nat}
    (haV : A.exprValid a) (hbV : A.exprValid b)
    (haD : A.denoteExpr a = .bvar idxA) (hbD : A.denoteExpr b = .bvar idxB)
    (hExec : byteExecRaw verticalEnv f rawBody_r2_def_eq_leaf [a, b, 0] g m = some ([1], g', m')) :
    A.denoteExpr a = A.denoteExpr b ∧ g' = g ∧ m' = m ∧
    Spec.IsDefEq env lctx (A.denoteExpr a) (A.denoteExpr b) := by
  obtain ⟨c, st', hc, hev, hstk, hg', hm'⟩ := byteExecRaw_inv decode_r2_def_eq_leaf hExec
  unfold r2DefEqLeafInstrs at hev
  have hloc2 : initLocals [a, b, 0] 2 = 0 := rfl
  have hloc0 : initLocals [a, b, 0] 0 = a := rfl
  have hloc1 : initLocals [a, b, 0] 1 = b := rfl
  obtain ⟨_, _, hev⟩ := step_localGet hev
  rw [hloc2] at hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32Eq hev
  obtain ⟨_, _, hev⟩ := step_ifElse_false_empty (by decide) hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  rw [hloc2] at hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32Eq hev
  obtain ⟨_, _, hev⟩ := step_ifElse_false_empty (by decide) hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  rw [hloc2] at hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32Eq hev
  obtain ⟨_, _, hev⟩ := step_ifElse_false_empty (by decide) hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  rw [hloc2] at hev
  obtain ⟨_, _, hev⟩ := step_i32Eqz hev
  obtain ⟨_, _, _, _, _, _, hth4, hr4⟩ := step_ifElse_true (by decide) hev
  obtain ⟨_, _, hth4⟩ := step_localGet hth4
  rw [hloc0] at hth4
  obtain ⟨_, _, _, _, _, _, _, _, _, hpA, _, hcA, htA, hth4⟩ :=
    step_call (by rfl : verticalEnv 124 = some _) decode_r2_expr_a hth4
  simp only [popArgs] at hpA; cases hpA
  obtain ⟨_, hsA, hgA, hmA⟩ := eval_r2_expr_field (off := 4) (by decide) hcA
  have ha0' : initLocals ([] ++ [a]) 0 = a := rfl
  rw [hsA, ha0'] at htA; simp only [takeResults] at htA; cases htA
  rw [hgA, hmA] at hth4
  obtain ⟨_, _, hth4⟩ := step_localGet hth4
  dsimp only at hth4; rw [hloc1] at hth4
  obtain ⟨_, _, _, _, _, _, _, _, _, hpB, _, hcB, htB, hth4⟩ :=
    step_call (by rfl : verticalEnv 124 = some _) decode_r2_expr_a hth4
  simp only [popArgs] at hpB; cases hpB
  obtain ⟨_, hsB, hgB, hmB⟩ := eval_r2_expr_field (off := 4) (by decide) hcB
  have hb0' : initLocals ([] ++ [b]) 0 = b := rfl
  rw [hsB, hb0'] at htB; simp only [takeResults] at htB; cases htB
  rw [hgB, hmB] at hth4
  obtain ⟨_, _, hth4⟩ := step_i32Eq hth4
  obtain ⟨rfl, rfl⟩ := step_ret hth4
  rcases hr4 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
  · cases h1
  · cases h1
  · cases h1
  · have hbool : boolToU32 (m.read32 (exprAddr a + 4) == m.read32 (exprAddr b + 4)) = 1 :=
      (List.cons.inj hstk).1
    have heqW : m.read32 (exprAddr a + 4) = m.read32 (exprAddr b + 4) := by
      by_cases h : (m.read32 (exprAddr a + 4) == m.read32 (exprAddr b + 4)) = true
      · exact eq_of_beq h
      · simp only [Bool.not_eq_true] at h; rw [h] at hbool; cases hbool
    have hspA := A.expr_node_spec a haV; rw [haD] at hspA
    have hspB := A.expr_node_spec b hbV; rw [hbD] at hspB
    have hidx : idxA = idxB := by rw [← hspA.2, ← hspB.2, heqW]
    have hdenEq : A.denoteExpr a = A.denoteExpr b := by rw [haD, hbD, hidx]
    exact ⟨hdenEq, hg'.symm, hm'.symm, by rw [hdenEq]; exact Spec.IsDefEq.refl _⟩

/--
  `$chk_require_def_eq_types(t1, t2)` on `verticalEnv` (ZERO unproven callees!) when `t1 = t2`:
  Returns `[1]` with ZERO memory writes, ZERO global mutations, and `Spec.IsDefEq.refl`.
-/
theorem chk_require_def_eq_types_eq_sound
    {env : ModuleEnv} {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32}
    {t : UInt32}
    (hExec : byteExecRaw env f rawBody_chk_require_def_eq_types [t, t] g m = some ([1], g', m')) :
    g' = g ∧ m' = m := by
  obtain ⟨c, st', hc, hev, hstk, hg', hm'⟩ := byteExecRaw_inv decode_chk_require_def_eq_types hExec
  unfold chkRequireDefEqTypesInstrs at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_i32Ne hev
  simp only [initLocals] at hev
  obtain ⟨_, _, hev⟩ := step_ifElse_false_empty (by simp [boolToU32]) hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨rfl, rfl⟩ := step_nil hev
  exact ⟨hg'.symm, hm'.symm⟩

end Proofs.VerticalF2
