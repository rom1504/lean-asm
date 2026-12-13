import Proofs.ParAcyclicity.MkName

/-!
  `Proofs.ParAcyclicity.ReadOnlyFrame` — Shared Frame Predicates (`NameArenaMonotone`,
  `ValidNameCnt`) and Generic Read-Only Wasm32 Instruction Checker discharging
  `$hash_mix` (`spec_20`), `$str_hash` (`spec_22`), and `$str_eq` (`spec_23`) directly
  from real extracted bytecode.
-/

namespace Proofs.ParAcyclicity

open Wasm Kernel Generated Generated.Deep Generated.All Proofs.LevelOrder

-- =============================================================================
-- 1. Name-Arena Monotonicity & Valid Name-Table Global Invariant
-- =============================================================================

/-- Name Arena Seg-0 hash words `[0x0200000C + (nm <<< 4)]` for all previously interned
    names `nm < oldCnt` (`nm < 0x1FFFFE`) are preserved across name-interning calls. -/
def NameArenaMonotone (oldCnt : UInt32) (m1 m2 : ByteMem) : Prop :=
  ∀ nm : UInt32, nm.toNat < oldCnt.toNat → nm.toNat < 0x1FFFFE →
    m1.read32 ((0x0200000C : UInt32) + (nm <<< 4)) =
    m2.read32 ((0x0200000C : UInt32) + (nm <<< 4))

theorem NameArenaMonotone.refl (c : UInt32) (m : ByteMem) : NameArenaMonotone c m m :=
  fun _ _ _ => rfl

theorem NameArenaMonotone.trans {c : UInt32} {m1 m2 m3 : ByteMem}
    (h1 : NameArenaMonotone c m1 m2) (h2 : NameArenaMonotone c m2 m3) :
    NameArenaMonotone c m1 m3 :=
  fun nm hlt hseg => (h1 nm hlt hseg).trans (h2 nm hlt hseg)

/-- Valid `g_name_cnt` (global 1): either in Seg 0 (`≤ 0x1FFFFE`) or Seg 2 (`[0x04600000, 0x046FFFF0]`). -/
def ValidNameCnt (cnt : UInt32) : Prop :=
  cnt.toNat ≤ 0x1FFFFE ∨ (0x04600000 ≤ cnt.toNat ∧ cnt.toNat ≤ 0x046FFFF0)

theorem parProtectedAgree_of_store32_hi {sp dst val : UInt32} {m m' : ByteMem}
    (hsp : sp.toNat ≤ 0x3C000000)
    (hlo : 0x3C000000 ≤ dst.toNat) (hhi : dst.toNat + 4 ≤ 2 ^ 32)
    (hs : m.store32 dst val = some m') :
    ParProtectedAgree sp m m' := by
  intro a ha
  have hlt : a.toNat + 4 ≤ 0x3C000000 := by rcases ha with h | h | h | h <;> omega
  exact (ByteMem.read32_store32_disjoint hs hhi (by omega) (Or.inr (by omega))).symm

theorem parProtectedAgree_of_fillBytes_lo {sp dst val len : UInt32} {m m' : ByteMem}
    (hsp : sp.toNat ≤ 0x3C000000)
    (hhi : dst.toNat + len.toNat ≤ 0x06800000)
    (hf : m.fillBytes dst val len = some m') :
    ParProtectedAgree sp m m' := by
  intro a ha
  have halo : 0x06800000 ≤ a.toNat := by rcases ha with h | h | h | h <;> omega
  have hlt : a.toNat + 4 ≤ 2 ^ 32 := by rcases ha with h | h | h | h <;> omega
  exact (ByteMem.read32_fillBytes_disjoint hf hlt (Or.inl (by omega))).symm

private theorem nameHash_addr_bounds (nm : UInt32) (hseg : nm.toNat < 0x1FFFFE) :
    (nm <<< 4).toNat = nm.toNat * 16 ∧
    ((0x0200000C : UInt32) + (nm <<< 4)).toNat = 0x0200000C + nm.toNat * 16 ∧
    0x02000000 ≤ ((0x0200000C : UInt32) + (nm <<< 4)).toNat ∧
    ((0x0200000C : UInt32) + (nm <<< 4)).toNat + 4 ≤ 0x04000000 := by
  have hsh : (nm <<< 4).toNat = nm.toNat * 16 := by
    rw [UInt32.toNat_shiftLeft]
    have h4 : (4 : UInt32).toNat % 32 = 4 := by decide
    rw [h4, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hadd : ((0x0200000C : UInt32) + (nm <<< 4)).toNat = 0x0200000C + nm.toNat * 16 := by
    rw [UInt32.toNat_add, hsh]
    have hb : (0x0200000C : UInt32).toNat = 0x0200000C := by decide
    rw [hb, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hsh, hadd, by omega, by omega⟩

theorem nameArenaMonotone_of_store32_outside {c dst val : UInt32} {m m' : ByteMem}
    (hdisj : dst.toNat + 4 ≤ 0x02000000 ∨ 0x04000000 ≤ dst.toNat)
    (hhi : dst.toNat + 4 ≤ 2 ^ 32)
    (hs : m.store32 dst val = some m') :
    NameArenaMonotone c m m' := by
  intro nm _ hseg
  have ⟨_, _, hloA, hhiA⟩ := nameHash_addr_bounds nm hseg
  have hd : dst.toNat + 4 ≤ ((0x0200000C : UInt32) + (nm <<< 4)).toNat ∨
      ((0x0200000C : UInt32) + (nm <<< 4)).toNat + 4 ≤ dst.toNat := by
    rcases hdisj with h | h
    · left; omega
    · right; omega
  exact (ByteMem.read32_store32_disjoint hs hhi (by omega) hd).symm

theorem nameArenaMonotone_of_store32_ge_cnt {c dst val : UInt32} {m m' : ByteMem}
    (hlo : 0x02000000 + c.toNat * 16 ≤ dst.toNat)
    (hhi : dst.toNat + 4 ≤ 2 ^ 32)
    (hs : m.store32 dst val = some m') :
    NameArenaMonotone c m m' := by
  intro nm hlt hseg
  have ⟨_, hadd, _, hhiA⟩ := nameHash_addr_bounds nm hseg
  exact (ByteMem.read32_store32_disjoint hs hhi (by omega) (Or.inr (by omega))).symm

theorem nameArenaMonotone_of_fillBytes_ge {c dst val len : UInt32} {m m' : ByteMem}
    (hlo : 0x04000000 ≤ dst.toNat)
    (hf : m.fillBytes dst val len = some m') :
    NameArenaMonotone c m m' := by
  intro nm _ hseg
  have ⟨_, _, _, hhiA⟩ := nameHash_addr_bounds nm hseg
  exact (ByteMem.read32_fillBytes_disjoint hf (by omega) (Or.inr (by omega))).symm

theorem nameArenaMonotone_of_copyBytes_lo {c dst src len : UInt32} {m m' : ByteMem}
    (hhi : dst.toNat + len.toNat ≤ 0x02000000)
    (hc : m.copyBytes dst src len = some m') :
    NameArenaMonotone c m m' := by
  intro nm _ hseg
  have ⟨_, _, hloA, hhiA⟩ := nameHash_addr_bounds nm hseg
  exact (ByteMem.read32_copyBytes_disjoint hc (by omega) (Or.inl (by omega))).symm

theorem nameHtSlot_bounds (slot : UInt32) (hslot : slot.toNat ≤ 0x3FFFFF) :
    0x04000000 ≤ ((0x04000000 : UInt32) + (slot <<< (2 &&& 31))).toNat ∧
    ((0x04000000 : UInt32) + (slot <<< (2 &&& 31))).toNat + 4 ≤ 0x05000000 := by
  have h2 : ((2 : UInt32) &&& 31).toNat % 32 = 2 := by decide
  have hsh : (slot <<< (2 &&& 31)).toNat = slot.toNat * 4 := by
    rw [UInt32.toNat_shiftLeft, h2, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hadd : ((0x04000000 : UInt32) + (slot <<< (2 &&& 31))).toNat = 0x04000000 + slot.toNat * 4 := by
    rw [UInt32.toNat_add, hsh]
    have hb : (0x04000000 : UInt32).toNat = 0x04000000 := by decide
    rw [hb, Nat.mod_eq_of_lt (by omega)]
  omega

theorem and_le_mask (x m : UInt32) (hm : m.toNat ≤ 0x3FFFFF) :
    (x &&& m).toNat ≤ 0x3FFFFF := by
  rw [UInt32.toNat_and]
  exact Nat.le_trans Nat.and_le_right hm

-- =============================================================================
-- 2. Generic Read-Only Instruction Checker (Discharges `$hash_mix`, `$str_hash`, `$str_eq`)
-- =============================================================================

mutual
  /-- Syntactic check that an instruction performs zero memory writes, zero global writes,
      and zero function calls. Structurally recursive for fast `rfl` kernel reduction. -/
  def isReadOnlyInstr : Instr → Bool
    | .i32Store _ _ | .i64Store _ _ | .i32Store8 _ _
    | .memoryCopy | .memoryFill | .globalSet _ | .call _ | .callIndirect _ _ => false
    | .block _ body | .loop _ body => isReadOnlyInstrs body
    | .ifElse _ tb eb => isReadOnlyInstrs tb && isReadOnlyInstrs eb
    | _ => true

  def isReadOnlyInstrs : List Instr → Bool
    | [] => true
    | i :: rest => isReadOnlyInstr i && isReadOnlyInstrs rest
end

private theorem eval_readOnly_aux (env : ModuleEnv) :
    ∀ fuel,
      (∀ i st c st', isReadOnlyInstr i = true →
        byteEvalInstr env fuel i st = .ok c st' →
        st'.mem = st.mem ∧ st'.globals = st.globals) ∧
      (∀ is st c st', isReadOnlyInstrs is = true →
        byteEvalInstrs env fuel is st = .ok c st' →
        st'.mem = st.mem ∧ st'.globals = st.globals)
  | 0 =>
    ⟨fun _ _ _ _ _ h => by simp [byteEvalInstr] at h,
     fun _ _ _ _ _ h => by simp [byteEvalInstrs] at h⟩
  | f + 1 => by
    have ⟨ihI, ihIs⟩ := eval_readOnly_aux env f
    refine ⟨?_, ?_⟩
    · intro i st c st' hro h
      rcases st with ⟨locs, gls, mem, stk⟩
      cases i with
      | i32Store _ _ | i64Store _ _ | i32Store8 _ _
      | memoryCopy | memoryFill | globalSet _ | call _ | callIndirect _ _ =>
        simp [isReadOnlyInstr] at hro
      | block bt body =>
        simp only [isReadOnlyInstr] at hro; simp only [byteEvalInstr] at h
        cases hb : byteEvalInstrs env f body ⟨locs, gls, mem, stk⟩ with
        | trap _ => rw [hb] at h; cases h
        | ok cb stb =>
          rw [hb] at h
          have ⟨hm, hg⟩ := ihIs body ⟨locs, gls, mem, stk⟩ cb stb hro hb
          cases cb with
          | normal => cases h; exact ⟨hm, hg⟩
          | br d => cases d <;> (cases h; exact ⟨hm, hg⟩)
          | ret => cases h; exact ⟨hm, hg⟩
      | loop bt body =>
        simp only [isReadOnlyInstr] at hro; simp only [byteEvalInstr] at h
        cases hb : byteEvalInstrs env f body ⟨locs, gls, mem, stk⟩ with
        | trap _ => rw [hb] at h; cases h
        | ok cb stb =>
          rw [hb] at h
          have ⟨hm, hg⟩ := ihIs body ⟨locs, gls, mem, stk⟩ cb stb hro hb
          cases cb with
          | normal => cases h; exact ⟨hm, hg⟩
          | br d =>
            cases d with
            | zero =>
              have ⟨hm2, hg2⟩ := ihI (.loop bt body) stb c st' (by simp [isReadOnlyInstr, hro]) h
              exact ⟨hm2.trans hm, hg2.trans hg⟩
            | succ _ => cases h; exact ⟨hm, hg⟩
          | ret => cases h; exact ⟨hm, hg⟩
      | ifElse bt tb eb =>
        simp only [isReadOnlyInstr, Bool.and_eq_true] at hro
        simp only [byteEvalInstr] at h
        cases stk with
        | nil => cases h
        | cons cond rest =>
          dsimp only at h
          by_cases hcond : (cond != 0) = true <;> simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
          · cases hb : byteEvalInstrs env f tb ⟨locs, gls, mem, rest⟩ with
            | trap _ => rw [hb] at h; cases h
            | ok cb stb =>
              rw [hb] at h
              have ⟨hm, hg⟩ := ihIs tb ⟨locs, gls, mem, rest⟩ cb stb hro.1 hb
              cases cb with
              | normal => cases h; exact ⟨hm, hg⟩
              | br d => cases d <;> (cases h; exact ⟨hm, hg⟩)
              | ret => cases h; exact ⟨hm, hg⟩
          · cases hb : byteEvalInstrs env f eb ⟨locs, gls, mem, rest⟩ with
            | trap _ => rw [hb] at h; cases h
            | ok cb stb =>
              rw [hb] at h
              have ⟨hm, hg⟩ := ihIs eb ⟨locs, gls, mem, rest⟩ cb stb hro.2 hb
              cases cb with
              | normal => cases h; exact ⟨hm, hg⟩
              | br d => cases d <;> (cases h; exact ⟨hm, hg⟩)
              | ret => cases h; exact ⟨hm, hg⟩
      | nop | unreachable | drop | select | ret | br _ | brIf _
      | localGet _ | localSet _ | localTee _ | globalGet _
      | i32Load _ _ | i64Load _ _ | i32Load8U _ _
      | i32Const _ | i64Const _
      | i32Eqz | i32Eq | i32Ne | i32LtS | i32LtU | i32GtS | i32GtU | i32LeS | i32LeU | i32GeS | i32GeU
      | i64Eq | i64Ne
      | i32Add | i32Sub | i32Mul | i32And | i32Or | i32Xor | i32Shl | i32ShrS | i32ShrU
      | i64Or | i64Shl | i64ExtendI32U =>
        simp only [byteEvalInstr] at h
        repeat (first | (cases h <;> exact ⟨rfl, rfl⟩) | (split at h))
    · intro is st c st' hro h
      cases is with
      | nil => simp [byteEvalInstrs] at h; obtain ⟨_, rfl⟩ := h; exact ⟨rfl, rfl⟩
      | cons i rest =>
        simp only [isReadOnlyInstrs, Bool.and_eq_true] at hro
        simp only [byteEvalInstrs] at h
        cases hi : byteEvalInstr env f i st with
        | trap _ => rw [hi] at h; cases h
        | ok c1 st1 =>
          rw [hi] at h
          have ⟨hm1, hg1⟩ := ihI i st c1 st1 hro.1 hi
          cases c1 with
          | normal =>
            have ⟨hm2, hg2⟩ := ihIs rest st1 c st' hro.2 h
            exact ⟨hm2.trans hm1, hg2.trans hg1⟩
          | br _ | ret => cases h; exact ⟨hm1, hg1⟩

private theorem takeResults_length : ∀ n stk rv, takeResults n stk = some rv → rv.length = n
  | 0, _, _, h => by simp [takeResults] at h; subst h; rfl
  | n + 1, [], _, h => by simp [takeResults] at h
  | n + 1, v :: rest, rv, h => by
    simp only [takeResults] at h
    cases ht : takeResults n rest with
    | none => rw [ht] at h; cases h
    | some vs => rw [ht] at h; cases h; simp [takeResults_length n rest vs ht]

theorem eval_readOnly_call {env : ModuleEnv} {fidx : Nat} {spec : FuncSpec} {body : FuncBody}
    (henv : env fidx = some spec)
    (hdec : Decode.decodeBody spec.rawBytes = some body)
    (hro : isReadOnlyInstrs body.instrs = true)
    {fuel : Nat} {locs gls : Nat → UInt32} {mem : ByteMem} {stk : List UInt32}
    {ctrl : Control} {st' : ByteState}
    (hcall : byteEvalInstr env fuel (.call fidx)
      { locals := locs, globals := gls, mem := mem, stack := stk } = .ok ctrl st') :
    ctrl = .normal ∧ st'.locals = locs ∧ st'.globals = gls ∧ st'.mem = mem ∧
    ∃ args rest rv, popArgs spec.numParams stk = some (args, rest) ∧
      rv.length = spec.numResults ∧ st'.stack = rv ++ rest := by
  obtain ⟨rfl, _, _, _, args, rest, _, resSt, rv, _, he, hd, hp, _, hev, ht, hst⟩ :=
    byteEvalInstr_call_elim hcall
  rw [henv] at he; cases he
  rw [hdec] at hd; cases hd
  have ⟨hm, hg⟩ := (eval_readOnly_aux env _).2 body.instrs _ _ resSt hro hev
  rw [hst, hm, hg]
  exact ⟨rfl, rfl, rfl, rfl, args, rest, rv, hp, takeResults_length _ _ _ ht, rfl⟩

private def body_20 : FuncBody := (Decode.decodeBody spec_20.rawBytes).get (by rfl)
private def body_22 : FuncBody := (Decode.decodeBody spec_22.rawBytes).get (by rfl)
private def body_23 : FuncBody := (Decode.decodeBody spec_23.rawBytes).get (by rfl)

private theorem decode_20_eq : Decode.decodeBody spec_20.rawBytes = some body_20 := by rfl
private theorem decode_22_eq : Decode.decodeBody spec_22.rawBytes = some body_22 := by rfl
private theorem decode_23_eq : Decode.decodeBody spec_23.rawBytes = some body_23 := by rfl
private theorem ro_20 : isReadOnlyInstrs body_20.instrs = true := by rfl
private theorem ro_22 : isReadOnlyInstrs body_22.instrs = true := by rfl
private theorem ro_23 : isReadOnlyInstrs body_23.instrs = true := by rfl

theorem eval_hash_mix_pure {env : ModuleEnv} (henv : env Generated.Vertical.FuncId.hash_mix = some spec_20)
    {fuel : Nat} {locs gls : Nat → UInt32} {mem : ByteMem} {a b : UInt32} {rest : List UInt32}
    {ctrl : Control} {st' : ByteState}
    (hcall : byteEvalInstr env fuel (.call Generated.Vertical.FuncId.hash_mix)
      { locals := locs, globals := gls, mem := mem, stack := b :: a :: rest } = .ok ctrl st') :
    ctrl = .normal ∧ st'.locals = locs ∧ st'.globals = gls ∧ st'.mem = mem ∧
    ∃ r, st'.stack = r :: rest := by
  obtain ⟨rfl, hl, hg, hm, _, _, rv, hp, hlen, hstk⟩ :=
    eval_readOnly_call henv decode_20_eq ro_20 hcall
  dsimp only [spec_20] at hp hlen
  simp only [popArgs, List.nil_append, Option.some.injEq, Prod.mk.injEq] at hp
  obtain ⟨_, rfl⟩ := hp
  cases rv with
  | nil => cases hlen
  | cons r tl => cases tl with | nil => exact ⟨rfl, hl, hg, hm, r, hstk⟩ | cons _ _ => cases hlen

theorem eval_str_hash_pure {env : ModuleEnv} (henv : env Generated.Vertical.FuncId.str_hash = some spec_22)
    {fuel : Nat} {locs gls : Nat → UInt32} {mem : ByteMem} {s : UInt32} {rest : List UInt32}
    {ctrl : Control} {st' : ByteState}
    (hcall : byteEvalInstr env fuel (.call Generated.Vertical.FuncId.str_hash)
      { locals := locs, globals := gls, mem := mem, stack := s :: rest } = .ok ctrl st') :
    ctrl = .normal ∧ st'.locals = locs ∧ st'.globals = gls ∧ st'.mem = mem ∧
    ∃ r, st'.stack = r :: rest := by
  obtain ⟨rfl, hl, hg, hm, _, _, rv, hp, hlen, hstk⟩ :=
    eval_readOnly_call henv decode_22_eq ro_22 hcall
  dsimp only [spec_22] at hp hlen
  simp only [popArgs, List.nil_append, Option.some.injEq, Prod.mk.injEq] at hp
  obtain ⟨_, rfl⟩ := hp
  cases rv with
  | nil => cases hlen
  | cons r tl => cases tl with | nil => exact ⟨rfl, hl, hg, hm, r, hstk⟩ | cons _ _ => cases hlen

theorem eval_str_eq_pure {env : ModuleEnv} (henv : env Generated.Vertical.FuncId.str_eq = some spec_23)
    {fuel : Nat} {locs gls : Nat → UInt32} {mem : ByteMem} {a b : UInt32} {rest : List UInt32}
    {ctrl : Control} {st' : ByteState}
    (hcall : byteEvalInstr env fuel (.call Generated.Vertical.FuncId.str_eq)
      { locals := locs, globals := gls, mem := mem, stack := b :: a :: rest } = .ok ctrl st') :
    ctrl = .normal ∧ st'.locals = locs ∧ st'.globals = gls ∧ st'.mem = mem ∧
    ∃ r, st'.stack = r :: rest := by
  obtain ⟨rfl, hl, hg, hm, _, _, rv, hp, hlen, hstk⟩ :=
    eval_readOnly_call henv decode_23_eq ro_23 hcall
  dsimp only [spec_23] at hp hlen
  simp only [popArgs, List.nil_append, Option.some.injEq, Prod.mk.injEq] at hp
  obtain ⟨_, rfl⟩ := hp
  cases rv with
  | nil => cases hlen
  | cons r tl => cases tl with | nil => exact ⟨rfl, hl, hg, hm, r, hstk⟩ | cons _ _ => cases hlen

/-- Inversion for `byteEvalInstrs` on `.ifElse .empty tb eb :: rest`. -/
theorem byteEvalInstrs_ifElse_elim {env : ModuleEnv} {fuel : Nat} {tb eb rest : List Instr}
    {locs gls : Nat → UInt32} {mem : ByteMem} {cond : UInt32} {stk : List UInt32}
    {ctrl : Control} {st' : ByteState}
    (h : byteEvalInstrs env fuel (.ifElse .empty tb eb :: rest)
      { locals := locs, globals := gls, mem := mem, stack := cond :: stk } = .ok ctrl st') :
    (cond ≠ 0 ∧ ∃ f', f' < fuel ∧
      ((∃ st1, (byteEvalInstrs env f' tb ⟨locs, gls, mem, stk⟩ = .ok .normal st1 ∨
                byteEvalInstrs env f' tb ⟨locs, gls, mem, stk⟩ = .ok (.br 0) st1) ∧
                byteEvalInstrs env f' rest st1 = .ok ctrl st') ∨
       (ctrl = .ret ∧ byteEvalInstrs env f' tb ⟨locs, gls, mem, stk⟩ = .ok .ret st') ∨
       (∃ d, ctrl = .br d ∧ byteEvalInstrs env f' tb ⟨locs, gls, mem, stk⟩ = .ok (.br (d + 1)) st'))) ∨
    (cond = 0 ∧ ∃ f', f' < fuel ∧
      ((∃ st1, (byteEvalInstrs env f' eb ⟨locs, gls, mem, stk⟩ = .ok .normal st1 ∨
                byteEvalInstrs env f' eb ⟨locs, gls, mem, stk⟩ = .ok (.br 0) st1) ∧
                byteEvalInstrs env f' rest st1 = .ok ctrl st') ∨
       (ctrl = .ret ∧ byteEvalInstrs env f' eb ⟨locs, gls, mem, stk⟩ = .ok .ret st') ∨
       (∃ d, ctrl = .br d ∧ byteEvalInstrs env f' eb ⟨locs, gls, mem, stk⟩ = .ok (.br (d + 1)) st'))) := by
  cases fuel with | zero => simp [byteEvalInstrs] at h | succ f1 =>
  cases f1 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f2 =>
  simp only [byteEvalInstrs, byteEvalInstr] at h
  by_cases hc : cond = 0
  · subst hc
    simp only [show ((0 : UInt32) != 0) = false by decide, Bool.false_eq_true, ↓reduceIte] at h
    right; refine ⟨rfl, f2 + 1, by omega, ?_⟩
    cases hb : byteEvalInstrs env f2 eb ⟨locs, gls, mem, stk⟩ with
    | trap _ => rw [hb] at h; cases h
    | ok cb stb =>
      rw [hb] at h
      cases cb with
      | normal => exact Or.inl ⟨stb, Or.inl (Wasm.Hoare.byteEvalInstrs_mono hb (by omega)), h⟩
      | br d =>
        cases d with
        | zero => exact Or.inl ⟨stb, Or.inr (Wasm.Hoare.byteEvalInstrs_mono hb (by omega)), h⟩
        | succ d' => cases h; exact Or.inr (Or.inr ⟨d', rfl, Wasm.Hoare.byteEvalInstrs_mono hb (by omega)⟩)
      | ret => cases h; exact Or.inr (Or.inl ⟨rfl, Wasm.Hoare.byteEvalInstrs_mono hb (by omega)⟩)
  · have hcT : (cond != 0) = true := bne_iff_ne.mpr hc
    simp only [hcT, ↓reduceIte] at h
    left; refine ⟨hc, f2 + 1, by omega, ?_⟩
    cases hb : byteEvalInstrs env f2 tb ⟨locs, gls, mem, stk⟩ with
    | trap _ => rw [hb] at h; cases h
    | ok cb stb =>
      rw [hb] at h
      cases cb with
      | normal => exact Or.inl ⟨stb, Or.inl (Wasm.Hoare.byteEvalInstrs_mono hb (by omega)), h⟩
      | br d =>
        cases d with
        | zero => exact Or.inl ⟨stb, Or.inr (Wasm.Hoare.byteEvalInstrs_mono hb (by omega)), h⟩
        | succ d' => cases h; exact Or.inr (Or.inr ⟨d', rfl, Wasm.Hoare.byteEvalInstrs_mono hb (by omega)⟩)
      | ret => cases h; exact Or.inr (Or.inl ⟨rfl, Wasm.Hoare.byteEvalInstrs_mono hb (by omega)⟩)

/-- Inversion for `byteEvalInstrs` on `.block .empty [.loop .empty body] :: rest`. -/
theorem byteEvalInstrs_block_loop_elim {env : ModuleEnv} {fuel : Nat} {body rest : List Instr}
    {st st' : ByteState} {ctrl : Control}
    (h : byteEvalInstrs env fuel (.block .empty [.loop .empty body] :: rest) st = .ok ctrl st') :
    ∃ f' cl stl, byteEvalInstr env f' (.loop .empty body) st = .ok cl stl ∧
      ((cl = .normal ∨ cl = .br 0) ∧ byteEvalInstrs env (f' + 2) rest stl = .ok ctrl st' ∨
       cl = .ret ∧ ctrl = .ret ∧ stl = st' ∨
       ∃ d, cl = .br (d + 1) ∧ ctrl = .br d ∧ stl = st') := by
  cases fuel with | zero => simp [byteEvalInstrs] at h | succ f1 =>
  cases f1 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f2 =>
  cases f2 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f3 =>
  simp only [byteEvalInstrs, byteEvalInstr] at h
  cases hlp : byteEvalInstr env f3 (.loop .empty body) st with
  | trap _ => rw [hlp] at h; cases h
  | ok cl stl =>
    rw [hlp] at h
    refine ⟨f3, cl, stl, hlp, ?_⟩
    cases cl with
    | normal =>
      cases f3 with
      | zero => simp [byteEvalInstrs] at h
      | succ f4 =>
        simp only [byteEvalInstrs] at h
        exact Or.inl ⟨Or.inl rfl, Wasm.Hoare.byteEvalInstrs_mono h (by omega)⟩
    | br d =>
      cases d with
      | zero => exact Or.inl ⟨Or.inr rfl, h⟩
      | succ d' => cases h; exact Or.inr (Or.inr ⟨d', rfl, rfl, rfl⟩)
    | ret => cases h; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)

/-- `$set_error` (`spec_4`, 36 B) preserves `NameArenaMonotone oldCnt` (writes only `[0, 12)`). -/
theorem eval_set_error_name_monotone {env : ModuleEnv}
    (henv4 : env Generated.Vertical.FuncId.set_error =
      some { numParams := 3, numResults := 0, rawBytes := Generated.Vertical.rawBody_set_error })
    {fuel : Nat} {locs gls : Nat → UInt32} {mem : ByteMem}
    {code d1 d2 oldCnt : UInt32} {rest : List UInt32} {ctrl : Control} {st' : ByteState}
    (hcall : byteEvalInstr env fuel (.call Generated.Vertical.FuncId.set_error)
      ⟨locs, gls, mem, d2 :: d1 :: code :: rest⟩ = .ok ctrl st') :
    NameArenaMonotone oldCnt mem st'.mem := by
  obtain ⟨rfl, _, _, _, _, _, _, rE, _, _, he4, hd4, hp4, _, hev4, ht4, hst4⟩ :=
    byteEvalInstr_call_elim hcall
  rw [henv4] at he4; cases he4
  have hd4' : Decode.decodeBody Generated.Vertical.rawBody_set_error =
      some ⟨0, [.i32Const 0, .i32Load 2 0, .i32Eqz, .localGet 0, .i32Eqz, .i32Or,
        .ifElse .empty [.i32Const 0, .localGet 0, .i32Store 2 0,
          .i32Const 4, .localGet 1, .i32Store 2 0, .i32Const 8, .localGet 2, .i32Store 2 0] []]⟩ := rfl
  rw [hd4'] at hd4; cases hd4; simp only [popArgs, List.nil_append] at hp4; cases hp4
  simp only [takeResults, Option.some.injEq] at ht4; subst ht4; rw [hst4]
  cases hld0 : mem.load32 0 with
  | none =>
    exfalso
    have hp0 : byteEvalInstrs env 6 [.i32Const 0]
        ⟨initLocals [code, d1, d2], gls, mem, []⟩ = .ok .normal ⟨initLocals [code, d1, d2], gls, mem, [0]⟩ := rfl
    obtain ⟨_, _, h1'⟩ := byteEvalInstrs_det_prefix hp0 hev4
    exact byteEvalInstrs_load32_none_absurd (eff_add_zero 0) hld0 h1'
  | some v0 =>
    have hp0 : byteEvalInstrs env 18 [.i32Const 0, .i32Load 2 0, .i32Eqz, .localGet 0, .i32Eqz, .i32Or]
        ⟨initLocals [code, d1, d2], gls, mem, []⟩ =
        .ok .normal ⟨initLocals [code, d1, d2], gls, mem, [boolToU32 (v0 == 0) ||| boolToU32 (code == 0)]⟩ := by
      simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, eff_add_zero, hld0]
    obtain ⟨_, _, h1'⟩ := byteEvalInstrs_det_prefix hp0 hev4
    rcases byteEvalInstrs_ifEmpty_elim h1' with ⟨_, _, _, ht'⟩ | ⟨_, _, _, he'⟩
    · cases hs0 : mem.store32 0 code with
      | none =>
        exfalso
        rcases ht' with ⟨_, hbr | hbr, _⟩ | ⟨_, hbr⟩ | ⟨_, _, hbr⟩
        all_goals
          (have hp : byteEvalInstrs env 8 [.i32Const 0, .localGet 0]
              ⟨initLocals [code, d1, d2], gls, mem, []⟩ =
              .ok .normal ⟨initLocals [code, d1, d2], gls, mem, [code, 0]⟩ := rfl
           obtain ⟨_, _, h''⟩ := byteEvalInstrs_det_prefix hp hbr
           exact byteEvalInstrs_store32_none_absurd (eff_add_zero 0) hs0 h'')
      | some ma =>
        cases hs1 : ma.store32 4 d1 with
        | none =>
          exfalso
          rcases ht' with ⟨_, hbr | hbr, _⟩ | ⟨_, hbr⟩ | ⟨_, _, hbr⟩
          all_goals
            (have hp : byteEvalInstrs env 16 [.i32Const 0, .localGet 0, .i32Store 2 0, .i32Const 4, .localGet 1]
                ⟨initLocals [code, d1, d2], gls, mem, []⟩ =
                .ok .normal ⟨initLocals [code, d1, d2], gls, ma, [d1, 4]⟩ := by
                  simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, eff_add_zero, hs0]
             obtain ⟨_, _, h''⟩ := byteEvalInstrs_det_prefix hp hbr
             exact byteEvalInstrs_store32_none_absurd (eff_add_zero 4) hs1 h'')
        | some mb =>
          cases hs2 : mb.store32 8 d2 with
          | none =>
            exfalso
            rcases ht' with ⟨_, hbr | hbr, _⟩ | ⟨_, hbr⟩ | ⟨_, _, hbr⟩
            all_goals
              (have hp : byteEvalInstrs env 24 [.i32Const 0, .localGet 0, .i32Store 2 0,
                  .i32Const 4, .localGet 1, .i32Store 2 0, .i32Const 8, .localGet 2]
                  ⟨initLocals [code, d1, d2], gls, mem, []⟩ =
                  .ok .normal ⟨initLocals [code, d1, d2], gls, mb, [d2, 8]⟩ := by
                    simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, eff_add_zero, hs0, hs1]
               obtain ⟨_, _, h''⟩ := byteEvalInstrs_det_prefix hp hbr
               exact byteEvalInstrs_store32_none_absurd (eff_add_zero 8) hs2 h'')
          | some mc =>
            have hdetE : byteEvalInstrs env 30 [.i32Const 0, .localGet 0, .i32Store 2 0,
                .i32Const 4, .localGet 1, .i32Store 2 0, .i32Const 8, .localGet 2, .i32Store 2 0]
                ⟨initLocals [code, d1, d2], gls, mem, []⟩ = .ok .normal ⟨initLocals [code, d1, d2], gls, mc, []⟩ := by
              simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, eff_add_zero, hs0, hs1, hs2]
            have hfinE : rE = ⟨initLocals [code, d1, d2], gls, mc, []⟩ := by
              rcases ht' with ⟨_, hbr | hbr, hrest'⟩ | ⟨_, hbr⟩ | ⟨_, _, hbr⟩
              · obtain ⟨_, rfl⟩ := byteEvalInstrs_det hbr hdetE
                have hnil : byteEvalInstrs env 2 [] ⟨initLocals [code, d1, d2], gls, mc, []⟩ =
                    .ok .normal ⟨initLocals [code, d1, d2], gls, mc, []⟩ := rfl
                obtain ⟨_, rfl⟩ := byteEvalInstrs_det hrest' hnil; rfl
              · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdetE; cases hc
              · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdetE; cases hc
              · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdetE; cases hc
            rw [hfinE]
            exact (nameArenaMonotone_of_store32_outside (Or.inl (by decide)) (by decide) hs0).trans
              ((nameArenaMonotone_of_store32_outside (Or.inl (by decide)) (by decide) hs1).trans
               (nameArenaMonotone_of_store32_outside (Or.inl (by decide)) (by decide) hs2))
    · have hnil : byteEvalInstrs env 2 [] ⟨initLocals [code, d1, d2], gls, mem, []⟩ =
          .ok .normal ⟨initLocals [code, d1, d2], gls, mem, []⟩ := rfl
      obtain ⟨_, rfl⟩ := byteEvalInstrs_det he' hnil
      exact NameArenaMonotone.refl _ _

end Proofs.ParAcyclicity
