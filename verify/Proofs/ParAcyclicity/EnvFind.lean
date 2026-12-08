import Proofs.ParAcyclicity.Spec

namespace Proofs.ParAcyclicity

open Wasm Kernel Generated Generated.Deep Proofs.LevelOrder

-- =============================================================================
-- 9. Direct Real-Bytecode Discharge of `$env_find` (func 232, 123 bytes)
-- =============================================================================

/-- Pure functional specification of `$chk_name_hash` (func 223) over `ByteMem`. -/
def parChkNameHash (mem : ByteMem) (nm : UInt32) : UInt32 :=
  (mem.read32 ((0x0200000C : UInt32) + (nm <<< 4)) ^^^ nm) * 0x9E3779B1

/-- Pure functional specification of `$env_find` linear probing over `ByteMem`. -/
def parEnvFindProbe (mem : ByteMem) (mask nm : UInt32) (slot : UInt32) : Nat → UInt32
  | 0 => 0
  | k + 1 =>
    let did := mem.read32 ((0x34800000 : UInt32) + (slot <<< 2))
    if did == 0 then 0
    else if mem.read32 (((0x32800000 : UInt32) + (did <<< 6)) + 4) == nm then did
    else parEnvFindProbe mem mask nm ((slot + 1) &&& mask) k

/-- Pure functional specification of `$env_find` (func 232) over `ByteMem`. -/
def parEnvFindMem (gls : Nat → UInt32) (mem : ByteMem) (nm : UInt32) : UInt32 :=
  if gls 5 ≤ 1 then 0
  else
    let mask := gls 40
    parEnvFindProbe mem mask nm (parChkNameHash mem nm &&& mask) (mask.toNat + 1)

private def parChkDeclAddrInstrs : List Instr :=
  [.i32Const 0x32800000, .localGet 0, .i32Const 6, .i32Shl, .i32Add]

private def parChkNameHashInstrs : List Instr :=
  [.i32Const 0x0200000C, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .i32Load 2 0,
   .localSet 1, .localGet 1, .localGet 0, .i32Xor, .i32Const 0x9E3779B1, .i32Mul]

private def parEnvFindLoopBody : List Instr :=
  [.localGet 3, .localGet 1, .i32GtU, .brIf 1,
   .i32Const 0x34800000, .localGet 2, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .localSet 4,
   .localGet 4, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
   .localGet 4, .call Generated.Vertical.FuncId.chk_decl_addr, .i32Const 4, .i32Add, .i32Load 2 0, .localSet 5,
   .localGet 5, .localGet 0, .i32Eq, .ifElse .empty [.localGet 4, .ret] [],
   .localGet 2, .i32Const 1, .i32Add, .localGet 1, .i32And, .localSet 2,
   .localGet 3, .i32Const 1, .i32Add, .localSet 3,
   .br 0]

private def parEnvFindInstrs : List Instr :=
  [.globalGet 5, .i32Const 1, .i32LeU,
   .ifElse .empty [.i32Const 0xFFFF, .globalSet 40, .i32Const 0, .ret] [],
   .globalGet 40, .localSet 1,
   .localGet 0, .call Generated.Vertical.FuncId.chk_name_hash, .localGet 1, .i32And, .localSet 2,
   .i32Const 0, .localSet 3,
   .block .empty [.loop .empty parEnvFindLoopBody],
   .i32Const 0]

theorem decode_par_chk_decl_addr :
    Decode.decodeBody Generated.Vertical.rawBody_chk_decl_addr = some ⟨0, parChkDeclAddrInstrs⟩ := rfl

theorem decode_par_chk_name_hash :
    Decode.decodeBody Generated.Vertical.rawBody_chk_name_hash = some ⟨1, parChkNameHashInstrs⟩ := rfl

theorem decode_par_env_find :
    Decode.decodeBody Generated.Vertical.rawBody_env_find = some ⟨5, parEnvFindInstrs⟩ := rfl

private theorem eval_par_chk_decl_addr {env : ModuleEnv} {f : Nat} {did : UInt32}
    {gls : Nat → UInt32} {mem : ByteMem} {c : Control} {st' : ByteState}
    (h : byteEvalInstrs env f parChkDeclAddrInstrs
      { locals := initLocals [did], globals := gls, mem := mem, stack := [] } = .ok c st') :
    c = .normal ∧ st'.stack = [(0x32800000 : UInt32) + (did <<< 6)] ∧
    st'.globals = gls ∧ st'.mem = mem := by
  unfold parChkDeclAddrInstrs at h
  cases f with | zero => simp [byteEvalInstrs] at h | succ f1 =>
  cases f1 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f2 =>
  cases f2 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f3 =>
  cases f3 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f4 =>
  cases f4 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f5 =>
  cases f5 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f6 =>
  simp only [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, List.getElem?_cons_zero,
    Option.getD_some] at h
  cases h
  have h6 : ((6 : UInt32) &&& 31) = 6 := by decide
  rw [h6]; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem eval_par_chk_name_hash {env : ModuleEnv} {f : Nat} {nm : UInt32}
    {gls : Nat → UInt32} {mem : ByteMem} {c : Control} {st' : ByteState}
    (h : byteEvalInstrs env f parChkNameHashInstrs
      { locals := initLocals [nm], globals := gls, mem := mem, stack := [] } = .ok c st') :
    c = .normal ∧ st'.stack = [parChkNameHash mem nm] ∧
    st'.globals = gls ∧ st'.mem = mem := by
  unfold parChkNameHashInstrs at h
  cases f with | zero => simp [byteEvalInstrs] at h | succ f1 =>
  cases f1 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f2 =>
  cases f2 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f3 =>
  cases f3 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f4 =>
  cases f4 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f5 =>
  cases f5 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f6 =>
  cases f6 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f7 =>
  simp only [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, List.getElem?_cons_zero,
    Option.getD_some, show ((4 : UInt32) &&& 31) = 4 by decide, eff_add_zero] at h
  cases hld : mem.load32 ((0x0200000C : UInt32) + (nm <<< 4)) with
  | none => rw [hld] at h; cases h
  | some hv =>
    rw [hld] at h
    have hveq : hv = mem.read32 ((0x0200000C : UInt32) + (nm <<< 4)) := by
      unfold ByteMem.load32 at hld; split at hld <;> cases hld; rfl
    subst hveq
    cases f7 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f8 =>
    cases f8 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f9 =>
    cases f9 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f10 =>
    cases f10 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f11 =>
    cases f11 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f12 =>
    cases f12 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f13 =>
    simp only [byteEvalInstrs, byteEvalInstr, setAt, beq_self_eq_true, ↓reduceIte,
      show (0 == 1) = false by decide, Bool.false_eq_true] at h
    cases h
    exact ⟨rfl, rfl, rfl, rfl⟩

private theorem eval_par_env_find_loop {env : ModuleEnv}
    (henv222 : env 213 = some { numParams := 1, numResults := 1, rawBytes := Generated.Vertical.rawBody_chk_decl_addr })
    (gls : Nat → UInt32) (mem : ByteMem) (nm mask : UInt32)
    (hmaskLt : mask.toNat < 2 ^ 32 - 1) :
    ∀ (f : Nat) (locs : Nat → UInt32) (c : Control) (st' : ByteState),
      locs 0 = nm →
      locs 1 = mask →
      (locs 3).toNat ≤ mask.toNat + 1 →
      byteEvalInstr env f (.loop .empty parEnvFindLoopBody)
        { locals := locs, globals := gls, mem := mem, stack := [] } = .ok c st' →
      st'.globals = gls ∧ st'.mem = mem ∧
      ((c = .br 0 ∧ st'.stack = [] ∧
        parEnvFindProbe mem mask nm (locs 2) (mask.toNat + 1 - (locs 3).toNat) = 0) ∨
       (c = .ret ∧
        st'.stack = [parEnvFindProbe mem mask nm (locs 2) (mask.toNat + 1 - (locs 3).toNat)])) := by
  intro f
  induction f with
  | zero => intro _ _ _ _ _ _ h; simp [byteEvalInstr] at h
  | succ f ih =>
    intro locs c st' hl0 hl1 hle h
    simp only [byteEvalInstr] at h
    cases hb : byteEvalInstrs env f parEnvFindLoopBody
        { locals := locs, globals := gls, mem := mem, stack := [] } with
    | trap _ => rw [hb] at h; cases h
    | ok cb stb =>
      rw [hb] at h
      by_cases hgt : mask < locs 3
      · have hdet : byteEvalInstrs env 10 parEnvFindLoopBody
            { locals := locs, globals := gls, mem := mem, stack := [] } =
            .ok (.br 1) { locals := locs, globals := gls, mem := mem, stack := [] } := by
          unfold parEnvFindLoopBody
          simp [byteEvalInstrs, byteEvalInstr, hl1, hgt, boolToU32]
        obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hdet hb
        cases h
        have hrem : mask.toNat + 1 - (locs 3).toNat = 0 := by
          change mask.toNat < (locs 3).toNat at hgt; omega
        rw [hrem]
        exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
      · have hleP : (locs 3).toNat ≤ mask.toNat := by
          have : ¬(mask.toNat < (locs 3).toNat) := hgt; omega
        have hrem : mask.toNat + 1 - (locs 3).toNat = (mask.toNat - (locs 3).toNat) + 1 := by omega
        have h2m : ((2 : UInt32) &&& 31) = 2 := by decide
        have hpre1 : byteEvalInstrs env 20 [
            .localGet 3, .localGet 1, .i32GtU, .brIf 1,
            .i32Const 0x34800000, .localGet 2, .i32Const 2, .i32Shl, .i32Add]
            { locals := locs, globals := gls, mem := mem, stack := [] } =
            .ok .normal ⟨locs, gls, mem, [(0x34800000 : UInt32) + (locs 2 <<< 2)]⟩ := by
          simp [byteEvalInstrs, byteEvalInstr, hl1, hgt, boolToU32, h2m]
        obtain ⟨f1, _, h1⟩ := byteEvalInstrs_det_prefix hpre1 hb
        cases hld1 : mem.load32 ((0x34800000 : UInt32) + (locs 2 <<< 2)) with
        | none =>
          exact absurd h1 (byteEvalInstrs_load32_none_absurd (eff_add_zero _) hld1)
        | some did =>
          have hdidEq : mem.read32 ((0x34800000 : UInt32) + (locs 2 <<< 2)) = did := by
            unfold ByteMem.load32 at hld1; split at hld1 <;> cases hld1; rfl
          by_cases hdid0 : did = 0
          · have hdet : byteEvalInstrs env 15 (
                .i32Load 2 0 :: .localSet 4 :: .localGet 4 :: .i32Eqz ::
                .ifElse .empty [.i32Const 0, .ret] [] ::
                [.localGet 4, .call Generated.Vertical.FuncId.chk_decl_addr, .i32Const 4, .i32Add, .i32Load 2 0, .localSet 5,
                 .localGet 5, .localGet 0, .i32Eq, .ifElse .empty [.localGet 4, .ret] [],
                 .localGet 2, .i32Const 1, .i32Add, .localGet 1, .i32And, .localSet 2,
                 .localGet 3, .i32Const 1, .i32Add, .localSet 3, .br 0])
                { locals := locs, globals := gls, mem := mem, stack := [(0x34800000 : UInt32) + (locs 2 <<< 2)] } =
                .ok .ret { locals := setAt locs 4 0, globals := gls, mem := mem, stack := [0] } := by
              simp [byteEvalInstrs, byteEvalInstr, eff_add_zero, hld1, hdid0, setAt, boolToU32]
            obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hdet h1
            cases h
            rw [hrem]; simp [parEnvFindProbe, hdidEq, hdid0]
          · have hdidF : (did == 0) = false := beq_false_of_ne hdid0
            let locs4 := setAt locs 4 did
            have hpre2 : byteEvalInstrs env 15 [
                .i32Load 2 0, .localSet 4, .localGet 4, .i32Eqz,
                .ifElse .empty [.i32Const 0, .ret] [], .localGet 4]
                { locals := locs, globals := gls, mem := mem, stack := [(0x34800000 : UInt32) + (locs 2 <<< 2)] } =
                .ok .normal { locals := locs4, globals := gls, mem := mem, stack := [did] } := by
              simp [byteEvalInstrs, byteEvalInstr, eff_add_zero, hld1, locs4, setAt, hdidF, boolToU32]
            obtain ⟨f2, _, h2⟩ := byteEvalInstrs_det_prefix hpre2 h1
            obtain ⟨f3, st222, _, hc222, h3⟩ := byteEvalInstrs_call_cons_elim h2
            obtain ⟨_, _, spec222, body222, _, _, _, res222, _, _, henv', hdec', hpop', _, hev222, ht222, hst222⟩ :=
              byteEvalInstr_call_elim hc222
            dsimp only [Generated.Vertical.FuncId.chk_decl_addr] at henv'
            rw [henv222] at henv'; cases henv'
            rw [decode_par_chk_decl_addr] at hdec'; cases hdec'
            simp only [popArgs, List.nil_append] at hpop'; cases hpop'
            obtain ⟨rfl, hs222, hg222, hm222⟩ := eval_par_chk_decl_addr hev222
            rw [hs222] at ht222; simp only [takeResults, Option.some.injEq] at ht222; subst ht222
            rw [hst222, hg222, hm222] at h3
            have hpre3 : byteEvalInstrs env 10 [.i32Const 4, .i32Add]
                ⟨locs4, gls, mem, [(0x32800000 : UInt32) + (did <<< 6)]⟩ =
                .ok .normal ⟨locs4, gls, mem, [((0x32800000 : UInt32) + (did <<< 6)) + 4]⟩ := by
              simp [byteEvalInstrs, byteEvalInstr]
            obtain ⟨f4, _, h4⟩ := byteEvalInstrs_det_prefix hpre3 h3
            cases hld2 : mem.load32 (((0x32800000 : UInt32) + (did <<< 6)) + 4) with
            | none =>
              exact absurd h4 (byteEvalInstrs_load32_none_absurd (eff_add_zero _) hld2)
            | some dname =>
              have hdnameEq : mem.read32 (((0x32800000 : UInt32) + (did <<< 6)) + 4) = dname := by
                unfold ByteMem.load32 at hld2; split at hld2 <;> cases hld2; rfl
              by_cases hdn : dname = nm
              · have hdet : byteEvalInstrs env 20 [
                    .i32Load 2 0, .localSet 5, .localGet 5, .localGet 0, .i32Eq,
                    .ifElse .empty [.localGet 4, .ret] [],
                    .localGet 2, .i32Const 1, .i32Add, .localGet 1, .i32And, .localSet 2,
                    .localGet 3, .i32Const 1, .i32Add, .localSet 3, .br 0]
                    ⟨locs4, gls, mem, [((0x32800000 : UInt32) + (did <<< 6)) + 4]⟩ =
                    .ok .ret { locals := setAt locs4 5 dname, globals := gls, mem := mem, stack := [did] } := by
                  simp [byteEvalInstrs, byteEvalInstr, eff_add_zero, hld2, locs4, setAt, hl0, hdn, boolToU32]
                obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hdet h4
                cases h
                rw [hrem]
                simp [parEnvFindProbe, hdidEq, hdidF, hdnameEq, hdn]
              · have hdnF : (dname == nm) = false := beq_false_of_ne hdn
                let locsNext := setAt (setAt (setAt locs4 5 dname) 2 ((locs 2 + 1) &&& mask)) 3 (locs 3 + 1)
                have hdet : byteEvalInstrs env 35 [
                    .i32Load 2 0, .localSet 5, .localGet 5, .localGet 0, .i32Eq,
                    .ifElse .empty [.localGet 4, .ret] [],
                    .localGet 2, .i32Const 1, .i32Add, .localGet 1, .i32And, .localSet 2,
                    .localGet 3, .i32Const 1, .i32Add, .localSet 3, .br 0]
                    ⟨locs4, gls, mem, [((0x32800000 : UInt32) + (did <<< 6)) + 4]⟩ =
                    .ok (.br 0) { locals := locsNext, globals := gls, mem := mem, stack := [] } := by
                  simp [byteEvalInstrs, byteEvalInstr, eff_add_zero, hld2, locsNext, locs4, setAt,
                    hl0, hl1, hdnF, boolToU32]
                obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hdet h4
                have hloc3' : (locs 3 + 1).toNat = (locs 3).toNat + 1 := by
                  rw [UInt32.toNat_add]; have h1 : (1 : UInt32).toNat = 1 := rfl
                  rw [h1, Nat.mod_eq_of_lt (by omega)]
                have hih := ih locsNext c st'
                  (by simp [locsNext, locs4, setAt, hl0])
                  (by simp [locsNext, locs4, setAt, hl1])
                  (by simp [locsNext, setAt, hloc3']; omega)
                  h
                have hsub : mask.toNat + 1 - (locs 3 + 1).toNat = mask.toNat - (locs 3).toNat := by
                  rw [hloc3']; omega
                simp only [locsNext, setAt, beq_self_eq_true, show (2 == 3) = false by decide,
                  Bool.false_eq_true, ↓reduceIte, hsub] at hih
                rw [hrem]
                simp only [parEnvFindProbe, hdidEq, hdidF, hdnameEq, hdnF, Bool.false_eq_true, ↓reduceIte]
                exact hih

private theorem byteEvalInstrs_block_loop_const0_elim {env : ModuleEnv} {fuel : Nat}
    {body : List Instr} {st : ByteState} {cc : Control} {resSt : ByteState}
    (h : byteEvalInstrs env fuel [.block .empty [.loop .empty body], .i32Const 0] st = .ok cc resSt) :
    ∃ f cl stl,
      byteEvalInstr env f (.loop .empty body) st = .ok cl stl ∧
      ((cl = .br 0 ∧ cc = .normal ∧ resSt = { stl with stack := 0 :: stl.stack }) ∨
       (cl = .ret ∧ cc = .ret ∧ resSt = stl) ∨
       (cl = .normal ∧ cc = .normal ∧ resSt = { stl with stack := 0 :: stl.stack }) ∨
       (∃ d, cl = .br (d + 1) ∧ cc = .br d ∧ resSt = stl)) := by
  cases fuel with | zero => simp [byteEvalInstrs] at h | succ f1 =>
  cases f1 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f2 =>
  cases f2 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f3 =>
  simp only [byteEvalInstrs, byteEvalInstr] at h
  cases hlp : byteEvalInstr env f3 (.loop .empty body) st with
  | trap _ => rw [hlp] at h; cases h
  | ok cl stl =>
    rw [hlp] at h
    cases cl with
    | normal =>
      cases f3 with
      | zero => simp [byteEvalInstrs, byteEvalInstr] at h
      | succ _ =>
        simp only [byteEvalInstrs, byteEvalInstr] at h; cases h
        exact ⟨_, .normal, stl, hlp, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩
    | ret =>
      cases h
      exact ⟨f3, .ret, resSt, hlp, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    | br d =>
      cases d with
      | zero =>
        cases h
        exact ⟨f3, .br 0, stl, hlp, Or.inl ⟨rfl, rfl, rfl⟩⟩
      | succ d' =>
        cases h
        exact ⟨f3, .br (d' + 1), resSt, hlp, Or.inr (Or.inr (Or.inr ⟨d', rfl, rfl, rfl⟩))⟩

private theorem eval_env_find_pre2 {env : ModuleEnv} {locs1 gls : Nat → UInt32} {mem : ByteMem}
    {h mask : UInt32} (hl1 : locs1 1 = mask) :
    byteEvalInstrs env 8 [.localGet 1, .i32And, .localSet 2, .i32Const 0, .localSet 3]
      { locals := locs1, globals := gls, mem := mem, stack := [h] } =
      .ok .normal { locals := setAt (setAt locs1 2 (h &&& mask)) 3 0, globals := gls, mem := mem, stack := [] } := by
  simp only [byteEvalInstrs, byteEvalInstr, hl1]

/--
  **Real-Bytecode Discharge of `$env_find` (func 232, 123 bytes)** over `ByteMem`:
  Whenever `env` maps `232 ↦ rawBody_env_find`, `223 ↦ rawBody_chk_name_hash`,
  `222 ↦ rawBody_chk_decl_addr`, `1 < (gls 5).toNat ∨ gls 40 = 0xFFFF`, and `(gls 40).toNat < 2^32 - 1`,
  executing `.call Deep.FuncId.env_find` NEVER modifies globals or memory and returns
  `parEnvFindMem gls mem nm`!
-/
theorem eval_env_find_bytecode_sound {env : ModuleEnv}
    (henv222 : env 213 = some { numParams := 1, numResults := 1, rawBytes := Generated.Vertical.rawBody_chk_decl_addr })
    (henv223 : env 214 = some { numParams := 1, numResults := 1, rawBytes := Generated.Vertical.rawBody_chk_name_hash })
    (henv232 : env Deep.FuncId.env_find = some { numParams := 1, numResults := 1, rawBytes := Generated.Vertical.rawBody_env_find })
    {fuel : Nat} {locs gls : Nat → UInt32} {mem : ByteMem} {nm : UInt32}
    {rest : List UInt32} {ctrl : Control} {st' : ByteState}
    (hgInit : 1 < (gls 5).toNat ∨ gls 40 = 0xFFFF)
    (hmaskLt : (gls 40).toNat < 2 ^ 32 - 1)
    (hcall : byteEvalInstr env fuel (.call Deep.FuncId.env_find)
      { locals := locs, globals := gls, mem := mem, stack := nm :: rest } = .ok ctrl st') :
    ctrl = .normal ∧
    st' = { locals := locs, globals := gls, mem := mem, stack := parEnvFindMem gls mem nm :: rest } := by
  obtain ⟨rfl, fsub, spec, body, _, _, cc, resSt, rv, _, henv, hdec, hpop, hcc, hev, htake, hstEq⟩ :=
    byteEvalInstr_call_elim hcall
  rw [henv232] at henv; cases henv
  rw [decode_par_env_find] at hdec; cases hdec
  simp only [popArgs, List.nil_append] at hpop; cases hpop
  by_cases hle1 : gls 5 ≤ 1
  · have hdet : byteEvalInstrs env 15 parEnvFindInstrs
        { locals := initLocals [nm], globals := gls, mem := mem, stack := [] } =
        .ok .ret { locals := initLocals [nm], globals := setAt gls 40 0xFFFF, mem := mem, stack := [0] } := by
      unfold parEnvFindInstrs
      simp [byteEvalInstrs, byteEvalInstr, hle1, boolToU32]
    obtain ⟨_, rfl⟩ := byteEvalInstrs_det hdet hev
    simp only [takeResults, Option.some.injEq] at htake; subst htake
    have hg40 : gls 40 = 0xFFFF := by
      rcases hgInit with hgt | h40
      · have : (gls 5).toNat ≤ 1 := hle1; omega
      · exact h40
    have hset : setAt gls 40 0xFFFF = gls := by
      funext i; unfold setAt
      by_cases hi : i = 40
      · subst hi; simp [hg40]
      · simp [beq_false_of_ne hi]
    rw [hstEq, hset]; unfold parEnvFindMem; simp [hle1]
  · let locs1 := setAt (initLocals [nm]) 1 (gls 40)
    have hpre1 : byteEvalInstrs env 18 [
        .globalGet 5, .i32Const 1, .i32LeU,
        .ifElse .empty [.i32Const 0xFFFF, .globalSet 40, .i32Const 0, .ret] [],
        .globalGet 40, .localSet 1, .localGet 0]
        { locals := initLocals [nm], globals := gls, mem := mem, stack := [] } =
        .ok .normal { locals := locs1, globals := gls, mem := mem, stack := [nm] } := by
      simp [byteEvalInstrs, byteEvalInstr, hle1, boolToU32, locs1, setAt, initLocals, List.getD]
    obtain ⟨f1, _, h1⟩ := byteEvalInstrs_det_prefix hpre1 hev
    obtain ⟨f2, st223, _, hc223, h2⟩ := byteEvalInstrs_call_cons_elim h1
    obtain ⟨_, _, spec223, body223, _, _, _, res223, _, _, henv', hdec', hpop', _, hev223, ht223, hst223⟩ :=
      byteEvalInstr_call_elim hc223
    dsimp only [Generated.Vertical.FuncId.chk_name_hash] at henv'
    rw [henv223] at henv'; cases henv'
    rw [decode_par_chk_name_hash] at hdec'; cases hdec'
    simp only [popArgs, List.nil_append] at hpop'; cases hpop'
    obtain ⟨rfl, hs223, hg223, hm223⟩ := eval_par_chk_name_hash hev223
    rw [hs223] at ht223; simp only [takeResults, Option.some.injEq] at ht223; subst ht223
    rw [hst223, hg223, hm223] at h2
    let locs3 := setAt (setAt locs1 2 (parChkNameHash mem nm &&& gls 40)) 3 0
    have hpre2 : byteEvalInstrs env 8 [
        .localGet 1, .i32And, .localSet 2, .i32Const 0, .localSet 3]
        { locals := locs1, globals := gls, mem := mem, stack := [parChkNameHash mem nm] } =
        .ok .normal { locals := locs3, globals := gls, mem := mem, stack := [] } :=
      eval_env_find_pre2 (by simp [locs1, setAt])
    obtain ⟨f3, _, h3⟩ := byteEvalInstrs_det_prefix hpre2 h2
    obtain ⟨f6, cl, stl, hlp, hres⟩ := byteEvalInstrs_block_loop_const0_elim h3
    have hloop := eval_par_env_find_loop henv222 gls mem nm (gls 40) hmaskLt f6 locs3 cl stl
      (by simp [locs3, locs1, setAt, initLocals, List.getD])
      (by simp [locs3, locs1, setAt])
      (by simp [locs3, setAt])
      hlp
    obtain ⟨hgl, hml, hcase⟩ := hloop
    have hloc2 : locs3 2 = parChkNameHash mem nm &&& gls 40 := by simp [locs3, setAt]
    have hloc3 : (locs3 3).toNat = 0 := by simp [locs3, setAt]
    rw [hloc2, hloc3, Nat.sub_zero] at hcase
    rcases hcase with ⟨rfl, hstkl, hpr0⟩ | ⟨rfl, hstkl⟩
    · rcases hres with ⟨_, _, rfl⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨_, hc, _⟩
      · simp only [hstkl, takeResults, Option.some.injEq] at htake; subst htake
        rw [hstEq, hgl, hml]; unfold parEnvFindMem; simp [hle1, hpr0]
      · cases hc
      · cases hc
      · cases hc
    · rcases hres with ⟨hc, _⟩ | ⟨_, _, rfl⟩ | ⟨hc, _⟩ | ⟨_, hc, _⟩
      · cases hc
      · rw [hstkl] at htake; simp only [takeResults, Option.some.injEq] at htake; subst htake
        rw [hstEq, hgl, hml]; unfold parEnvFindMem; simp [hle1]
      · cases hc
      · cases hc


end Proofs.ParAcyclicity
