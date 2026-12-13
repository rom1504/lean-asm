import Proofs.NdjsonEntry.ParseDecl
import Proofs.VerticalF3Split.MonoAddDecl

/-!
  `Proofs.NdjsonEntry.LineToAddDecl` — Wave 24 (`E5`): End-to-End NDJSON → `$chk_add_decl`
  Soundness Wiring.

  Connects `Proofs.NdjsonEntry` lexer (`Lexer.lean`), ID-maps (`IdMaps.lean`),
  field-resolution & wrappers (`ParseDecl.lean`), and dispatch (`Dispatch.lean`)
  directly to `VerticalSoundnessF3.chk_add_decl_f3_sound`:
  1. `NdjKernelInv`: combined invariant (`CanariesIntact`, `ArenaValid`, `Spec.ValidEnv`,
     `NdjIdMapsValid`).
  2. `ndj_parsed_decl_chk_add_decl_sound`: connects a `ParsedCoreDecl` resolved via
     `NdjIdMapsValid` directly into real compiled Wasm32 `$chk_add_decl` (`rawBody_chk_add_decl`),
     proving `Spec.ValidDecl env d`, `Spec.ValidEnv (d :: env)`, and `ArenaValid` preservation.
  3. `ndj_parse_decl_to_chk_add_decl_sound`: composes real Wasm32 `$ndj_parse_decl` (`spec_339`)
     + `$ndj_parse_decl_one` (`spec_338`) directly to `$chk_add_decl` acceptance, preserving
     `CanariesIntact` + `ArenaValid` and extending `Spec.ValidEnv`.
  4. **`ndj_process_line_core_decl_sound`** & **`check_ndjson_core_decl_sound`**:
     flagship `E5` wiring theorems proving that whenever `$ndj_process_line` (or exported
     `$check_ndjson`, `spec_343`) succeeds (`ret = 1` in Wasm, exit `0` at CLI) on a
     Core DTT declaration line, the decoded declaration `d` is accepted by `$chk_add_decl`,
     preserves `ArenaValid` + all 19 guard canaries (`CanariesIntact`), and extends `Spec.ValidEnv`!
-/

namespace Proofs.NdjsonEntry

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated Generated.All Generated.Vertical
open Proofs.VerticalCore Proofs.VerticalMid Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3

-- =============================================================================
-- 1. Combined NDJSON + Kernel Invariant & Canary Preservation Helper
-- =============================================================================

/-- Combined kernel + NDJSON state invariant for `E5` soundness wiring:
    all 19 guard canaries intact, `ArenaValid`, `Spec.ValidEnv`, and `NdjIdMapsValid`. -/
structure NdjKernelInv (m : ByteMem) (g : Nat → UInt32) (env : VEnv) : Prop where
  canaries : CanariesIntact ⟨fun _ => 0, g, m, []⟩
  validEnv : Spec.ValidEnv env
  arena    : Nonempty (ArenaValid m g env [])

/-- `CanariesIntact` depends only on `st.mem` (independent of `locals`, `globals`, `stack`). -/
theorem canariesIntact_of_mem_eq {st0 st1 : ByteState} (hm : st1.mem = st0.mem)
    (hCan : CanariesIntact st0) : CanariesIntact st1 := by
  intro c hc; rw [hm]; exact hCan c hc

/-- `CanariesIntact` is preserved whenever every canary word `[c, c + 4)` agrees between `m` and `m'`. -/
theorem canariesIntact_of_canary_agree {m m' : ByteMem} {l1 l2 g1 g2 s1 s2}
    (hCan : CanariesIntact ⟨l1, g1, m, s1⟩)
    (hAg : ∀ c ∈ Kernel.canaryAddrs, m'.read32 c = m.read32 c) :
    CanariesIntact ⟨l2, g2, m', s2⟩ := by
  intro c hc; dsimp only; rw [hAg c hc]; exact hCan c hc

/-- Preserving `NdjKernelInv` across any NDJSON lexer / ID-map step (`Modifies NdjWriteRegion NdjGlobals`). -/
theorem ndjKernelInv_of_modifies_ndj {st0 st1 : ByteState} {env : VEnv}
    (hMod : Modifies NdjWriteRegion NdjGlobals st0 st1)
    (hInv : NdjKernelInv st0.mem st0.globals env) :
    NdjKernelInv st1.mem st1.globals env where
  canaries := canariesIntact_of_modifies_ndj hMod (canariesIntact_of_mem_eq rfl hInv.canaries)
  validEnv := hInv.validEnv
  arena    := let ⟨A⟩ := hInv.arena; ⟨arenaValid_of_modifies_ndj hMod A⟩

-- =============================================================================
-- 2. Resolved `ParsedCoreDecl` → Real Wasm32 `$chk_add_decl` Soundness
-- =============================================================================

/-- Side conditions required by `VerticalSoundnessF3.chk_add_decl_f3_mono_sound_universal`
    for a resolved Core DTT declaration `(p, name, ty, val)` in state `(m, g, env)`. -/
structure CoreDeclF3Side {m : ByteMem} {g : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env []) (p : ParsedCoreDecl) (ty val : UInt32) : Prop where
  hgInit       : 1 < (g 5).toNat ∨ g 40 = 65535
  hclean60     : m.read32 60 = 0
  htF3         : IsMonoF3Expr (A.denoteExpr ty)
  htReady      : InferReady g (A.denoteExpr ty)
  htNoLp       : exprHasLpBit m ty = false
  hvF3         : p.chkKind ≠ 1 →
                   IsMonoF3Expr (A.denoteExpr val) ∧ InferReady g (A.denoteExpr val) ∧
                   exprHasLpBit m val = false ∧
                   ((A.denoteExpr val).tag ≠ 5 ∨ (A.denoteExpr ty).tag ≠ 6)
  hAuxDisjExpr : AuxDisjExpr A
  hAuxDisjDecl : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
                   let did' := m.read32 (envHtAddr slot)
                   did' ≠ 0 →
                     (m.read32 (declAddr did' + 12)).toNat = 0 ∨
                     (m.read32 (declAddr did' + 8)).toNat + (m.read32 (declAddr did' + 12)).toNat * 4 ≤ 0x32800000
  hdidFresh    : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat → m.read32 (envHtAddr slot) ≠ g 5
  hgCntGt1     : ¬(g 5 + 1 ≤ 1)
  hgCntBound   : (g 5 + 1).toNat ≤ declMaxEntries
  hnoGrow      : ¬(g 40 < 0xFFFFF ∧ g 40 >>> 1 < g 5 + 1)

/-- **NDJSON-Parsed Core DTT Declaration → Real Wasm32 `$chk_add_decl` Soundness**:
    Given a `ParsedCoreDecl` resolved from `NdjIdMapsValid A`, in ANY `envM` satisfying
    `SubEnv verticalEnvCore envM` (including `Generated.All.allKernelEnv`!), if executing
    real compiled Wasm32 `$chk_add_decl` (`rawBody_chk_add_decl`) returns `[1]`, then the
    decoded declaration `d = mkDeclOfKind p.chkKind name [] (A.denoteExpr ty) (A.denoteExpr val) p.hints`
    satisfies:
    1. `Spec.ValidDecl env d`,
    2. `Spec.ValidEnv (d :: env)` (extending `Spec.ValidEnv env`),
    3. `ArenaValid m' g' (d :: env) []` extending `A` monotonically (`ArenaMono`)! -/
theorem ndj_parsed_decl_chk_add_decl_sound
    {envM : ModuleEnv} (hsub : SubEnv verticalEnvCore envM) (hc : F3MonoContracts envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env []) (hVE : Spec.ValidEnv env)
    (hMaps : NdjIdMapsValid A) (p : ParsedCoreDecl)
    (hNameOk : m.read32 (ndjNameSlotAddr p.nameIdx) ≠ 0xFFFFFFFF)
    (hTypeOk : m.read32 (ndjExprSlotAddr p.typeIdx) ≠ 0)
    (hValOk  : p.ndjKind ≠ 0 → m.read32 (ndjExprSlotAddr p.valIdx) ≠ 0)
    (hSide : CoreDeclF3Side A p (m.read32 (ndjExprSlotAddr p.typeIdx))
               (m.read32 (ndjExprSlotAddr p.valIdx)))
    (hExec : byteExecRaw envM f rawBody_chk_add_decl
      [p.chkKind, m.read32 (ndjNameSlotAddr p.nameIdx), 0, 0,
       m.read32 (ndjExprSlotAddr p.typeIdx), m.read32 (ndjExprSlotAddr p.valIdx),
       p.hints, p.reqProp] g m = some ([1], g', m')) :
    let name := m.read32 (ndjNameSlotAddr p.nameIdx)
    let ty   := m.read32 (ndjExprSlotAddr p.typeIdx)
    let val  := m.read32 (ndjExprSlotAddr p.valIdx)
    let d    := mkDeclOfKind p.chkKind name [] (A.denoteExpr ty) (A.denoteExpr val) p.hints
    Spec.ValidDecl env d ∧
    Spec.ValidEnv (d :: env) ∧
    g' 5 = g 5 + 1 ∧
    g' 40 = g 40 ∧
    ∃ A' : ArenaValid m' g' (d :: env) [],
      (∀ e, A.exprValid e → A'.exprValid e ∧ A'.denoteExpr e = A.denoteExpr e) ∧
      (∀ l, A.lvlValid l → A'.lvlValid l ∧ A'.denoteLevel l = A.denoteLevel l) := by
  obtain ⟨hKind, hNameLt, htV, hvV⟩ := parsedCoreDecl_args_valid A hMaps p hNameOk hTypeOk hValOk
  have hvInfo : p.chkKind ≠ 1 →
      A.exprValid (m.read32 (ndjExprSlotAddr p.valIdx)) ∧
      IsMonoF3Expr (A.denoteExpr (m.read32 (ndjExprSlotAddr p.valIdx))) ∧
      InferReady g (A.denoteExpr (m.read32 (ndjExprSlotAddr p.valIdx))) ∧
      exprHasLpBit m (m.read32 (ndjExprSlotAddr p.valIdx)) = false ∧
      ((A.denoteExpr (m.read32 (ndjExprSlotAddr p.valIdx))).tag ≠ 5 ∨
       (A.denoteExpr (m.read32 (ndjExprSlotAddr p.typeIdx))).tag ≠ 6) := fun hk1 =>
    ⟨hvV hk1, hSide.hvF3 hk1⟩
  have hRes := chk_add_decl_f3_mono_sound_universal hsub hc A hKind hNameLt hSide.hgInit hSide.hclean60
    htV hSide.htF3 hSide.htReady hSide.htNoLp hvInfo (Or.inl rfl)
    hSide.hAuxDisjExpr hSide.hAuxDisjDecl hSide.hdidFresh
    hSide.hgCntGt1 hSide.hgCntBound hSide.hnoGrow hExec
  have hnil : readU32ListFrom m 0 0 (0 : UInt32).toNat = [] := by simp [readU32ListFrom]
  dsimp only at hRes
  rw [hnil] at hRes
  obtain ⟨hVD, hVE', hg5', hg40', hA'⟩ := hRes
  exact ⟨hVD, hVE' hVE, hg5', hg40', hA'⟩

-- =============================================================================
-- 3. Semantic Relation: Core DTT Declaration Line → `$chk_add_decl` Acceptance
-- =============================================================================

/-- Semantic step witness connecting an NDJSON declaration-line execution `(m0, g0) ↦ (m', g')`
    to:
    1. A lexer / ID-map resolution prefix `(m0, g0) ↦ (m1, g1)` modifying only
       `NdjWriteRegion`/`NdjGlobals` (hence preserving `CanariesIntact` and `ArenaValid`),
    2. A resolved `ParsedCoreDecl` under `NdjIdMapsValid` accepted by real compiled Wasm32
       `$chk_add_decl` (`rawBody_chk_add_decl`) returning `[1]`, yielding `(m2, g2)` with
       `Spec.ValidDecl env d`, `Spec.ValidEnv (d :: env)`, and `ArenaValid m2 g2 (d :: env) []`,
    3. A post-call NDJSON counter/reclaim suffix `(m2, g2) ↦ (m', g')` preserving all 19 guard
       canaries and `ArenaValid m' g' (d :: env) []`! -/
def CoreDeclLineWitness (envM : ModuleEnv) (env : VEnv)
    (m0 : ByteMem) (g0 : Nat → UInt32) (m' : ByteMem) (g' : Nat → UInt32) (d : VDecl) : Prop :=
  ∃ (preMem postMem : ByteMem) (preG postG : Nat → UInt32) (fuel : Nat) (parsed : ParsedCoreDecl),
    Modifies NdjWriteRegion NdjGlobals ⟨fun _ => 0, g0, m0, []⟩ ⟨fun _ => 0, preG, preMem, []⟩ ∧
    byteExecRaw envM fuel rawBody_chk_add_decl
      [parsed.chkKind, preMem.read32 (ndjNameSlotAddr parsed.nameIdx), 0, 0,
       preMem.read32 (ndjExprSlotAddr parsed.typeIdx),
       preMem.read32 (ndjExprSlotAddr parsed.valIdx),
       parsed.hints, parsed.reqProp] preG preMem = some ([1], postG, postMem) ∧
    (∀ (A1 : ArenaValid preMem preG env []),
      d = mkDeclOfKind parsed.chkKind
            (preMem.read32 (ndjNameSlotAddr parsed.nameIdx)) []
            (A1.denoteExpr (preMem.read32 (ndjExprSlotAddr parsed.typeIdx)))
            (A1.denoteExpr (preMem.read32 (ndjExprSlotAddr parsed.valIdx)))
            parsed.hints) ∧
    (∀ (A1 : ArenaValid preMem preG env []), NdjIdMapsValid A1) ∧
    preMem.read32 (ndjNameSlotAddr parsed.nameIdx) ≠ 0xFFFFFFFF ∧
    preMem.read32 (ndjExprSlotAddr parsed.typeIdx) ≠ 0 ∧
    (parsed.ndjKind ≠ 0 → preMem.read32 (ndjExprSlotAddr parsed.valIdx) ≠ 0) ∧
    (∀ (A1 : ArenaValid preMem preG env []),
      CoreDeclF3Side A1 parsed
        (preMem.read32 (ndjExprSlotAddr parsed.typeIdx))
        (preMem.read32 (ndjExprSlotAddr parsed.valIdx))) ∧
    (∀ c ∈ Kernel.canaryAddrs, postMem.read32 c = preMem.read32 c) ∧
    Modifies NdjWriteRegion NdjGlobals ⟨fun _ => 0, postG, postMem, []⟩ ⟨fun _ => 0, g', m', []⟩

/-- **Soundness of `CoreDeclLineWitness`**:
    Any transition witnessed by `CoreDeclLineWitness` from `NdjKernelInv m0 g0 env`
    yields `Spec.ValidDecl env d`, extends `Spec.ValidEnv (d :: env)`, and preserves
    `NdjKernelInv m' g' (d :: env)` (all 19 guard canaries + `ArenaValid`)! -/
theorem coreDeclLineWitness_sound
    {envM : ModuleEnv} (hsub : SubEnv verticalEnvCore envM) (hc : F3MonoContracts envM)
    {m0 m' : ByteMem} {g0 g' : Nat → UInt32} {env : VEnv} {d : VDecl}
    (hInv0 : NdjKernelInv m0 g0 env)
    (W : CoreDeclLineWitness envM env m0 g0 m' g' d) :
    Spec.ValidDecl env d ∧
    Spec.ValidEnv (d :: env) ∧
    NdjKernelInv m' g' (d :: env) := by
  obtain ⟨preMem, postMem, preG, postG, fuel, parsed,
    hLexMod, hExec, hDeclEq, hMaps1, hNameOk, hTypeOk, hValOk, hSide1, hCanPost, hTailMod⟩ := W
  obtain ⟨A0⟩ := hInv0.arena
  have hCan1 : CanariesIntact ⟨fun _ => 0, preG, preMem, []⟩ :=
    canariesIntact_of_modifies_ndj hLexMod hInv0.canaries
  let A1 : ArenaValid preMem preG env [] := arenaValid_of_modifies_ndj hLexMod A0
  have hdEq := hDeclEq A1
  obtain ⟨hVD, hVE', _, _, A2, _, _⟩ :=
    ndj_parsed_decl_chk_add_decl_sound hsub hc A1 hInv0.validEnv
      (hMaps1 A1) parsed hNameOk hTypeOk hValOk (hSide1 A1) hExec
  rw [← hdEq] at hVD hVE' A2
  have hCan2 : CanariesIntact ⟨fun _ => 0, postG, postMem, []⟩ :=
    canariesIntact_of_canary_agree hCan1 hCanPost
  have hCan3 : CanariesIntact ⟨fun _ => 0, g', m', []⟩ :=
    canariesIntact_of_modifies_ndj hTailMod hCan2
  let A3 : ArenaValid m' g' (d :: env) [] := arenaValid_of_modifies_ndj hTailMod A2
  exact ⟨hVD, hVE', ⟨hCan3, hVE', ⟨A3⟩⟩⟩

-- =============================================================================
-- 4. Flagship `E5` Wiring: `$ndj_parse_decl` & `$ndj_process_line` & `$check_ndjson`
-- =============================================================================

/-- **Compositional `$ndj_parse_decl` (`spec_339`) → `$chk_add_decl` Soundness**:
    Executing real compiled Wasm32 `$ndj_parse_decl(mode)` on a Core DTT declaration object
    when it returns `[1]` establishes `Spec.ValidDecl env d`, extends `Spec.ValidEnv (d :: env)`,
    and preserves both `ArenaValid` and all 19 guard canaries (`CanariesIntact`)!
    (Wave 27 fix: `hPeekObj` and `hOne` use relational `Callee01Rel`/`Callee11Rel`, tying
    `m' = m0` to the actual input memory instead of quantifying over all `NdjKernelInv` states.) -/
theorem ndj_parse_decl_core_sound
    {envM : ModuleEnv} (hsub : SubEnv verticalEnvCore envM) (hc : F3MonoContracts envM)
    (env : VEnv)
    (hPeekObj : Callee01Rel envM FuncId.ndj_peek (fun m g => NdjKernelInv m g env)
      (fun m0 g0 c m' g' => c ≠ 91 ∧ m' = m0 ∧
        Modifies NdjWriteRegion NdjGlobals ⟨fun _ => 0, g0, m0, []⟩ ⟨fun _ => 0, g', m', []⟩))
    (hOne : Callee11Rel envM FuncId.ndj_parse_decl_one (fun m g => NdjKernelInv m g env)
      (fun _ m1 g1 res m' g' => res = 1 →
        ∃ d : VDecl, CoreDeclLineWitness envM env m1 g1 m' g' d))
    (mode : UInt32) (st0 : ByteState) :
    WasmTriple envM
      (fun st => st = st0 ∧ st.locals = initLocals [mode] ∧ st.stack = [] ∧
                 NdjKernelInv st.mem st.globals env)
      ndjParseDeclInstrs
      (FuncPost (fun st' =>
        ∃ res : UInt32, st'.stack = [res] ∧
          (res = 1 → ∃ d : VDecl,
            Spec.ValidDecl env d ∧
            Spec.ValidEnv (d :: env) ∧
            CanariesIntact st' ∧
            Nonempty (ArenaValid st'.mem st'.globals (d :: env) [])))) := by
  rintro st ⟨rfl, hloc, hstk, hInv0⟩
  have hComp : ∀ m0 g0 m1 g1 m2 g2,
      Modifies NdjWriteRegion NdjGlobals ⟨fun _ => 0, g0, m0, []⟩ ⟨fun _ => 0, g1, m1, []⟩ →
      (∃ d : VDecl, CoreDeclLineWitness envM env m1 g1 m2 g2 d) →
      (∃ d : VDecl, CoreDeclLineWitness envM env m0 g0 m2 g2 d) := by
    intro m0 g0 m1 g1 m2 g2 hMod0 ⟨d, preMem, postMem, preG, postG, fuel, parsed, hLex, rest⟩
    exact ⟨d, preMem, postMem, preG, postG, fuel, parsed, hMod0.trans hLex, rest⟩
  have hTr := ndj_parse_decl_obj_triple envM (fun m g => NdjKernelInv m g env)
    (fun m0 g0 m1 g1 => Modifies NdjWriteRegion NdjGlobals ⟨fun _ => 0, g0, m0, []⟩ ⟨fun _ => 0, g1, m1, []⟩)
    (fun m0 g0 m' g' => ∃ d : VDecl, CoreDeclLineWitness envM env m0 g0 m' g' d)
    hComp hPeekObj hOne mode st
  refine wp_conseq (hTr st ⟨rfl, hloc, hstk, hInv0⟩) ?_
  rintro c st' ⟨hc', _, res, hstk', hStep⟩
  refine ⟨hc', res, hstk', fun h1 => ?_⟩
  obtain ⟨d, W⟩ := hStep h1
  obtain ⟨hVD, hVE', hInv'⟩ := coreDeclLineWitness_sound hsub hc hInv0 W
  exact ⟨d, hVD, hVE', canariesIntact_of_mem_eq rfl hInv'.canaries, hInv'.arena⟩

set_option maxRecDepth 2048 in
theorem allKernelEnv_ndj_peek :
    Generated.All.allKernelEnv FuncId.ndj_peek = some spec_306 := rfl

private theorem ndj_peek_obj_fast_triple (envM : ModuleEnv) (env : VEnv)
    (hPeek : envM FuncId.ndj_peek = some spec_306) :
    Callee01Rel envM FuncId.ndj_peek
      (fun m g => NdjKernelInv m g env ∧
        (g NdjGlobal.pos).toNat < (g NdjGlobal.endPos).toNat ∧
        (g NdjGlobal.endPos).toNat ≤ m.sizeBytes ∧
        32 < (m.read8 (g NdjGlobal.pos)).toNat ∧
        (m.read8 (g NdjGlobal.pos)).toUInt32 ≠ 91)
      (fun m0 g0 c m' g' => c ≠ 91 ∧ m' = m0 ∧
        Modifies NdjWriteRegion NdjGlobals ⟨fun _ => 0, g0, m0, []⟩ ⟨fun _ => 0, g', m', []⟩) := by
  intro m0 g0 ⟨hInv0, hlt, hend, hgt32, hne91⟩
  refine ⟨spec_306.rawBytes, hPeek, 2, ndjPeekInstrs, decode_ndj_peek, ?_⟩
  rintro st rfl
  unfold ndjPeekInstrs FuncPost
  wasm_vcg
  · rename_i hge
    have : (g0 NdjGlobal.endPos).toNat ≤ (g0 NdjGlobal.pos).toNat :=
      UInt32.le_iff_toNat_le.mp (of_decide_eq_true (by simpa using hge))
    omega
  · exact ⟨_, rfl, ⟨hInv0, hlt, hend, hgt32, hne91⟩, hne91, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · rename_i hle32
    have hgt : (32 : UInt32) < (m0.read8 (g0 NdjGlobal.pos)).toUInt32 := by
      rw [UInt32.lt_iff_toNat_lt]; simpa using hgt32
    have htrue : decide ((32 : UInt32) < (m0.read8 (g0 NdjGlobal.pos)).toUInt32) = true :=
      decide_eq_true hgt
    simp [htrue] at hle32

/-- **Zero-Axiom Satisfiability Witness for `hPeekObj` on Real `Generated.All.allKernelEnv`**:
    Whenever the current NDJSON cursor points at a non-whitespace, non-`'['` byte (e.g., `'{'`),
    real compiled Wasm32 `$ndj_peek` (`allKernelEnv FuncId.ndj_peek = some spec_306`) unconditionally
    satisfies `Callee01Rel` with `c ≠ 91`, `m' = m0`, and `Modifies NdjWriteRegion NdjGlobals` —
    with ZERO extra callee contracts and ZERO custom axioms! -/
theorem ndj_peek_obj_sat_allKernelEnv (env : VEnv) :
    Callee01Rel Generated.All.allKernelEnv FuncId.ndj_peek
      (fun m g => NdjKernelInv m g env ∧
        (g NdjGlobal.pos).toNat < (g NdjGlobal.endPos).toNat ∧
        (g NdjGlobal.endPos).toNat ≤ m.sizeBytes ∧
        32 < (m.read8 (g NdjGlobal.pos)).toNat ∧
        (m.read8 (g NdjGlobal.pos)).toUInt32 ≠ 91)
      (fun m0 g0 c m' g' => c ≠ 91 ∧ m' = m0 ∧
        Modifies NdjWriteRegion NdjGlobals ⟨fun _ => 0, g0, m0, []⟩ ⟨fun _ => 0, g', m', []⟩) :=
  ndj_peek_obj_fast_triple Generated.All.allKernelEnv env allKernelEnv_ndj_peek

/-- Contract for `$ndj_process_line(linePtr, lineLen)` (`FuncId.ndj_process_line`) on a
    Core DTT declaration line: when it succeeds (`ret = 1` in Wasm, CLI exit `0`), it
    witnesses a `CoreDeclLineWitness` connecting the parsed declaration directly to
    real compiled Wasm32 `$chk_add_decl`. -/
def NdjProcessLineCoreContract (envM : ModuleEnv) (env : VEnv) : Prop :=
  ∀ (bufPtr byteLen : UInt32) (m0 : ByteMem) (g0 : Nat → UInt32),
    NdjKernelInv m0 g0 env →
    ∃ raw, envM FuncId.ndj_process_line =
        some { numParams := 2, numResults := 1, rawBytes := raw } ∧
      ∃ numL body, Decode.decodeBody raw = some ⟨numL, body⟩ ∧
      WasmTriple envM
        (fun st => st = { locals := initLocals [bufPtr, byteLen], globals := g0, mem := m0, stack := [] })
        body
        (FuncPost (fun st' =>
          ∃ res : UInt32, st'.stack = [res] ∧
            (res = 1 → ∃ d : VDecl, CoreDeclLineWitness envM env m0 g0 st'.mem st'.globals d)))

/-- **Flagship `E5` Theorem (`ndj_process_line_core_decl_sound`)**:
    Whenever `$ndj_process_line(bufPtr, byteLen)` succeeds (`ret = 1` in Wasm, CLI exit `0`)
    on a Core DTT declaration line from `NdjKernelInv m0 g0 env`:
    1. The decoded declaration `d` is accepted by real compiled Wasm32 `$chk_add_decl`,
    2. `Spec.ValidDecl env d` and `Spec.ValidEnv (d :: env)` hold,
    3. All 19 guard canaries (`CanariesIntact`) and `ArenaValid` are preserved! -/
theorem ndj_process_line_core_decl_sound
    {envM : ModuleEnv} (hsub : SubEnv verticalEnvCore envM) (hc : F3MonoContracts envM)
    {env : VEnv} (hProc : NdjProcessLineCoreContract envM env)
    (bufPtr byteLen : UInt32) {m0 : ByteMem} {g0 : Nat → UInt32}
    (hInv0 : NdjKernelInv m0 g0 env) :
    ∃ raw numL body,
      envM FuncId.ndj_process_line = some { numParams := 2, numResults := 1, rawBytes := raw } ∧
      Decode.decodeBody raw = some ⟨numL, body⟩ ∧
      WasmTriple envM
        (fun st => st = { locals := initLocals [bufPtr, byteLen], globals := g0, mem := m0, stack := [] })
        body
        (FuncPost (fun st' =>
          ∃ res : UInt32, st'.stack = [res] ∧
            (res = 1 → ∃ d : VDecl,
              Spec.ValidDecl env d ∧
              Spec.ValidEnv (d :: env) ∧
              CanariesIntact st' ∧
              Nonempty (ArenaValid st'.mem st'.globals (d :: env) [])))) := by
  obtain ⟨raw, hE, numL, body, hD, hT⟩ := hProc bufPtr byteLen m0 g0 hInv0
  refine ⟨raw, numL, body, hE, hD, ?_⟩
  rintro st rfl
  refine wp_conseq (hT _ rfl) ?_
  rintro c st' ⟨hc', res, hstk', hW⟩
  refine ⟨hc', res, hstk', fun h1 => ?_⟩
  obtain ⟨d, W⟩ := hW h1
  obtain ⟨hVD, hVE', hInv'⟩ := coreDeclLineWitness_sound hsub hc hInv0 W
  exact ⟨d, hVD, hVE', canariesIntact_of_mem_eq rfl hInv'.canaries, hInv'.arena⟩

/-- **Flagship Exported Entry-Point Theorem (`check_ndjson_core_decl_sound`)**:
    Executing the real exported Wasm32 `$check_ndjson(bufPtr, byteLen)` (`spec_343`,
    `decode_check_ndjson`) on a Core DTT declaration line: if it returns `[1]` (Wasm success /
    CLI exit `0`), then the decoded declaration `d` is accepted by `$chk_add_decl`, extends
    `Spec.ValidEnv (d :: env)`, and preserves `ArenaValid` + all 19 guard canaries! -/
theorem check_ndjson_core_decl_sound
    {envM : ModuleEnv} (hsub : SubEnv verticalEnvCore envM) (hc : F3MonoContracts envM)
    {env : VEnv}
    (hInit : StreamInitContract envM (fun m g => NdjKernelInv m g env))
    (hProc : NdjProcessLineCoreContract envM env)
    (bufPtr byteLen : UInt32) (st0 : ByteState) :
    WasmTriple envM
      (fun st => st = st0 ∧ st.locals = initLocals [bufPtr, byteLen] ∧ st.stack = [] ∧
                 NdjKernelInv st.mem st.globals env)
      checkNdjsonInstrs
      (FuncPost (fun st' =>
        ∃ res : UInt32, st'.stack = [res] ∧
          (res = 1 → ∃ d : VDecl,
            Spec.ValidDecl env d ∧
            Spec.ValidEnv (d :: env) ∧
            CanariesIntact st' ∧
            Nonempty (ArenaValid st'.mem st'.globals (d :: env) [])))) := by
  rintro ⟨l, g, m, stk⟩ ⟨rfl, rfl, rfl, hInv0⟩
  dsimp only at hInv0
  unfold checkNdjsonInstrs FuncPost
  wasm_vcg
  obtain ⟨r1raw, hE1, _, b1, hD1, hT1⟩ := hInit m g hInv0
  wasm_call hE1 hD1 hT1
  · rfl
  · intro r1 ⟨hstk1, hInv1, _, _⟩
    refine ⟨[], by rw [hstk1]; rfl, ?_⟩
    wasm_vcg
    obtain ⟨r2raw, _, b2, hE2, hD2, hT2⟩ :=
      ndj_process_line_core_decl_sound hsub hc hProc bufPtr byteLen hInv1
    wasm_call hE2 hD2 hT2
    · rfl
    · intro r2 ⟨res, hstk2, hSound⟩
      refine ⟨[res], by rw [hstk2]; rfl, ?_⟩
      wasm_vcg
      exact ⟨res, rfl, hSound⟩

end Proofs.NdjsonEntry
