import Proofs.SubstRec.AppLamForall
import Proofs.SubstRec.LetMData

namespace Proofs.SubstRec

open Wasm Wasm.VCG Wasm.Hoare Spec Generated.All Generated.Vertical Proofs.VerticalCore

/-- **Flagship E1 Theorem (`$r2_inst_rev_closed_rec` 131 — Full Recursive Substitution)**:
    For ANY open or closed `VExpr` DAG `e` in `ArenaValid`, arbitrary depth `depth`,
    arbitrary closed argument array `args` of length `n`, and valid L2 Subst Cache at `epoch`,
    real compiled `spec_131` bytecode over `ByteMem` monotonically extends `ArenaValid`,
    preserves `SubstCacheValid`, and returns a valid node denoting
    `Spec.VExpr.instantiateRevClosed args depth.toNat (A.denoteExpr e)`. -/
theorem r2_inst_rev_closed_rec_triple
    (env : ModuleEnv) (envV : VEnv) (lctx : VLctx)
    (argsPtr n : UInt32) (args : List VExpr)
    (C : SubstCtorContract env envV lctx argsPtr n.toNat)
    (hEnv130 : env 130 = some spec_130)
    (hEnv131 : env 131 = some spec_131)
    (hRoDisj : argsPtr.toNat + n.toNat * 4 ≤ 0x38000000 ∨ 0x38010000 ≤ argsPtr.toNat)
    (epoch : UInt32) :
    ∀ (bound : Nat) {m g} (A : ArenaValid m g envV lctx) (e depth : UInt32),
      sizeOf (A.denoteExpr e) ≤ bound →
      depth.toNat + sizeOf (A.denoteExpr e) < 2 ^ 32 →
      C.inv A → ArgsValid A argsPtr n.toNat args →
      SubstCacheValid A epoch (fun ex d => VExpr.instantiateRevClosed args d ex) →
      A.exprValid e →
      WasmTriple env
        (fun st => st = ⟨initLocals [e, argsPtr, n, depth, epoch], g, m, []⟩)
        r2InstRevClosedRecInstrs
        (FuncPost (fun st' =>
          ∃ res, st'.stack = [res] ∧
          ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
            C.inv A' ∧ ArenaExt A A' ∧
            SubstCacheValid A' epoch (fun ex d => VExpr.instantiateRevClosed args d ex) ∧
            BufPreserved m st'.mem argsPtr n.toNat ∧
            A'.exprValid res ∧
            A'.denoteExpr res = VExpr.instantiateRevClosed args depth.toNat (A.denoteExpr e)))
  | 0, _, _, A, e, _, hBnd, _, _, _, _, _ => by
    exfalso; cases h : A.denoteExpr e <;> simp [h] at hBnd
  | bound + 1, m, g, A, e, depth, hBnd, hDepthBnd, hInv, hArgs, hSC, heV => by
    have ih := fun {m' g'} => r2_inst_rev_closed_rec_triple env envV lctx argsPtr n args C hEnv130 hEnv131 hRoDisj epoch bound (m := m') (g := g')
    rintro _ rfl
    apply wp_r2_inst_prefix C hEnv130 A e depth epoch hInv hArgs hSC heV
    intro loc hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl16 hTagNe0
    have hns := A.expr_node_spec e heV
    apply wp_block
    cases hDen : A.denoteExpr e with
    | bvar idx =>
      simp only [hDen] at hns; exact absurd hns.1 hTagNe0
    | fvar _ | sort _ | const _ _ | litNat _ _ _ | litStr _ =>
      simp only [hDen] at hns
      have hTagVal : m.read32 (exprAddr e) = 1 ∨ m.read32 (exprAddr e) = 2 ∨ m.read32 (exprAddr e) = 3 ∨
                     m.read32 (exprAddr e) = 8 ∨ m.read32 (exprAddr e) = 9 := by
        first
        | exact Or.inl hns.1
        | exact Or.inr (Or.inl hns.1)
        | exact Or.inr (Or.inr (Or.inl hns.1))
        | exact Or.inr (Or.inr (Or.inr (Or.inl hns.1)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr hns.1)))
      rw [← hDen]
      exact r2_inst_case_leaf C A e depth epoch loc hl0 hl6 hInv hSC heV hTagVal
        (by simp [VExpr.instantiateRevClosed, hDen])
    | app fnV argV =>
      rw [← hDen]
      exact r2_inst_case_app C hEnv130 hEnv131 hRoDisj A e depth epoch loc hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl16
        hDen hBnd hDepthBnd hInv hArgs hSC heV ih
    | lam nm tyV bdV bi =>
      rw [← hDen]
      exact r2_inst_case_lam C hEnv131 hRoDisj A e depth epoch loc hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl16
        hDen hBnd hDepthBnd hInv hArgs hSC heV ih
    | forallE nm tyV bdV bi =>
      rw [← hDen]
      exact r2_inst_case_forallE C hEnv131 hRoDisj A e depth epoch loc hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl16
        hDen hBnd hDepthBnd hInv hArgs hSC heV ih
    | letE nm tyV valV bdV =>
      rw [← hDen]
      exact r2_inst_case_letE C hEnv131 hRoDisj A e depth epoch loc hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl16
        hDen hBnd hDepthBnd hInv hArgs hSC heV ih
    | proj sn idx sV =>
      rw [← hDen]
      exact r2_inst_case_proj C hEnv131 hRoDisj A e depth epoch loc hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl16
        hDen hBnd hDepthBnd hInv hArgs hSC heV ih
    | mdata innV =>
      rw [← hDen]
      exact r2_inst_case_mdata C hEnv131 hRoDisj A e depth epoch loc hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl16
        hDen hBnd hDepthBnd hInv hArgs hSC heV ih

end Proofs.SubstRec
