/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualGuestRealAlgebraModule
public import LeanPool.C179Clock.C179Cover.ActualGuestRealCommutant

/-! Appendix E: Actual Guest Real Full Span. -/

@[expose] public section
namespace C179Cover

open Matrix Set UpperHalfPlane Module A62U5.Deck
open scoped MatrixGroups UpperHalfPlane C179Cover
noncomputable section

theorem actual_guest_real_module_end_scalar
    (Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    {D : ℝ} (hD : DiamLe Λ D) (f : Module.End (actualGuestRealAlgebra Λ) CoverVector) :
    ∃ r : ℝ, ∀ z : CoverVector, f z = r • z := by
  let L : Module.End ℝ CoverVector := {
    toFun := f
    map_add' := f.map_add
    map_smul' := by
      intro r z
      change f (r • z) = r • f z
      have hScal (x : CoverVector) :
          actualGuestRealAction Λ (algebraMap ℝ (actualGuestRealAlgebra Λ) r) x =
            r • x := by
        rw [(actualGuestRealAction Λ).commutes r, Module.algebraMap_end_apply]
      have hAct : f (actualGuestRealAction Λ (algebraMap ℝ (actualGuestRealAlgebra Λ) r) z) =
          actualGuestRealAction Λ (algebraMap ℝ (actualGuestRealAlgebra Λ) r) (f z) :=
        f.map_smul (algebraMap ℝ (actualGuestRealAlgebra Λ) r) z
      simpa only [hScal] using hAct
  }
  let M : CoverMatrix := LinearMap.toMatrixAlgEquiv' L
  have hM (z : CoverVector) : M.mulVec z = f z := by
    calc
      _ = Matrix.toLinAlgEquiv' M z := (Matrix.toLinAlgEquiv'_apply M z).symm
      _ = L z := congrArg (fun H : Module.End ℝ CoverVector => H z)
        (Matrix.toLinAlgEquiv'_toMatrixAlgEquiv' L)
      _ = _ := rfl
  have hComm (g : Λ) :
      M * actualDeckMatrix (g : PGL(2, ℝ)) = actualDeckMatrix (g : PGL(2, ℝ)) * M := by
    apply matrix_ext_on_future_ports
    intro v
    simp only [← Matrix.mulVec_mulVec, hM]
    let a := actualGuestRealDeck Λ g
    have hv : f (actualGuestRealAction Λ a (futurePort v)) =
        actualGuestRealAction Λ a (f (futurePort v)) := f.map_smul a (futurePort v)
    have hd (z : CoverVector) : actualGuestRealAction Λ a z =
        (actualDeckMatrix (g : PGL(2, ℝ))).mulVec z :=
      Matrix.toLinAlgEquiv'_apply (actualDeckMatrix (g : PGL(2, ℝ))) z
    simpa only [hd] using hv
  obtain ⟨r, hr⟩ := actual_guest_real_commuting_matrix_scalar Λ hD M hComm
  refine ⟨r, ?_⟩
  intro z
  rw [← hM z, hr, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem actual_guest_real_algebra_contains_matrix
    (Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    {D : ℝ} (hD : DiamLe Λ D) (T : CoverMatrix) :
    T ∈ actualGuestRealAlgebra Λ := by
  classical
  let _ : IsSimpleModule (actualGuestRealAlgebra Λ) CoverVector :=
    actual_guest_real_algebra_simple Λ hD
  let L : Module.End ℝ CoverVector := Matrix.toLinAlgEquiv' T
  let Q : Module.End (Module.End (actualGuestRealAlgebra Λ) CoverVector) CoverVector := {
    toFun := L
    map_add' := L.map_add
    map_smul' := by
      intro ψ z
      change L (ψ z) = ψ (L z)
      obtain ⟨r, hr⟩ := actual_guest_real_module_end_scalar Λ hD ψ
      rw [hr z, hr (L z)]
      exact L.map_smul r z
  }
  have hEval (z : CoverVector) : Q z = T.mulVec z := Matrix.toLinAlgEquiv'_apply T z
  let S : Finset CoverVector :=
    Finset.univ.image (fun j : Fin 3 => Pi.single j (1 : ℝ))
  obtain ⟨a, ha⟩ := jacobson_density (R := actualGuestRealAlgebra Λ) (M := CoverVector) Q S
  have hMat : (a : CoverMatrix) = T := by
    apply Matrix.ext
    intro i j
    have hmem : Pi.single j (1 : ℝ) ∈ S :=
      Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩
    have hh := ha (Pi.single j 1) hmem
    change Q (Pi.single j 1) = actualGuestRealAction Λ a (Pi.single j 1) at hh
    have hAct (z : CoverVector) : actualGuestRealAction Λ a z = (a : CoverMatrix).mulVec z :=
      Matrix.toLinAlgEquiv'_apply (a : CoverMatrix) z
    rw [hEval, hAct, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hh
    exact congrFun hh.symm i
  exact hMat ▸ a.property

theorem original_guest_real_deck_matrix_span_eq_top
    (Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    {D : ℝ} (hD : DiamLe Λ D) :
    Submodule.span ℝ (Set.range (fun g : Λ => actualDeckMatrix (g : PGL(2, ℝ)))) = ⊤ := by
  rw [← actual_guest_real_algebra_toSubmodule]
  apply top_unique
  intro T _
  exact actual_guest_real_algebra_contains_matrix Λ hD T

end
end C179Cover
