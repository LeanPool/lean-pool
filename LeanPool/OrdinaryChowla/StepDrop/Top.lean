/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.StepDrop.Section
public import LeanPool.OrdinaryChowla.Adapted.Basis
public import LeanPool.OrdinaryChowla.Progressions.Geometry.CoordinateQuotientModel

/-! # A top quotient with a controlled adapted basis -/

@[expose] public section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration
open Module

namespace Chowla.StepDrop

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L (s + 1) d)

theorem top_model {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p) :
    ∃ (f : ℕ) (Q : RationalFilteredNilmanifold (L ⧸ D.filtration.layerIdeal (s + 1)) s f),
      Q.filtration = D.filtration.quotientTop ∧
      Q.lattice = D.lattice.map
        (D.filtration.quotientStepHom (D.filtration.layerIdeal (s + 1)) le_rfl) ∧
      Q.GeometryComplexityLE ((p + 3) ^ 11) ∧
      MatrixBound D Q (topProjection D.filtration).toLinearMap ((p + 3) ^ 11) ∧
      ∃ w : Fin f → ℕ, ∀ j, Q.filtration.layer j = Submodule.span ℚ (Q.basis '' {i | j ≤ w i}) := by
  classical
  obtain ⟨A⟩ := Chowla.Adapted.exists_control D hp hD
  let I := D.filtration.layerIdeal (s + 1)
  let S := {i | s + 1 ≤ A.weight i}
  have hspan : I.toSubmodule = Submodule.span ℚ (A.basis '' S) := A.layers (s + 1)
  let Q := D.filtration.coordinateQuotientModel A.basis A.weight A.layers I
    (t := s) le_rfl S hspan D.lattice A.grid A.grid_pos A.inner A.outer
  refine ⟨_, Q, rfl, rfl, ?_, ?_, quotientFinWeight A.weight S, ?_⟩
  · exact D.filtration.coordinateQuotientModel_geometry A.basis A.weight A.layers I
      (t := s) le_rfl S hspan D.lattice A.grid A.grid_pos A.inner A.outer
      (by positivity) (by simpa only [Fintype.card_fin] using A.geometry.1)
      A.geometry.2.1 A.bracket
  · intro i j
    change rationalLogHeight ((quotientFinBasis A.basis I S hspan).repr
      (I.toSubmodule.mkQ (D.basis i)) j) ≤ _
    rw [quotientFinBasis, Basis.repr_reindex_apply,
      supportedQuotientBasis_repr_mk A.basis I.toSubmodule S hspan]
    exact (A.backward_height i _).trans (pow_le_pow_right₀ (by linarith) (by decide))
  · exact D.filtration.quotientFinBasis_layers A.basis A.weight A.layers I le_rfl S hspan

end Chowla.StepDrop
