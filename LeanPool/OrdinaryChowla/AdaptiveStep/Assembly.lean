/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.AdaptiveStep.Polynomial
public import LeanPool.OrdinaryChowla.StepDrop.Refilter

/-! # Assemble the model for the middle factor

A rational complexity bound on the embedding suffices. It is unnecessary
to put a second topology on the realified subgroup at this stage. -/

@[expose] public noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators
namespace Chowla.AdaptiveStep
open StepDrop

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L (s + 1) d)
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem assemble (T : D.Niltest wt) {H p : ℝ}
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    {e : ℕ} (E : RationalFilteredNilmanifold
      (D.filtration.gradedRefiltrationSubalgebra W) (s + 1) e)
    (hE : E.filtration = D.filtration.gradedRefiltration W)
    (hc : E.GeometryComplexityLE p)
    (hb : MatrixBound E D (inc D.filtration W).toLinearMap p)
    (hinv : ∀ z : D.RealGroup, z.coord ∈ piece D.filtration W (s + 1) →
      ∀ x : D.Space, T.observable (z • x) = T.observable x)
    (X b Z : PolyGroup D.filtration.realification)
    (κ : D.RealGroup) (hκ : κ ∈ D.realLattice)
    (houter : Outer D H p X Z)
    (h₀ : coefficients (coords D.filtration b) 0 = 0)
    (hpiece : ∀ α, coefficients (coords D.filtration b) α ∈
      piece D.filtration W (Finsupp.weight wt α))
    (he : X * b * Z * D.filtration.realification.adaptedConstantGroupHom wt κ = traj D T) :
    Nonempty (Refilter D T H p) := by
  obtain ⟨Y, hY⟩ := polynomial_lift D.filtration W E.filtration hE b h₀ hpiece
  refine ⟨{
    M := D.filtration.gradedRefiltrationSubalgebra W
    e := e
    E := E
    cost := hc
    φ := inc D.filtration W
    filtered := filtered D.filtration W E.filtration hE
    inj := realificationLieHom_incl_injective _
    embedding := hb
    invariant := ?_
    Y := Y
    X := X
    Z := Z
    κ := κ
    lattice := hκ
    outer := houter
    exactness := ?_ }⟩
  · intro z hz
    exact hinv (groupMap D E.filtration (inc D.filtration W) z)
      ((mem_layer D.filtration W E.filtration hE (s + 1) z.coord).mp hz)
  · rw [hY]
    exact he

end Chowla.AdaptiveStep
