/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.StepDrop.Through
public import LeanPool.OrdinaryChowla.StepDrop.Section
public import LeanPool.OrdinaryChowla.StepDrop.Transport
public import LeanPool.OrdinaryChowla.Freeze.Maps

/-! # Restriction of the observable to the intermediate group -/

@[expose] public section
noncomputable section
open OAI.Erdos3
open scoped TensorProduct NNReal

namespace Chowla.StepDrop

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d)
  (E : RationalFilteredNilmanifold M (s + 1) e)
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

/-- The observable is invariant under the highest layer of the realified filtration. -/
def TopInvariant (T : D.Niltest wt) (F : NilpotentLieFiltration M (s + 1))
    (φ : M →ₗ⁅ℚ⁆ L) : Prop :=
  ∀ z ∈ F.realification.subgroup (s + 1), ∀ x : D.Space,
    T.observable (groupMap D F φ z • x) = T.observable x

variable [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]

theorem frozen_test (T : D.Niltest wt) (Y : PolyGroup E.filtration.realification)
    (φ : M →ₗ⁅ℚ⁆ L) {p u : ℝ} (hu : 0 ≤ u)
    (hT : T.ComplexityLE p) (hE : E.GeometryComplexityLE p)
    (a r : D.RealGroup) (f : E.Space → D.Space)
    (hf : letI := E.metricSpace
          letI := D.metricSpace
          ∀ x y, dist (f x) (f y) ≤ Real.exp u * dist x y)
    (he : ∀ x, f (QuotientGroup.mk x) =
        QuotientGroup.mk (a * groupMap D E.filtration φ x * r)) :
    ∃ U : E.Niltest wt, U.ComplexityLE (p + u) ∧ traj E U = Y ∧
      ∀ x, U.observable (QuotientGroup.mk x) =
        T.observable (QuotientGroup.mk (a * groupMap D E.filtration φ x * r)) := by
  let K : ℝ≥0 := ⟨Real.exp u, (Real.exp_pos u).le⟩
  let U : E.Niltest wt := {
    orbit := (E.filtration.realification.polynomialOrbitCoordinates wt).symm Y
    observable := T.observable ∘ f
    normBound := T.normBound
    lipBound := T.lipBound * K
    norm_le := fun x => T.norm_le (f x)
    lipschitz := by
      let := E.metricSpace
      let := D.metricSpace
      exact T.lipschitz.comp (LipschitzWith.of_dist_le_mul hf)
  }
  refine ⟨U, ⟨hE.mono E (le_add_of_nonneg_right hu), ?_⟩, rfl, ?_⟩
  · apply (Real.log_le_iff_le_exp (by positivity)).mpr
    change 2 + (T.normBound : ℝ) + ((T.lipBound * K : ℝ≥0) : ℝ) ≤ _
    rw [NNReal.coe_mul, Real.exp_add]
    have h := Real.one_le_exp hu
    change 2 + (T.normBound : ℝ) + (T.lipBound : ℝ) * Real.exp u ≤ _
    linarith [mul_le_mul_of_nonneg_right (T.observable_budget hT) (Real.exp_pos u).le,
      mul_le_mul_of_nonneg_left h T.normBound.coe_nonneg]
  · intro x
    exact congrArg T.observable (he x)

theorem frozen_invariant (T : D.Niltest wt) (U : E.Niltest wt)
    (φ : M →ₗ⁅ℚ⁆ L) (hφ : Filtered E.filtration D.filtration φ.toLinearMap)
    (hinv : TopInvariant D T E.filtration φ) (a r : D.RealGroup)
    (ho : ∀ x, U.observable (QuotientGroup.mk x) =
      T.observable (QuotientGroup.mk (a * groupMap D E.filtration φ x * r))) :
    ∀ z ∈ E.filtration.realification.subgroup (s + 1), ∀ x : E.RealGroup,
      U.observable (QuotientGroup.mk (z * x)) = U.observable (QuotientGroup.mk x) := by
  intro z hz x
  have hcomm : Commute (groupMap D E.filtration φ z) a := by
    apply NilpotentLieBCHGroup.commute_of_lie_eq_zero
    have hz' : (groupMap D E.filtration φ z).coord ∈ D.filtration.realification.layer (s + 1) :=
      hφ.baseChange E.filtration D.filtration (s + 1) z.coord hz
    have ha : a.coord ∈ D.filtration.realification.layer 1 := by
      rw [D.filtration.realification.one_eq_top]
      exact Submodule.mem_top
    have hl := D.filtration.realification.lie_mem hz' ha
    rwa [D.filtration.realification.terminal, Submodule.mem_bot] at hl
  rw [ho, ho, map_mul, ← mul_assoc, hcomm.eq.symm, mul_assoc _ a, mul_assoc]
  exact hinv z hz (QuotientGroup.mk (a * groupMap D E.filtration φ x * r))

end Chowla.StepDrop
