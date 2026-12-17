/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import LeanPool.OrdinaryChowla.Progressions.Fourier.NiltestConjugateFrequency
public import LeanPool.OrdinaryChowla.Progressions.Estimates.CommonPositivePartitionRefinement
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.RankAdaptedNiltest
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.CommonVariableDimensionNiltests
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.NiltestOrbitOne

/-! # Maps and pullbacks for lowered covers -/

@[expose] public section
namespace OAI

section

namespace Erdos3.NilpotentLieBCHGroup

open scoped TensorProduct

theorem realificationMap_id_eq_changeStep {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s t : ℕ} (hs : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (ht : LieModule.lowerCentralSeries ℚ L L t = ⊥) :
    (realificationMap (hnil := hs) (hM := ht) (LieHom.id : L →ₗ⁅ℚ⁆ L) : _ → _) =
      (changeStep (realification_lowerCentralSeries_eq_bot hs)
        (realification_lowerCentralSeries_eq_bot ht) : _ → _) := by
  funext x
  apply ext
  exact realificationLieHom_id_apply x.coord

end Erdos3.NilpotentLieBCHGroup

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s t d : ℕ}
  (D : RationalFilteredNilmanifold L s d) (hst : s ≤ t)
  (Λ : Subgroup (D.raiseStep hst).filtration.Group) (N : ℕ) (hN : 0 < N)
  (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates D.basis Λ)
  (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid N)

/-- Map from the lowered cover to the underlying quotient space. -/
noncomputable def loweredCoverMap :
    (D.loweredCover hst Λ N hN hin hout).Space →
      ((D.raiseStep hst).withLattice Λ N hN hin hout).Space :=
  cosetMap (D.loweredCover hst Λ N hN hin hout).realLattice
    ((D.raiseStep hst).withLattice Λ N hN hin hout).realLattice
    (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := (D.raiseStep hst).filtration.lowerCentralSeries_eq_bot) (LieHom.id : L →ₗ⁅ℚ⁆ L))
    (realificationMap_subgroup (LieHom.id : L →ₗ⁅ℚ⁆ L) (D.lowerCoverLattice hst Λ) Λ
      (D.lowerCoverLattice_forward hst Λ))

theorem loweredCoverMap_mk (x : (D.loweredCover hst Λ N hN hin hout).RealGroup) :
    D.loweredCoverMap hst Λ N hN hin hout (QuotientGroup.mk x) =
      QuotientGroup.mk (changeStep D.filtration.realification.lowerCentralSeries_eq_bot
        (D.raiseStep hst).filtration.realification.lowerCentralSeries_eq_bot x) := by
  change QuotientGroup.mk (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
    (hM := (D.raiseStep hst).filtration.lowerCentralSeries_eq_bot) (LieHom.id : L →ₗ⁅ℚ⁆ L) x) = _
  rw [realificationMap_id_eq_changeStep]

theorem loweredCoverMap_surjective :
    Function.Surjective (D.loweredCoverMap hst Λ N hN hin hout) := by
  apply cosetMap_surjective
  rw [realificationMap_id_eq_changeStep]
  exact (changeStep _ _).surjective

section Metric

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem loweredCoverMap_lipschitz :
    letI := (D.loweredCover hst Λ N hN hin hout).metricSpace
    letI := ((D.raiseStep hst).withLattice Λ N hN hin hout).metricSpace
    LipschitzWith 1 (D.loweredCoverMap hst Λ N hN hin hout) := by
  let : FiniteDimensional ℝ (ℝ ⊗[ℚ] L) := (D.basis.baseChange ℝ).finiteDimensional_of_finite
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  let := rightMetricSpace (hnil :=
    (D.raiseStep hst).filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  let := rightMetricSpace_isIsometricSMul (hnil :=
    D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  let := rightMetricSpace_isIsometricSMul
    (hnil := (D.raiseStep hst).filtration.realification.lowerCentralSeries_eq_bot)
      (D.basis.baseChange ℝ)
  have hLip : LipschitzWith 1
      (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := (D.raiseStep hst).filtration.lowerCentralSeries_eq_bot) (LieHom.id :
          L →ₗ⁅ℚ⁆ L)) := by
    rw [realificationMap_id_eq_changeStep]
    exact lipschitz_changeStep (D.basis.baseChange ℝ) _ _
  exact lipschitz_cosetMap (D.loweredCover hst Λ N hN hin hout).realLattice
    ((D.raiseStep hst).withLattice Λ N hN hin hout).realLattice
    (D.loweredCover hst Λ N hN hin hout).realLattice_closed_discrete.1
    ((D.raiseStep hst).withLattice Λ N hN hin hout).realLattice_closed_discrete.1
    _ _ hLip

end Metric

theorem loweredCoverMap_orbit {σ : Type*} {w : σ → ℕ}
    (g : D.filtration.realification.PolynomialOrbit w) (x : σ → ℤ) :
    D.loweredCoverMap hst Λ N hN hin hout
      (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval w x g)) =
      QuotientGroup.mk ((D.raiseStep hst).filtration.realification.polynomialOrbitEval w x
        (D.raiseStepRealOrbit hst g)) := by
  rw [D.loweredCoverMap_mk]
  rfl

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {L Z : Type*} [LieRing L] [LieAlgebra ℚ L] {s t d : ℕ}
  (D : RationalFilteredNilmanifold L s d) (hst : s ≤ t)
  (Λ : Subgroup (D.raiseStep hst).filtration.Group) (N : ℕ) (hN : 0 < N)
  (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates D.basis Λ)
  (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid N)
  (v : ((D.raiseStep hst).withLattice Λ N hN hin hout).Space × Z → ℂ)

/-- Pull back a function on the product along the lowered cover in the first coordinate. -/
noncomputable def loweredCoverPullback : (D.loweredCover hst Λ N hN hin hout).Space × Z → ℂ :=
  fun y => v (D.loweredCoverMap hst Λ N hN hin hout y.1, y.2)

theorem loweredCoverPullback_mk (x : D.RealGroup) (z : Z) :
    D.loweredCoverPullback hst Λ N hN hin hout v (QuotientGroup.mk x, z) =
      v (QuotientGroup.mk (changeStep D.filtration.realification.lowerCentralSeries_eq_bot
        (D.raiseStep hst).filtration.realification.lowerCentralSeries_eq_bot x), z) := by
  unfold loweredCoverPullback
  rw [D.loweredCoverMap_mk]

theorem loweredCoverPullback_orbit {σ : Type*} {w : σ → ℕ}
    (g : D.filtration.realification.PolynomialOrbit w) (x : σ → ℤ) (z : Z) :
    D.loweredCoverPullback hst Λ N hN hin hout v
      (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval w x g), z) =
      v (QuotientGroup.mk ((D.raiseStep hst).filtration.realification.polynomialOrbitEval w x
        (D.raiseStepRealOrbit hst g)), z) := by
  unfold loweredCoverPullback
  rw [D.loweredCoverMap_orbit]

theorem loweredCoverPullback_bounds
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] [PseudoMetricSpace Z]
    {K : ℝ≥0}
    (hv : letI := ((D.raiseStep hst).withLattice Λ N hN hin hout).metricSpace; LipschitzWith K v)
    (hpositive : ∀ y, (v y).im = 0 ∧ 0 ≤ (v y).re ∧ (v y).re ≤ 1) :
    letI := (D.loweredCover hst Λ N hN hin hout).metricSpace
    LipschitzWith K (D.loweredCoverPullback hst Λ N hN hin hout v) ∧
      ∀ y, (D.loweredCoverPullback hst Λ N hN hin hout v y).im = 0 ∧
        0 ≤ (D.loweredCoverPullback hst Λ N hN hin hout v y).re ∧
        (D.loweredCoverPullback hst Λ N hN hin hout v y).re ≤ 1 := by
  let := (D.loweredCover hst Λ N hN hin hout).metricSpace
  let := ((D.raiseStep hst).withLattice Λ N hN hin hout).metricSpace
  have hm := ((D.loweredCoverMap_lipschitz hst Λ N hN hin hout).comp
    (LipschitzWith.prod_fst (β := Z))).prodMk
      (LipschitzWith.prod_snd (α := (D.loweredCover hst Λ N hN hin hout).Space))
  have hpair : LipschitzWith 1 (fun y : (D.loweredCover hst Λ N hN hin hout).Space × Z =>
      (D.loweredCoverMap hst Λ N hN hin hout y.1, y.2)) := by
    simpa only [mul_one, max_self, Function.comp_def] using hm
  refine ⟨?_, fun y => hpositive _⟩
  unfold loweredCoverPullback
  simpa only [mul_one, Function.comp_def] using hv.comp hpair

end Erdos3.RationalFilteredNilmanifold

end

end OAI
