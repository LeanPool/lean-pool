/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173FrozenDriftFromFourthIncrement
public import LeanPool.C173.C173ActualShortTime
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The frozen cubic force error in the actual C173 additive-noise dynamics. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace C173

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- A Gibbs-started shifted path has an integrable squared frozen-drift error bounded
by a constant times the cube of the elapsed time. -/
theorem physical_frozenDrift_second_moment {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ι → ℝ≥0 → Ω → ℝ} (hW : ∀ i, IsPreBrownianReal (W i) μ)
    (g h : ι → ℝ) (K : ι → ι → ℝ) (hg : ∀ i, 0 < g i) {T : ℝ} (hT : 0 < T)
    (y : Ω → ℝ → ι → ℝ) (hStart : HasLaw (fun w => y w 0) (gibbsMeasure g h K T) μ)
    {H : ℝ}
    (hNoise : AEStronglyMeasurable (fun z : Ω × ℝ => additiveNoise W T z.1 z.2)
      (μ.prod (volume.restrict (Ioc 0 H))))
    (hState : ∀ t ∈ Icc 0 H, AEStronglyMeasurable (fun w => y w t + additiveNoise W T w t) μ)
    (hPath : ∀ᵐ w ∂μ, ContinuousOn (additiveNoise W T w) (Icc 0 H) ∧
      ∀ s ∈ Icc 0 H, ∀ i, HasDerivAt (fun v => y w v i)
        (Pathwise.drift K g h (y w s + additiveNoise W T w s) i) s)
    (hJoint : AEStronglyMeasurable
      (fun z : Ω × ℝ => quarticForce K g h (y z.1 z.2 + additiveNoise W T z.1 z.2))
      (μ.prod (volume.restrict (Ioc 0 H)))) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ H → b - a ≤ 1 →
      let X (t : ℝ) (w : Ω) := y w t + additiveNoise W T w t
      let R (w : Ω) := -(∫ t in a..b, quarticForce K g h (X t w))
      let B (w : Ω) := -quarticForce K g h (X a w)
      Integrable (fun w => ‖R w - (b - a) • B w‖ ^ 2) μ ∧
        (∫ w, ‖R w - (b - a) • B w‖ ^ 2 ∂μ) ≤ L * (b - a) ^ 3 := by
  apply physical_frozenDrift_second_moment_of_fourth_increments hW g h K hg hT y
    hStart hNoise hState hPath hJoint
  have hq4 : (1 : ℝ) ≤ 4 := by norm_num
  obtain ⟨M, hM, hForce⟩ :=
    gibbsBrownian_forceMoments_uniform hW g h K hg hT y hStart hq4 hNoise hState hPath
  let N := (Fintype.card ι : ℝ) * |Real.sqrt (2 * T)| ^ (4 : ℝ) *
    ∫ z, |z| ^ (4 : ℝ) ∂gaussianReal 0 1
  let D := (2 : ℝ) ^ (4 : ℝ) * (3 : ℝ) ^ ((4 : ℝ) - 1) * (N + M)
  have hN : 0 ≤ N := by
    dsimp [N]
    exact mul_nonneg (by positivity) (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro a b ha hab hb hsmall
  have hsub : Ioc a b ⊆ Ioc 0 H := fun _ hu => ⟨ha.trans_lt hu.1, hu.2.trans hb⟩
  have hFJ := hJoint.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono_set _ hsub))
  have hs := physical_stateAndDrift_increments hW T K g h y hPath hState
    ha hab hb hsmall hq4 hM hFJ hForce
  refine ⟨hs.1, ?_⟩
  have hexp : (4 : ℝ) / 2 = 2 := by norm_num
  simpa only [hexp, D, N] using hs.2.1

end C173
