/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173PhysicalStateMoments
public import LeanPool.C173.C173WeightedMomentInputs
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform force and state slice moments for the literal C173 additive-noise path. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace C173

variable {Ω ι τ E : Type*} [MeasurableSpace Ω] [Fintype ι] [NormedAddCommGroup E]

/-- The literal force is continuous in the finite state space. -/
theorem continuous_quarticForce (K : ι → ι → ℝ) (g h : ι → ℝ) :
    Continuous (quarticForce K g h) := by
  unfold quarticForce
  fun_prop

/-- The literal quartic force is bounded by a fixed multiple of the fourth-order norm envelope. -/
theorem quarticForce_growth (K : ι → ι → ℝ) (g h : ι → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ι → ℝ, ‖quarticForce K g h x‖ ≤ C * (1 + ‖x‖ ^ 2) ^ 2 := by
  obtain ⟨C, hC, hsub⟩ := quarticForce_sub_bound K g h
  let b := ‖quarticForce K g h 0‖
  refine ⟨C + b, add_nonneg hC (norm_nonneg _), fun x => ?_⟩
  let R := 1 + ‖x‖ ^ 2
  have hR1 : 1 ≤ R := by dsimp [R]; linarith [sq_nonneg ‖x‖]
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have hxR : ‖x‖ ≤ R := by dsimp [R]; nlinarith [sq_nonneg (‖x‖ - 1), sq_nonneg ‖x‖]
  have hdiff : ‖quarticForce K g h x - quarticForce K g h 0‖ ≤ C * R * ‖x‖ := by
    simpa only [R, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, sub_zero] using hsub x 0
  calc
    ‖quarticForce K g h x‖ ≤ ‖quarticForce K g h x - quarticForce K g h 0‖ + b := by
      conv_lhs => rw [← sub_add_cancel (quarticForce K g h x) (quarticForce K g h 0)]
      exact norm_add_le _ _
    _ ≤ C * R * ‖x‖ + b := add_le_add_left hdiff _
    _ ≤ C * R ^ 2 + b * R ^ 2 := by
      apply add_le_add
      · rw [pow_two, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hxR (mul_nonneg hC hR0)
      · exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hR1)
    _ = _ := (add_mul C b (R ^ 2)).symm

/-- A continuous function with fourth-order norm growth has uniform slice moments
when the state family has uniform squared-radius moments. -/
theorem uniform_normMoments_of_growth {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : τ → Ω → ι → ℝ} (hX : ∀ t, AEStronglyMeasurable (X t) μ)
    (hXm : UniformRadiusMoments μ X) {F : (ι → ℝ) → E} (hF : Continuous F)
    {C : ℝ} (hC : 0 ≤ C) (hFg : ∀ x, ‖F x‖ ≤ C * (1 + ‖x‖ ^ 2) ^ 2)
    {q : ℝ} (hq : 1 ≤ q) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t,
      Integrable (fun w => ‖F (X t w)‖ ^ q) μ ∧ (∫ w, ‖F (X t w)‖ ^ q ∂μ) ≤ M := by
  let p := 2 * q
  have hp : 1 ≤ p := by dsimp [p]; linarith
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  obtain ⟨M, hM, hMom⟩ := hXm p hp
  let B := (2 : ℝ) ^ p * (3 : ℝ) ^ (p - 1) * (1 + M)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨C ^ q * B, mul_nonneg (Real.rpow_nonneg hC _) hB, fun t => ?_⟩
  have hzero : Integrable (fun w : Ω => (∑ i : ι, (0 : ℝ) ^ 2) ^ p) μ := by
    simp [Real.zero_rpow hp0.ne']
  have hzero' : (∫ _ : Ω, (∑ i : ι, (0 : ℝ) ^ 2) ^ p ∂μ) ≤ 0 := by
    simp [Real.zero_rpow hp0.ne']
  have hzmeas : AEStronglyMeasurable (fun _ : Ω => (0 : ι → ℝ)) μ := aestronglyMeasurable_const
  obtain ⟨hi, hb⟩ := statePairWeight_rpow_moment hp (hX t) hzmeas (hMom t).1
    (by simpa only [Pi.zero_apply] using hzero) (hMom t).2
    (by simpa only [Pi.zero_apply] using hzero')
  let R (w : Ω) := 1 + ‖X t w‖ ^ 2
  have hri : Integrable (fun w => R w ^ p) μ := by
    simpa only [R, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using hi
  have hrb : (∫ w, R w ^ p ∂μ) ≤ B := by
    simpa only [R, B, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using hb
  have hR0 (w : Ω) : 0 ≤ R w := by dsimp [R]; positivity
  have hle (w : Ω) : ‖F (X t w)‖ ^ q ≤ C ^ q * R w ^ p := by
    calc
      _ ≤ (C * R w ^ 2) ^ q := Real.rpow_le_rpow (norm_nonneg _) (hFg (X t w)) hq0
      _ = _ := by
        rw [Real.mul_rpow hC (sq_nonneg _), ← Real.rpow_two (R w), ← Real.rpow_mul (hR0 w)]
  have hd : Integrable (fun w => C ^ q * R w ^ p) μ := hri.const_mul _
  have hm := ((Real.continuous_rpow_const hq0).comp continuous_norm).comp_aestronglyMeasurable
    (hF.comp_aestronglyMeasurable (hX t))
  have hf : Integrable (fun w => ‖F (X t w)‖ ^ q) μ := by
    refine hd.mono' hm (Filter.Eventually.of_forall (fun w => ?_))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hle w
  refine ⟨hf, (integral_mono hf hd hle).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hrb (Real.rpow_nonneg hC _)

/-- The state sup norm has all finite uniform slice moments. -/
theorem uniform_stateSupNorm_moments {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : τ → Ω → ι → ℝ} (hX : ∀ t, AEStronglyMeasurable (X t) μ)
    (hXm : UniformRadiusMoments μ X) {q : ℝ} (hq : 1 ≤ q) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t,
      Integrable (fun w => ‖X t w‖ ^ q) μ ∧ (∫ w, ‖X t w‖ ^ q ∂μ) ≤ M := by
  refine uniform_normMoments_of_growth hX hXm (F := id) continuous_id zero_le_one ?_ hq
  intro x
  simp only [id_eq, one_mul]
  rw [pow_two (1 + ‖x‖ ^ 2)]
  have hR : 1 ≤ 1 + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
  have hx : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1), sq_nonneg ‖x‖]
  exact hx.trans (le_mul_of_one_le_right (zero_le_one.trans hR) hR)

/-- The literal force has all finite uniform slice moments. -/
theorem uniform_quarticForce_moments {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : τ → Ω → ι → ℝ} (hX : ∀ t, AEStronglyMeasurable (X t) μ)
    (hXm : UniformRadiusMoments μ X) (K : ι → ι → ℝ) (g h : ι → ℝ)
    {q : ℝ} (hq : 1 ≤ q) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t,
      Integrable (fun w => ‖quarticForce K g h (X t w)‖ ^ q) μ ∧
        (∫ w, ‖quarticForce K g h (X t w)‖ ^ q ∂μ) ≤ M := by
  obtain ⟨C, hC, hg⟩ := quarticForce_growth K g h
  exact uniform_normMoments_of_growth hX hXm (continuous_quarticForce K g h) hC hg hq

/-- Squared-radius moments of the literal Gibbs-started path, indexed by its legal times. -/
theorem gibbsBrownian_uniformRadiusMoments {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ι → ℝ≥0 → Ω → ℝ} (hW : ∀ i, IsPreBrownianReal (W i) μ)
    (g h : ι → ℝ) (K : ι → ι → ℝ) (hg : ∀ i, 0 < g i) {T : ℝ} (hT : 0 < T)
    (y : Ω → ℝ → ι → ℝ) (hStart : HasLaw (fun w => y w 0) (gibbsMeasure g h K T) μ)
    {H : ℝ}
    (hNoise : AEStronglyMeasurable (fun z : Ω × ℝ => additiveNoise W T z.1 z.2)
      (μ.prod (volume.restrict (Ioc 0 H))))
    (hState : ∀ t ∈ Icc 0 H, AEStronglyMeasurable (fun w => y w t + additiveNoise W T w t) μ)
    (hPath : ∀ᵐ w ∂μ, ContinuousOn (additiveNoise W T w) (Icc 0 H) ∧
      ∀ s ∈ Icc 0 H, ∀ i, HasDerivAt (fun v => y w v i)
        (Pathwise.drift K g h (y w s + additiveNoise W T w s) i) s) :
    UniformRadiusMoments μ
      (fun (t : Icc (0 : ℝ) H) w => y w t + additiveNoise W T w t) := by
  intro p hp
  obtain ⟨M, hm⟩ := gibbsBrownian_stateEnergy_uniform hW g h K hg hT y hStart hp hNoise hState hPath
  exact ⟨max M 0, le_max_right _ _, fun t =>
    ⟨(hm t t.property).1, (hm t t.property).2.trans (le_max_left _ _)⟩⟩

/-- The Gibbs-started literal path has uniform force moments on its legal time interval. -/
theorem gibbsBrownian_forceMoments_uniform {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ι → ℝ≥0 → Ω → ℝ} (hW : ∀ i, IsPreBrownianReal (W i) μ)
    (g h : ι → ℝ) (K : ι → ι → ℝ) (hg : ∀ i, 0 < g i) {T : ℝ} (hT : 0 < T)
    (y : Ω → ℝ → ι → ℝ) (hStart : HasLaw (fun w => y w 0) (gibbsMeasure g h K T) μ)
    {H : ℝ} {q : ℝ} (hq : 1 ≤ q)
    (hNoise : AEStronglyMeasurable (fun z : Ω × ℝ => additiveNoise W T z.1 z.2)
      (μ.prod (volume.restrict (Ioc 0 H))))
    (hState : ∀ t ∈ Icc 0 H, AEStronglyMeasurable (fun w => y w t + additiveNoise W T w t) μ)
    (hPath : ∀ᵐ w ∂μ, ContinuousOn (additiveNoise W T w) (Icc 0 H) ∧
      ∀ s ∈ Icc 0 H, ∀ i, HasDerivAt (fun v => y w v i)
        (Pathwise.drift K g h (y w s + additiveNoise W T w s) i) s) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 H,
      Integrable (fun w => ‖quarticForce K g h (y w t + additiveNoise W T w t)‖ ^ q) μ ∧
        (∫ w, ‖quarticForce K g h (y w t + additiveNoise W T w t)‖ ^ q ∂μ) ≤ M := by
  have hXm := gibbsBrownian_uniformRadiusMoments hW g h K hg hT y hStart hNoise hState hPath
  obtain ⟨M, hM, hi⟩ := uniform_quarticForce_moments
    (fun t : Icc (0 : ℝ) H => hState t t.property) hXm K g h hq
  exact ⟨M, hM, fun t ht => hi ⟨t, ht⟩⟩

end C173
