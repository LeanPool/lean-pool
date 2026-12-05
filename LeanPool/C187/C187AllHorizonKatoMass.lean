/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187DiscountedNativeKhasminskii

/-! Global exponential growth for the literal continuous configuration occupation. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace C187.PassB

private theorem positive_exp_series {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal (Real.exp a) =
      ∑' n : ℕ, ENNReal.ofReal (a ^ n / (n.factorial : ℝ)) := by
  have hs := NormedSpace.expSeries_div_hasSum_exp a
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable,
    hs.tsum_eq, Real.exp_eq_exp_ℝ]

attribute [local irreducible] configBrownian in
/-- A native small discounted row gives all-horizon finiteness and exponential mass control. -/
theorem configBrownian_allHorizon_of_discounted_row {L : ℕ}
    (V : KatoConfiguration L → ℝ≥0∞) (hV : Measurable V) {r : ℝ} (hr : 0 ≤ r)
    (hrow : ∀ x : KatoConfiguration L, (∫⁻ s in Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-r * s)) * (∫⁻ y, V y ∂configFreeLaw x s.toNNReal)) ≤
        (2 : ℝ≥0∞)⁻¹)
    (T : ℝ) (hT : 0 ≤ T) (a : KatoConfiguration L) :
    (∀ᵐ ω ∂configBrownianMeasure L,
      (∫⁻ s in Icc 0 T, V (configBrownian a s.toNNReal ω)) ≠ ∞) ∧
    (∫⁻ ω, ENNReal.ofReal (Real.exp
      ((∫⁻ s in Icc 0 T, V (configBrownian a s.toNNReal ω)).toReal))
      ∂configBrownianMeasure L) ≤ 2 * ENNReal.ofReal (Real.exp (r * T)) := by
  let A (ω : BrownianConfigurationPaths L) :=
    ∫⁻ s in Icc 0 T, V (configBrownian a s.toNNReal ω)
  let E := ENNReal.ofReal (Real.exp (r * T))
  let q := (2 : ℝ≥0∞)⁻¹
  have hq : q ≠ ∞ := by norm_num [q]
  have hE : E ≠ ∞ := ENNReal.ofReal_ne_top
  have hA : Measurable A := measurable_configBrownianOccupation a T V hV
  have hm (n : ℕ) : (∫⁻ ω, A ω ^ n / (n.factorial : ℝ≥0∞) ∂configBrownianMeasure L) ≤ E * q ^ n :=
    (lintegral_configBrownianOccupation_normalized V hV n T a).le.trans
      (orderedOccupationMoment_le_discounted (fun s x => configFreeLaw x s.toNNReal)
        V hr hq hrow n T hT a)
  have hfirst : (∫⁻ ω, A ω ∂configBrownianMeasure L) ≤ E * q := by
    simpa only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] using hm 1
  have hfin : ∀ᵐ ω ∂configBrownianMeasure L, A ω ≠ ∞ :=
    (ae_lt_top hA (hfirst.trans_lt (ENNReal.mul_ne_top hE hq).lt_top).ne).mono fun _ h => h.ne
  refine ⟨hfin, ?_⟩
  change (∫⁻ ω, ENNReal.ofReal (Real.exp (A ω).toReal) ∂configBrownianMeasure L) ≤ 2 * E
  calc
    _ = ∫⁻ ω, ∑' n : ℕ, A ω ^ n / (n.factorial : ℝ≥0∞) ∂configBrownianMeasure L := by
      apply lintegral_congr_ae
      filter_upwards [hfin] with ω hω
      rw [positive_exp_series ENNReal.toReal_nonneg]
      apply tsum_congr
      intro n
      have hp : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
      rw [ENNReal.ofReal_div_of_pos hp, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hω, ENNReal.ofReal_natCast]
    _ = ∑' n : ℕ, ∫⁻ ω, A ω ^ n / (n.factorial : ℝ≥0∞) ∂configBrownianMeasure L :=
      lintegral_tsum fun n => ((hA.pow_const n).div_const _).aemeasurable
    _ ≤ ∑' n : ℕ, E * q ^ n := tsum_le_tsum hm
    _ = 2 * E := by rw [ENNReal.tsum_mul_left]; simp only [q, ENNReal.tsum_geometric_two,
        mul_comm E]

/-- At every coupling, the actual continuous configuration Brownian paths have a uniform
all-horizon exponential mass bound with the original global-Kato absolute pair occupation. -/
theorem continuousConfigBrownian_allHorizon_of_planarKato {L : ℕ} {w : KatoPlane → ℝ}
    (hw : Measurable w) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (c : ℝ) (hc : 0 ≤ c) :
    ∃ r > 0, ∀ T ≥ 0, ∀ a : KatoConfiguration L,
      (∀ᵐ ω ∂configBrownianMeasure L,
        (∫⁻ s in Icc 0 T, scaledAbsolutePairWeight w c
          (continuousConfigBrownian a s.toNNReal ω)) ≠ ∞) ∧
      (∫⁻ ω, ENNReal.ofReal (Real.exp
        ((∫⁻ s in Icc 0 T, scaledAbsolutePairWeight w c
          (continuousConfigBrownian a s.toNNReal ω)).toReal)) ∂configBrownianMeasure L) ≤
          2 * ENNReal.ofReal (Real.exp (r * T)) := by
  obtain ⟨r, hr, hrow⟩ := exists_scaledAbsolutePairWeight_discounted_row (L := L) hw hKato c hc
  refine ⟨r, hr, fun T hT a => ?_⟩
  let V : KatoConfiguration L → ℝ≥0∞ := scaledAbsolutePairWeight w c
  have hV : Measurable V := by
    have hu : Measurable (fun x : KatoConfiguration L => |pairPotential w x|) := by
      simpa only [Real.norm_eq_abs] using (measurable_pairPotential (L := L) hw).norm
    exact (hu.const_mul c).ennreal_ofReal
  have hb := configBrownian_allHorizon_of_discounted_row V hV hr.le hrow T hT a
  have heq := ae_continuousConfigBrownianOccupation_eq a T V
  refine ⟨?_, ?_⟩
  · filter_upwards [heq, hb.1] with ω hω hfin
    rw [show (∫⁻ s in Icc 0 T, scaledAbsolutePairWeight w c
      (continuousConfigBrownian a s.toNNReal ω)) = _ from hω]
    exact hfin
  · have hsame := lintegral_congr_ae (heq.mono fun _ h =>
      congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal (Real.exp z.toReal)) h)
    exact hsame.le.trans hb.2

end C187.PassB
