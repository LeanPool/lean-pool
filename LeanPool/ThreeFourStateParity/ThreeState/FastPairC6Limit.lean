/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.FastPairC6CompactData

/-! # Normalized denominators and exact physical slow-center limits in C.6 -/

@[expose] public section

noncomputable section
open Matrix Set Filter Finset
open scoped Matrix.Norms.Operator Topology BigOperators

namespace C153.FastPairC6
open C153.BoundedLostMass C153.BoundedPhysical C153.FiniteSampleCH C153.ThreeStateC1
open C153.RegularFastSlow C153.RegularTwoState

theorem d₁_tendsto_atTop (m : ℕ → PhysicalThree) (K : ℝ)
    (h : ∀ᶠ k in atTop, PairHypotheses (m k) K) (hd₂ : Tendsto (fun k => d₂ (m k)) atTop atTop) :
    Tendsto (fun k => d₁ (m k)) atTop atTop :=
  tendsto_atTop_mono' atTop (h.mono fun _ hk => hk.order12) hd₂

theorem exit_ratio_real_limit (m : ℕ → PhysicalThree) (K : ℝ)
    (h : ∀ᶠ k in atTop, PairHypotheses (m k) K)
    (hd₂ : Tendsto (fun k => d₂ (m k)) atTop atTop) :
    Tendsto (fun k => fastExit (m k)/d₁ (m k)) atTop (𝓝 1) := by
  have hK : Tendsto (fun k => K/d₂ (m k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hd₂)
  have hb : ∀ᶠ k in atTop, 0 ≤ 1-fastExit (m k)/d₁ (m k) ∧
      1-fastExit (m k)/d₁ (m k) ≤ K/d₂ (m k) := by
    filter_upwards [h] with k hk
    obtain ⟨hl,hh,_⟩ := fastExit_deficit_bound (m k) K hk
    have hd : 0 < d₁ (m k) := hk.positive₂.trans_le hk.order12
    have he : (1:ℝ)-fastExit (m k)/d₁ (m k) = (d₁ (m k)-fastExit (m k))/d₁ (m k) := by
      rw [sub_div, div_self hd.ne']
    rw [he]
    refine ⟨div_nonneg hl hd.le, ?_⟩
    apply (div_le_iff₀ hd).2
    calc
      _ ≤ K*d₁ (m k)/d₂ (m k) := hh
      _ = _ := by ring
  have hh := squeeze_zero' (hb.mono fun _ hx => hx.1) (hb.mono fun _ hx => hx.2) hK
  simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub hh

theorem D_ratio_fast_diagonal_limit (m : ℕ → PhysicalThree) (K R : ℝ)
    (hR : 1 ≤ R) (h : ∀ᶠ k in atTop, PairHypotheses (m k) K)
    (hd₂ : Tendsto (fun k => d₂ (m k)) atTop atTop) (z : ℂ) (hz : z ∈ band R) :
    Tendsto (fun k => actualD (m k) z / (d₁ (m k) : ℂ)) atTop (𝓝 1) := by
  have hDA := (D_ratio_uniform m K R hR h hd₂).tendsto_at hz
  have hA : Tendsto (fun k => (fastExit (m k) : ℂ)/(d₁ (m k) : ℂ)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto 1).comp (exit_ratio_real_limit m K h hd₂)
  have hp := hDA.mul hA
  rw [one_mul] at hp
  apply hp.congr'
  filter_upwards [h,tendsto_atTop.1 hd₂ (2*K)] with k hk hlarge
  have hAₖ : (fastExit (m k) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (positive_fastExit (m k) K hk hlarge).ne'
  field_simp

theorem proper_D_eventually_nonzero (m : ℕ → PhysicalThree) (K R : ℝ)
    (hR : 1 ≤ R) (h : ∀ᶠ k in atTop, PairHypotheses (m k) K)
    (hd₂ : Tendsto (fun k => d₂ (m k)) atTop atTop) (z : ℂ) (hz : z ∈ band R) :
    ∀ᶠ k in atTop, (fastExit (m k) : ℂ) ≠ 0 ∧ actualD (m k) z ≠ 0 := by
  filter_upwards [h,tendsto_atTop.1 hd₂ (2*(1+R)*K)] with k hk hlarge
  have ha := positive_fastExit (m k) K hk (large_implies_basic (m k) K R hk.nonneg hR hlarge)
  have hD := D_norm_lower (m k) K R hk hR hlarge z hz
  exact ⟨Complex.ofReal_ne_zero.mpr ha.ne', norm_pos_iff.mp ((half_pos ha).trans_le hD)⟩

theorem bounded_over_divergent (f : ℕ → ℂ) (d : ℕ → ℝ) (B : ℝ)
    (hf : ∀ᶠ k in atTop, ‖f k‖ ≤ B) (hd : Tendsto d atTop atTop) :
    Tendsto (fun k => f k/(d k : ℂ)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun k => B/d k) atTop (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hd)
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hlim
  filter_upwards [hf, tendsto_atTop.1 hd 1] with k hk hdk
  have hpos : 0 < d k := (by norm_num : (0:ℝ) < 1).trans_le hdk
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right hk hpos.le

private theorem projected_divide (f D : ℕ → ℂ) (d : ℕ → ℝ) (F₀ : ℂ)
    (hD : Tendsto (fun k => D k / (d k : ℂ)) atTop (𝓝 1))
    (hf : Tendsto (fun k => f k / (d k : ℂ)) atTop (𝓝 F₀))
    (hd : Tendsto d atTop atTop) :
    Tendsto (fun k => f k/D k) atTop (𝓝 F₀) := by
  have h := hf.div hD one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [tendsto_atTop.1 hd 1] with k hk
  have hp : 0 < d k := (by norm_num : (0:ℝ) < 1).trans_le hk
  exact div_div_div_cancel_right₀ (Complex.ofReal_ne_zero.mpr hp.ne') _ _

theorem U_limit_of_extracted (m : ℕ → PhysicalThree) (K R : ℝ) (a : ChartCoeffs)
    (he : ExtractedLimits m a) (hR : 1 ≤ R) (h : ∀ᶠ k in atTop, PairHypotheses (m k) K)
    (hd₂ : Tendsto (fun k => d₂ (m k)) atTop atTop) (z : ℂ) (hz : z ∈ band R) (i : Fin 2) :
    Tendsto (fun k => physicalChartU (m k) z i) atTop (𝓝 (liftedU a z i)) :=
  projected_divide (fun k => actualU (m k) z i) (fun k => actualD (m k) z)
    (fun k => d₁ (m k)) _ (D_ratio_fast_diagonal_limit m K R hR h hd₂ z hz)
    (he.matrix z hz.1 i.succ 0) (d₁_tendsto_atTop m K h hd₂)

theorem V_limit_of_extracted (m : ℕ → PhysicalThree) (K R : ℝ) (a : ChartCoeffs)
    (he : ExtractedLimits m a) (hR : 1 ≤ R) (h : ∀ᶠ k in atTop, PairHypotheses (m k) K)
    (hd₂ : Tendsto (fun k => d₂ (m k)) atTop atTop) (z : ℂ) (hz : z ∈ band R) (j : Fin 2) :
    Tendsto (fun k => physicalChartV (m k) z j) atTop (𝓝 (liftedV a z j)) :=
  projected_divide (fun k => actualV (m k) z j) (fun k => actualD (m k) z)
    (fun k => d₁ (m k)) _ (D_ratio_fast_diagonal_limit m K R hR h hd₂ z hz)
    (he.matrix z hz.1 0 j.succ) (d₁_tendsto_atTop m K h hd₂)

theorem C_limit_of_extracted (m : ℕ → PhysicalThree) (K R : ℝ) (a : ChartCoeffs)
    (he : ExtractedLimits m a) (hR : 1 ≤ R) (h : ∀ᶠ k in atTop, PairHypotheses (m k) K)
    (hd₂ : Tendsto (fun k => d₂ (m k)) atTop atTop) (z : ℂ) (hz : z ∈ band R) (i j : Fin 2) :
    Tendsto (fun k => physicalChartC (m k) z i j) atTop (𝓝 (centerLimit a z i j)) := by
  have hDA := (D_ratio_uniform m K R hR h hd₂).tendsto_at hz
  have h₀ := (he.numerator z hz.1 i j).div hDA one_ne_zero
  rw [div_one] at h₀
  apply h₀.congr'
  filter_upwards [proper_D_eventually_nonzero m K R hR h hd₂ z hz] with k hk
  change centerNumerator (m k) z i j / (actualD (m k) z/(fastExit (m k) : ℂ)) =
    physicalChartC (m k) z i j
  rw [centerNumerator_factor (m k) z i j hk.2]
  exact mul_div_cancel_right₀ _ (div_ne_zero hk.2 hk.1)

/-- The normalized limiting rate from the second phase back to the first. -/
def eta (a : ChartCoeffs) : ℝ := (normalizedLimit a 1 0 1).re

theorem link_at_one (m : PhysicalThree) :
    m.tilted 1 0 1 = (unsignedRate m 0 1 : ℂ) := by
  rw [actual_offdiag_Laurent m (by decide : (0 : Fin 3) ≠ 1)]
  have hm : Finset.Icc (-1 : ℤ) 1 = {-1,0,1} := by decide
  norm_num [rateLaurent, hm, Finset.sum_insert, unsignedRate, Complex.ofReal_add]
  ring

theorem eta_limit (m : ℕ → PhysicalThree) (a : ChartCoeffs) (he : ExtractedLimits m a) :
    Tendsto (fun k => unsignedRate (m k) 0 1 / d₁ (m k)) atTop (𝓝 (eta a)) := by
  have hp := (Complex.continuous_re.tendsto _).comp (he.matrix 1 one_ne_zero 0 1)
  simpa only [Function.comp_def, eta, link_at_one,
    Complex.div_ofReal_re, Complex.ofReal_re] using hp

theorem eta_nonneg (m : ℕ → PhysicalThree) (K : ℝ) (a : ChartCoeffs) (he : ExtractedLimits m a)
    (h : ∀ᶠ k in atTop, PairHypotheses (m k) K) : 0 ≤ eta a :=
  le_of_tendsto_of_tendsto (tendsto_const_nhds (x := (0:ℝ))) (eta_limit m a he)
    (h.mono fun _ hk => div_nonneg (unsignedRate_nonneg _ _ _) (hk.positive₂.le.trans hk.order12))

theorem eta_le_one (m : ℕ → PhysicalThree) (K : ℝ) (a : ChartCoeffs) (he : ExtractedLimits m a)
    (h : ∀ᶠ k in atTop, PairHypotheses (m k) K) : eta a ≤ 1 := by
  apply le_of_tendsto (eta_limit m a he)
  filter_upwards [h] with k hk
  have hD : 0 < d₁ (m k) := hk.positive₂.trans_le hk.order12
  apply (div_le_iff₀ hD).2
  simpa only [one_mul] using
    (unsignedRate_le_diagonal (m k) (by decide : (0 : Fin 3) ≠ 1)).trans hk.order12

/-- The normalized slow block limit with only the first diagonal surviving. -/
def scaledSlowLimit (a : ChartCoeffs) (i j : Fin 2) : ℂ :=
  if i = 0 ∧ j = 0 then -(eta a : ℂ) else 0

theorem E_scaled_limit (m : ℕ → PhysicalThree) (K R : ℝ) (a : ChartCoeffs)
    (he : ExtractedLimits m a) (hR : 1 ≤ R) (h : ∀ᶠ k in atTop, PairHypotheses (m k) K)
    (hd₂ : Tendsto (fun k => d₂ (m k)) atTop atTop) (z : ℂ) (hz : z ∈ band R) (i j : Fin 2) :
    Tendsto (fun k => actualE (m k) z i j / (d₁ (m k) : ℂ)) atTop (𝓝 (scaledSlowLimit a i j)) := by
  have h₁ := d₁_tendsto_atTop m K h hd₂
  by_cases hdom : i = 0 ∧ j = 0
  · obtain ⟨rfl,rfl⟩ := hdom
    have hsmall := bounded_over_divergent (fun k => slowSelfAndThird (m k) z)
      (fun k => d₁ (m k)) ((2+R)*K)
        (h.mono fun k hk => slowSelfAndThird_norm (m k) K R hk hR z hz) h₁
    have hη := (Complex.continuous_ofReal.tendsto _).comp (eta_limit m a he)
    have hη' : Tendsto (fun k => (unsignedRate (m k) 0 1 : ℂ)/(d₁ (m k) : ℂ))
        atTop (𝓝 (eta a : ℂ)) := by
      simpa only [Function.comp_def, Complex.ofReal_div] using hη
    simpa only [slow11_large_piece, add_div, neg_div, scaledSlowLimit, and_self, ite_true, add_zero]
      using hη'.neg.add hsmall
  · have hs : ∀ᶠ k in atTop, ‖actualE (m k) z i j‖ ≤ 2*(1+R)*K :=
      h.mono fun k hk => E_off_dominant_bound (m k) K R hk hR z hz i j (not_and_or.mp hdom)
    simpa only [scaledSlowLimit, ite_eq_right hdom] using
      bounded_over_divergent (fun k => actualE (m k) z i j) (fun k => d₁ (m k)) _ hs h₁

end C153.FastPairC6
