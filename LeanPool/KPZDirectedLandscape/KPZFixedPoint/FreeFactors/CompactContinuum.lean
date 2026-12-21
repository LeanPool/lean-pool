/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.FreeFactors.RootFactors
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.FreeFactors.FactorLp
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.AiryHit.AiryVertical
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
A common positive vertical line gives Gaussian domination in the contour variable
and exponential decay on the output half-lines, including for negative hit times.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem packedFactors_vertical_bound (r : TASEP.Positive) {D X x z v t : ℝ}
    (hx : |x| ≤ X) :
    ‖mqrVerticalIntegrand r x z v D t‖ ≤
      Real.exp (r.val * D ^ 3 / 3 + X * D ^ 2 + (z - v) * D) /
        (2 * Real.pi) * Real.exp (-(r.val * D - X) * t ^ 2) := by
  rw [norm_mqrVerticalIntegrand]
  apply mul_le_mul
  · exact div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr (by gcongr; exact (le_abs_self x).trans hx)) (by positivity)
  · apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by linarith only [(neg_abs_le x).trans' (neg_le_neg hx)])
      (sq_nonneg t)
  · positivity
  · positivity

theorem packedFactors_uniform_airy_bound (r : TASEP.Positive) (X D : ℝ) (hD : 0 < D)
    (hdecay : X < r.val * D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x z v : ℝ, |x| ≤ X →
      |airyKernel r x z v| ≤ C * Real.exp (D * (z - v)) := by
  let G := fun t : ℝ => Real.exp (-(r.val * D - X) * t ^ 2)
  let A := Real.exp (r.val * D ^ 3 / 3 + X * D ^ 2) / (2 * Real.pi)
  have hG : Integrable G := integrable_exp_neg_mul_sq (sub_pos.mpr hdecay)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A * ∫ t, G t, mul_nonneg hA (integral_nonneg fun _ => Real.exp_nonneg _), ?_⟩
  intro x z v hx
  have he : 0 < r.val * D + x := by linarith only [hdecay, (neg_abs_le x).trans' (neg_le_neg hx)]
  have hi := integrable_mqrVerticalIntegrand r x z v D he
  rw [airyKernel, integral_mqrAiryIntegrand_eq_vertical r x z v D hD he]
  calc
    _ ≤ ‖∫ t, mqrVerticalIntegrand r x z v D t‖ := Complex.abs_re_le_norm _
    _ ≤ ∫ t, ‖mqrVerticalIntegrand r x z v D t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, (A * Real.exp (D * (z - v))) * G t := by
      apply integral_mono hi.norm (hG.const_mul _)
      intro t
      have hb := packedFactors_vertical_bound r (z := z) (v := v) (t := t) (D := D) hx
      refine hb.trans_eq ?_
      dsimp only [A, G]
      rw [Real.exp_add (r.val * D ^ 3 / 3 + X * D ^ 2), mul_div_right_comm,
        mul_comm D (z - v)]
    _ = _ := by rw [integral_const_mul]; ring

theorem packedFactors_airy_continuous (r : TASEP.Positive) :
    Continuous (fun p : HitPoint => airyKernel r p.1 p.2.1 p.2.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let X := |p.1| + 1
  let Z := |p.2.1 - p.2.2| + 1
  let D := (X + 1) / r.val
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hD : 0 < D := div_pos (by linarith only [hX]) r.property
  have hd : r.val * D = X + 1 := by dsimp [D]; field_simp [r.property.ne']
  have hdecay : X < r.val * D := by rw [hd]; linarith
  have hXp : |p.1| < X := by
    dsimp [X]
    linarith
  have hnX : ∀ᶠ q : HitPoint in 𝓝 p, |q.1| ≤ X :=
    (continuous_fst.abs.continuousAt.eventually_lt_const hXp).mono fun _ h => h.le
  have hnZ : ∀ᶠ q : HitPoint in 𝓝 p, |q.2.1 - q.2.2| ≤ Z :=
    ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd)).abs.continuousAt
      |>.eventually_le_const (show |p.2.1 - p.2.2| < Z by dsimp [Z]; linarith)
  let G := fun t : ℝ => Real.exp (r.val * D ^ 3 / 3 + X * D ^ 2 + Z * D) /
    (2 * Real.pi) * Real.exp (-(r.val * D - X) * t ^ 2)
  have hi : Integrable G := (integrable_exp_neg_mul_sq (sub_pos.mpr hdecay)).const_mul _
  have hcont (t : ℝ) :
      Continuous (fun q : HitPoint => mqrVerticalIntegrand r q.1 q.2.1 q.2.2 D t) := by
    unfold mqrVerticalIntegrand mqrContour
    fun_prop
  have hm (q : HitPoint) : AEStronglyMeasurable (mqrVerticalIntegrand r q.1 q.2.1 q.2.2 D) := by
    apply Continuous.aestronglyMeasurable
    unfold mqrVerticalIntegrand mqrContour
    fun_prop
  have hI : ContinuousAt (fun q : HitPoint => ∫ t, mqrVerticalIntegrand r q.1 q.2.1 q.2.2 D t) p
    := by
    refine continuousAt_of_dominated (Eventually.of_forall hm) ?_ hi
      (ae_of_all _ fun t => (hcont t).continuousAt)
    filter_upwards [hnX, hnZ] with q hqx hqz
    apply ae_of_all
    intro t
    refine (packedFactors_vertical_bound r hqx).trans ?_
    dsimp only [G]
    gcongr
    exact (le_abs_self _).trans hqz
  apply (Complex.continuous_re.continuousAt.comp hI).congr
  filter_upwards [hnX] with q hq
  have hcoef : 0 < r.val * D + q.1 := by linarith only [hdecay, (neg_abs_le q.1).trans' (neg_le_neg
    hq)]
  simp only [Function.comp_apply, airyKernel, integral_mqrAiryIntegrand_eq_vertical r q.1 q.2.1
    q.2.2 D hD hcoef]

theorem packedFactors_airy_sub_zero (r : TASEP.Positive) (x z v : ℝ) :
    airyKernel r x (z - v) 0 = airyKernel r x z v := by
  simp only [airyKernel, airyIntegrand, Complex.ofReal_sub, Complex.ofReal_zero, sub_zero]

theorem continuumFreeFactor_measurable {k m : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) (ξ : Fin m → ℝ) (z : ℝ) :
    Measurable (continuumFreeFactor h r ξ z) := by
  apply measurable_from_prod_countable_right
  intro i
  have hc : Continuous (fun v : ℝ => airyKernel r (ξ i + h.time 0) z v) :=
    (packedFactors_airy_continuous r).comp (continuous_const.prodMk (continuous_const.prodMk
      continuous_id))
  exact hc.measurable.div ((packedConjugatingWeight_measurable ξ).comp measurable_prodMk_left)

theorem continuumHittingFactor_measurable {k m : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) (ξ : Fin m → ℝ) (p : HitPoint) :
    Measurable (continuumHittingFactor h r ξ p) := by
  apply measurable_from_prod_countable_right
  intro i
  have hc : Continuous (fun u : ℝ => airyKernel r (-(ξ i + h.time 0) - p.2.1) p.2.2 u) :=
    (packedFactors_airy_continuous r).comp (continuous_const.prodMk (continuous_const.prodMk
      continuous_id))
  exact ((packedConjugatingWeight_measurable ξ).comp measurable_prodMk_left).mul hc.measurable

theorem packedFactors_continuum_bounds {k m : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) (ξ b : Fin m → ℝ) (R c : ℝ) (hR : 0 ≤ R) (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : HitPoint,
      |p.1| ≤ R → |p.2.1| ≤ R → |p.2.2| ≤ R →
      ∀ u ∈ Fredholm.thresholdSet b,
        |continuumFreeFactor h r ξ p.1 u| ≤ C * packedFactorsEnvelope b c u ∧
        |continuumHittingFactor h r ξ p u| ≤ C * packedFactorsEnvelope b c u := by
  let X := R + ∑ i, |ξ i + h.time 0|
  let Z := R + ∑ i, |b i|
  have hX : 0 ≤ X := by dsimp [X]; positivity
  let D := c + (X + 1) / r.val
  have hcd : c ≤ D := le_add_of_nonneg_right (div_nonneg (by positivity) r.property.le)
  have hD := hc.trans_le hcd
  have hd : r.val * D = r.val * c + X + 1 := by dsimp [D]; field_simp [r.property.ne']; ring
  have hpos := mul_pos r.property hc
  obtain ⟨A, hA, hA'⟩ := packedFactors_uniform_airy_bound r X D hD (by linarith only [hd, hpos])
  refine ⟨A * Real.exp (D * Z), by positivity, ?_⟩
  intro p hp hS hβ u hu
  have hx : |ξ u.1 + h.time 0| ≤ ∑ i, |ξ i + h.time 0| :=
    Finset.single_le_sum (fun i _ => abs_nonneg (ξ i + h.time 0)) (Finset.mem_univ u.1)
  have hxF : |ξ u.1 + h.time 0| ≤ X := hx.trans (le_add_of_nonneg_left hR)
  have hxB : |-(ξ u.1 + h.time 0) - p.2.1| ≤ X := by
    calc
      _ ≤ |ξ u.1 + h.time 0| + |p.2.1| := by
        simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (-(ξ u.1 + h.time 0)) 0 p.2.1
      _ ≤ X := by dsimp [X]; linarith only [hx, hS]
  have hb : |b u.1| ≤ ∑ i, |b i| :=
    Finset.single_le_sum (fun i _ => abs_nonneg (b i)) (Finset.mem_univ u.1)
  have huv : 0 ≤ u.2 - b u.1 := sub_nonneg.mpr (le_of_lt hu)
  have hentry (x z : ℝ) (hxz : |x| ≤ X) (hz : |z| ≤ R) :
      |airyKernel r x z u.2| ≤ A * Real.exp (D * Z) * Real.exp (-c * (u.2 - b u.1)) := by
    rw [mul_assoc, ← Real.exp_add]
    refine (hA' x z u.2 hxz).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA)
    have hzb : z - b u.1 ≤ Z := by
      dsimp [Z]
      linarith only [hz, le_abs_self z, neg_abs_le (b u.1), hb]
    nlinarith only [mul_le_mul_of_nonneg_left hzb hD.le, mul_nonneg (sub_nonneg.mpr hcd) huv]
  have hw := packedConjugatingWeight_pos ξ u
  have hwu := packedFactors_weight_le ξ u
  have hw1 := packedConjugatingWeight_one_le ξ u
  have hex : 0 ≤ A * Real.exp (D * Z) * Real.exp (-c * (u.2 - b u.1)) := by positivity
  have hpoly : 1 ≤ (1 + u.2 ^ 2) ^ (m + 1) := hw1.trans hwu
  constructor
  · rw [continuumFreeFactor, abs_div, abs_of_pos hw, packedFactorsEnvelope, ← mul_assoc]
    exact ((div_le_self (abs_nonneg _) hw1).trans (hentry _ _ hxF hp)).trans
      (le_mul_of_one_le_right hex hpoly)
  · rw [continuumHittingFactor, abs_mul, abs_of_pos hw, packedFactorsEnvelope, ← mul_assoc,
      mul_comm (packedConjugatingWeight ξ u)]
    exact mul_le_mul (hentry _ _ hxB hβ) hwu hw.le hex

private theorem packedFactors_param_norm_tendsto {m : ℕ} (b : Fin m → ℝ)
    (p : HitPoint) (F : HitPoint → Fin m × ℝ → ℝ)
    (hm : ∀ q, Measurable (F q)) (hp : ∀ u, Continuous (fun q => F q u))
    {C c : ℝ} (hc : 0 < c)
    (hbound : ∀ᶠ q in 𝓝 p, ∀ u ∈ Fredholm.thresholdSet b,
      |F q u| ≤ C * packedFactorsEnvelope b c u) :
    Tendsto (fun q => factorL2 (fredholmMeasure b) (F q - F p)) (𝓝 p) (𝓝 0) := by
  have hi := (packedFactors_square_envelope b hc).const_mul ((2 * C) ^ 2)
  have hF (q : HitPoint) : AEStronglyMeasurable
      (fun u => (F q u - F p u) ^ 2) (fredholmMeasure b) :=
    ((hm q).sub (hm p) |>.pow_const 2).aestronglyMeasurable
  have hs : ContinuousAt (fun q => ∫ u, (F q u - F p u) ^ 2 ∂fredholmMeasure b) p := by
    refine continuousAt_of_dominated (Eventually.of_forall hF) ?_ hi
      (ae_of_all _ fun u => (((hp u).sub continuous_const).pow 2).continuousAt)
    filter_upwards [hbound] with q hq
    filter_upwards [packedFactors_ae_threshold b] with u hu
    have hh := add_le_add (hq u hu) (hbound.self_of_nhds u hu)
    have hab : |F q u - F p u| ≤ (2 * C) * packedFactorsEnvelope b c u := by
      refine (abs_sub_le (F q u) 0 (F p u)).trans ?_
      rw [sub_zero, zero_sub, abs_neg, two_mul, add_mul]
      exact hh
    simpa only [Real.norm_of_nonneg (sq_nonneg _), sq_abs, mul_pow] using
      pow_le_pow_left₀ (abs_nonneg _) hab 2
  simpa only [factorL2, Pi.sub_apply, sub_self, zero_pow (by decide : 2 ≠ (0 : ℕ)), integral_zero,
    Real.sqrt_zero] using hs.sqrt.tendsto

theorem continuumAiryFactors_continuous_L2 {k m : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) (ξ b : Fin m → ℝ) (p : HitPoint) :
    Tendsto (fun q : HitPoint =>
      factorL2 (fredholmMeasure b) (continuumFreeFactor h r ξ q.1 - continuumFreeFactor h r ξ p.1) +
      factorL2 (fredholmMeasure b) (continuumHittingFactor h r ξ q - continuumHittingFactor h r ξ
        p))
      (𝓝 p) (𝓝 0) := by
  let R := |p.1| + |p.2.1| + |p.2.2| + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  obtain ⟨C, _hC, hbox⟩ := packedFactors_continuum_bounds h r ξ b R 1 hR zero_lt_one
  have h1 : |p.1| < R := by dsimp [R]; linarith only [abs_nonneg p.2.1, abs_nonneg p.2.2]
  have h2 : |p.2.1| < R := by dsimp [R]; linarith only [abs_nonneg p.1, abs_nonneg p.2.2]
  have h3 : |p.2.2| < R := by dsimp [R]; linarith only [abs_nonneg p.1, abs_nonneg p.2.1]
  have he : ∀ᶠ q : HitPoint in 𝓝 p, |q.1| ≤ R ∧ |q.2.1| ≤ R ∧ |q.2.2| ≤ R :=
    (continuous_fst.abs.continuousAt.eventually_le_const h1).and
      (((continuous_fst.comp continuous_snd).abs.continuousAt.eventually_le_const h2).and
        ((continuous_snd.comp continuous_snd).abs.continuousAt.eventually_le_const h3))
  have hfree (u : Fin m × ℝ) :
      Continuous (fun q : HitPoint => continuumFreeFactor h r ξ q.1 u) := by
    exact ((packedFactors_airy_continuous r).comp (continuous_const.prodMk
      (continuous_fst.prodMk continuous_const))).div_const _
  have hhit (u : Fin m × ℝ) :
      Continuous (fun q : HitPoint => continuumHittingFactor h r ξ q u) := by
    exact continuous_const.mul ((packedFactors_airy_continuous r).comp
      ((continuous_const.sub (continuous_fst.comp continuous_snd)).prodMk
        ((continuous_snd.comp continuous_snd).prodMk continuous_const)))
  have hf := packedFactors_param_norm_tendsto b p (fun q => continuumFreeFactor h r ξ q.1)
    (fun q => continuumFreeFactor_measurable h r ξ q.1) hfree zero_lt_one
    (he.mono fun q hq u hu => (hbox q hq.1 hq.2.1 hq.2.2 u hu).1)
  have hg := packedFactors_param_norm_tendsto b p (continuumHittingFactor h r ξ)
    (continuumHittingFactor_measurable h r ξ) hhit zero_lt_one
    (he.mono fun q hq u hu => (hbox q hq.1 hq.2.1 hq.2.2 u hu).2)
  simpa only [add_zero] using hf.add hg

end KPZDirectedLandscape.KPZFixedPoint
