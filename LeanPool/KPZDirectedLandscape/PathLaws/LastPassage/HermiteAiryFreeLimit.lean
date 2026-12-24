/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteExtendedFiniteKernel
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Hermite airy free limit -/

@[expose] public section

open Filter
open scoped Topology

namespace PathLaws

/-- The cubic correction to the Gaussian clock ratio in the edge expansion,
as used in Adler–van Moerbeke (2005), Proposition 7.1. -/
theorem tendsto_gaussianClockRatio_cubic :
    Tendsto (fun t : ℝ => (((1 - Real.exp (-t)) / (1 + Real.exp (-t))) - t / 2) / t ^ 3)
      (𝓝[>] 0) (𝓝 (-(1 / 24 : ℝ))) := by
  -- Expand the exponential through cubic order, with a vanishing remainder.
  let R := fun t : ℝ =>
    (Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)) / t ^ 3
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_zero] using
      (continuous_neg.continuousAt : ContinuousAt (fun t : ℝ => -t) 0).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hraw := ((Real.exp_sub_sum_range_succ_isLittleO_pow 3).tendsto_div_nhds_zero.comp hneg).neg
  have hR : Tendsto R (𝓝[>] 0) (𝓝 0) := by
    rw [neg_zero] at hraw
    refine hraw.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp [R, Function.comp_def]
    norm_num [Finset.sum_range_succ]
    ring
  -- Divide the resulting numerator by the clock-ratio denominator.
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have he := Real.continuous_exp.continuousAt.tendsto.comp hneg
  rw [Real.exp_zero] at he
  have hnum : Tendsto (fun t : ℝ => -(1 / 12 : ℝ) + t / 12 - (1 + t / 2) * R t)
      (𝓝[>] 0) (𝓝 (-(1 / 12 : ℝ))) := by
    convert (tendsto_const_nhds.add (ht.div_const 12)).sub
      ((tendsto_const_nhds.add (ht.div_const 2)).mul hR) using 1
    norm_num
  have hden : Tendsto (fun t : ℝ => 1 + Real.exp (-t)) (𝓝[>] 0) (𝓝 (2 : ℝ)) := by
    simpa [Function.comp_def, show (1 : ℝ) + 1 = 2 by norm_num] using
      (tendsto_const_nhds (x := (1 : ℝ))).add he
  have hlim := hnum.div hden (by norm_num)
  rw [show -(1 / 12 : ℝ) / 2 = -(1 / 24 : ℝ) by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hd : 1 + Real.exp (-t) ≠ 0 := by positivity
  change (-(1 / 12 : ℝ) + t / 12 - (1 + t / 2) * R t) / (1 + Real.exp (-t)) =
    (((1 - Real.exp (-t)) / (1 + Real.exp (-t))) - t / 2) / t ^ 3
  unfold R
  field_simp
  ring

/-- The cubic clock correction along a sequence of positive scaled clocks,
as used in Adler–van Moerbeke (2005), Proposition 7.1. -/
theorem tendsto_gaussianClockRatio_cubic_seq {d h : ℕ → ℝ} {D : ℝ}
    (hd : Tendsto d atTop (𝓝 D)) (hh : Tendsto h atTop (𝓝 0))
    (hpos : ∀ᶠ n in atTop, 0 < d n * h n) :
    Tendsto (fun n => (((1 - Real.exp (-(d n * h n))) /
      (1 + Real.exp (-(d n * h n)))) - d n * h n / 2) / h n ^ 3)
      atTop (𝓝 (-(D ^ 3 / 24))) := by
  -- Compose the scalar cubic limit with the positive clock increment.
  have hdh : Tendsto (fun n => d n * h n) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa only [mul_zero] using hd.mul hh, hpos⟩
  have ht := (hd.pow 3).mul (tendsto_gaussianClockRatio_cubic.comp hdh)
  rw [show D ^ 3 * (-(1 / 24 : ℝ)) = -(D ^ 3 / 24) by ring] at ht
  -- Cancel the cubic powers of the scaled clock on the eventual positive set.
  refine ht.congr' ?_
  filter_upwards [hpos] with n hn
  have hd0 : d n ≠ 0 := by intro hz; simp [hz] at hn
  have hh0 : h n ≠ 0 := by intro hz; simp [hz] at hn
  dsimp only [Function.comp_def]
  field_simp

/-- The compensated free transition factors into its edge-scale prefactor and
exponent, using `symmetricGaussianTransition_apply` and
`gaussian_edge_compensated_exponent`. -/
theorem gaussian_free_edge_factorization (d u v h : ℝ)
    (hd : 0 < d) (hh : 0 < h) :
    let r := Real.exp (-d * h)
    let hr : r ^ 2 < 1 := by
      have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hd hh])
      have hr₀ : 0 < r := Real.exp_pos _
      nlinarith
    let k := (1 - r) / (1 + r)
    let x := Real.sqrt h * (2 / h ^ 2 + u)
    let y := Real.sqrt h * (2 / h ^ 2 + v)
    Real.sqrt h * Real.exp (d / h ^ 2) * symmetricGaussianTransition r x y hr =
      (Real.sqrt (2 * Real.pi * ((1 - r ^ 2) / h)))⁻¹ *
        Real.exp (-(h / k) * (u - v) ^ 2 / 8 - (k / h) * (u + v) -
          k * h * (u + v) ^ 2 / 8 - 2 * ((k - d * h / 2) / h ^ 3)) := by
  intro r hr k x y
  -- Positive clock separation gives a positive ratio and variance.
  have hr₀ : 0 < r := Real.exp_pos _
  have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hd hh])
  have hk : 0 < k := by dsimp [k]; positivity
  have hv : 0 ≤ 2 * Real.pi * (1 - r ^ 2) := by
    have : 0 ≤ 1 - r ^ 2 := sub_nonneg.mpr hr.le
    positivity
  -- Move the spatial Jacobian into the Gaussian normalization.
  have hpref : (Real.sqrt (2 * Real.pi * ((1-r^2)/h)))⁻¹ =
      Real.sqrt h * (Real.sqrt (2 * Real.pi * (1-r^2)))⁻¹ := by
    rw [show 2 * Real.pi * ((1-r^2)/h) = (2 * Real.pi * (1-r^2))/h by ring,
      Real.sqrt_div hv, inv_div, div_eq_mul_inv]
  -- Complete the compensated quadratic using the accepted edge expansion.
  have hexp :
      d / h ^ 2 + (-(1 + r) / (8 * (1 - r)) * (x - y)^2 -
        (1 - r) / (8 * (1 + r)) * (x + y)^2) =
        -(h / k) * (u - v)^2 / 8 - (k / h) * (u + v) -
          k * h * (u + v)^2 / 8 - 2 * ((k - d * h / 2) / h^3) := by
    rw [← gaussian_edge_compensated_exponent h d k u v hh hk]
    change _ = d / h ^ 2 - (x-y)^2 / (8*((1-r)/(1+r))) -
      ((1-r)/(1+r)) * (x+y)^2 / 8
    have h1 : 1-r ≠ 0 := ne_of_gt (sub_pos.mpr hr₁)
    have h2 : 1+r ≠ 0 := by positivity
    field_simp
    ring
  rw [symmetricGaussianTransition_apply r x y hr₀ hr₁, hpref, ← hexp, Real.exp_add]
  ring

/-- The factored free transition converges along varying positive clocks and
spatial coordinates, by the cubic expansion in Adler–van Moerbeke (2005),
Proposition 7.1. -/
theorem gaussian_free_edge_factored_limit {d h u v : ℕ → ℝ} {D U V : ℝ}
    (hD : 0 < D) (hd : Tendsto d atTop (𝓝 D)) (hh : Tendsto h atTop (𝓝 0))
    (hu : Tendsto u atTop (𝓝 U)) (hv : Tendsto v atTop (𝓝 V))
    (hpos : ∀ᶠ n in atTop, 0 < h n) :
    Tendsto (fun n =>
      let r := Real.exp (-(d n * h n))
      let k := (1 - r) / (1 + r)
      (Real.sqrt (2 * Real.pi * ((1-r^2)/h n)))⁻¹ *
        Real.exp (-(h n/k)*(u n-v n)^2/8-(k/h n)*(u n+v n)-
          k*h n*(u n+v n)^2/8-2*((k-d n*h n/2)/h n^3)))
      atTop (𝓝 ((Real.sqrt (4 * Real.pi * D))⁻¹ *
        Real.exp (-(U-V)^2/(4*D)-D*(U+V)/2+D^3/12))) := by
  let k := fun n => (1 - Real.exp (-(d n * h n))) / (1 + Real.exp (-(d n * h n)))
  have hdpos : ∀ᶠ n in atTop, 0 < d n := hd.eventually (lt_mem_nhds hD)
  have hc := tendsto_gaussianClockRatio_cubic_seq hd hh (by
    filter_upwards [hdpos, hpos] with n hn hn'; exact mul_pos hn hn')
  change Tendsto (fun n => (k n - d n * h n / 2) / h n ^ 3) atTop _ at hc
  -- The cubic correction determines both first-order clock ratios.
  have hk : Tendsto (fun n => k n / h n) atTop (𝓝 (D / 2)) := by
    have ha := (hd.div_const 2).add (hc.mul (hh.pow 2))
    rw [show D / 2 + -(D ^ 3 / 24) * 0 ^ 2 = D / 2 by ring] at ha
    refine ha.congr' ?_
    filter_upwards [hpos] with n hn
    field_simp
    ring
  have hi : Tendsto (fun n => h n / k n) atTop (𝓝 (2 / D)) := by
    have hx := hk.inv₀ (show D / 2 ≠ 0 by positivity)
    simpa only [inv_div] using hx
  have hz : Tendsto (fun n => k n * h n) atTop (𝓝 0) := by
    have hx := hk.mul (hh.pow 2)
    rw [show D / 2 * 0 ^ 2 = 0 by ring] at hx
    refine hx.congr' ?_
    filter_upwards [hpos] with n hn
    field_simp
  -- The variance prefactor tends to the heat-kernel normalization.
  have he : Tendsto (fun n => Real.exp (-(d n * h n))) atTop (𝓝 1) := by
    have ht := (hd.mul hh).neg
    rw [mul_zero, neg_zero] at ht
    simpa only [Real.exp_zero, Function.comp_def] using
      Real.continuous_exp.continuousAt.tendsto.comp ht
  have hvariance : Tendsto (fun n => (1 - Real.exp (-(d n*h n))^2) / h n)
      atTop (𝓝 (2*D)) := by
    have hx := hk.mul (((tendsto_const_nhds (x := (1:ℝ))).add he).pow 2)
    rw [show D / 2 * (1 + 1) ^ 2 = 2 * D by ring] at hx
    refine hx.congr' ?_
    filter_upwards [hpos] with n hn
    dsimp [k]
    have hn' : 1 + Real.exp (-(d n*h n)) ≠ 0 := by positivity
    field_simp
    ring
  have hpre : Tendsto (fun n => (Real.sqrt (2 * Real.pi *
      ((1 - Real.exp (-(d n*h n))^2)/h n)))⁻¹) atTop
      (𝓝 ((Real.sqrt (4 * Real.pi * D))⁻¹)) := by
    have hx := hvariance.const_mul (2 * Real.pi)
    rw [show 2 * Real.pi * (2*D) = 4 * Real.pi * D by ring] at hx
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hx
    simpa only [Function.comp_def] using hs.inv₀ (ne_of_gt (Real.sqrt_pos.2 (by positivity)))
  -- Combine the varying spatial factors with the limiting cubic correction.
  have hexp := (((hi.neg.mul ((hu.sub hv).pow 2)).div_const 8).sub
    (hk.mul (hu.add hv))).sub ((hz.mul ((hu.add hv).pow 2)).div_const 8) |>.sub (hc.const_mul 2)
  have hexp' := Real.continuous_exp.continuousAt.tendsto.comp hexp
  convert hpre.mul hexp' using 1
  · funext n
    simp only [k, Function.comp_def]
  · congr 2
    field_simp [ne_of_gt hD]
    ring_nf

/-- The Gaussian clock ratio is asymptotic to half its argument, using the
cubic expansion in Adler–van Moerbeke (2005), Proposition 7.1. -/
theorem tendsto_gaussianClockRatio_div :
    Tendsto (fun t : ℝ => ((1 - Real.exp (-t)) / (1 + Real.exp (-t))) / t)
      (𝓝[>] 0) (𝓝 (1 / 2 : ℝ)) := by
  -- The cubic remainder contributes a vanishing quadratic term.
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ha := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add
    (tendsto_gaussianClockRatio_cubic.mul (ht.pow 2))
  rw [show (1 / 2 : ℝ) + -(1 / 24 : ℝ) * 0 ^ 2 = 1 / 2 by ring] at ha
  refine ha.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  field_simp
  ring

/-- Uniform local bounds for the Gaussian clock ratio and its cubic remainder,
following the expansion in Adler–van Moerbeke (2005), Proposition 7.1. -/
theorem gaussianClockRatio_local_bounds :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : ℝ, 0 < q → q < δ →
      (1 / 4 : ℝ) ≤ ((1 - Real.exp (-q)) / (1 + Real.exp (-q))) / q ∧
      ((1 - Real.exp (-q)) / (1 + Real.exp (-q))) / q ≤ 1 ∧
      |(((1 - Real.exp (-q)) / (1 + Real.exp (-q))) - q / 2) / q ^ 3| ≤ 1 := by
  -- Convergence supplies simultaneous bounds in a right neighborhood of zero.
  have hl := tendsto_gaussianClockRatio_div.eventually_const_le (by norm_num : (1/4 : ℝ) < 1/2)
  have hu := tendsto_gaussianClockRatio_div.eventually_le_const (by norm_num : (1/2 : ℝ) < 1)
  have hc := tendsto_gaussianClockRatio_cubic.eventually (Ioo_mem_nhds
    (show (-1 : ℝ) < -(1/24 : ℝ) by norm_num) (show -(1/24 : ℝ) < 1 by norm_num))
  have hall : ∀ᶠ q in 𝓝[>] (0 : ℝ),
      (1 / 4 : ℝ) ≤ ((1 - Real.exp (-q)) / (1 + Real.exp (-q))) / q ∧
      ((1 - Real.exp (-q)) / (1 + Real.exp (-q))) / q ≤ 1 ∧
      |(((1 - Real.exp (-q)) / (1 + Real.exp (-q))) - q / 2) / q ^ 3| ≤ 1 := by
    filter_upwards [hl, hu, hc] with q hq hq' hq''
    exact ⟨hq, hq', abs_le.mpr ⟨le_of_lt hq''.1, le_of_lt hq''.2⟩⟩
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hall
  obtain ⟨δ, hδ, hbound⟩ := hall
  refine ⟨δ, hδ, ?_⟩
  intro q hq hqδ
  apply hbound
  · simpa only [Real.dist_eq, sub_zero, abs_of_pos hq] using hqδ
  · exact hq

/-- The free Gaussian edge transition has a separable exponential envelope
uniformly over a fixed positive compact clock interval, using
`gaussianClockRatio_local_bounds` and `gaussian_free_edge_factorization`. -/
theorem gaussian_free_edge_uniform_bound (a b M : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hM : 0 ≤ M) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ d h u v : ℝ,
      ∀ (had : a ≤ d) (_hdb : d ≤ b) (hh : 0 < h), h < ε → -M ≤ u → -M ≤ v →
      let r := Real.exp (-d * h)
      let hr : r ^ 2 < 1 := by
        have hd : 0 < d := lt_of_lt_of_le ha had
        have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hd hh])
        have hr₀ : 0 < r := Real.exp_pos _
        nlinarith
      |Real.sqrt h * Real.exp (d / h ^ 2) *
        symmetricGaussianTransition r (Real.sqrt h * (2 / h ^ 2 + u))
          (Real.sqrt h * (2 / h ^ 2 + v)) hr| ≤
        C * Real.exp (-(a / 4) * (u + v)) := by
  obtain ⟨δ, hδ, hlocal⟩ := gaussianClockRatio_local_bounds
  have hb : 0 < b := lt_of_lt_of_le ha hab
  let P := (Real.sqrt (2 * Real.pi * (a / 4)))⁻¹
  let C := P * Real.exp (2 * b ^ 3 + 2 * M * b)
  refine ⟨C, δ / b, by dsimp [C, P]; positivity, by positivity, ?_⟩
  intro d h u v had hdb hh hhδ hu hv r hr
  let k := (1-r)/(1+r)
  have hd : 0 < d := lt_of_lt_of_le ha had
  have hq : 0 < d*h := mul_pos hd hh
  have hqδ : d*h < δ := by
    have hx : b*h < δ := by simpa only [mul_comm] using (lt_div_iff₀ hb).mp hhδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hdb hh.le) hx
  obtain ⟨hl, hupp, hc⟩ := hlocal (d*h) hq hqδ
  simp only [show -(d*h) = -d*h by ring] at hl hupp hc
  change (1/4 : ℝ) ≤ k / (d*h) at hl
  change k / (d*h) ≤ 1 at hupp
  change |(k - d*h/2)/(d*h)^3| ≤ 1 at hc
  -- Restore the factors of the clock to obtain uniform coefficient bounds.
  have hk_eq : k/h = d * (k/(d*h)) := by field_simp
  have hklo : a/4 ≤ k/h := by
    rw [hk_eq]
    have hx := mul_le_mul_of_nonneg_left hl hd.le
    nlinarith
  have hkhi : k/h ≤ b := by
    rw [hk_eq]
    have hx := mul_le_mul_of_nonneg_left hupp hd.le
    nlinarith
  have hkpos : 0 < k := by
    have : 0 < k/h := lt_of_lt_of_le (by positivity : 0 < a/4) hklo
    exact (div_pos_iff.mp this).elim And.left (fun hbad => (hbad.2.not_gt hh).elim)
  have hc_eq : (k-d*h/2)/h^3 = d^3 * ((k-d*h/2)/(d*h)^3) := by field_simp
  have hcube : -2 * ((k-d*h/2)/h^3) ≤ 2*b^3 := by
    rw [hc_eq]
    have hc' := (abs_le.mp hc).1
    have hd3 : d^3 ≤ b^3 := pow_le_pow_left₀ hd.le hdb 3
    have hx := mul_le_mul_of_nonneg_left hc' (pow_nonneg hd.le 3)
    nlinarith
  -- The variance is at least the first-order clock coefficient.
  have hvariance : a/4 ≤ (1-r^2)/h := by
    have hrp : 0 < r := Real.exp_pos _
    have hsq : 1 ≤ (1+r)^2 := by nlinarith
    have hx := mul_le_mul_of_nonneg_left hsq (le_of_lt (div_pos hkpos hh))
    have heq : k/h * (1+r)^2 = (1-r^2)/h := by
      dsimp [k]
      have hrne : 1+r ≠ 0 := by positivity
      field_simp
      ring
    rw [heq] at hx
    nlinarith
  have hpref : (Real.sqrt (2*Real.pi*((1-r^2)/h)))⁻¹ ≤ P := by
    dsimp [P]
    apply (inv_le_inv₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 (by positivity))).2
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left hvariance (by positivity)
  have he : -(h/k)*(u-v)^2/8 - (k/h)*(u+v) - k*h*(u+v)^2/8 ≤
      2*M*b - (a/4)*(u+v) := by
    have hsum : 0 ≤ u+v+2*M := by linarith
    have h1 := mul_le_mul_of_nonneg_right hklo hsum
    have h2 := mul_le_mul_of_nonneg_left hkhi (show 0 ≤ 2*M by positivity)
    have h3 : 0 ≤ (h/k)*(u-v)^2/8 := by positivity
    have h4 : 0 ≤ k*h*(u+v)^2/8 := by positivity
    nlinarith only [h1,h2,h3,h4, mul_nonneg hM ha.le]
  -- Apply the factorization and discard the two nonpositive squares.
  have hf := gaussian_free_edge_factorization d u v h hd hh
  change _ = (Real.sqrt (2*Real.pi*((1-r^2)/h)))⁻¹ *
    Real.exp (-(h/k)*(u-v)^2/8-(k/h)*(u+v)-k*h*(u+v)^2/8-
      2*((k-d*h/2)/h^3)) at hf
  rw [hf, abs_of_nonneg (by positivity)]
  calc
    _ ≤ P * Real.exp ((2*b^3 + 2*M*b) + (-(a/4)*(u+v))) := by
      apply mul_le_mul hpref (Real.exp_le_exp.mpr (by linarith [he, hcube]))
        (by positivity) (by dsimp [P]; positivity)
    _ = C * Real.exp (-(a/4)*(u+v)) := by rw [Real.exp_add]; dsimp [C]; ring

/-- The actual compensated Gaussian transition converges along positive edge
scales and varying clocks and spatial coordinates, by
`gaussian_free_edge_factorization` and `gaussian_free_edge_factored_limit`. -/
theorem gaussian_free_edge_transition_limit {d h u v : ℕ → ℝ} {D U V : ℝ}
    (hD : 0 < D) (hd : Tendsto d atTop (𝓝 D)) (hh : Tendsto h atTop (𝓝 0))
    (hu : Tendsto u atTop (𝓝 U)) (hv : Tendsto v atTop (𝓝 V))
    (hpos : ∀ᶠ n in atTop, 0 < h n) :
    Tendsto (fun n =>
      if hp : 0 < d n * h n then
        Real.sqrt (h n) * Real.exp (d n / (h n)^2) *
          symmetricGaussianTransition (Real.exp (-(d n*h n)))
            (Real.sqrt (h n) * (2 / (h n)^2 + u n))
            (Real.sqrt (h n) * (2 / (h n)^2 + v n)) (by
              have hr₁ : Real.exp (-(d n*h n)) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hp)
              have hr₀ := Real.exp_pos (-(d n*h n))
              nlinarith)
      else 0) atTop (𝓝 ((Real.sqrt (4 * Real.pi * D))⁻¹ *
        Real.exp (-(U-V)^2/(4*D)-D*(U+V)/2+D^3/12))) := by
  -- Positive limiting clock and scale select the strict-variance branch eventually.
  have hdpos : ∀ᶠ n in atTop, 0 < d n := hd.eventually (lt_mem_nhds hD)
  have hf := gaussian_free_edge_factored_limit hD hd hh hu hv hpos
  refine hf.congr' ?_
  filter_upwards [hdpos, hpos] with n hdn hhn
  have hp : 0 < d n * h n := mul_pos hdn hhn
  simp only [dite_eq_left hp]
  -- The completed-square identity identifies the factored expression.
  have hx := (gaussian_free_edge_factorization (d n) (u n) (v n) (h n) hdn hhn).symm
  simpa only [neg_mul] using hx

/-- The edge coordinate written with the inverse cubic scale is the usual
`2 * sqrt N + sqrt h * u`, as in Adler–van Moerbeke (2005), Proposition 7.1. -/
theorem gaussian_free_edge_coordinate (N u : ℝ) (hN : 0 < N) :
    Real.sqrt (N ^ (-(1 : ℝ)/3)) * (2 / (N ^ (-(1 : ℝ)/3))^2 + u) =
      2 * Real.sqrt N + Real.sqrt (N ^ (-(1 : ℝ)/3)) * u := by
  -- Combine the powers of the positive rank in the centering term.
  have hp : Real.sqrt (N ^ (-(1 : ℝ)/3)) / (N ^ (-(1 : ℝ)/3))^2 = Real.sqrt N := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hN.le, ← Real.rpow_sub hN, Real.sqrt_eq_rpow]
    congr 1
    norm_num
  calc
    _ = 2 * (Real.sqrt (N ^ (-(1 : ℝ)/3)) / (N ^ (-(1 : ℝ)/3))^2) +
        Real.sqrt (N ^ (-(1 : ℝ)/3)) * u := by ring
    _ = _ := by rw [hp]

/-- The Gaussian free propagation at rank `N` has the Airy heat-term limit,
with the usual edge coordinates, by `gaussian_free_edge_transition_limit`. -/
theorem gaussian_free_edge_rank_limit {d u v : ℕ → ℝ} {D U V : ℝ}
    (hD : 0 < D) (hd : Tendsto d atTop (𝓝 D))
    (hu : Tendsto u atTop (𝓝 U)) (hv : Tendsto v atTop (𝓝 V)) :
    Tendsto (fun n : ℕ =>
      let h := (n : ℝ) ^ (-(1 : ℝ)/3)
      if hp : 0 < d n * h then
        Real.sqrt h * Real.exp (d n / h^2) *
          symmetricGaussianTransition (Real.exp (-(d n*h)))
            (2 * Real.sqrt n + Real.sqrt h * u n)
            (2 * Real.sqrt n + Real.sqrt h * v n) (by
              have hr₁ : Real.exp (-(d n*h)) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hp)
              have hr₀ := Real.exp_pos (-(d n*h))
              nlinarith)
      else 0) atTop (𝓝 ((Real.sqrt (4 * Real.pi * D))⁻¹ *
        Real.exp (-(U-V)^2/(4*D)-D*(U+V)/2+D^3/12))) := by
  -- The inverse cubic power is positive eventually and tends to zero.
  have hh : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ)/3)) atTop (𝓝 0) := by
    simpa only [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/3 by norm_num)).comp tendsto_natCast_atTop_atTop
  have hn : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact_mod_cast hn
  have hp : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ (-(1 : ℝ)/3) := by
    filter_upwards [hn] with n hn
    exact Real.rpow_pos_of_pos hn _
  have ht := gaussian_free_edge_transition_limit hD hd hh hu hv hp
  -- Rewrite both spatial coordinates into their rank form.
  refine ht.congr' ?_
  filter_upwards [hn] with n hn
  dsimp only
  split
  · rw [gaussian_free_edge_coordinate _ _ hn, gaussian_free_edge_coordinate _ _ hn]
  · rfl

/-- The rank-scaled free transition has one spatial envelope uniformly over a
positive compact clock interval, by `gaussian_free_edge_uniform_bound`. -/
theorem gaussian_free_edge_rank_uniform_bound (a b M : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ d u v : ℝ,
      ∀ (hn : 0 < n) (had : a ≤ d) (_hdb : d ≤ b) (_hu : -M ≤ u) (_hv : -M ≤ v),
      let h := (n : ℝ) ^ (-(1 : ℝ)/3)
      let hr : Real.exp (-d*h)^2 < 1 := by
        have hd : 0 < d := lt_of_lt_of_le ha had
        have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
        have hh : 0 < h := Real.rpow_pos_of_pos hn' _
        have ht : Real.exp (-d*h) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hd hh])
        have he := Real.exp_pos (-d*h)
        nlinarith
      |Real.sqrt h * Real.exp (d/h^2) * symmetricGaussianTransition (Real.exp (-d*h))
        (2*Real.sqrt n + Real.sqrt h*u) (2*Real.sqrt n + Real.sqrt h*v) hr| ≤
          C * Real.exp (-(a/4)*(u+v)) := by
  obtain ⟨C, ε, hC, hε, hbound⟩ := gaussian_free_edge_uniform_bound a b M ha hab hM
  refine ⟨C, hC, ?_⟩
  -- The inverse cubic rank scale is eventually below the uniform cutoff.
  have hh : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ)/3)) atTop (𝓝 0) := by
    simpa only [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/3 by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hh.eventually (gt_mem_nhds hε)] with n hsmall
  intro d u v hn had hdb hu hv h hr
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < h := Real.rpow_pos_of_pos hn' _
  -- Rewrite the edge-coordinate centering in the uniform estimate.
  have hest := hbound d h u v had hdb hpos hsmall hu hv
  dsimp only at hest
  rw [gaussian_free_edge_coordinate _ _ hn', gaussian_free_edge_coordinate _ _ hn'] at hest
  exact hest

end PathLaws
