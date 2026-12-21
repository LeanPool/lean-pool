/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteAiryExtendedKernel
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianBridgeEdgeScaling
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Brownian observation coordinates at the Hermite-to-Airy edge. -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace PathLaws.DL

/-- Rationalization of the Brownian edge threshold, for positive observation
 time (DOV §2 and `T:airy-line`). -/
theorem brownian_edge_threshold_eq (h y u : ℝ) (hh : h ≠ 0)
    (ht : 0 < 1 + 2 * y * h) :
    (u + 2 * y^2 / (1 + y * h + Real.sqrt (1 + 2 * y * h))) /
      Real.sqrt (1 + 2 * y * h) =
      ((2 + 2 * y * h + u * h^2) / Real.sqrt (1 + 2 * y * h) - 2) / h^2 := by
  -- Rationalize the centering difference using the positive square root.
  let a := Real.sqrt (1 + 2 * y * h)
  have ha : 0 < a := Real.sqrt_pos.mpr ht
  have hs : a^2 = 1 + 2 * y * h := Real.sq_sqrt ht.le
  have hb : 0 < 1 + y * h + a := by linarith
  have he : (1 + y * h - a) * (1 + y * h + a) = y^2 * h^2 := by
    nlinarith only [hs]
  change (u + 2 * y^2 / (1 + y * h + a)) / a =
    ((2 + 2 * y * h + u * h^2) / a - 2) / h^2
  field_simp [hh, ha.ne', hb.ne']
  linear_combination -2 * he

/-- The normalized Brownian threshold converges to the parabolic Airy
coordinate (DOV §2 and `T:airy-line`). -/
theorem tendsto_brownian_edge_threshold (y u : ℝ) :
    Tendsto (fun h : ℝ => (u + 2 * y^2 / (1 + y*h + Real.sqrt (1 + 2*y*h))) /
      Real.sqrt (1 + 2*y*h)) (𝓝 0) (𝓝 (u + y^2)) := by
  -- The denominator is nonzero at the limiting mesh size.
  have hc : ContinuousAt (fun h : ℝ =>
      (u + 2 * y^2 / (1 + y*h + Real.sqrt (1 + 2*y*h))) /
        Real.sqrt (1 + 2*y*h)) 0 := by
    fun_prop (disch := norm_num)
  have hz : (u + 2 * y^2 / (1 + y * 0 + Real.sqrt (1 + 2*y*0))) /
      Real.sqrt (1 + 2*y*0) = u + y^2 := by norm_num
  rwa [ContinuousAt, hz] at hc

/-- The normalized logarithmic Brownian clock tends to the Airy clock
(DOV §2 and `T:airy-line`). -/
theorem tendsto_brownian_edge_clock (x y : ℝ) :
    Tendsto (fun h : ℝ =>
      (Real.log (1 + 2*y*h) - Real.log (1 + 2*x*h)) / (2*h))
      (𝓝[≠] (0 : ℝ)) (𝓝 (y-x)) := by
  -- Differentiate both logarithms at zero and take their slope difference.
  have hlog (z : ℝ) : HasDerivAt (fun h : ℝ => Real.log (1 + 2*z*h)) (2*z) 0 := by
    have hf : HasDerivAt (fun h : ℝ => 1 + 2*z*h) (2*z) 0 := by
      convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
        ((hasDerivAt_id (0 : ℝ)).const_mul (2*z)) using 1
      · rfl
      · simp
    have hd : (fun h : ℝ => 1 + 2*z*h) 0 ≠ 0 := by norm_num
    simpa [Function.comp_def] using (Real.hasDerivAt_log hd).comp 0 hf
  have hd := ((hlog y).sub (hlog x)).tendsto_slope_zero
  have hhalf := hd.div_const 2
  have hlim : (2*y - 2*x) / 2 = y-x := by ring
  rw [hlim] at hhalf
  refine hhalf.congr' (Eventually.of_forall fun h => ?_)
  simp [smul_eq_mul, div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_left_comm, mul_comm]

/-- The Brownian mesh gives positive observation times and the correct clock
 and threshold limits (DOV §2 and `T:airy-line`). -/
theorem brownian_edge_coordinates (x y u v : ℝ) :
    let h : ℕ → ℝ := fun n => (n : ℝ)^(-(1 : ℝ)/3)
    (∀ᶠ n : ℕ in atTop, 0 < 1 + 2*x*h n ∧ 0 < 1 + 2*y*h n) ∧
    Tendsto (fun n => (Real.log (1 + 2*y*h n) - Real.log (1 + 2*x*h n)) /
      (2*h n)) atTop (𝓝 (y-x)) ∧
    Tendsto (fun n => (u + 2*x^2 / (1 + x*h n + Real.sqrt (1 + 2*x*h n))) /
      Real.sqrt (1 + 2*x*h n)) atTop (𝓝 (u+x^2)) ∧
    Tendsto (fun n => (v + 2*y^2 / (1 + y*h n + Real.sqrt (1 + 2*y*h n))) /
      Real.sqrt (1 + 2*y*h n)) atTop (𝓝 (v+y^2)) := by
  -- The positive rank mesh tends to zero through nonzero values.
  have hh : Tendsto (fun n : ℕ => (n : ℝ)^(-(1 : ℝ)/3)) atTop (𝓝 0) := by
    simpa only [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/3 by norm_num)).comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hn : ∀ᶠ n : ℕ in atTop, (n : ℝ)^(-(1 : ℝ)/3) ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact ne_of_gt (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)
  have hp : Tendsto (fun n : ℕ => (n : ℝ)^(-(1 : ℝ)/3)) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hh, hn⟩
  -- Continuity supplies both time guards, and the coordinate limits compose.
  have hx : Tendsto (fun n : ℕ => 1 + 2*x*((n : ℝ)^(-(1 : ℝ)/3))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hh)
  have hy : Tendsto (fun n : ℕ => 1 + 2*y*((n : ℝ)^(-(1 : ℝ)/3))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hh)
  exact ⟨(hx.eventually_const_lt (by norm_num)).and (hy.eventually_const_lt (by norm_num)),
    (tendsto_brownian_edge_clock x y).comp hp,
    (tendsto_brownian_edge_threshold x u).comp hh,
    (tendsto_brownian_edge_threshold y v).comp hh⟩

/-- Uniform Brownian observation-time and threshold bounds on a bounded time
window, using the direct rationalized lower bound for the threshold (DOV §2). -/
theorem brownian_edge_threshold_uniform (T M h : ℝ) (hM : 0 ≤ M)
    (hh : 0 ≤ h) (hsmall : 2 * T * h ≤ 1 / 2) :
    ∀ x u : ℝ, |x| ≤ T → -M ≤ u →
      1/2 ≤ 1 + 2*x*h ∧
      1/2 ≤ Real.sqrt (1 + 2*x*h) ∧ Real.sqrt (1 + 2*x*h) ≤ 2 ∧
      u/2 - 2*M ≤ (u + 2*x^2 / (1 + x*h + Real.sqrt (1 + 2*x*h))) /
        Real.sqrt (1 + 2*x*h) := by
  intro x u hx hu
  -- The observation times and both square-root denominators stay positive.
  have hx' := abs_le.mp hx
  have hxh : -(T*h) ≤ x*h ∧ x*h ≤ T*h := by
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hx'.1) hh,
      mul_nonneg (sub_nonneg.mpr hx'.2) hh]
  have ht : 1/2 ≤ 1 + 2*x*h := by linarith [hxh.1]
  have hs := Real.sq_sqrt (by linarith : 0 ≤ 1 + 2*x*h)
  have hs0 := Real.sqrt_nonneg (1 + 2*x*h)
  have hslo : 1/2 ≤ Real.sqrt (1 + 2*x*h) := by nlinarith
  have hshi : Real.sqrt (1 + 2*x*h) ≤ 2 := by nlinarith [hxh.2]
  have hd : 0 < 1 + x*h + Real.sqrt (1 + 2*x*h) := by linarith [hxh.1]
  have hz : 0 ≤ 2*x^2 / (1 + x*h + Real.sqrt (1 + 2*x*h)) :=
    div_nonneg (by positivity) hd.le
  refine ⟨ht, hslo, hshi, ?_⟩
  -- A lower-half-line bound absorbs the possible negative part of the height.
  apply (le_div_iff₀ (by linarith : 0 < Real.sqrt (1 + 2*x*h))).2
  have hm := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hshi)
  have hm' := mul_nonneg hM (sub_nonneg.mpr hslo)
  nlinarith

/-- A logarithmic clock increment on a positive bounded time window is
comparable to the observation-time separation (DOV §2). -/
theorem brownian_log_clock_bounds (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (b-a)/b ≤ Real.log b - Real.log a ∧
      Real.log b - Real.log a ≤ (b-a)/a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  -- Apply the logarithm's tangent bound to each ratio.
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hb ha)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div (ne_of_gt hb) (ne_of_gt ha)] at h₁
  rw [Real.log_div (ne_of_gt ha) (ne_of_gt hb)] at h₂
  constructor
  · rw [div_le_iff₀ hb]
    have he : (a / b - 1) * b = a-b := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right h₂ hb.le]
  · rw [le_div_iff₀ ha]
    have he : (b / a - 1) * a = b-a := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right h₁ ha.le]

/-- Equal Brownian observation times, including repeated spatial locations,
have a uniform integrable envelope by `hermiteOccupied_edge_uniform_bound`
(Adler–van Moerbeke, Proposition 7.1 and DOV §2). -/
theorem brownian_same_time_uniform_bound (T M : ℝ) (hM : 0 ≤ M) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      IntegrableOn (fun u : ℝ => Real.exp (-c*u)) (Set.Ici (-M)) ∧
      ∀ᶠ n : ℕ in atTop, ∀ x u v : ℝ, |x| ≤ T → -M ≤ u → -M ≤ v →
        let h := (n : ℝ)^(-(1 : ℝ)/3)
        let U := (u + 2*x^2 / (1 + x*h + Real.sqrt (1 + 2*x*h))) / Real.sqrt (1 + 2*x*h)
        let V := (v + 2*x^2 / (1 + x*h + Real.sqrt (1 + 2*x*h))) / Real.sqrt (1 + 2*x*h)
        0 < 1 + 2*x*h ∧
        |Real.sqrt h * hermiteExtendedFiniteKernel n 0
          (2*Real.sqrt n + Real.sqrt h*U) (2*Real.sqrt n + Real.sqrt h*V)| ≤
          C * Real.exp (-c*(u+v)) := by
  obtain ⟨C, c, hC, hc, _, hb⟩ := hermiteOccupied_edge_uniform_bound (3*M) 0 (by positivity)
  have hi : IntegrableOn (fun u : ℝ => Real.exp (-(c/2)*u)) (Set.Ici (-M)) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).2
      (exp_neg_integrableOn_Ioi (-M) (by positivity))
  refine ⟨C * Real.exp (4*c*M), c/2, by positivity, by positivity, hi, ?_⟩
  -- The rank mesh tends uniformly to zero on the fixed time window.
  have ht : Tendsto (fun n : ℕ => 2*T*((n : ℝ)^(-(1 : ℝ)/3))) atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℕ => (n : ℝ)^(-(1 : ℝ)/3)) atTop (𝓝 0) := by
      simpa only [neg_div, Function.comp_def] using
        (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/3 by norm_num)).comp
          (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    simpa using tendsto_const_nhds.mul hh
  filter_upwards [hb, (ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2))] with n hn hs
  intro x u v hx hu hv
  let h := (n : ℝ)^(-(1 : ℝ)/3)
  have hh : 0 ≤ h := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hxU := brownian_edge_threshold_uniform T M h hM hh hs.le x u hx hu
  have hxV := brownian_edge_threshold_uniform T M h hM hh hs.le x v hx hv
  dsimp only
  refine ⟨by simpa only [h] using (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hxU.1), ?_⟩
  -- At equal clocks the extended kernel is exactly the occupied kernel.
  rw [hermiteExtendedFiniteKernel_nonpos _ _ _ _ (by norm_num)]
  have hu' : -3*M ≤ (u + 2*x^2 / (1 + x*h + Real.sqrt (1 + 2*x*h))) / Real.sqrt (1 + 2*x*h) := by
    linarith [hxU.2.2.2]
  have hv' : -3*M ≤ (v + 2*x^2 / (1 + x*h + Real.sqrt (1 + 2*x*h))) / Real.sqrt (1 + 2*x*h) := by
    linarith [hxV.2.2.2]
  have hhbound := hn 0 ((u + 2*x^2 / (1 + x*h + Real.sqrt (1 + 2*x*h))) / Real.sqrt (1 + 2*x*h)) ((v
    + 2*x^2 / (1 + x*h + Real.sqrt (1 + 2*x*h))) / Real.sqrt (1 + 2*x*h)) (by simp) (by linarith
    [hu']) (by linarith [hv'])
  dsimp only at hhbound
  simp only [zero_mul, mul_zero, Real.exp_zero, mul_one] at hhbound
  refine hhbound.trans ?_
  have hexp : Real.exp (-c *
      ((u + 2*x^2 / (1 + x*h + Real.sqrt (1 + 2*x*h))) / Real.sqrt (1 + 2*x*h) +
       (v + 2*x^2 / (1 + x*h + Real.sqrt (1 + 2*x*h))) / Real.sqrt (1 + 2*x*h))) ≤
      Real.exp (4*c*M) * Real.exp (-(c/2)*(u+v)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [hxU.2.2.2, hxV.2.2.2, mul_nonneg hc.le
      (sub_nonneg.mpr hxU.2.2.2), mul_nonneg hc.le (sub_nonneg.mpr hxV.2.2.2)]
  calc
    _ ≤ C * (Real.exp (4*c*M) * Real.exp (-(c/2)*(u+v))) :=
      mul_le_mul_of_nonneg_left hexp hC.le
    _ = _ := by ring

/-- On a bounded observation-time window the normalized Brownian clock is
comparable to the positive time separation, by `brownian_log_clock_bounds`
(DOV §2). -/
theorem brownian_edge_clock_uniform (T h x y : ℝ) (hh : 0 < h)
    (hsmall : 2 * T * h ≤ 1 / 2) (hx : |x| ≤ T) (hy : |y| ≤ T) (hxy : x ≤ y) :
    (y-x)/2 ≤ (Real.log (1+2*y*h) - Real.log (1+2*x*h))/(2*h) ∧
    (Real.log (1+2*y*h) - Real.log (1+2*x*h))/(2*h) ≤ 2*(y-x) := by
  -- Both times lie between one half and two.
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  have hxa : 1/2 ≤ 1+2*x*h := by nlinarith [mul_nonneg (sub_nonneg.mpr hx'.1) hh.le]
  have hyb : 1+2*y*h ≤ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hy'.2) hh.le]
  have hab : 1+2*x*h ≤ 1+2*y*h := by nlinarith [mul_nonneg (sub_nonneg.mpr hxy) hh.le]
  obtain ⟨hl, hu⟩ := brownian_log_clock_bounds (1+2*x*h) (1+2*y*h) (by linarith) hab
  have hb : 0 < 1+2*y*h := by linarith
  have ha : 0 < 1+2*x*h := by linarith
  have hg : 0 ≤ y-x := sub_nonneg.mpr hxy
  -- Cancel the mesh after comparing each denominator with its endpoint.
  have hl' : (y-x)*h ≤ Real.log (1+2*y*h) - Real.log (1+2*x*h) := by
    have hm := (div_le_iff₀ hb).mp hl
    nlinarith [mul_nonneg hg hh.le, mul_nonneg (sub_nonneg.mpr hyb) (mul_nonneg hg hh.le)]
  have hu' : Real.log (1+2*y*h) - Real.log (1+2*x*h) ≤ 4*(y-x)*h := by
    have hm := (le_div_iff₀ ha).mp hu
    have hl0 : 0 ≤ Real.log (1+2*y*h) - Real.log (1+2*x*h) := by nlinarith [mul_nonneg hg hh.le]
    nlinarith [mul_nonneg hl0 (sub_nonneg.mpr hxa)]
  constructor
  · apply (le_div_iff₀ (by positivity : 0 < 2*h)).2
    nlinarith
  · apply (div_le_iff₀ (by positivity : 0 < 2*h)).2
    nlinarith

/-- Exponential transfer through `brownian_edge_threshold_uniform` (DOV §2). -/
theorem brownian_edge_exp_bound (c δ M w W : ℝ) (hc : 0 < c) (hδ : 0 < δ)
  (hw : w / 2 - 2 * M ≤ W) :
    Real.exp (-c*W) + Real.exp (-((δ/2)/4)*W) ≤
      (Real.exp (2*c*M) + Real.exp (δ*M/4)) * (Real.exp (-(c/2)*w) + Real.exp (-(δ/16)*w)) := by
  -- Transfer each rate through the common affine lower bound.
  have h1 : Real.exp (-c*W) ≤ Real.exp (2*c*M)*Real.exp (-(c/2)*w) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hw)]
  have h2 : Real.exp (-((δ/2)/4)*W) ≤ Real.exp (δ*M/4)*Real.exp (-(δ/16)*w) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hw)]
  nlinarith [mul_nonneg (Real.exp_pos (2*c*M)).le (Real.exp_pos (-(δ/16)*w)).le,
    mul_nonneg (Real.exp_pos (δ*M/4)).le (Real.exp_pos (-(c/2)*w)).le]

/-- Positively separated Brownian observation times have an integrable
separable envelope in physical coordinates, by
`hermiteExtendedFiniteKernel_edge_uniform_bound` and `brownian_edge_clock_uniform`
(Adler–van Moerbeke, Proposition 7.1 and DOV §2). -/
theorem brownian_positive_time_uniform_bound (T M δ : ℝ)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hδ : 0 < δ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      IntegrableOn (fun u : ℝ => Real.exp (-c*u) + Real.exp (-(δ/16)*u)) (Set.Ici (-M)) ∧
      ∀ᶠ n : ℕ in atTop, ∀ x y u v : ℝ, |x| ≤ T → |y| ≤ T → δ ≤ y-x →
        -M ≤ u → -M ≤ v →
        let h := (n : ℝ)^(-(1 : ℝ)/3)
        let d := (Real.log (1+2*y*h)-Real.log (1+2*x*h))/(2*h)
        let U := (u + 2*x^2/(1+x*h+Real.sqrt (1+2*x*h)))/Real.sqrt (1+2*x*h)
        let V := (v + 2*y^2/(1+y*h+Real.sqrt (1+2*y*h)))/Real.sqrt (1+2*y*h)
        (0 < 1+2*x*h ∧ 0 < 1+2*y*h) ∧
        |Real.sqrt h * Real.exp ((n : ℝ)*(d*h)) *
          hermiteExtendedFiniteKernel n (d*h) (2*Real.sqrt n+Real.sqrt h*U)
            (2*Real.sqrt n+Real.sqrt h*V)| ≤
          C * (Real.exp (-c*u) + Real.exp (-(δ/16)*u)) *
            (Real.exp (-c*v) + Real.exp (-(δ/16)*v)) := by
  let a := δ/2
  let b := 4*T+δ+1
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a ≤ b := by dsimp [a,b]; linarith
  obtain ⟨C, c, hC, hc, _, hb⟩ :=
    hermiteExtendedFiniteKernel_edge_uniform_bound a b (3*M) ha hab (by positivity)
  have hi : IntegrableOn (fun u : ℝ => Real.exp (-(c/2)*u) + Real.exp (-(δ/16)*u)) (Set.Ici (-M))
    := by
    apply IntegrableOn.add
    · exact (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).2
        (exp_neg_integrableOn_Ioi (-M) (by positivity))
    · exact (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).2
        (exp_neg_integrableOn_Ioi (-M) (by positivity))
  let K := Real.exp (2*c*M) + Real.exp (δ*M/4)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨C*K^2, c/2, by positivity, by positivity, hi, ?_⟩
  -- The mesh is eventually positive and uniformly small on the time window.
  have ht : Tendsto (fun n : ℕ => 2*T*((n : ℝ)^(-(1 : ℝ)/3))) atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℕ => (n : ℝ)^(-(1 : ℝ)/3)) atTop (𝓝 0) := by
      simpa only [neg_div, Function.comp_def] using
        (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/3 by norm_num)).comp
          (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    simpa using tendsto_const_nhds.mul hh
  filter_upwards [hb, ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2),
    eventually_gt_atTop 0] with n hn hs hn0
  intro x y u v hx hy hxy hu hv
  let h := (n : ℝ)^(-(1 : ℝ)/3)
  let d := (Real.log (1+2*y*h)-Real.log (1+2*x*h))/(2*h)
  let U := (u + 2*x^2/(1+x*h+Real.sqrt (1+2*x*h)))/Real.sqrt (1+2*x*h)
  let V := (v + 2*y^2/(1+y*h+Real.sqrt (1+2*y*h)))/Real.sqrt (1+2*y*h)
  have hh : 0 < h := Real.rpow_pos_of_pos (by exact_mod_cast hn0) _
  have hu0 := brownian_edge_threshold_uniform T M h hM hh.le hs.le x u hx hu
  have hv0 := brownian_edge_threshold_uniform T M h hM hh.le hs.le y v hy hv
  have hclock := brownian_edge_clock_uniform T h x y hh hs.le hx hy (by linarith)
  have had : a ≤ d := by dsimp [a,d]; linarith [hclock.1]
  have hdb : d ≤ b := by
    dsimp [b,d]
    have hx' := abs_le.mp hx
    have hy' := abs_le.mp hy
    linarith [hclock.2]
  have hU : -(3*M) ≤ U := by dsimp [U]; linarith [hu0.2.2.2]
  have hV : -(3*M) ≤ V := by dsimp [V]; linarith [hv0.2.2.2]
  -- Transfer each exponential factor using the physical-coordinate lower bound.
  have hfu := brownian_edge_exp_bound c δ M u U hc hδ hu0.2.2.2
  have hfv := brownian_edge_exp_bound c δ M v V hc hδ hv0.2.2.2
  have hbase := hn d U V had hdb hU hV
  dsimp only at hbase ⊢
  refine ⟨⟨by simpa only [h] using lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hu0.1,
    by simpa only [h] using lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hv0.1⟩, ?_⟩
  have hq : 0 ≤ Real.exp (-c*V) + Real.exp (-(a/4)*V) := by positivity
  have hp' : 0 ≤ K*(Real.exp (-(c/2)*u)+Real.exp (-(δ/16)*u)) := by positivity
  have hprod := mul_le_mul hfu hfv hq hp'
  calc
    _ ≤ C * (Real.exp (-c*U) + Real.exp (-(a/4)*U)) *
        (Real.exp (-c*V) + Real.exp (-(a/4)*V)) := hbase
    _ ≤ C * (K*(Real.exp (-(c/2)*u)+Real.exp (-(δ/16)*u))) *
        (K*(Real.exp (-(c/2)*v)+Real.exp (-(δ/16)*v))) := by
          simpa only [a, K, mul_assoc] using mul_le_mul_of_nonneg_left hprod hC.le
    _ = _ := by ring

/-- Nonpositive Brownian clock separations have an integrable physical-coordinate
 envelope, by `hermiteOccupied_edge_uniform_bound` and
 `brownian_edge_clock_uniform` (Adler–van Moerbeke, Proposition 7.1; DOV §2). -/
theorem brownian_nonpos_time_uniform_bound (T M : ℝ) (hM : 0 ≤ M) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      IntegrableOn (fun u : ℝ => Real.exp (-c*u)) (Set.Ici (-M)) ∧
      ∀ᶠ n : ℕ in atTop, ∀ x y u v : ℝ, |x| ≤ T → |y| ≤ T → y ≤ x →
        -M ≤ u → -M ≤ v →
        let h := (n : ℝ)^(-(1 : ℝ)/3)
        let d := (Real.log (1+2*y*h)-Real.log (1+2*x*h))/(2*h)
        let U := (u + 2*x^2/(1+x*h+Real.sqrt (1+2*x*h)))/Real.sqrt (1+2*x*h)
        let V := (v + 2*y^2/(1+y*h+Real.sqrt (1+2*y*h)))/Real.sqrt (1+2*y*h)
        (0 < 1+2*x*h ∧ 0 < 1+2*y*h) ∧
        |Real.sqrt h * Real.exp ((n : ℝ)*(d*h)) *
          hermiteExtendedFiniteKernel n (d*h) (2*Real.sqrt n+Real.sqrt h*U)
            (2*Real.sqrt n+Real.sqrt h*V)| ≤ C * Real.exp (-c*(u+v)) := by
  obtain ⟨C, c, hC, hc, _, hb⟩ := hermiteOccupied_edge_uniform_bound (3*M) (4*T) (by positivity)
  have hi : IntegrableOn (fun u : ℝ => Real.exp (-(c/2)*u)) (Set.Ici (-M)) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).2
      (exp_neg_integrableOn_Ioi (-M) (by positivity))
  refine ⟨C * Real.exp (4*c*M), c/2, by positivity, by positivity, hi, ?_⟩
  -- On the bounded time window the positive mesh is eventually small.
  have ht : Tendsto (fun n : ℕ => 2*T*((n : ℝ)^(-(1 : ℝ)/3))) atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℕ => (n : ℝ)^(-(1 : ℝ)/3)) atTop (𝓝 0) := by
      simpa only [neg_div, Function.comp_def] using
        (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/3 by norm_num)).comp
          (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    simpa using tendsto_const_nhds.mul hh
  filter_upwards [hb, ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2),
    eventually_gt_atTop 0] with n hn hs hn0
  intro x y u v hx hy hxy hu hv
  let h := (n : ℝ)^(-(1 : ℝ)/3)
  let d := (Real.log (1+2*y*h)-Real.log (1+2*x*h))/(2*h)
  let U := (u + 2*x^2/(1+x*h+Real.sqrt (1+2*x*h)))/Real.sqrt (1+2*x*h)
  let V := (v + 2*y^2/(1+y*h+Real.sqrt (1+2*y*h)))/Real.sqrt (1+2*y*h)
  have hh : 0 < h := Real.rpow_pos_of_pos (by exact_mod_cast hn0) _
  have hu0 := brownian_edge_threshold_uniform T M h hM hh.le hs.le x u hx hu
  have hv0 := brownian_edge_threshold_uniform T M h hM hh.le hs.le y v hy hv
  have hclock := brownian_edge_clock_uniform T h y x hh hs.le hy hx hxy
  have hd : d ≤ 0 := by dsimp [d]; rw [← neg_sub, neg_div]; linarith [hclock.1]
  have hdabs : |d| ≤ 4*T := by
    rw [abs_of_nonpos hd]
    dsimp [d]
    rw [← neg_sub, neg_div]
    have hx' := abs_le.mp hx
    have hy' := abs_le.mp hy
    linarith [hclock.2]
  have hU : -(3*M) ≤ U := by dsimp [U]; linarith [hu0.2.2.2]
  have hV : -(3*M) ≤ V := by dsimp [V]; linarith [hv0.2.2.2]
  have hbase := hn d U V hdabs hU hV
  -- The nonpositive clock selects the occupied branch, also at equality.
  dsimp only at hbase ⊢
  refine ⟨⟨by simpa only [h] using lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hu0.1,
    by simpa only [h] using lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hv0.1⟩, ?_⟩
  rw [hermiteExtendedFiniteKernel_nonpos _ _ _ _ (mul_nonpos_of_nonpos_of_nonneg hd hh.le)]
  refine hbase.trans ?_
  have hexp : Real.exp (-c*(U+V)) ≤ Real.exp (4*c*M) * Real.exp (-(c/2)*(u+v)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hu0.2.2.2),
      mul_nonneg hc.le (sub_nonneg.mpr hv0.2.2.2)]
  calc
    _ ≤ C * (Real.exp (4*c*M) * Real.exp (-(c/2)*(u+v))) :=
      mul_le_mul_of_nonneg_left hexp hC.le
    _ = _ := by ring

end PathLaws.DL
