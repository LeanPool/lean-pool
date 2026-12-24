/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Saddles.BarredLength
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Saddles.FreeReference
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Cubic descent on the barred curve and the sum of its absolute integrals in real-part strips. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private noncomputable def saddle_bar_log (l u : ℝ) : ℝ :=
  Real.log (saddlesBarD l u + 2 * u) / 2

private theorem saddle_barD_sq (l u : ℝ) :
    saddlesBarD l u ^ 2 = (1 - l ^ 2) ^ 2 + 4 * u ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem saddle_bar_log_deriv {l u : ℝ} (hu : 0 < u) :
    HasDerivAt (saddle_bar_log l) (saddlesBarD l u)⁻¹ u := by
  let D := saddlesBarD l u
  have hD : 0 < D := by
    apply Real.sqrt_pos_of_pos
    positivity
  have he := ((hasDerivAt_id u).pow 2 |>.const_mul (4 : ℝ)).const_add ((1 - l ^ 2) ^ 2)
  have he' : HasDerivAt (fun x : ℝ => (1 - l ^ 2) ^ 2 + 4 * x ^ 2) (8 * u) u := by
    convert he using 1
    · rfl
    · change 8 * u = 4 * (2 * u ^ 1 * 1)
      ring
  have hs := (Real.hasDerivAt_sqrt
    (show (1 - l ^ 2) ^ 2 + 4 * u ^ 2 ≠ 0 from (by positivity : 0 < (1 - l ^ 2) ^ 2 + 4 * u ^
      2).ne')).comp u he'
  have hs' : HasDerivAt (saddlesBarD l) (4 * u / D) u := by
    convert hs using 1
    · rfl
    · change 4 * u / D = (1 / (2 * D)) * (8 * u)
      ring
  have hsum := hs'.add ((hasDerivAt_id u).const_mul (2 : ℝ))
  have hlog := (Real.hasDerivAt_log (x := D + 2 * u)
    ((by positivity : 0 < D + 2 * u).ne')).comp u hsum
  convert hlog.div_const 2 using 1
  · rfl
  · change D⁻¹ = ((D + 2 * u)⁻¹ * (4 * u / D + 2 * 1)) / 2
    field_simp
    ring

private theorem saddle_barD_decay {l u : ℝ} (hl : 0 < l) (hsmall : l ≤ 1 / 2)
    (hlu : l ≤ u) (hu : u ^ 2 ≤ 1 + (1 - l ^ 2)) :
    (saddlesBarD l u)⁻¹ ≤ 1 - u ^ 2 / 6 := by
  let D := saddlesBarD l u
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hs : D ^ 2 = (1 - l ^ 2) ^ 2 + 4 * u ^ 2 := saddle_barD_sq l u
  have hx := pow_le_pow_left₀ hl.le hlu 2
  have hl2 := pow_le_pow_left₀ hl.le hsmall 2
  norm_num at hl2
  have hρ : (1 - l ^ 2) ^ 2 ≤ 1 := by
    calc
      _ ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) (by nlinarith only [sq_nonneg l]) _
      _ = _ := one_pow 2
  have hD₁ : 1 ≤ D := (sq_le_sq₀ zero_le_one hD0).mp (by
    nlinarith only [hs, hx, sq_nonneg (l ^ 2)])
  have hD₃ : D ≤ 3 := (sq_le_sq₀ hD0 (by norm_num)).mp (by
    nlinarith only [hs, hρ, hu, sq_nonneg l])
  have hd : 0 < D := zero_lt_one.trans_le hD₁
  have hprod : D * (D + 1) ≤ 12 := by
    nlinarith only [mul_nonneg hD0 (sub_nonneg.mpr hD₃), hD₃]
  have hq : u ^ 2 / 6 * (D * (D + 1)) ≤ 2 * u ^ 2 := by
    calc
      _ ≤ u ^ 2 / 6 * 12 := mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = _ := by ring
  change D⁻¹ ≤ _
  rw [inv_le_iff_one_le_mul₀ hd]
  apply le_of_mul_le_mul_right _ (show 0 < D + 1 by positivity)
  have hgap : 2 * u ^ 2 ≤ D ^ 2 - 1 := by
    nlinarith only [hs, hx, sq_nonneg (l ^ 2)]
  calc
    _ ≤ (1 - u ^ 2 / 6) * D * (D + 1) := by
      nlinarith only [hgap, hq]

private theorem saddle_bar_log_drop {l u : ℝ} (hl : 0 < l) (hsmall : l ≤ 1 / 2)
    (hlu : l ≤ u) (hu : u ^ 2 ≤ 1 + (1 - l ^ 2)) :
    0 ≤ saddle_bar_log l u - saddle_bar_log l l ∧
      saddle_bar_log l u - saddle_bar_log l l - (u - l) ≤ -(u ^ 3 - l ^ 3) / 18 := by
  let g := saddle_bar_log l
  let f (x : ℝ) := g x - x + x ^ 3 / 18
  have hg (x : ℝ) (hx : x ∈ Icc l u) : HasDerivAt g (saddlesBarD l x)⁻¹ x :=
    saddle_bar_log_deriv (hl.trans_le hx.1)
  have hf (x : ℝ) (hx : x ∈ Icc l u) :
      HasDerivAt f ((saddlesBarD l x)⁻¹ - 1 + x ^ 2 / 6) x := by
    have hh := ((hg x hx).sub (hasDerivAt_id x)).add
      (((hasDerivAt_id x).pow 3).div_const 18)
    convert hh using 1
    · rfl
    · norm_num [id]
      ring
  have hcont {F F' : ℝ → ℝ} (h : ∀ x ∈ Icc l u, HasDerivAt F (F' x) x) :
      ContinuousOn F (Icc l u) := fun x hx => (h x hx).continuousAt.continuousWithinAt
  have hint : interior (Icc l u) ⊆ Icc l u := interior_subset
  have hmono : MonotoneOn g (Icc l u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc l u) (hcont hg)
      (fun x hx => (hg x (hint hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(hg x (hint hx)).deriv]
    exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hanti : AntitoneOn f (Icc l u) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc l u) (hcont hf)
      (fun x hx => (hf x (hint hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(hf x (hint hx)).deriv]
    have hx : x ∈ Icc l u := hint hx
    have hb := saddle_barD_decay hl hsmall hx.1
      ((pow_le_pow_left₀ (hl.le.trans hx.1) hx.2 2).trans hu)
    linarith only [hb]
  have h₁ := hmono (left_mem_Icc.mpr hlu) (right_mem_Icc.mpr hlu) hlu
  have h₂ := hanti (left_mem_Icc.mpr hlu) (right_mem_Icc.mpr hlu) hlu
  exact ⟨sub_nonneg.mpr h₁, by dsimp only [f, g] at h₂; linarith only [h₂]⟩

private theorem saddle_bar_log_at_tip (l : ℝ) :
    saddle_bar_log l l = Real.log (1 + l) := by
  have hD : saddlesBarD l l = 1 + l ^ 2 := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    change saddlesBarD l l ^ 2 = _
    rw [saddle_barD_sq]
    ring
  rw [saddle_bar_log, hD, show 1 + l ^ 2 + 2 * l = (1 + l) ^ 2 by ring, Real.log_pow]
  push_cast
  ring

private theorem saddle_bar_log_reference (ε r : TASEP.Positive) (n : ℕ+) (y p : ℤ)
    (R a θ : ℝ) (hR : 0 ≤ R) (ha : 0 < a)
    (hl' : a * Real.sqrt ε.val ≤ 1 / 2) (hH : |airyHeightCoord ε r n y p| ≤ R) :
    let l := a * Real.sqrt ε.val
    let z := saddlesBarCurve l θ
    let Z := z.re / Real.sqrt ε.val
    Real.log ‖deformWeight true ε r n y p z‖ -
      Real.log ‖deformWeight true ε r n y p (l : ℂ)‖ ≤
        -r.val * (Z ^ 3 - a ^ 3) / 18 + (R + 1) * Z := by
  let δ := Real.sqrt ε.val
  let l := a * δ
  let z := saddlesBarCurve l θ
  let u := z.re
  let ρ := 1 - l ^ 2
  let T := r.val / δ ^ 3
  let A := (airyPlusExponent true n y p : ℝ)
  let B := (airyMinusExponent true n y p : ℝ)
  have hd : 0 < δ := Real.sqrt_pos_of_pos ε.property
  have hl : 0 < l := mul_pos ha hd
  have hr : 0 < r.val := r.property
  obtain ⟨hlu, hu⟩ := saddles_barCurve_re_bounds l θ hl hl'
  obtain ⟨hp, hm⟩ := saddles_barCurve_avoids l θ hl hl'
  have hlp : 0 < 1 + l := by positivity
  have hlm : 0 < 1 - l := by linarith
  have hzp : (1 + (l : ℂ)) ≠ 0 := by exact_mod_cast hlp.ne'
  have hzm : (1 - (l : ℂ)) ≠ 0 := by exact_mod_cast hlm.ne'
  have hplus : Real.log ‖1 + z‖ = saddle_bar_log l u := by
    rw [saddle_bar_log, ← saddles_barCurve_plus_norm_sq l θ hl hl', Real.log_pow]
    push_cast
    ring
  have hlogsum : Real.log ‖1 + z‖ + Real.log ‖1 - z‖ = Real.log ρ := by
    rw [← Real.log_mul (norm_ne_zero_iff.mpr hp) (norm_ne_zero_iff.mpr hm),
      ← norm_mul, show (1 + z) * (1 - z) = 1 - z ^ 2 by ring]
    exact congrArg Real.log (saddles_barCurve_quad_norm l θ hl hl')
  have htip : Real.log ‖1 + (l : ℂ)‖ = saddle_bar_log l l := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_of_nonneg hlp.le,
      saddle_bar_log_at_tip l]
  have htipsum : Real.log ‖1 + (l : ℂ)‖ + Real.log ‖1 - (l : ℂ)‖ = Real.log ρ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_sub,
      Complex.norm_of_nonneg hlp.le, Complex.norm_of_nonneg hlm.le,
      ← Real.log_mul hlp.ne' hlm.ne', show (1 + l) * (1 - l) = ρ by dsimp [ρ]; ring]
  have hdiff : A - B - T ≤ (R + 1) / δ := by
    have he := congrArg (Int.cast : ℤ → ℝ) (airy_exponents_sub true n y p)
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, ↓reduceIte,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat] at he
    change A - B = _ at he
    have hs : δ ^ 2 = ε.val := Real.sq_sqrt ε.property.le
    have hT : r.val / (ε.val * δ) = T := by rw [← hs]; congr 1
    have hh := (abs_le.mp hH).2
    rw [airyHeightCoord, show Real.sqrt ε.val = δ by rfl, hT, Int.cast_sub] at hh
    rw [le_div_iff₀ hd]
    have hed := congrArg (fun x : ℝ => x * δ) he
    nlinarith only [hh, hed, hd]
  obtain ⟨hg₀, hg₁⟩ := saddle_bar_log_drop hl hl' hlu hu
  let G := saddle_bar_log l u - saddle_bar_log l l
  have hcube : 0 ≤ u ^ 3 - l ^ 3 :=
    sub_nonneg.mpr (pow_le_pow_left₀ hl.le hlu 3)
  have hg₂ : G ≤ u := by
    dsimp only [G]
    linarith only [hg₁, hcube, hl]
  have hM : 0 ≤ (R + 1) / δ := by positivity
  have htop : (A - B - T) * G ≤ ((R + 1) / δ) * u :=
    (mul_le_mul_of_nonneg_right hdiff hg₀).trans (mul_le_mul_of_nonneg_left hg₂ hM)
  have ht := mul_le_mul_of_nonneg_left hg₁ (show 0 ≤ T by dsimp [T]; positivity)
  have heq : T * (-(u ^ 3 - l ^ 3) / 18) = -r.val * ((u / δ) ^ 3 - a ^ 3) / 18 := by
    dsimp only [T, l]
    field_simp
  rw [heq] at ht
  change _ - _ ≤ -r.val * ((u / δ) ^ 3 - a ^ 3) / 18 + (R + 1) * (u / δ)
  rw [deformWeight_log_norm _ _ _ _ _ _ hp hm, deformWeight_log_norm _ _ _ _ _ _ hzp hzm]
  change -T * u + A * Real.log ‖1 + z‖ + B * Real.log ‖1 - z‖ -
    (-T * l + A * Real.log ‖1 + (l : ℂ)‖ + B * Real.log ‖1 - (l : ℂ)‖) ≤ _
  rw [show Real.log ‖1 - z‖ = Real.log ρ - saddle_bar_log l u by linarith only [hlogsum, hplus],
    show Real.log ‖1 - (l : ℂ)‖ = Real.log ρ - saddle_bar_log l l by linarith only [htipsum, htip],
    hplus, htip]
  change T * (G - (u - l)) ≤ _ at ht
  calc
    _ = T * (G - (u - l)) + (A - B - T) * G := by dsimp only [G]; ring
    _ ≤ -r.val * ((u / δ) ^ 3 - a ^ 3) / 18 + ((R + 1) / δ) * u := add_le_add ht htop
    _ = _ := by ring

private theorem saddle_bar_strip_series (c R : ℝ) (hc : 0 < c) (hR : 0 ≤ R) :
    Summable fun N : ℕ => ((N : ℝ) + 1) * Real.exp (-c * (N : ℝ) ^ 3 + (R + 1) * (N + 1)) := by
  have h := (Real.summable_pow_mul_exp_neg_nat_mul 1 (r := 1) zero_lt_one).add
    Real.summable_exp_neg_nat
  have hsum : Summable fun N : ℕ => ((N : ℝ) + 1) * Real.exp (-(N : ℝ)) := by
    simpa only [pow_one, neg_mul, one_mul, add_mul] using h
  apply hsum.of_norm_bounded_eventually_nat
  obtain ⟨M, hM⟩ := exists_nat_ge (max 1 ((2 * R + 3) / c))
  filter_upwards [eventually_ge_atTop M] with N hN
  have hNN := (Nat.cast_le.mpr hN : (M : ℝ) ≤ N)
  have h1 := (le_max_left 1 ((2 * R + 3) / c)).trans (hM.trans hNN)
  have h2 := (le_max_right 1 ((2 * R + 3) / c)).trans (hM.trans hNN)
  rw [div_le_iff₀ hc] at h2
  have hn := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (N : ℝ) by positivity)
  have hsq : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by
    nlinarith only [mul_nonneg (sq_nonneg (N : ℝ)) (sub_nonneg.mpr h1)]
  have hq := mul_le_mul_of_nonneg_left hsq hc.le
  rw [Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
  nlinarith only [hn, hq, mul_nonneg (show 0 ≤ R + 1 by positivity) (sub_nonneg.mpr h1)]

theorem saddles_bar_reference_integral (r : TASEP.Positive) (R a : ℝ)
    (hR : 0 ≤ R) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in positiveAtZero, ∀ (n : ℕ+) (y p : ℤ),
      |airySpatialCoord ε y p| ≤ R → |airyHeightCoord ε r n y p| ≤ R →
      let l := a * Real.sqrt ε.val
      (∫ t in -Real.pi..Real.pi,
        ‖deformWeight true ε r n y p (saddlesBarCurve l t) *
          saddlesBarVelocity l t‖) ≤ C * Real.sqrt ε.val := by
  obtain ⟨B, hB, htip⟩ := saddles_reference_tip r R a hR ha
  have hr : 0 < r.val := r.property
  let c := r.val / 18
  let E (N : ℕ) := Real.exp (-c * (N : ℝ) ^ 3 + (R + 1) * (N + 1))
  let C₀ := B * Real.exp (c * a ^ 3)
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hsum : Summable (fun N : ℕ => ((N : ℝ) + 1) * E N) :=
    saddle_bar_strip_series c R (by dsimp [c]; positivity) hR
  refine ⟨6 * C₀ * (∑' N : ℕ, ((N : ℝ) + 1) * E N), by positivity, ?_⟩
  filter_upwards [htip, (deform_mesh_tendsto.const_mul a).eventually_le_const
      (by norm_num : a * 0 < (1 : ℝ) / 2)] with ε hε hl'
  intro n y p hX hH
  let δ := Real.sqrt ε.val
  let l := a * δ
  let z := saddlesBarCurve l
  let F (t : ℝ) := ‖deformWeight true ε r n y p (z t) * saddlesBarVelocity l t‖
  let S (N : ℕ) := Icc (-Real.pi) Real.pi ∩ (fun t => (z t).re / δ) ⁻¹'
    Ico (N : ℝ) ((N : ℝ) + 1)
  have hd : 0 < δ := Real.sqrt_pos_of_pos ε.property
  have hl : 0 < l := mul_pos ha hd
  have hz := saddles_barCurve_continuous l hl hl'
  have hv := saddles_barVelocity_continuous l hl hl'
  have hF : Continuous F := by
    have hw : Continuous (fun t => deformWeight true ε r n y p (z t)) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      obtain ⟨hp, hm⟩ := saddles_barCurve_avoids l t hl hl'
      exact (deformWeight_differentiableAt true ε r n y p (z := z t)
        (fun h => hp (by change 1 + z t = 0; rw [h]; ring))
        (fun h => hm (by change 1 - z t = 0; rw [h]; ring))).continuousAt.comp
          hz.continuousAt
    exact (hw.mul hv).norm
  have hS (N : ℕ) : MeasurableSet (S N) :=
    measurableSet_Icc.inter (measurableSet_Ico.preimage
      ((Complex.continuous_re.comp hz).div_const δ).measurable)
  have hcover : ⋃ N, S N = Icc (-Real.pi) Real.pi := by
    ext t
    rw [mem_iUnion]
    refine ⟨fun ⟨N, ht⟩ => ht.1, fun ht => ?_⟩
    let x := (z t).re / δ
    have hx : 0 ≤ x := div_nonneg (saddles_barCurve_re_pos l t hl hl').le hd.le
    exact ⟨⌊x⌋₊, ht, Nat.floor_le hx, Nat.lt_floor_add_one x⟩
  have hdis : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro N M hne
    apply disjoint_left.mpr
    intro t ht hs
    have hN := ht.2
    have hM := hs.2
    rcases lt_or_gt_of_ne hne with h | h
    · have h' : (N : ℝ) + 1 ≤ M := by exact_mod_cast (show N + 1 ≤ M by omega)
      exact (hN.2.trans_le (h'.trans hM.1)).false
    · have h' : (M : ℝ) + 1 ≤ N := by exact_mod_cast (show M + 1 ≤ N by omega)
      exact (hM.2.trans_le (h'.trans hN.1)).false
  have hi := hF.continuousOn.integrableOn_compact (μ := volume) (K := Icc (-Real.pi) Real.pi)
    isCompact_Icc
  have hpieces := hasSum_integral_iUnion hS hdis (show IntegrableOn F (⋃ N, S N) from hcover ▸ hi)
  have hpiece (N : ℕ) :
      (∫ t in S N, F t) ≤ (6 * C₀ * δ) * (((N : ℝ) + 1) * E N) := by
    have hm : 0 ≤ δ * ((N : ℝ) + 1) := by positivity
    have hlength := saddles_barCurve_strip_length l (δ * ((N : ℝ) + 1)) hl hl' hm
      (hS N) inter_subset_left (fun t ht => by
        have h := (div_lt_iff₀ hd).mp ht.2.2
        linarith only [h])
    have hvint := hv.norm.continuousOn.integrableOn_compact (μ := volume)
      (K := Icc (-Real.pi) Real.pi) isCompact_Icc
    calc
      _ ≤ ∫ t in S N, (C₀ * E N) * ‖saddlesBarVelocity l t‖ := by
        apply setIntegral_mono_on (hi.mono_set inter_subset_left)
          ((hvint.mono_set inter_subset_left).const_mul _) (hS N)
        intro t ht
        have htN : (N : ℝ) ≤ (z t).re / δ := ht.2.1
        have htS : (z t).re / δ ≤ (N : ℝ) + 1 := ht.2.2.le
        have hlog := saddle_bar_log_reference ε r n y p R a t hR ha hl' hH
        change Real.log ‖deformWeight true ε r n y p (z t)‖ -
          Real.log ‖deformWeight true ε r n y p (l : ℂ)‖ ≤
            -r.val * (((z t).re / δ) ^ 3 - a ^ 3) / 18 + (R + 1) * ((z t).re / δ) at hlog
        have hup : Real.log ‖deformWeight true ε r n y p (z t)‖ -
            Real.log ‖deformWeight true ε r n y p (l : ℂ)‖ ≤
              c * a ^ 3 + (-c * (N : ℝ) ^ 3 + (R + 1) * (N + 1)) := by
          have hcu := pow_le_pow_left₀ (show 0 ≤ (N : ℝ) by positivity) htN 3
          have h₁ := mul_le_mul_of_nonneg_left hcu (show 0 ≤ c by dsimp [c]; positivity)
          have h₂ := mul_le_mul_of_nonneg_left htS (show 0 ≤ R + 1 by positivity)
          dsimp only [c] at h₁ ⊢
          nlinarith only [hlog, h₁, h₂]
        have hlp : 0 < 1 + l := by positivity
        have hlm : 0 < 1 - l := by linarith
        have hpt := saddles_deformWeight_norm_pos true ε r n y p (z := (l : ℂ))
          (by exact_mod_cast hlp.ne') (by exact_mod_cast hlm.ne')
        have ha' := saddles_barCurve_avoids l t hl hl'
        have ht' := saddles_deformWeight_norm_pos true ε r n y p (z := z t) ha'.1 ha'.2
        have hex := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp hup)
        rw [Real.exp_log ht', Real.exp_add, Real.exp_add, Real.exp_log hpt] at hex
        dsimp only [F]
        rw [norm_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        calc
          _ ≤ (Real.exp (c * a ^ 3) * E N) * ‖deformWeight true ε r n y p (l : ℂ)‖ := hex
          _ ≤ (Real.exp (c * a ^ 3) * E N) * B :=
            mul_le_mul_of_nonneg_left (hε true n y p hX hH) (by dsimp [E]; positivity)
          _ = _ := by dsimp only [C₀]; ring
      _ ≤ _ := by
        rw [integral_const_mul]
        calc
          _ ≤ (C₀ * E N) * (6 * (δ * ((N : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hlength (by dsimp [E]; positivity)
          _ = _ := by ring
  change (∫ t in -Real.pi..Real.pi, F t) ≤ _
  rw [intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le), ← integral_Icc_eq_integral_Ioc,
    ← hcover, ← hpieces.tsum_eq]
  calc
    _ ≤ ∑' N : ℕ, (6 * C₀ * δ) * (((N : ℝ) + 1) * E N) :=
      hpieces.summable.tsum_mono (hsum.mul_left _) hpiece
    _ = _ := by rw [tsum_mul_left]; ring

end KPZDirectedLandscape.KPZFixedPoint
