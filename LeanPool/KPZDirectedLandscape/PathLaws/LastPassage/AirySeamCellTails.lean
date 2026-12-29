/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import Mathlib.MeasureTheory.Order.Group.Lattice
public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.DyadicGaussianLogModulus

/-! Integer-site and unit-cell estimates for DOV Lemma `L:airy-max`. -/

@[expose] public section

namespace PathLaws.DL

open MeasureTheory

/-- Each coordinate event has its original probability by
`Measure.map_fst_prod` and `Measure.map_snd_prod`, as used in the
independent-path reduction in DOV `L:airy-max`. -/
theorem airy_seam_product_coordinate_events {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Set Ω) (hs : MeasurableSet s) :
    (μ.prod μ) (Prod.fst ⁻¹' s) = μ s ∧
      (μ.prod μ) (Prod.snd ⁻¹' s) = μ s := by
  constructor
  · rw [← Measure.map_apply measurable_fst hs, Measure.map_fst_prod, measure_univ, one_smul]
  · rw [← Measure.map_apply measurable_snd hs, Measure.map_snd_prod, measure_univ, one_smul]

private theorem airy_seam_parabolic_deficit {a b z x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : x - a * (1 + (a / b) ^ 3) * z ^ 2 > y - a * z ^ 2 / 2) :
    a * z ^ 2 / 2 < x - y := by
  -- The additional parabola has a nonnegative coefficient.
  have hparabola : 0 ≤ a * (a / b) ^ 3 * z ^ 2 := by positivity
  nlinarith only [h, hparabola]

/-- In DOV `E:on-Z`, crossing the parabolic threshold forces at least one of the
 two stationary increments to exceed half of the remaining quadratic deficit. -/
theorem airy_seam_parabolic_increment_split (a b z x y : ℝ)
    (ha : 0 < a) (hb : 0 < b)
    (h : x + y - a * (1 + (a / b) ^ 3) * z ^ 2 > -a * z ^ 2 / 2) :
    a * z ^ 2 / 4 < |x| ∨ a * z ^ 2 / 4 < |y| := by
  have h' : x + y - a * (1 + (a / b) ^ 3) * z ^ 2 > 0 - a * z ^ 2 / 2 := by
    linarith only [h]
  have hdeficit := airy_seam_parabolic_deficit ha hb h'
  -- Split the quadratic deficit equally between the two increments.
  by_contra hn
  push Not at hn
  have hx : x ≤ |x| := le_abs_self x
  have hy : y ≤ |y| := le_abs_self y
  linarith only [hdeficit, hn.1, hn.2, hx, hy]

/-- The rescaled larger path has the same Gaussian increment scale as the
smaller path in the application of DOV `L:airy-tails` to `E:B-eqn`. -/
theorem airy_seam_sqrt_rescaling (a b s : ℝ)
    (ha : 0 < a) (hb : 0 < b) :
    b * Real.sqrt (a ^ 2 * s / b ^ 2) = a * Real.sqrt s := by
  have h : a ^ 2 * s / b ^ 2 = (a / b) ^ 2 * s := by ring
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
    abs_of_pos (div_pos ha hb)]
  field_simp

/-- Splitting a sum of increments at half the threshold gives the event
inclusion used to combine the marginal bounds in DOV `E:B-my`. -/
theorem airy_seam_sum_increment_event_subset {Ω : Type*}
    (X Y : Ω → ℝ) (r : ℝ) :
    {ω | r < |X ω + Y ω|} ⊆
      {ω | r / 2 < |X ω|} ∪ {ω | r / 2 < |Y ω|} := by
  intro ω hω
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at h
  have htriangle := abs_add_le (X ω) (Y ω)
  simp only [Set.mem_ofPred_eq] at hω
  linarith

/-- At the origin the strict event in DOV `E:on-Z` is empty. -/
theorem airy_seam_origin_event_empty {Ω : Type*} (F : Ω → ℝ → ℝ) (a : ℝ) :
    {ω | F ω 0 > F ω 0 - a * (0 : ℝ) ^ 2 / 2} = ∅ := by
  ext ω
  simp

private theorem airy_seam_increment_tail_ordered
    (μ : Measure C(ℝ, ℝ))
    {K c : ℝ}
    (hGaussian : ∀ t s q : ℝ, 0 < s → 0 < q →
      μ {f | q * Real.sqrt s < |f t - f (t + s)|} ≤
        ENNReal.ofReal (K * Real.exp (-c * q ^ 2)))
    {u v q : ℝ} (huv : u < v) (hq : 0 < q) :
    μ {f | q * Real.sqrt (v - u) < |f v - f u|} ≤
      ENNReal.ofReal (K * Real.exp (-c * q ^ 2)) := by
  -- Use the smaller argument as the origin of the positive displacement.
  have h := hGaussian u (v - u) q (sub_pos.mpr huv) hq
  rw [show u + (v - u) = v by ring] at h
  simpa only [abs_sub_comm] using h

/-- DOV `L:airy-tails` gives the uniform Gaussian increment bound for the
stationary seam sum divided by the smaller height scale, as in `E:B-my`.
The coordinate `z` represents the physical seam `a ^ 2 * z`. -/
theorem airy_seam_normalized_increment_tail
    (μ : Measure C(ℝ, ℝ)) [IsProbabilityMeasure μ]
    {K c : ℝ} (hK : 0 < K)
    (hGaussian : ∀ t s q : ℝ, 0 < s → 0 < q →
      μ {f | q * Real.sqrt s < |f t - f (t + s)|} ≤
        ENNReal.ofReal (K * Real.exp (-c * q ^ 2)))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {u v q : ℝ} (huv : u < v) (hq : 0 < q) :
    let C := fun (w : C(ℝ, ℝ) × C(ℝ, ℝ)) z => a * w.1 z + b * w.2 (a ^ 2 * z / b ^ 2)
    (μ.prod μ) {w | q * Real.sqrt (v - u) < |C w v / a - C w u / a|} ≤
      ENNReal.ofReal (2 * K * Real.exp (-(c / 4) * q ^ 2)) := by
  intro C
  have hb : 0 < b := ha.trans_le hab
  let u' := a ^ 2 * u / b ^ 2
  let v' := a ^ 2 * v / b ^ 2
  have hdisp : v' - u' = a ^ 2 * (v - u) / b ^ 2 := by dsimp [u', v']; ring
  have huv' : u' < v' := by
    apply sub_pos.mp
    rw [hdisp]
    exact div_pos (mul_pos (sq_pos_of_pos ha) (sub_pos.mpr huv)) (sq_pos_of_pos hb)
  have hq' : 0 < q / 2 := by positivity
  let r := a * (q * Real.sqrt (v - u))
  let X := fun (w : C(ℝ, ℝ) × C(ℝ, ℝ)) => a * (w.1 v - w.1 u)
  let Y := fun (w : C(ℝ, ℝ) × C(ℝ, ℝ)) => b * (w.2 v' - w.2 u')
  let S := {f : C(ℝ, ℝ) | (q / 2) * Real.sqrt (v - u) < |f v - f u|}
  let T := {g : C(ℝ, ℝ) | (q / 2) * Real.sqrt (v' - u') < |g v' - g u'|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const
    (((ContinuousMap.measurable_eval v).sub (ContinuousMap.measurable_eval u)).abs)
  have hT : MeasurableSet T := measurableSet_lt measurable_const
    (((ContinuousMap.measurable_eval v').sub (ContinuousMap.measurable_eval u')).abs)
  -- Each rescaled increment event is a pullback through its product projection.
  have hfst : {w | r / 2 < |X w|} = Prod.fst ⁻¹' S := by
    ext w
    change r / 2 < |a * (w.1 v - w.1 u)| ↔
      (q / 2) * Real.sqrt (v - u) < |w.1 v - w.1 u|
    rw [abs_mul, abs_of_pos ha, show r / 2 = a * ((q / 2) * Real.sqrt (v - u)) by
      dsimp [r]; ring, mul_lt_mul_iff_of_pos_left ha]
  have hsqrt : b * Real.sqrt (v' - u') = a * Real.sqrt (v - u) := by
    rw [hdisp, airy_seam_sqrt_rescaling a b (v - u) ha hb]
  have hsnd : {w | r / 2 < |Y w|} = Prod.snd ⁻¹' T := by
    ext w
    change r / 2 < |b * (w.2 v' - w.2 u')| ↔
      (q / 2) * Real.sqrt (v' - u') < |w.2 v' - w.2 u'|
    have hr : r / 2 = b * ((q / 2) * Real.sqrt (v' - u')) := by
      calc
        _ = (q / 2) * (a * Real.sqrt (v - u)) := by dsimp [r]; ring
        _ = _ := by rw [← hsqrt]; ring
    rw [hr, abs_mul, abs_of_pos hb, mul_lt_mul_iff_of_pos_left hb]
  have hnormalize :
      {w | q * Real.sqrt (v - u) < |C w v / a - C w u / a|} = {w | r < |X w + Y w|} := by
    ext w
    change q * Real.sqrt (v - u) < |C w v / a - C w u / a| ↔ r < |X w + Y w|
    have hΔ : C w v - C w u = X w + Y w := by dsimp [C, X, Y, u', v']; ring
    rw [← sub_div, hΔ, abs_div, abs_of_pos ha, lt_div_iff₀ ha, mul_comm]
  have hboundS := airy_seam_increment_tail_ordered μ hGaussian huv hq'
  have hboundT := airy_seam_increment_tail_ordered μ hGaussian huv' hq'
  -- Split at half the threshold and evaluate the two marginal probabilities.
  rw [hnormalize]
  calc
    _ ≤ (μ.prod μ) ({w | r / 2 < |X w|} ∪ {w | r / 2 < |Y w|}) :=
      measure_mono (airy_seam_sum_increment_event_subset X Y r)
    _ ≤ (μ.prod μ) {w | r / 2 < |X w|} + (μ.prod μ) {w | r / 2 < |Y w|} :=
      measure_union_le _ _
    _ = μ S + μ T := by
      rw [hfst, hsnd, (airy_seam_product_coordinate_events μ S hS).1,
        (airy_seam_product_coordinate_events μ T hT).2]
    _ ≤ ENNReal.ofReal (K * Real.exp (-c * (q / 2) ^ 2)) +
        ENNReal.ofReal (K * Real.exp (-c * (q / 2) ^ 2)) := add_le_add hboundS hboundT
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      rw [show -c * (q / 2) ^ 2 = -(c / 4) * q ^ 2 by ring]
      ring

private theorem airy_seam_one_point_increment_tail
    (μ : Measure C(ℝ, ℝ)) {L k : ℝ} (hL : 0 < L)
    (hOnePoint : ∀ t m : ℝ, 0 < m →
      μ {f | m < |f t|} ≤ ENNReal.ofReal (L * Real.exp (-k * m ^ ((3 : ℝ) / 2))))
    (u v r : ℝ) (hr : 0 < r) :
    μ {f | 2 * r < |f v - f u|} ≤
      ENNReal.ofReal (2 * L * Real.exp (-k * r ^ ((3 : ℝ) / 2))) := by
  -- An increment above twice the threshold forces one endpoint above it.
  have hsubset : {f : C(ℝ, ℝ) | 2 * r < |f v - f u|} ⊆
      {f | r < |f v|} ∪ {f | r < |f u|} := by
    intro f hf
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hn
    have htriangle : |f v - f u| ≤ |f v| + |f u| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (f v) (-f u)
    simp only [Set.mem_ofPred_eq] at hf
    linarith only [hf, hn.1, hn.2, htriangle]
  calc
    _ ≤ μ ({f | r < |f v|} ∪ {f | r < |f u|}) := measure_mono hsubset
    _ ≤ μ {f | r < |f v|} + μ {f | r < |f u|} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (L * Real.exp (-k * r ^ ((3 : ℝ) / 2))) +
        ENNReal.ofReal (L * Real.exp (-k * r ^ ((3 : ℝ) / 2))) :=
      add_le_add (hOnePoint v r hr) (hOnePoint u r hr)
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

private theorem airy_seam_one_point_exponent {x D r : ℝ}
    (hD : 0 < D) (hr : x ^ 2 / D ≤ r) :
    |x| ^ 3 / D ^ ((3 : ℝ) / 2) ≤ r ^ ((3 : ℝ) / 2) := by
  calc
    _ = (x ^ 2 / D) ^ ((3 : ℝ) / 2) := by
      rw [Real.div_rpow (sq_nonneg _) hD.le, ← sq_abs x, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (abs_nonneg x), show ((2 : ℕ) : ℝ) * (3 / 2) = (3 : ℕ) by norm_num,
        Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hr (by norm_num)

private theorem airy_seam_exp_tail_le {A B d e p : ℝ}
    (hAB : A ≤ B) (hed : e ≤ d) (hp : 0 ≤ p) (hB : 0 ≤ B) :
    ENNReal.ofReal (A * Real.exp (-d * p)) ≤ ENNReal.ofReal (B * Real.exp (-e * p)) :=
  ENNReal.ofReal_le_ofReal (mul_le_mul hAB (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hed) hp)) (Real.exp_nonneg _) hB)

/-- DOV `E:on-Z` on the signed integer lattice in units of the smaller
spatial scale. For the two marginal estimates in `E:B-eqn`, use the
absolute one-point tail from `T:TW-airy` for the smaller process and for
the larger process at comparable scales. At or above the cutoff, use
`L:airy-tails` for the larger process. The strict origin event is empty. -/
theorem airy_seam_integer_site_tail
    (μ : Measure C(ℝ, ℝ)) [IsProbabilityMeasure μ]
    {K c : ℝ} (hK : 0 < K) (hc : 0 < c)
    (hGaussian : ∀ t s q : ℝ, 0 < s → 0 < q →
      μ {f | q * Real.sqrt s < |f t - f (t + s)|} ≤
        ENNReal.ofReal (K * Real.exp (-c * q ^ 2)))
    {L k : ℝ} (hL : 0 < L) (hk : 0 < k)
    (hOnePoint : ∀ t m : ℝ, 0 < m →
      μ {f | m < |f t|} ≤ ENNReal.ofReal (L * Real.exp (-k * m ^ ((3 : ℝ) / 2)))) :
    ∃ A d : ℝ, 0 < A ∧ 0 < d ∧ ∀ {a b : ℝ}, 0 < a → a ≤ b → ∀ j : ℤ,
      let F := fun (w : C(ℝ, ℝ) × C(ℝ, ℝ)) z =>
        a * w.1 z + b * w.2 (a ^ 2 * z / b ^ 2) - a * (1 + (a / b) ^ 3) * z ^ 2
      (μ.prod μ) {w | F w j > F w 0 - a * (j : ℝ) ^ 2 / 2} ≤
        ENNReal.ofReal (A * Real.exp (-d * |(j : ℝ)| ^ 3)) := by
  let cutoff : ℝ := (28 : ℝ) ^ ((1 : ℝ) / 3)
  have hcut : 1 ≤ cutoff := Real.one_le_rpow (by norm_num) (by norm_num)
  have hcut0 : 0 < cutoff := zero_lt_one.trans_le hcut
  let d₁ := k / (8 * cutoff) ^ ((3 : ℝ) / 2)
  let d := min d₁ (c / 16)
  let B := max (2 * L) K
  have hB : 0 < B := hK.trans_le (le_max_right _ _)
  refine ⟨2 * L + B, d, by positivity, lt_min (by dsimp [d₁]; positivity) (by positivity), ?_⟩
  intro a b ha hab j F
  by_cases hj : j = 0
  · subst j
    rw [Int.cast_zero, airy_seam_origin_event_empty, measure_empty]
    exact zero_le
  let x : ℝ := j
  have hx : x ≠ 0 := by
    change (j : ℝ) ≠ 0
    exact_mod_cast hj
  have hb := ha.trans_le hab
  let v := a ^ 2 * x / b ^ 2
  let r₁ := x ^ 2 / 8
  let r₂ := a * x ^ 2 / (8 * b)
  let S := {f : C(ℝ, ℝ) | 2 * r₁ < |f x - f 0|}
  let T := {g : C(ℝ, ℝ) | 2 * r₂ < |g v - g 0|}
  -- The parabola forces one of the two marginal quarter-threshold events.
  have hsplit : {w | F w j > F w 0 - a * (j : ℝ) ^ 2 / 2} ⊆
      Prod.fst ⁻¹' S ∪ Prod.snd ⁻¹' T := by
    intro w hw
    change a * w.1 x + b * w.2 v - a * (1 + (a / b) ^ 3) * x ^ 2 >
      a * w.1 0 + b * w.2 (a ^ 2 * 0 / b ^ 2) -
        a * (1 + (a / b) ^ 3) * (0 : ℝ) ^ 2 - a * x ^ 2 / 2 at hw
    rw [mul_zero, zero_div, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero] at hw
    have hdeficit : a * (w.1 x - w.1 0) + b * (w.2 v - w.2 0) -
        a * (1 + (a / b) ^ 3) * x ^ 2 > -a * x ^ 2 / 2 := by linarith only [hw]
    rcases airy_seam_parabolic_increment_split a b x _ _ ha hb hdeficit with h | h
    · left
      change 2 * r₁ < |w.1 x - w.1 0|
      apply (mul_lt_mul_iff_of_pos_left ha).mp
      rw [show a * (2 * r₁) = a * x ^ 2 / 4 by dsimp [r₁]; ring]
      simpa only [abs_mul, abs_of_pos ha] using h
    · right
      change 2 * r₂ < |w.2 v - w.2 0|
      apply (mul_lt_mul_iff_of_pos_left hb).mp
      rw [show b * (2 * r₂) = a * x ^ 2 / 4 by dsimp [r₂]; field_simp; ring]
      simpa only [abs_mul, abs_of_pos hb] using h
  have hS : MeasurableSet S := measurableSet_lt measurable_const
    (((ContinuousMap.measurable_eval x).sub (ContinuousMap.measurable_eval 0)).abs)
  have hT : MeasurableSet T := measurableSet_lt measurable_const
    (((ContinuousMap.measurable_eval v).sub (ContinuousMap.measurable_eval 0)).abs)
  -- A common one-point rate follows by raising the uniform endpoint threshold to 3/2.
  have hpoint {r : ℝ} (hr : x ^ 2 / (8 * cutoff) ≤ r) :
      ENNReal.ofReal (2 * L * Real.exp (-k * r ^ ((3 : ℝ) / 2))) ≤
        ENNReal.ofReal (2 * L * Real.exp (-d * |x| ^ 3)) := by
    have hpow := airy_seam_one_point_exponent (x := x) (by positivity : 0 < 8 * cutoff) hr
    have hexp : -k * r ^ ((3 : ℝ) / 2) ≤ -d₁ * |x| ^ 3 := by
      calc
        _ ≤ -k * (|x| ^ 3 / (8 * cutoff) ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonpos_left hpow (neg_nonpos.mpr hk.le)
        _ = _ := by dsimp [d₁]; ring
    exact (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity))).trans
        (airy_seam_exp_tail_le le_rfl (min_le_left _ _) (by positivity) (by positivity))
  -- For the smaller process, each unscaled endpoint is tested at x²/8.
  have hsmall : μ S ≤ ENNReal.ofReal (2 * L * Real.exp (-d * |x| ^ 3)) :=
    (airy_seam_one_point_increment_tail μ hL hOnePoint 0 x r₁
      (div_pos (sq_pos_of_ne_zero hx) (by norm_num))).trans
      (hpoint (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith only [hcut])))
  have hlarge : μ T ≤ ENNReal.ofReal (B * Real.exp (-d * |x| ^ 3)) := by
    by_cases hscale : cutoff * a ≤ b
    · -- At or above the cutoff, use the Gaussian law at the rescaled displacement.
      have hvabs : |v| = a ^ 2 * |x| / b ^ 2 := by
        dsimp [v]
        rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg a), abs_of_nonneg (sq_nonneg b)]
      have hsqrt : b * Real.sqrt |v| = a * Real.sqrt |x| := by
        rw [hvabs, airy_seam_sqrt_rescaling a b |x| ha hb]
      let q := |x| * Real.sqrt |x| / 4
      have hq : 0 < q := by
        dsimp [q]
        exact div_pos (mul_pos (abs_pos.mpr hx) (Real.sqrt_pos.mpr (abs_pos.mpr hx))) (by norm_num)
      have hsq : Real.sqrt |x| ^ 2 = |x| := Real.sq_sqrt (abs_nonneg _)
      have hthreshold : q * Real.sqrt |v| = 2 * r₂ := by
        apply (mul_left_cancel₀ hb.ne')
        calc
          b * (q * Real.sqrt |v|) = q * (b * Real.sqrt |v|) := by ring
          _ = a * (|x| * Real.sqrt |x| ^ 2 / 4) := by rw [hsqrt]; dsimp [q]; ring
          _ = a * (|x| ^ 2 / 4) := by rw [hsq, pow_two]
          _ = b * (2 * r₂) := by rw [sq_abs]; dsimp [r₂]; field_simp; ring
      have hqpow : q ^ 2 = |x| ^ 3 / 16 := by
        dsimp [q]
        rw [div_pow, mul_pow, hsq]
        ring
      have hv : v ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero _ ha.ne') hx) (pow_ne_zero _ hb.ne')
      -- Signed sites use the earlier endpoint as the start of the positive displacement.
      have hGaussianTail : μ {g | q * Real.sqrt |v| < |g v - g 0|} ≤
          ENNReal.ofReal (K * Real.exp (-c * q ^ 2)) := by
        rcases lt_or_gt_of_ne hv with hn | hp
        · simpa only [zero_sub, abs_of_neg hn, abs_sub_comm] using
            (airy_seam_increment_tail_ordered μ hGaussian hn hq)
        · simpa only [sub_zero, abs_of_pos hp] using
            (airy_seam_increment_tail_ordered μ hGaussian hp hq)
      change μ {g | 2 * r₂ < |g v - g 0|} ≤ _
      rw [← hthreshold]
      apply hGaussianTail.trans
      rw [hqpow, show -c * (|x| ^ 3 / 16) = -(c / 16) * |x| ^ 3 by ring]
      exact airy_seam_exp_tail_le (le_max_right _ _) (min_le_right _ _) (by positivity) hB.le
    · -- At comparable scales, compare the unscaled endpoint threshold using the cutoff.
      have hr₂ : 0 < r₂ := div_pos (mul_pos ha (sq_pos_of_ne_zero hx)) (by positivity)
      have hcompare : x ^ 2 / (8 * cutoff) ≤ r₂ := by
        apply (div_le_div_iff₀ (by positivity : 0 < 8 * cutoff) (by positivity : 0 < 8 * b)).mpr
        calc
          x ^ 2 * (8 * b) = (8 * x ^ 2) * b := by ring
          _ ≤ (8 * x ^ 2) * (cutoff * a) :=
            mul_le_mul_of_nonneg_left (le_of_not_ge hscale) (by positivity)
          _ = a * x ^ 2 * (8 * cutoff) := by ring
      exact (airy_seam_one_point_increment_tail μ hL hOnePoint 0 v r₂ hr₂).trans
        ((hpoint hcompare).trans
          (airy_seam_exp_tail_le (le_max_left _ _) le_rfl (by positivity) hB.le))
  -- Pull back the measurable marginal events through the product projections.
  calc
    _ ≤ (μ.prod μ) (Prod.fst ⁻¹' S ∪ Prod.snd ⁻¹' T) := measure_mono hsplit
    _ ≤ (μ.prod μ) (Prod.fst ⁻¹' S) + (μ.prod μ) (Prod.snd ⁻¹' T) := measure_union_le _ _
    _ = μ S + μ T := by rw [(airy_seam_product_coordinate_events μ S hS).1,
      (airy_seam_product_coordinate_events μ T hT).2]
    _ ≤ ENNReal.ofReal (2 * L * Real.exp (-d * |x| ^ 3)) +
        ENNReal.ofReal (B * Real.exp (-d * |x| ^ 3)) := add_le_add hsmall hlarge
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]

private theorem airy_seam_unit_log_factor_le {s : ℝ} (hs : 0 < s) :
    Real.sqrt (s * Real.log (2 / s)) ≤ 2 := by
  -- Multiplying log x ≤ x − 1 by the displacement bounds the squared factor.
  have hlog := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 2) hs)) hs.le
  have heval : s * (2 / s - 1) = 2 - s := by field_simp
  rw [heval] at hlog
  exact (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hlog, hs]⟩)

private theorem airy_seam_modulus_tail
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : Ω → ℝ) {D d K : ℝ} (hD : 0 < D) (hd : 0 < d) (hK : 0 < K)
    (htail : ∀ t : ℝ, 1 ≤ t →
      μ {ω | D * t < M ω} ≤ ENNReal.ofReal (D * K * Real.exp (-d * t ^ 2)))
    {m : ℝ} (hm : 0 < m) :
    μ {ω | m < 2 * M ω} ≤
      ENNReal.ofReal ((1 + D * K) * Real.exp d * Real.exp (-(d / (2 * D) ^ 2) * m ^ 2)) := by
  let t := m / (2 * D)
  have hscale : -(d / (2 * D) ^ 2) * m ^ 2 = -d * t ^ 2 := by
    dsimp [t]
    rw [div_pow]
    ring
  rw [hscale, mul_assoc, ← Real.exp_add]
  -- For small thresholds the probability bound by one fills the gap in the dyadic tail.
  by_cases ht : 1 ≤ t
  · have hevent : {ω | m < 2 * M ω} = {ω | D * t < M ω} := by
      ext ω
      change m < 2 * M ω ↔ D * t < M ω
      rw [show D * t = m / 2 by dsimp [t]; field_simp, div_lt_iff₀ (by norm_num)]
      rw [mul_comm (M ω)]
    rw [hevent]
    apply (htail t ht).trans
    apply ENNReal.ofReal_le_ofReal
    gcongr
    · linarith
    · linarith
  · have ht0 : 0 ≤ t := by dsimp [t]; positivity
    have hsq : t ^ 2 ≤ 1 := by nlinarith only [ht0, le_of_not_ge ht, sq_nonneg (1 - t)]
    have hpow : d * t ^ 2 ≤ d := by simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left hsq hd.le)
    have hexp : 1 ≤ Real.exp (d + -d * t ^ 2) :=
      Real.one_le_exp (by linarith only [hpow])
    calc
      _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = ENNReal.ofReal 1 := by rw [measure_univ, ENNReal.ofReal_one]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        calc
          1 ≤ (1 + D * K) * 1 := by rw [mul_one]; linarith [mul_pos hD hK]
          _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity))

/-- DOV `E:B-cb` on closed unit cells in the coordinates of the smaller
spatial scale, using `gaussianDyadic_random_modulus`. In the cell
`[j, j + 1]` the anchor is the endpoint closer to zero. The strict event,
written with a point in the cell, is the measurable strict tail event for
the maximum absolute oscillation. The constants are uniform over the cell
position and both height scales. -/
theorem airy_seam_unit_cell_tail
    (μ : Measure C(ℝ, ℝ)) [IsProbabilityMeasure μ]
    {K c : ℝ} (hK : 0 < K) (hc : 0 < c)
    (hGaussian : ∀ t s q : ℝ, 0 < s → 0 < q →
      μ {f | q * Real.sqrt s < |f t - f (t + s)|} ≤
        ENNReal.ofReal (K * Real.exp (-c * q ^ 2))) :
    ∃ A d : ℝ, 0 < A ∧ 0 < d ∧
      ∀ {a b : ℝ}, 0 < a → a ≤ b → ∀ (j : ℤ) (m : ℝ), 0 < m →
      let C := fun (w : C(ℝ, ℝ) × C(ℝ, ℝ)) z => a * w.1 z + b * w.2 (a ^ 2 * z / b ^ 2)
      let e : ℝ := if j < 0 then (j : ℝ) + 1 else j
      let E := {w | ∃ z ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1), m * a < |C w z - C w e|}
      MeasurableSet E ∧ (μ.prod μ) E ≤ ENNReal.ofReal (A * Real.exp (-d * m ^ 2)) := by
  obtain ⟨D, d, hD, hd, hmod⟩ := gaussianDyadic_random_modulus (c / 4) (by positivity)
  let K₁ := max 1 (2 * K)
  have hK₁ : 0 < K₁ := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨(1 + D * K₁) * Real.exp d, d / (2 * D) ^ 2, by positivity, by positivity, ?_⟩
  intro a b ha hab j m hm C e E
  -- Translate the cell to the unit interval and divide the sum by the smaller scale.
  let Z (w : C(ℝ, ℝ) × C(ℝ, ℝ)) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun u => C w ((j : ℝ) + u) / a, by
      have h₁ : Continuous fun u : Set.Icc (0 : ℝ) 1 => (j : ℝ) + (u : ℝ) :=
        continuous_const.add continuous_subtypeVal
      have h₂ : Continuous fun u : Set.Icc (0 : ℝ) 1 =>
          a ^ 2 * ((j : ℝ) + (u : ℝ)) / b ^ 2 :=
        (continuous_const.mul h₁).div_const _
      exact ((continuous_const.mul (w.1.continuous.comp h₁)).add
        (continuous_const.mul (w.2.continuous.comp h₂))).div_const _⟩
  have hZ : Measurable Z := ContinuousMap.measurable_iff_eval.mpr fun u => by
    change Measurable fun w : C(ℝ, ℝ) × C(ℝ, ℝ) => C w ((j : ℝ) + u) / a
    exact ((((ContinuousMap.measurable_eval _).comp measurable_fst).const_mul a).add
      (((ContinuousMap.measurable_eval _).comp measurable_snd).const_mul b)).div_const a
  obtain ⟨M, _, hM0, hM, htail⟩ := hmod (μ.prod μ) Z hZ K₁ hK₁ (by
    intro u v huv q hq
    -- Translation cancels in the displacement, so the constants are unchanged.
    have huv' : (j : ℝ) + (u : ℝ) < (j : ℝ) + (v : ℝ) := add_lt_add_right huv _
    have hdisp : (j : ℝ) + (v : ℝ) - ((j : ℝ) + (u : ℝ)) = (v : ℝ) - u := by ring
    rcases hq.eq_or_lt with hzero | hpos
    · subst q
      have hpref : 1 ≤ K₁ := le_max_left _ _
      calc
        _ ≤ (μ.prod μ) Set.univ := measure_mono (Set.subset_univ _)
        _ = ENNReal.ofReal 1 := by rw [measure_univ, ENNReal.ofReal_one]
        _ ≤ _ := by simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero,
          Real.exp_zero, mul_one] using ENNReal.ofReal_le_ofReal hpref
    · have h := airy_seam_normalized_increment_tail μ hK hGaussian ha hab huv' hpos
      rw [hdisp] at h
      exact h.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_right 1 (2 * K)) (Real.exp_nonneg _))))
  -- Center the continuous unit path at the endpoint nearer the origin.
  let e' : Set.Icc (0 : ℝ) 1 := if j < 0 then ⟨1, by simp⟩ else ⟨0, by simp⟩
  have he : (j : ℝ) + (e' : ℝ) = e := by
    by_cases hj : j < 0 <;> simp [e', e, hj]
  let G (w : C(ℝ, ℝ) × C(ℝ, ℝ)) := Z w - ContinuousMap.const _ (Z w e')
  have hG : Measurable G := ContinuousMap.measurable_iff_eval.mpr fun u =>
    ((ContinuousMap.measurable_eval u).comp hZ).sub ((ContinuousMap.measurable_eval e').comp hZ)
  have hGabs (w : C(ℝ, ℝ) × C(ℝ, ℝ)) (u : Set.Icc (0 : ℝ) 1) :
      ‖G w u‖ = |C w ((j : ℝ) + u) - C w e| / a := by
    change ‖C w ((j : ℝ) + u) / a - C w ((j : ℝ) + e') / a‖ = _
    rw [he, Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos ha]
  -- The compact sup norm is the maximum of the absolute anchored increments.
  have hevent : E = {w | m < ‖G w‖} := by
    ext w
    change (∃ z ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1), m * a < |C w z - C w e|) ↔ m < ‖G w‖
    rw [← not_le, (G w).norm_le hm.le]
    push Not
    constructor
    · rintro ⟨z, hz, h⟩
      let u : Set.Icc (0 : ℝ) 1 := ⟨z - j, by constructor <;> linarith [hz.1, hz.2]⟩
      refine ⟨u, ?_⟩
      rw [hGabs, show (j : ℝ) + (u : ℝ) = z by dsimp [u]; ring, lt_div_iff₀ ha]
      exact h
    · rintro ⟨u, h⟩
      rw [hGabs, lt_div_iff₀ ha] at h
      exact ⟨(j : ℝ) + u, ⟨by linarith [u.property.1], by linarith [u.property.2]⟩, h⟩
  refine ⟨hevent ▸ measurableSet_lt measurable_const hG.norm, ?_⟩
  -- On the full-measure modulus event, the logarithmic factor is uniformly bounded.
  have hsup : ∀ᵐ w ∂(μ.prod μ), ‖G w‖ ≤ 2 * M w := by
    filter_upwards [hM] with w hw
    apply (G w).norm_le (by have := hM0 w; positivity) |>.mpr
    have hordered (u v : Set.Icc (0 : ℝ) 1) (huv : (u : ℝ) < v) :
        |Z w v - Z w u| ≤ 2 * M w :=
      (hw u v huv).trans (by
        rw [mul_comm (2 : ℝ)]
        exact mul_le_mul_of_nonneg_left (airy_seam_unit_log_factor_le (sub_pos.mpr huv)) (hM0 w))
    intro u
    change |Z w u - Z w e'| ≤ _
    rcases lt_trichotomy (u : ℝ) (e' : ℝ) with h | h | h
    · rw [abs_sub_comm]
      exact hordered u e' h
    · have hue : u = e' := Subtype.ext h
      rw [hue, sub_self, abs_zero]
      exact mul_nonneg (by norm_num) (hM0 w)
    · exact hordered e' u h
  rw [hevent]
  calc
    _ ≤ (μ.prod μ) {w | m < 2 * M w} := by
      apply measure_mono_ae
      filter_upwards [hsup] with w hw h
      exact (show m < ‖G w‖ from h).trans_le hw
    _ ≤ _ := airy_seam_modulus_tail (μ.prod μ) M hD hd hK₁ htail hm

/-- The two seam estimates from DOV `L:airy-max`, with common constants
for the stationary top-row law and its product. Here centered means the
parabola has been removed as in `E:st-airy`. The law has the Gaussian
increment input of `L:airy-tails` and the absolute one-point tail from
`T:TW-airy`. The site estimate `E:on-Z` combines the marginal tails from `E:B-eqn`
at the printed scale cutoff. The uniform Gaussian increment bound for the
sum gives the unit-cell consequence of `E:B-cb`. -/
theorem airy_seam_site_and_cell_tails
    (μ : Measure C(ℝ, ℝ)) [IsProbabilityMeasure μ]
    (_hStationary : ∀ t : ℝ, MeasurePreserving
      (fun f : C(ℝ, ℝ) => f.comp ⟨fun s => s + t, continuous_id.add continuous_const⟩) μ μ)
    {K c : ℝ} (hK : 0 < K) (hc : 0 < c)
    (hGaussian : ∀ t s q : ℝ, 0 < s → 0 < q →
      μ {f | q * Real.sqrt s < |f t - f (t + s)|} ≤
        ENNReal.ofReal (K * Real.exp (-c * q ^ 2)))
    {L k : ℝ} (_hL : 0 < L) (_hk : 0 < k)
    (_hOnePoint : ∀ t m : ℝ, 0 < m →
      μ {f | m < |f t|} ≤ ENNReal.ofReal (L * Real.exp (-k * m ^ ((3 : ℝ) / 2)))) :
    ∃ A d : ℝ, 0 < A ∧ 0 < d ∧ ∀ {a b : ℝ}, 0 < a → a ≤ b →
      let C := fun (w : C(ℝ, ℝ) × C(ℝ, ℝ)) z => a * w.1 z + b * w.2 (a ^ 2 * z / b ^ 2)
      let F := fun w z => C w z - a * (1 + (a / b) ^ 3) * z ^ 2
      (∀ j : ℤ, (μ.prod μ) {w | F w j > F w 0 - a * (j : ℝ) ^ 2 / 2} ≤
        ENNReal.ofReal (A * Real.exp (-d * |(j : ℝ)| ^ 3))) ∧
      (∀ (j : ℤ) (m : ℝ), 0 < m →
        let e : ℝ := if j < 0 then (j : ℝ) + 1 else j
        let E := {w | ∃ z ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1), m * a < |C w z - C w e|}
        MeasurableSet E ∧ (μ.prod μ) E ≤ ENNReal.ofReal (A * Real.exp (-d * m ^ 2))) := by
  obtain ⟨B, δ, hB, hδ, hcell⟩ := airy_seam_unit_cell_tail μ hK hc hGaussian
  obtain ⟨S, σ, hS, hσ, hsite⟩ := airy_seam_integer_site_tail μ hK hc hGaussian _hL _hk _hOnePoint
  -- Enlarge the prefactor and decrease the rate to use one pair of constants.
  let A := max S B
  let d := min σ δ
  have hA : 0 < A := hB.trans_le (le_max_right _ _)
  refine ⟨A, d, hA, lt_min hσ hδ, ?_⟩
  intro a b ha hab C F
  constructor
  · intro j
    exact (hsite ha hab j).trans
      (airy_seam_exp_tail_le (le_max_left _ _) (min_le_left _ _) (by positivity) hA.le)
  · intro j m hm
    obtain ⟨hE, ht⟩ := hcell ha hab j m hm
    exact ⟨hE, ht.trans (airy_seam_exp_tail_le (le_max_right _ _) (min_le_right _ _)
      (sq_nonneg _) hA.le)⟩

end PathLaws.DL
end
