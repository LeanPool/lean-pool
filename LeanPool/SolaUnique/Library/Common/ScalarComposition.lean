/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import LeanPool.SolaUnique.Library.Common.Sobolev.Truncation

/-!
# Scalar inequalities and derivatives for Sobolev compositions

The positive-part estimates apply both at zero and at a shifted level.
-/

public section

namespace PLaplace

section

open Filter Topology
open scoped NNReal

/-- Young's inequality with coefficient one half on the first term. -/
theorem young_half {a Y p : ℝ} (ha : 0 ≤ a) (hY : 0 ≤ Y) (hp : 1 < p) :
    a ^ (1 - p⁻¹) * Y ^ p⁻¹ ≤ 2⁻¹ * a + 2 ^ (p - 1) * Y := by
  have hp0 : 0 < p := by linarith
  have hpi : p⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp.le
  have hw1 : 0 ≤ 1 - p⁻¹ := sub_nonneg.2 hpi
  have hw2 : 0 ≤ p⁻¹ := inv_nonneg.2 hp0.le
  have h2 : (0 : ℝ) < 2 ^ (p - 1) := Real.rpow_pos_of_pos (by norm_num) _
  have h := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 (by positivity : 0 ≤ 2⁻¹ * a)
    (mul_nonneg h2.le hY) (by ring)
  have e : (2⁻¹ * a) ^ (1 - p⁻¹) * (2 ^ (p - 1) * Y) ^ p⁻¹ = a ^ (1 - p⁻¹) * Y ^ p⁻¹ := by
    rw [Real.mul_rpow (by norm_num) ha, Real.mul_rpow h2.le hY, ← Real.rpow_mul (by norm_num)]
    have hpp : (p - 1) * p⁻¹ = 1 - p⁻¹ := by field_simp
    rw [hpp, Real.inv_rpow (by norm_num)]
    have h2w : (0 : ℝ) < 2 ^ (1 - p⁻¹) := Real.rpow_pos_of_pos (by norm_num) _
    field_simp
  rw [e] at h
  have h1 : (1 - p⁻¹) * (2⁻¹ * a) ≤ 2⁻¹ * a :=
    mul_le_of_le_one_left (by positivity) (by linarith)
  have h3 : p⁻¹ * (2 ^ (p - 1) * Y) ≤ 2 ^ (p - 1) * Y :=
    mul_le_of_le_one_left (mul_nonneg h2.le hY) hpi
  linarith

/-- A factor of the base increments a real exponent by one. -/
theorem rpow_sub_one_mul {p a : ℝ} (hp : 1 < p) (ha : 0 ≤ a) : a ^ (p - 1) * a = a ^ p := by
  rcases ha.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), zero_mul]
  · rw [Real.rpow_sub_one h.ne', div_mul_cancel₀ _ h.ne']

/-- Young's inequality with a reciprocal weight on the first power term. -/
theorem young_div {p a y M : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hy : 0 ≤ y) (hM : 0 < M) :
    a ^ (p - 1) * y ≤ a ^ p / M + M ^ (p - 1) * y ^ p := by
  have hp0 : 0 ≤ p - 1 := by linarith
  have hsplit : ∀ z : ℝ, 0 ≤ z → z ^ p = z ^ (p - 1) * z := fun z hz => by
    rw [← Real.rpow_add_one' hz (by linarith), sub_add_cancel]
  rcases le_or_gt y (a / M) with h | h
  · have h1 : a ^ (p - 1) * y ≤ a ^ (p - 1) * (a / M) :=
      mul_le_mul_of_nonneg_left h (Real.rpow_nonneg ha _)
    have h2 : a ^ (p - 1) * (a / M) = a ^ p / M := by
      rw [hsplit a ha]
      ring
    have h3 : 0 ≤ M ^ (p - 1) * y ^ p :=
      mul_nonneg (Real.rpow_nonneg hM.le _) (Real.rpow_nonneg hy _)
    linarith
  · have hay : a ≤ M * y := by
      have := (div_lt_iff₀ hM).1 h
      linarith
    have h1 : a ^ (p - 1) ≤ (M * y) ^ (p - 1) := Real.rpow_le_rpow ha hay hp0
    have h2 : (M * y) ^ (p - 1) * y = M ^ (p - 1) * y ^ p := by
      rw [Real.mul_rpow hM.le hy, hsplit y hy]
      ring
    have h3 : a ^ (p - 1) * y ≤ (M * y) ^ (p - 1) * y := mul_le_mul_of_nonneg_right h1 hy
    have h4 : 0 ≤ a ^ p / M := div_nonneg (Real.rpow_nonneg ha _) hM.le
    linarith

/-- The shifted clipped affine function is strictly positive. -/
theorem clipped_add_pos {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : 0 < max t (-(δ / 2)) + δ := by
  linarith [le_max_right t (-(δ / 2))]

/-- Every real power of the shifted clipped affine function is positive. -/
theorem clipped_add_rpow_pos {e δ : ℝ} (hδ : 0 < δ) (t : ℝ) : 0 < (max t (-(δ / 2)) + δ) ^ e :=
  Real.rpow_pos_of_pos (by linarith [le_max_right t (-(δ / 2))]) _

/-- A shifted clipped base gives a uniform upper bound for its nonpositive powers. -/
theorem clipped_add_rpow_le {e δ : ℝ} (he : e ≤ 0) (hδ : 0 < δ) (t : ℝ) :
    (max t (-(δ / 2)) + δ) ^ e ≤ (δ / 2) ^ e :=
  Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [le_max_right t (-(δ / 2))]) he

/-- The shifted clipped power has the usual power derivative on nonnegative arguments. -/
theorem deriv_clipped_add_rpow {e δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : 0 ≤ t) :
    deriv (fun t : ℝ => (max t (-(δ / 2)) + δ) ^ e) t = e * (t + δ) ^ (e - 1) := by
  have hev : (fun t : ℝ => (max t (-(δ / 2)) + δ) ^ e) =ᶠ[𝓝 t] fun u => (u + δ) ^ e := by
    filter_upwards [Ioi_mem_nhds (show -(δ / 2) < t by linarith)] with u hu
    rw [max_eq_left (le_of_lt hu)]
  rw [hev.deriv_eq]
  have h := ((hasDerivAt_id' t).add_const δ).rpow_const (p := e)
    (Or.inl (by linarith : (0 : ℝ) < t + δ).ne')
  rw [h.deriv, one_mul]

/-- The shifted clipped power is globally Lipschitz when the exponent is at most one. -/
theorem exists_lipschitzWith_clipped_add_rpow {e δ : ℝ} (he : e ≤ 1) (hδ : 0 < δ) :
    ∃ K : NNReal, LipschitzWith K (fun t : ℝ => (max t (-(δ / 2)) + δ) ^ e) := by
  have hC : 0 ≤ |e| * (δ / 2) ^ (e - 1) := by positivity
  have hL : LipschitzOnWith (Real.toNNReal (|e| * (δ / 2) ^ (e - 1)))
      (fun u : ℝ => (u + δ) ^ e) (Set.Ici (-(δ / 2))) := by
    refine (convex_Ici _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun u => 1 * e * (u + δ) ^ (e - 1)) (fun u hu => ?_) (fun u hu => ?_)
    · have hu' : 0 < u + δ := by
        have : -(δ / 2) ≤ u := hu
        linarith
      exact ((hasDerivAt_id' u).add_const δ |>.rpow_const (Or.inl hu'.ne')).hasDerivWithinAt
    · have hu' : δ / 2 ≤ u + δ := by
        have : -(δ / 2) ≤ u := hu
        linarith
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hC, Real.norm_eq_abs, one_mul,
        abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < u + δ) _)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) hu' (by linarith)) (abs_nonneg _)
  refine ⟨Real.toNNReal (|e| * (δ / 2) ^ (e - 1)), LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have hx : max x (-(δ / 2)) ∈ Set.Ici (-(δ / 2)) := le_max_right _ _
  have hy : max y (-(δ / 2)) ∈ Set.Ici (-(δ / 2)) := le_max_right _ _
  calc dist ((max x (-(δ / 2)) + δ) ^ e) ((max y (-(δ / 2)) + δ) ^ e)
      ≤ Real.toNNReal (|e| * (δ / 2) ^ (e - 1)) * dist (max x (-(δ / 2))) (max y (-(δ / 2))) :=
        hL.dist_le_mul _ hx _ hy
    _ ≤ Real.toNNReal (|e| * (δ / 2) ^ (e - 1)) * dist x y := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Real.dist_eq, Real.dist_eq]
        exact abs_max_sub_max_le_abs x y (-(δ / 2))

/-- The inequality a ≤ c + b bounds the rescaled power aᵖ / 2ᵖ by bᵖ + cᵖ. -/
theorem rpow_div_sub_le {p a b c : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a ≤ c + b) : a ^ p / 2 ^ p - b ^ p ≤ c ^ p := by
  have e : a ^ p / 2 ^ p = (a / 2) ^ p := (Real.div_rpow ha (by norm_num) p).symm
  rw [e]
  by_cases hcase : b ≤ a / 2
  · have h1 : a / 2 ≤ c := by linarith
    have := Real.rpow_le_rpow (by positivity) h1 hp.le
    have := Real.rpow_nonneg hb p
    linarith
  · push Not at hcase
    have := Real.rpow_le_rpow (by positivity) hcase.le hp.le
    have := Real.rpow_nonneg hc p
    linarith

/-- An extended real bounded above by a finite number is at most its nonnegative real truncation. -/
theorem le_coe_max_toReal {e : EReal} {u : ℝ} (h : e ≤ u) :
    e ≤ ((max 0 e.toReal : ℝ) : EReal) :=
  (EReal.le_coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top u) h)).trans
    (EReal.coe_le_coe_iff.2 (le_max_right _ _))

/-- A nonnegative real upper bound for an extended-real number also bounds its nonnegative real
truncation. -/
theorem max_toReal_le {e : EReal} {u : ℝ} (hu : 0 ≤ u) (h : e ≤ u) :
    max 0 e.toReal ≤ u := by
  refine max_le hu ?_
  induction e using EReal.rec with
  | bot => simpa using hu
  | coe a => simpa using h
  | top => exact absurd h (by simp)

/-- Comparison with a finite extended real is equivalent to comparison with its real value. -/
theorem coe_le_iff {y : ℝ} {w : EReal} (h1 : w ≠ ⊤) (h2 : w ≠ ⊥) :
    (y : EReal) ≤ w ↔ y ≤ w.toReal := by
  conv_lhs => rw [← EReal.coe_toReal h1 h2]
  exact EReal.coe_le_coe_iff

/-- Strict comparison with a finite extended real is equivalent to comparison with its real value.
-/
theorem coe_lt_iff {y : ℝ} {w : EReal} (h1 : w ≠ ⊤) (h2 : w ≠ ⊥) :
    (y : EReal) < w ↔ y < w.toReal := by
  conv_lhs => rw [← EReal.coe_toReal h1 h2]
  exact EReal.coe_lt_coe_iff

/-- The positive part above a fixed level is 1-Lipschitz. -/
theorem lipschitzWith_shifted_posPart (k : ℝ) : LipschitzWith 1 fun s : ℝ => max (s - k) 0 :=
  LipschitzWith.of_dist_le_mul fun a b => by
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    simpa using abs_max_sub_max_le_abs (a - k) (b - k) 0

/-- The positive-part derivative is one above the level. The total derivative `deriv` is zero at
and below the level. -/
theorem deriv_shifted_posPart (k t : ℝ) :
    deriv (fun s : ℝ => max (s - k) 0) t = if k < t then 1 else 0 := by
  rcases lt_trichotomy t k with h | h | h
  · rw [ite_eq_right (not_lt.2 h.le)]
    have e : (fun s : ℝ => max (s - k) 0) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h] with s hs
      exact max_eq_right (by linarith [Set.mem_Iio.1 hs])
    rw [e.deriv_eq]
    simp
  · rw [h, ite_eq_right (lt_irrefl k)]
    apply deriv_zero_of_not_differentiableAt
    intro hd
    have h1 : deriv (fun s : ℝ => max (s - k) 0) k = 1 :=
      (uniqueDiffOn_Ici k k Set.self_mem_Ici).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt <|
        ((hasDerivWithinAt_id k (Set.Ici k)).sub_const k).congr_of_mem
          (fun s hs => max_eq_left (sub_nonneg.2 hs)) Set.self_mem_Ici
    have h2 : deriv (fun s : ℝ => max (s - k) 0) k = 0 :=
      (uniqueDiffOn_Iic k k Set.self_mem_Iic).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt <|
        (hasDerivWithinAt_const k (Set.Iic k) (0 : ℝ)).congr_of_mem
          (fun s hs => max_eq_right (sub_nonpos.2 hs)) Set.self_mem_Iic
    rw [h1] at h2
    exact one_ne_zero h2
  · rw [ite_eq_left h]
    have e : (fun s : ℝ => max (s - k) 0) =ᶠ[𝓝 t] fun s => s - k := by
      filter_upwards [Ioi_mem_nhds h] with s hs
      exact max_eq_left (by linarith [Set.mem_Ioi.1 hs])
    rw [e.deriv_eq]
    simp

/-- A weighted Young inequality for a product of the form a to the power p minus one times b. -/
theorem young_mul_rpow {p s a b : ℝ} (hp : 1 < p) (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ (p - 1) * b ≤ s * a ^ p + s ^ (1 - p) * b ^ p := by
  have h1 : 0 ≤ s * a ^ p := by positivity
  have h2 : 0 ≤ s ^ (1 - p) * b ^ p := by positivity
  rcases le_or_gt b (s * a) with hba | hba
  · calc a ^ (p - 1) * b ≤ a ^ (p - 1) * (s * a) :=
          mul_le_mul_of_nonneg_left hba (by positivity)
      _ = s * (a ^ (p - 1) * a) := by ring
      _ = s * a ^ p := by rw [rpow_sub_one_mul hp ha]
      _ ≤ s * a ^ p + s ^ (1 - p) * b ^ p := le_add_of_nonneg_right h2
  · have hab : a ≤ b / s := by
      rw [le_div_iff₀ hs]
      linarith
    calc a ^ (p - 1) * b ≤ (b / s) ^ (p - 1) * b :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha hab (by linarith)) hb
      _ = s ^ (1 - p) * b ^ p := by
          rw [Real.div_rpow hb hs.le, show (1 : ℝ) - p = -(p - 1) by ring, Real.rpow_neg hs.le,
            ← rpow_sub_one_mul hp hb, div_eq_mul_inv]
          ring
      _ ≤ s * a ^ p + s ^ (1 - p) * b ^ p := le_add_of_nonneg_left h1

/-- The shifted clipped power with nonpositive exponent is globally Lipschitz. -/
theorem exists_lipschitzWith_clipped_add_rpow_of_nonpos {s δ : ℝ} (hs : s ≤ 0) (hδ : 0 < δ) :
    ∃ K : NNReal, LipschitzWith K (fun t : ℝ => (max t (-(δ / 2)) + δ) ^ s) :=
  exists_lipschitzWith_clipped_add_rpow (hs.trans zero_le_one) hδ

/-- Weighted Young's inequality for the error term in the negative-power energy estimate. -/
theorem young_negative_power {p q s e g d U : ℝ} (hp : 1 < p) (hs : 0 < s) (he : 0 ≤ e) (hg : 0 ≤ g)
    (hd : 0 ≤ d) (hU : 0 < U) :
    e ^ (p - 1) * U ^ (-(p - 1 + q)) * (g ^ (p - 1) * d) ≤
      s * (e ^ p * (g ^ p * U ^ (-(p + q)))) + s ^ (1 - p) * (U ^ (-q) * d ^ p) := by
  have hp0 : 0 < p := by linarith
  have hA0 : 0 ≤ e * g * U ^ (-(p + q) / p) := by positivity
  have hB0 : 0 ≤ U ^ (-q / p) * d := by positivity
  have h1 : (e * g * U ^ (-(p + q) / p)) ^ (p - 1) * (U ^ (-q / p) * d) =
      e ^ (p - 1) * U ^ (-(p - 1 + q)) * (g ^ (p - 1) * d) := by
    rw [Real.mul_rpow (mul_nonneg he hg) (Real.rpow_nonneg hU.le _),
      Real.mul_rpow he hg, ← Real.rpow_mul hU.le]
    have e1 : U ^ (-(p + q) / p * (p - 1)) * U ^ (-q / p) = U ^ (-(p - 1 + q)) := by
      rw [← Real.rpow_add hU]
      congr 1
      field_simp
      ring
    calc e ^ (p - 1) * g ^ (p - 1) * U ^ (-(p + q) / p * (p - 1)) * (U ^ (-q / p) * d)
        = e ^ (p - 1) * (U ^ (-(p + q) / p * (p - 1)) * U ^ (-q / p)) * (g ^ (p - 1) * d) := by
          ring
      _ = _ := by rw [e1]
  have h2 : (e * g * U ^ (-(p + q) / p)) ^ p = e ^ p * (g ^ p * U ^ (-(p + q))) := by
    rw [Real.mul_rpow (mul_nonneg he hg) (Real.rpow_nonneg hU.le _), Real.mul_rpow he hg,
      ← Real.rpow_mul hU.le, div_mul_cancel₀ _ hp0.ne']
    ring
  have h3 : (U ^ (-q / p) * d) ^ p = U ^ (-q) * d ^ p := by
    rw [Real.mul_rpow (Real.rpow_nonneg hU.le _) hd, ← Real.rpow_mul hU.le,
      div_mul_cancel₀ _ hp0.ne']
  rw [← h1, ← h2, ← h3]
  exact young_mul_rpow hp hs hA0 hB0

end

section

section

open MeasureTheory Filter Topology Set
variable {n : ℕ}

/-- `|max t 0| ≤ |t|`. -/
theorem abs_posPart_le (t : ℝ) : |max t 0| ≤ |t| := by
  rcases le_total 0 t with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, abs_zero]
    exact abs_nonneg t

/-- Mathlib's totalized derivative of `t ↦ max t 0` is `1` on `(0, ∞)` and `0` elsewhere, also at
the kink `0`, which is a global minimum. -/
theorem deriv_posPart (t : ℝ) :
    deriv (fun s : ℝ => max s 0) t = if 0 < t then 1 else 0 :=
  by
    simpa only [sub_zero] using deriv_shifted_posPart 0 t

/-- The positive part `t ↦ max t 0` is `1`-Lipschitz. -/
theorem lipschitzWith_posPart : LipschitzWith 1 (fun t : ℝ => max t 0) :=
  by
    simpa only [sub_zero] using lipschitzWith_shifted_posPart 0

end

section

open MeasureTheory Filter Topology
open scoped ContDiff
open scoped NNReal

/-- Clamping the bottom extended real number gives the lower real threshold. -/
theorem ereal_clamp_bot_toReal (m : ℝ) : (max ((-m : ℝ) : EReal) (min (m : EReal) ⊥)).toReal =
    -m := by
  rw [min_eq_right bot_le, max_eq_left bot_le, EReal.toReal_coe]

/-- `t ↦ max t 0` has derivative `0` at its kink (it is not differentiable there). -/
theorem deriv_posPart_zero : deriv (fun t : ℝ => max t 0) 0 = 0 := by
  simpa using deriv_posPart (0 : ℝ)

/-- `t ↦ min t 0` has derivative `0` at its kink. -/
theorem deriv_negPart_zero : deriv (fun t : ℝ => min t 0) 0 = 0 := by
  apply deriv_zero_of_not_differentiableAt
  intro h
  have hmax : (fun t : ℝ => max t 0) = fun t => t - min t 0 := by
    funext t
    have := max_add_min t 0
    linarith
  have hd : DifferentiableAt ℝ (fun t : ℝ => t - min t 0) 0 := differentiableAt_id.sub h
  rw [← hmax] at hd
  apply not_differentiableAt_abs_zero
  have habs : (fun t : ℝ => |t|) = fun t => 2 * max t 0 - t := by
    funext t
    rcases le_total t 0 with ht | ht
    · rw [abs_of_nonpos ht, max_eq_right ht]
      ring
    · rw [abs_of_nonneg ht, max_eq_left ht]
      ring
  have hd' : DifferentiableAt ℝ (fun t : ℝ => 2 * max t 0 - t) 0 :=
    (hd.const_mul 2).sub differentiableAt_id
  rw [← habs] at hd'
  exact hd'

end

section

open MeasureTheory Filter Topology
open scoped ContDiff

/-- A function constant on `[M, ∞)` and on `(-∞, -M]` does not see the truncation `T_M`. -/
theorem comp_trunc_eq_of_constOutside {h : ℝ → ℝ} {M : ℝ} (hM : 0 < M) (hhM : ∀ t : ℝ, M ≤ t → h
    t = h M)
    (hhm : ∀ t : ℝ, t ≤ -M → h t = h (-M)) (t : ℝ) : h (trunc M hM t) = h t := by
  unfold trunc
  rcases le_total t M with h1 | h1
  · rw [min_eq_left h1]
    rcases le_total (-M) t with h2 | h2
    · rw [max_eq_right h2]
    · rw [max_eq_left h2, hhm t h2]
  · rw [min_eq_right h1, max_eq_right (by linarith), hhM t h1]

/-- A Lipschitz function constant on `[M, ∞)` and on `(-∞, -M]` is bounded. -/
theorem abs_le_of_lipschitz_constOutside {h : ℝ → ℝ} {L : NNReal} (hL : LipschitzWith L h) {M :
    ℝ} (hM : 0 < M)
    (hhM : ∀ t : ℝ, M ≤ t → h t = h M) (hhm : ∀ t : ℝ, t ≤ -M → h t = h (-M)) (t : ℝ) :
    |h t| ≤ |h 0| + L * M := by
  rw [← comp_trunc_eq_of_constOutside hM hhM hhm t]
  have h1 : |h (trunc M hM t) - h 0| ≤ L * |trunc M hM t - 0| := by
    have := hL.dist_le_mul (trunc M hM t) 0
    simpa [Real.dist_eq] using this
  have h2 : |trunc M hM t - 0| ≤ M := by
    rw [sub_zero]
    exact (abs_trunc_le_both M hM t).2
  have h3 : (L : ℝ) * |trunc M hM t - 0| ≤ L * M :=
    mul_le_mul_of_nonneg_left h2 L.coe_nonneg
  have h4 : |h (trunc M hM t)| ≤ |h (trunc M hM t) - h 0| + |h 0| := by
    have := abs_sub_abs_le_abs_sub (h (trunc M hM t)) (h 0)
    linarith
  linarith

/-- A function constant on `[M, ∞)` and on `(-∞, -M]` has zero derivative at every `t` with
`M ≤ |t|`. -/
theorem deriv_eq_zero_of_constOutside {h : ℝ → ℝ} {M : ℝ} (hhM : ∀ t : ℝ, M ≤ t → h t = h M)
    (hhm : ∀ t : ℝ, t ≤ -M → h t = h (-M)) {t : ℝ} (ht : M ≤ |t|) : deriv h t = 0 := by
  by_cases hd : DifferentiableAt ℝ h t
  · rcases le_abs'.1 ht with ht' | ht'
    · rw [← hd.derivWithin (uniqueDiffWithinAt_Iic t)]
      have heq : Set.EqOn h (fun _ => h (-M)) (Set.Iic t) := fun s hs =>
        hhm s ((Set.mem_Iic.1 hs).trans ht')
      rw [derivWithin_congr heq (heq (Set.mem_Iic.2 le_rfl))]
      rw [derivWithin_fun_const, Pi.zero_apply]
    · rw [← hd.derivWithin (uniqueDiffWithinAt_Ici t)]
      have heq : Set.EqOn h (fun _ => h M) (Set.Ici t) := fun s hs =>
        hhM s (ht'.trans (Set.mem_Ici.1 hs))
      rw [derivWithin_congr heq (heq (Set.mem_Ici.2 le_rfl))]
      rw [derivWithin_fun_const, Pi.zero_apply]
  · exact deriv_zero_of_not_differentiableAt hd

end

section

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
variable {n : ℕ}

/-- The derivative of the smooth transition function is bounded. -/
theorem exists_bound_deriv_smoothTransition :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ L := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
  · exact (Real.norm_eq_abs _ ▸ hC t ht).trans (le_max_left _ _)
  · have h0 : deriv Real.smoothTransition t = 0 := by
      rcases not_and_or.1 ht with h | h
      · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds (not_le.1 h)] with s hs
          exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
        rw [hev.deriv_eq, deriv_const]
      · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds (not_le.1 h)] with s hs
          exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
        rw [hev.deriv_eq, deriv_const]
    rw [h0, abs_zero]
    exact le_max_right _ _

end

end

end PLaplace
