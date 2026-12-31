/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorRate.Limit
public import Mathlib.Analysis.Convex.Function
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Convexity of the finite rate from concatenation at two different savings. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

private theorem corRate_weighted_real_term (P : Measure (Config 1)) (μ : PtNorm 1) (k : ℤ)
    (z : {z : Vertex 1 // z ≠ 0}) (a : ℝ) {j n : ℕ} (hj : 0 < j) (hn : 0 < n) :
    (j : ℝ) * corRealRateTerm P μ k z.val a (n * j) =
      (corFreeCost P z.val (μ.val (point z.val) - a * corRadius k z.val) (n * j)).toReal /
        ((n : ℝ) * corRadius k z.val) := by
  have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hr : (corRadius k z.val : ℝ) ≠ 0 := by exact_mod_cast (corRadius_pos k z.property).ne'
  rw [corRealRateTerm, Nat.cast_mul]
  field_simp

private theorem corRate_tendsto_mul_nat {j : ℕ} (hj : 0 < j) :
    Tendsto (fun n : ℕ => n * j) atTop atTop :=
  tendsto_atTop_mono (fun n => by
    simpa only [id_eq, Nat.mul_one] using Nat.mul_le_mul_left n (show 1 ≤ j from hj)) tendsto_id

private theorem corRate_nat_jensen {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (k : ℤ) (z : {z : Vertex 1 // z ≠ 0}) {A : ℝ}
    (hpos : ∀ a < A, 0 < P (corFreeEvent 0 z.val (μ.val (point z.val) - a * corRadius k z.val)))
    {x y : ℝ} (hx : x < A) (hy : y < A) {j l : ℕ} (hj : 0 < j) (hl : 0 < l) :
    let a := ((j : ℝ) * x + l * y) / (j + l : ℝ)
    (j + l : ℝ) * (corRate P μ k z a).toReal ≤
      (j : ℝ) * (corRate P μ k z x).toReal + (l : ℝ) * (corRate P μ k z y).toReal := by
  intro a
  let t (a : ℝ) := μ.val (point z.val) - a * corRadius k z.val
  let r : ℝ := corRadius k z.val
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hs : 0 < (j + l : ℝ) := add_pos hj' hl'
  have haEq : a * (j + l : ℝ) = (j : ℝ) * x + l * y :=
    (div_mul_cancel₀ _ hs.ne')
  have ha : a < A := by
    change ((j : ℝ) * x + l * y) / (j + l : ℝ) < A
    apply (div_lt_iff₀ hs).mpr
    nlinarith only [mul_lt_mul_of_pos_left hx hj', mul_lt_mul_of_pos_left hy hl']
  have hFin (b : ℝ) (hb : b < A) (n : ℕ) :
      (((corFreeCost P z.val (t b) n).toReal : ℝ) : EReal) = corFreeCost P z.val (t b) n :=
    corFreeCost_coe_toReal P _ _ _ (corFreeCost_lt_top_of_one P hP z.val (t b) (hpos b hb) n)
  have he (n : ℕ) :
      (corFreeCost P z.val (t a) (n * (j + l))).toReal ≤
        (corFreeCost P z.val (t x) (n * j)).toReal + (corFreeCost P z.val (t y) (n *
            l)).toReal := by
    apply EReal.coe_le_coe_iff.mp
    rw [EReal.coe_add, hFin a ha, hFin x hx, hFin y hy, mul_add]
    apply corFreeCost_concat hP
    push_cast
    dsimp only [t]
    linear_combination (n : ℝ) * r * haEq
  have hlimit (b : ℝ) (hb : b < A) (m : ℕ) (hm : 0 < m) :
      Tendsto (fun n : ℕ => (m : ℝ) * corRealRateTerm P μ k z.val b (n * m)) atTop
        (𝓝 ((m : ℝ) * (corRate P μ k z b).toReal)) :=
    ((corRate_finite_limit P hP μ k z b (hpos b hb)).2.2.comp
      (corRate_tendsto_mul_nat hm)).const_mul _
  have hsum : 0 < j + l := Nat.add_pos_left hj _
  have hleft := hlimit a ha (j + l) hsum
  rw [Nat.cast_add] at hleft
  refine le_of_tendsto_of_tendsto hleft ((hlimit x hx j hj).add (hlimit y hy l hl)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  change (j + l : ℝ) * corRealRateTerm P μ k z.val a (n * (j + l)) ≤
    (j : ℝ) * corRealRateTerm P μ k z.val x (n * j) +
      (l : ℝ) * corRealRateTerm P μ k z.val y (n * l)
  rw [← Nat.cast_add, corRate_weighted_real_term P μ k z _ hsum hn,
    corRate_weighted_real_term P μ k z _ hj hn, corRate_weighted_real_term P μ k z _ hl hn,
    ← add_div]
  exact div_le_div_of_nonneg_right (he n) (by positivity)

private theorem corRate_rat_jensen {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (k : ℤ) (z : {z : Vertex 1 // z ≠ 0}) {A : ℝ}
    (hpos : ∀ a < A, 0 < P (corFreeEvent 0 z.val (μ.val (point z.val) - a * corRadius k z.val)))
    {x y : ℝ} (hx : x < A) (hy : y < A) (q : ℚ) (hq : 0 < (q : ℝ)) (hq' : (q : ℝ) < 1) :
    (corRate P μ k z ((1 - (q : ℝ)) * x + q * y)).toReal ≤
      (1 - (q : ℝ)) * (corRate P μ k z x).toReal + q * (corRate P μ k z y).toReal := by
  let l := q.num.toNat
  let j := q.den - l
  have hden : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hl : 0 < l := by
    have := Rat.num_pos.mpr (show (0 : ℚ) < q by exact_mod_cast hq)
    omega
  have hqEq : (q : ℝ) = (l : ℝ) / q.den := by
    rw [Rat.cast_def]
    have hn' : (0 : ℤ) ≤ q.num := Rat.num_nonneg.mpr (by exact_mod_cast hq.le)
    have hcast : (q.num : ℝ) = (l : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hn').symm
    rw [hcast]
  have hld : l < q.den := by
    rw [hqEq, div_lt_iff₀ hden, one_mul] at hq'
    exact_mod_cast hq'
  have hj : 0 < j := Nat.sub_pos_of_lt hld
  have hsum : (j + l : ℝ) = q.den := by exact_mod_cast (Nat.sub_add_cancel hld.le)
  have hq'Eq : 1 - (q : ℝ) = (j : ℝ) / q.den := by
    rw [hqEq, sub_div' hden.ne', one_mul, ← hsum, add_sub_cancel_right]
  have h := corRate_nat_jensen P hP μ k z hpos hx hy hj hl
  dsimp only at h
  rw [hsum] at h
  rw [hq'Eq, hqEq, show (j : ℝ) / q.den * x + (l : ℝ) / q.den * y =
      ((j : ℝ) * x + l * y) / q.den by ring,
    show (j : ℝ) / q.den * (corRate P μ k z x).toReal +
        (l : ℝ) / q.den * (corRate P μ k z y).toReal =
      ((j : ℝ) * (corRate P μ k z x).toReal + l * (corRate P μ k z y).toReal) / q.den by ring]
  exact (le_div_iff₀ hden).mpr (by simpa only [mul_comm (q.den : ℝ)] using h)

theorem corRate_convex_of_positive {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (k : ℤ) (z : {z : Vertex 1 // z ≠ 0}) {A : ℝ}
    (hpos : ∀ a < A, 0 < P (corFreeEvent 0 z.val (μ.val (point z.val) - a * corRadius k z.val))) :
    ConvexOn ℝ (Iio A) (fun a => (corRate P μ k z a).toReal) := by
  let f (a : ℝ) := (corRate P μ k z a).toReal
  have hc : Convex ℝ (Iio A) := convex_Iio _
  have hmono : MonotoneOn f (Iio A) := by
    intro x hx y hy hxy
    exact EReal.toReal_le_toReal (corRate_mono P μ k z hxy)
      ((EReal.bot_lt_coe 0).trans_le (corRate_nonneg P μ k z x)).ne'
      (corRate_finite_limit P hP μ k z y (hpos y hy)).1.ne
  refine ⟨hc, ?_⟩
  intro x hx y hy s t hs ht hst
  change f (s * x + t * y) ≤ s * f x + t * f y
  wlog hxy : x ≤ y generalizing x y s t
  · simpa only [add_comm] using this hy hx ht hs (by linarith) (le_of_not_ge hxy)
  have hsEq : s = 1 - t := by linarith
  rw [hsEq] at hs ⊢
  by_cases ht0 : t = 0
  · simp [ht0]
  by_cases ht1 : t = 1
  · simp [ht1]
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have htlt : t < 1 := lt_of_le_of_ne (by linarith only [hs]) ht1
  by_contra! h
  let ε := (f ((1 - t) * x + t * y) - ((1 - t) * f x + t * f y)) /
    (1 + (f y - f x))
  have hfy : 0 ≤ f y - f x := sub_nonneg.mpr (hmono hx hy hxy)
  have hD : 0 < 1 + (f y - f x) := by linarith
  have hε : 0 < ε := div_pos (sub_pos.mpr h) hD
  obtain ⟨q, htq, hq⟩ := exists_rat_btwn (lt_min htlt (lt_add_of_pos_right t hε))
  have hq0 : 0 < (q : ℝ) := htpos.trans htq
  have hq1 := (lt_min_iff.mp hq).1
  have hqε := (lt_min_iff.mp hq).2
  have hm (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
      (1 - p) * x + p * y ∈ Iio A :=
    hc hx hy (by linarith) hp (by ring)
  have hcmp : (1 - t) * x + t * y ≤ (1 - (q : ℝ)) * x + q * y := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr htq.le) (sub_nonneg.mpr hxy)]
  have hj := (hmono (hm t ht htlt.le) (hm q hq0.le hq1.le) hcmp).trans
    (corRate_rat_jensen P hP μ k z hpos hx hy q hq0 hq1)
  have hεeq : ε * (1 + (f y - f x)) =
      f ((1 - t) * x + t * y) - ((1 - t) * f x + t * f y) := div_mul_cancel₀ _ hD.ne'
  nlinarith only [hj, hεeq, hε, mul_nonneg (sub_nonneg.mpr hqε.le) hfy]

end FPPLattice
