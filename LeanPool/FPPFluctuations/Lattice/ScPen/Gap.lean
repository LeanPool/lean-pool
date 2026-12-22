/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Convex.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Convex.Strict
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform secant and directional gaps

Compare the symmetric secant with chords from the reference slope at radii
`r` and `2 * r`. The gain between those chords is a second difference,
so its positive lower bound is uniform on the compact range of slopes.
-/

public section

namespace FPPLattice

open CurvatureVariance Set

private theorem sc_pen_chord_mono {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (f x - f 0) / x ≤ (f y - f 0) / y := by
  have h := hf.monotoneOn_slope_gt (mem_univ (0 : ℝ))
    ⟨mem_univ _, hx⟩ ⟨mem_univ _, hx.trans_le hxy⟩ hxy
  simpa only [slope_def_field, sub_zero] using h

private theorem sc_pen_secant_le_chord {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    {u : ℝ} (hu : 0 < u) : (f u - f (-u)) / (2 * u) ≤ (f u - f 0) / u := by
  have h := hf.slope_mono_adjacent (mem_univ (-u)) (mem_univ u) (neg_lt_zero.mpr hu) hu
  simp only [zero_sub, neg_neg, sub_zero] at h
  have hn := (div_le_div_iff_of_pos_right hu).mp h
  rw [div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hu)]
  rw [mul_comm 2 u, ← mul_assoc, div_mul_cancel₀ _ hu.ne']
  linarith only [hn]

private theorem sc_pen_signed_chord_gap (μ : PtNorm 1) {r k t u e : ℝ}
    (hr : 0 < r) (hu : 0 < u) (hur : u ≤ r) (he : e = 1 ∨ e = -1)
    (hk : k ≤ secondDiff μ (t + e * r) r / r) :
    e * symmSecant μ t u + k ≤
        (slopeCost μ (t + e * (2 * r)) - slopeCost μ t) / (2 * r) ∧
    ∀ x : ℝ, 2 * r ≤ x →
      slopeCost μ t + (e * symmSecant μ t u + k) * x ≤ slopeCost μ (t + e * x) := by
  let f : ℝ → ℝ := fun x => slopeCost μ (t + e * x)
  have hf : ConvexOn ℝ univ f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have h := (slopeCost_convexOn μ).2 (mem_univ (t + e * x)) (mem_univ (t + e * y)) ha hb hab
    have harg : a * (t + e * x) + b * (t + e * y) = t + e * (a * x + b * y) := by
      calc
        _ = (a + b) * t + e * (a * x + b * y) := by ring
        _ = _ := by rw [hab, one_mul]
    simpa only [f, smul_eq_mul, harg] using h
  have h0 : f 0 = slopeCost μ t := by simp only [f, mul_zero, add_zero]
  have hp : (f u - f (-u)) / (2 * u) = e * symmSecant μ t u := by
    rcases he with rfl | rfl
    · simp only [f, symmSecant, one_mul, sub_eq_add_neg]
    · simp only [f, symmSecant, neg_one_mul, neg_neg]
      rw [← neg_div, neg_sub]
      simp only [sub_eq_add_neg]
  have hd : (f (2 * r) - f 0) / (2 * r) - (f r - f 0) / r =
      secondDiff μ (t + e * r) r / r := by
    rw [h0]
    change (slopeCost μ (t + e * (2 * r)) - slopeCost μ t) / (2 * r) -
      (slopeCost μ (t + e * r) - slopeCost μ t) / r = _
    rcases he with rfl | rfl
    · rw [secondDiff, one_mul, one_mul, add_sub_cancel_right,
        show t + r + r = t + 2 * r by ring]
      ring
    · rw [secondDiff, neg_one_mul, neg_one_mul, neg_add_cancel_right,
        show t + -r - r = t + -(2 * r) by ring]
      ring
  have h := (sc_pen_secant_le_chord hf hu).trans (sc_pen_chord_mono hf hu hur)
  rw [hp] at h
  have hgap : e * symmSecant μ t u + k ≤ (f (2 * r) - f 0) / (2 * r) := by
    linarith only [h, hk, hd]
  refine ⟨by simpa only [f, h0] using hgap, fun x hx => ?_⟩
  have h2r : 0 < 2 * r := by positivity
  have hlarge := hgap.trans (sc_pen_chord_mono hf h2r hx)
  have hmul := (le_div_iff₀ (h2r.trans_le hx)).mp hlarge
  rw [h0] at hmul
  change _ ≤ slopeCost μ (t + e * x) - slopeCost μ t at hmul
  linarith only [hmul]

private theorem sc_pen_uniform_chord_gap (μ : PtNorm 1)
    (hS : StrictConvex ℝ {z : Pt 1 | μ.val z ≤ 1}) {r : ℝ} (hr : 0 < r) :
    ∃ k : ℝ, 0 < k ∧ ∀ t u e : ℝ, |t| ≤ 2 → 0 < u → u ≤ r → (e = 1 ∨ e = -1) →
      e * symmSecant μ t u + k ≤ μ.val (pt2 0 1) ∧
      ∀ x : ℝ, 2 * r ≤ x →
        slopeCost μ t + (e * symmSecant μ t u + k) * x ≤ slopeCost μ (t + e * x) := by
  obtain ⟨d, hd, hmin⟩ := exists_le_secondDiff_of_strictConvex μ hS (2 + r) r hr
  refine ⟨d / r, div_pos hd hr, fun t u e ht hu hur he => ?_⟩
  have heabs : |e| = 1 := by rcases he with rfl | rfl <;> norm_num
  have htr : |t + e * r| ≤ 2 + r := calc
    _ ≤ |t| + |e * r| := abs_add_le _ _
    _ ≤ _ := by rwa [abs_mul, heabs, one_mul, abs_of_pos hr, add_le_add_iff_right]
  obtain ⟨hc, hlarge⟩ := sc_pen_signed_chord_gap μ hr hu hur he
    (div_le_div_of_nonneg_right (hmin _ htr) hr.le)
  refine ⟨hc.trans ?_, hlarge⟩
  apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hr)).mpr
  have h := (le_abs_self _).trans (abs_slopeCost_sub_le μ (t + e * (2 * r)) t)
  rwa [add_sub_cancel_left, abs_mul, heabs, one_mul,
    abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hr)] at h

theorem sc_exists_secant_gap (μ : PtNorm 1) (hS : StrictConvex ℝ {z : Pt 1 | μ.val z ≤ 1}) :
    ∃ κ u₀ : ℝ, 0 < κ ∧ 0 < u₀ ∧ ∀ t u : ℝ, |t| ≤ 2 → 0 < u → u ≤ u₀ →
      |symmSecant μ t u| ≤ μ.val (pt2 0 1) - κ := by
  obtain ⟨k, hk, h⟩ := sc_pen_uniform_chord_gap μ hS zero_lt_one
  refine ⟨k, 1, hk, zero_lt_one, fun t u ht hu hur => abs_le.mpr ⟨?_, ?_⟩⟩
  · have hm := (h t u (-1) ht hu hur (Or.inr rfl)).1
    rw [neg_one_mul] at hm
    linarith only [hm]
  · have hp := (h t u 1 ht hu hur (Or.inl rfl)).1
    rw [one_mul] at hp
    linarith only [hp]

private theorem sc_pen_pt2_smul (a x y : ℝ) : a • pt2 x y = pt2 (a * x) (a * y) := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · rfl
  · apply PiLp.ext
    intro i
    fin_cases i
    rfl

theorem sc_exists_shape_gap (μ : PtNorm 1) (hS : StrictConvex ℝ {z : Pt 1 | μ.val z ≤ 1})
    (ε : ℝ) (hε : 0 < ε) :
    ∃ κ u₀ : ℝ, 0 < κ ∧ 0 < u₀ ∧ ∀ t u a b : ℝ,
      |t| ≤ 2 → 0 < u → u ≤ u₀ → 0 ≤ a → ε * (|a| + |b|) ≤ |b - t * a| →
      a * slopeCost μ t + symmSecant μ t u * (b - t * a) + κ * (|a| + |b|) ≤ μ.val (pt2 a b) := by
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  obtain ⟨k, hk, h⟩ := sc_pen_uniform_chord_gap μ hS hr
  refine ⟨k * min ε 1, r, mul_pos hk (lt_min hε zero_lt_one), hr, fun t u a b ht hu hur ha hb => ?_⟩
  let v := b - t * a
  obtain ⟨e, he, hev⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ e * |v| = v := by
    rcases le_total 0 v with hv | hv
    · exact ⟨1, Or.inl rfl, by rw [one_mul, abs_of_nonneg hv]⟩
    · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul, abs_of_nonpos hv, neg_neg]⟩
  obtain ⟨hvertical, hlarge⟩ := h t u e ht hu hur he
  rcases ha.eq_or_lt with rfl | ha
  · have hpt : pt2 0 b = b • pt2 0 1 := by rw [sc_pen_pt2_smul, mul_zero, mul_one]
    rw [hpt, map_smul_eq_mul, Real.norm_eq_abs]
    dsimp only [v] at hev
    simp only [mul_zero, sub_zero] at hev
    simp only [mul_zero, zero_mul, sub_zero, zero_add, abs_zero]
    have hm := mul_le_mul_of_nonneg_right hvertical (abs_nonneg b)
    have hmin : k * min ε 1 ≤ k := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (min_le_right ε (1 : ℝ)) hk.le
    calc
      _ ≤ symmSecant μ t u * b + k * |b| :=
        add_le_add_right (mul_le_mul_of_nonneg_right hmin (abs_nonneg b)) _
      _ = (e * symmSecant μ t u + k) * |b| := by
        calc
          _ = symmSecant μ t u * (e * |b|) + k * |b| := by rw [hev]
          _ = _ := by ring
      _ ≤ _ := by rwa [mul_comm (μ.val (pt2 0 1))] at hm
  · have hscale : ε * a ≤ |v| := calc
      _ ≤ ε * (|a| + |b|) := by
        rw [abs_of_pos ha]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg b)) hε.le
      _ ≤ _ := hb
    have hx : 2 * r ≤ |v| / a := by
      apply (le_div_iff₀ ha).mpr
      rwa [show 2 * r = ε by dsimp [r]; ring]
    have harg : t + e * (|v| / a) = b / a := by
      rw [← mul_div_assoc, hev]
      dsimp only [v]
      field_simp
      ring
    have hcost : μ.val (pt2 a b) = a * slopeCost μ (b / a) := by
      have hpt : a • pt2 1 (b / a) = pt2 a b := by
        rw [sc_pen_pt2_smul, mul_one, mul_div_cancel₀ _ ha.ne']
      rw [← hpt, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos ha, slopeCost]
    have hm := mul_le_mul_of_nonneg_left (hlarge _ hx) ha.le
    rw [harg, ← hcost, mul_add,
      show a * ((e * symmSecant μ t u + k) * (|v| / a)) =
        symmSecant μ t u * v + k * |v| by
          calc
            _ = symmSecant μ t u * (e * |v|) + k * |v| := by field_simp
            _ = _ := by rw [hev]] at hm
    have hg : k * min ε 1 * (|a| + |b|) ≤ k * |v| := calc
      _ ≤ k * ε * (|a| + |b|) := by gcongr; exact min_le_left _ _
      _ = k * (ε * (|a| + |b|)) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hb hk.le
    rw [add_assoc]
    exact (add_le_add_right (add_le_add_right hg _) _).trans hm

end FPPLattice
