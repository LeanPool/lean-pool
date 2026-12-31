/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScCell.Defs
public import LeanPool.FPPFluctuations.Lattice.ScPair.Defs
public import LeanPool.FPPFluctuations.Lattice.Convex.Defs
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Convex.Reduced
import LeanPool.FPPFluctuations.Lattice.Convex.Secant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Thresholds for the edges of a scale cell

A rounded edge has a reduced shape cost proportional to its ideal transverse
component, plus a bounded cost in physical units. The lower bound on the
record envelope absorbs the bounded cost and the amplitude of rounding.
-/

@[expose] public section

namespace FPPLattice

open CurvatureVariance

/-- Tail rate given by the larger of the normalized deviation and its square. -/
noncomputable def scCellTail (x v : ℝ) : ℝ := max (v / x) ((v / x) ^ 2)

theorem scCellTail_nonneg (x v : ℝ) : 0 ≤ scCellTail x v :=
  (sq_nonneg _).trans (le_max_right _ _)

theorem scCell_linear_sub (μ : PtNorm 1) (t b : ℝ) (q p : Vertex 1) :
    scLinear μ t b (q - p) = scLinear μ t b q - scLinear μ t b p := by
  simp only [scLinear, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
  ring

theorem scCell_linear_zero (μ : PtNorm 1) (t b : ℝ) :
    scLinear μ t b 0 = 0 := by
  simp [scLinear]

private theorem scCell_pair_weight {ρ r y δ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 2 * δ) (hy : |y| ≤ δ) :
    scPairWeight ρ r y ≤ 4 * δ ^ ρ ∧ max 1 (r ^ ((1 - ρ) / 4)) ≤ 2 := by
  have hr₂ : r ≤ 2 := by linarith only [hr', hδ₁]
  have hα : 0 ≤ (1 - ρ) / 4 := by linarith only [hρ']
  have hα' : (1 - ρ) / 4 ≤ 1 := by linarith only [hρ]
  have hm : max 1 (r ^ ((1 - ρ) / 4)) ≤ 2 := by
    refine max_le (by norm_num) ((Real.rpow_le_rpow hr hr₂ hα).trans ?_)
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα'
  have htime : scTimeFactor ρ r ≤ 2 * δ ^ ρ := by
    have htwo : (2 : ℝ) ^ ρ ≤ 2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1 : ℝ) ≤ 2) (by linarith only [hρ'] : ρ ≤ 1)
    have hδpow := Real.rpow_nonneg hδ.le ρ
    unfold scTimeFactor
    split
    · calc
        r ^ ρ ≤ (2 * δ) ^ ρ := Real.rpow_le_rpow hr hr' hρ.le
        _ = 2 ^ ρ * δ ^ ρ := Real.mul_rpow (by norm_num) hδ.le
        _ ≤ _ := mul_le_mul_of_nonneg_right htwo hδpow
    · rename_i h
      have hb : 1 ≤ r := le_of_lt (lt_of_not_ge h)
      have hrpow : r ^ (1 - ρ / 2) ≤ r := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hb (by linarith only [hρ] : 1 - ρ / 2 ≤ 1)
      have hδpow' : δ ≤ δ ^ ρ := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hδ hδ₁
          (by linarith only [hρ'] : ρ ≤ 1)
      linarith only [hrpow, hr', hδpow']
  have hsqrt : Real.sqrt |y| ≤ δ ^ ρ := calc
    _ ≤ Real.sqrt δ := Real.sqrt_le_sqrt hy
    _ ≤ _ := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ hρ'.le
  refine ⟨?_, hm⟩
  unfold scPairWeight
  linarith only [htime, mul_le_mul hm hsqrt (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]

private theorem scCell_secant_gap (μ : PtNorm 1) {n w Q t b : ℝ}
    (hn : 0 < n) (hw : 0 < w) (hQ : 0 < Q) (heq : n * secondDiff μ t (w / n) = Q)
    (hb : b = symmSecant μ t (w / n) ∨ ∀ s : ℝ, slopeCost μ t + b * (s - t) ≤ slopeCost μ s)
    (hp : |symmSecant μ t (w / n)| + Q / w ≤ μ.val (pt2 0 1)) :
    |b| ≤ μ.val (pt2 0 1) ∧ |symmSecant μ t (w / n) - b| ≤ Q / w := by
  have hratio : secondDiff μ t (w / n) / (w / n) = Q / w := by
    rw [div_div_eq_mul_div, mul_comm _ n, heq]
  have hgap : |symmSecant μ t (w / n) - b| ≤ Q / w := by
    rcases hb with rfl | hb
    · rw [sub_self, abs_zero]
      exact div_nonneg hQ.le hw.le
    · rw [← hratio]
      exact abs_symmSecant_sub_le μ (div_pos hw hn) hb
  refine ⟨?_, hgap⟩
  have hh := abs_sub (symmSecant μ t (w / n)) (symmSecant μ t (w / n) - b)
  rw [sub_sub_cancel] at hh
  linarith only [hh, hgap, hp]

private theorem scCell_reduced_shape (μ : PtNorm 1) {n w Q t b s y : ℝ}
    (hn : 0 < n) (hw : 0 < w) (hQ : 0 < Q) (heq : n * secondDiff μ t (w / n) = Q)
    (hs : 0 < s) (hy : |y| ≤ s / n) (hgap : |symmSecant μ t (w / n) - b| ≤ Q / w) :
    s * (slopeCost μ (t + w * y / s) - slopeCost μ t) - b * (w * y) ≤ 2 * Q * |y| := by
  let u := w / n
  let p := symmSecant μ t u
  let m := n * y / s
  have hu : 0 < u := div_pos hw hn
  have hd : secondDiff μ t u = Q / n := (eq_div_iff hn.ne').2 (by simpa only [mul_comm] using heq)
  have hd₀ : 0 < secondDiff μ t u := hd ▸ div_pos hQ hn
  have hm : |m| ≤ 1 := by
    dsimp only [m]
    rw [abs_div, abs_mul, abs_of_pos hn, abs_of_pos hs, div_le_one hs]
    have hh := (le_div_iff₀ hn).1 hy
    simpa only [mul_comm] using hh
  have hc := (le_abs_self (reducedSlopeCost μ t u m)).trans
    ((reducedSlopeCost_bounds μ hu hd₀).2.2.2.1 m hm)
  rw [reducedSlopeCost, div_le_iff₀ hd₀] at hc
  change slopeCost μ (t + u * m) - slopeCost μ t - p * (u * m) ≤ |m| * secondDiff μ t u at hc
  have hum : u * m = w * y / s := by dsimp only [u, m]; field_simp
  have hh := mul_le_mul_of_nonneg_left hc hs.le
  have hrhs : s * (|m| * secondDiff μ t u) = Q * |y| := by
    rw [hd]
    dsimp only [m]
    rw [abs_div, abs_mul, abs_of_pos hn, abs_of_pos hs]
    field_simp
  rw [hum, hrhs] at hh
  have hgap' := calc
    (p - b) * (w * y) ≤ |(p - b) * (w * y)| := le_abs_self _
    _ = |p - b| * (w * |y|) := by rw [abs_mul, abs_mul, abs_of_pos hw]
    _ ≤ (Q / w) * (w * |y|) := mul_le_mul_of_nonneg_right hgap (by positivity)
    _ = Q * |y| := by field_simp
  calc
    _ = s * (slopeCost μ (t + w * y / s) - slopeCost μ t - p * (w * y / s)) +
        (p - b) * (w * y) := by field_simp; ring
    _ ≤ _ := by linarith only [hh, hgap']

private theorem scCell_rounded_shape (μ : PtNorm 1) {n w Q t b s k y : ℝ}
    (hn : 0 < n) (hw : 0 < w) (hQ : 0 < Q) (heq : n * secondDiff μ t (w / n) = Q)
    (hs : 0 < s) (hy : |y| ≤ s / n) (hr : |k - t * s - w * y| ≤ 3)
    (hb : |b| ≤ μ.val (pt2 0 1)) (hgap : |symmSecant μ t (w / n) - b| ≤ Q / w) :
    s * slopeCost μ (k / s) - (s * slopeCost μ t + b * (k - t * s)) ≤
      2 * Q * |y| + 6 * μ.val (pt2 0 1) := by
  let L := μ.val (pt2 0 1)
  let e := k - t * s - w * y
  have hL : 0 ≤ L := apply_nonneg _ _
  have hid : k / s - (t + w * y / s) = e / s := by dsimp only [e]; field_simp; ring
  have hLip := abs_slopeCost_sub_le μ (k / s) (t + w * y / s)
  rw [hid, abs_div, abs_of_pos hs] at hLip
  have hcost : s * (slopeCost μ (k / s) - slopeCost μ (t + w * y / s)) ≤ 3 * L := calc
    _ ≤ s * |slopeCost μ (k / s) - slopeCost μ (t + w * y / s)| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hs.le
    _ ≤ s * (L * (|e| / s)) := by
      apply mul_le_mul_of_nonneg_left _ hs.le
      simpa only [mul_comm] using hLip
    _ = L * |e| := by field_simp
    _ ≤ _ := by rw [mul_comm 3 L]; exact mul_le_mul_of_nonneg_left hr hL
  have hb' : -(b * e) ≤ 3 * L := calc
    _ ≤ |b * e| := neg_le_abs _
    _ = |b| * |e| := abs_mul _ _
    _ ≤ _ := by rw [mul_comm 3 L]; exact mul_le_mul hb hr (abs_nonneg _) hL
  have hshape := scCell_reduced_shape μ hn hw hQ heq hs hy hgap
  dsimp only [e, L] at hcost hb'
  linarith only [hcost, hb', hshape]

theorem scCell_edge_threshold (μ : PtNorm 1) {ρ c D : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1 / 2) (hc : 0 < c) (hD : 0 < D) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n w Q t b A x v θ δ s k y : ℝ},
      0 < n → 0 < w → c * (A * x) ^ 2 * n ^ ρ ≤ Q → 1 ≤ A → 1 ≤ x → 1 ≤ v →
      n * secondDiff μ t (w / n) = Q →
      (b = symmSecant μ t (w / n) ∨ ∀ u : ℝ, slopeCost μ t + b * (u - t) ≤ slopeCost μ u) →
      |symmSecant μ t (w / n)| + Q / w ≤ μ.val (pt2 0 1) →
      0 < δ → δ ≤ 1 → 32 ≤ n * δ → θ ≤ 1 / 8 →
      n * δ / 4 ≤ s → s ≤ 2 * n * δ → |y| ≤ θ * δ → |k - t * s - w * y| ≤ 3 →
      D * scCellTail x v *
          (scPairWeight ρ (s / n) y * Q + A * x * max 1 ((s / n) ^ ((1 - ρ) / 4))) +
        (s * slopeCost μ (k / s) - (s * slopeCost μ t + b * (k - t * s))) ≤
        2 * θ * δ * Q + K * δ ^ ρ * Q * scCellTail x v := by
  let L := μ.val (pt2 0 1)
  have hL : 0 ≤ L := apply_nonneg _ _
  refine ⟨D * (4 + 2 / c) + 6 * L / c, by positivity, ?_⟩
  intro n w Q t b A x v θ δ s k y hn hw hQlow hA hx hv heq hb hp hδ hδ₁ hphys hθ hs hs' hy hr
  let z := A * x
  let B := scCellTail x v
  have hz : 1 ≤ z := one_le_mul_of_one_le_of_one_le hA hx
  have hz₀ : 0 < z := zero_lt_one.trans_le hz
  have hQ : 0 < Q := (by positivity : 0 < c * z ^ 2 * n ^ ρ).trans_le hQlow
  have hs₀ : 0 < s := by linarith only [hs, hphys]
  have hr' : s / n ≤ 2 * δ := (div_le_iff₀ hn).2 (by linarith only [hs'])
  have hyδ := mul_le_mul_of_nonneg_right hθ hδ.le
  have hy' : |y| ≤ s / n := (le_div_iff₀ hn).2 (by
    calc
      |y| * n ≤ (1 / 8 * δ) * n := mul_le_mul_of_nonneg_right (hy.trans hyδ) hn.le
      _ ≤ s := by linarith only [hs, hphys])
  obtain ⟨hweight, hm⟩ := scCell_pair_weight hρ hρ' hδ hδ₁ (div_nonneg hs₀.le hn.le) hr'
    (by linarith only [hy, hyδ, hδ])
  obtain ⟨hb', hgap⟩ := scCell_secant_gap μ hn hw hQ heq hb hp
  have hshape := scCell_rounded_shape μ hn hw hQ heq hs₀ hy' hr hb' hgap
  have hphysρ : 1 ≤ n ^ ρ * δ ^ ρ := by
    rw [← Real.mul_rpow hn.le hδ.le, ← Real.one_rpow ρ]
    exact Real.rpow_le_rpow zero_le_one (by linarith only [hphys]) hρ.le
  have hQδ : c * z ^ 2 ≤ δ ^ ρ * Q := calc
    _ ≤ (c * z ^ 2) * (n ^ ρ * δ ^ ρ) := le_mul_of_one_le_right (by positivity) hphysρ
    _ = δ ^ ρ * (c * z ^ 2 * n ^ ρ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hQlow (by positivity)
  have hzQ : z ≤ δ ^ ρ * Q / c := (le_div_iff₀ hc).2 (by
    nlinarith only [hQδ, mul_le_mul_of_nonneg_left hz hz₀.le,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz hz₀.le) hc.le])
  have hB : 0 ≤ B := scCellTail_nonneg x v
  have hzB : 1 ≤ z * B := calc
    1 ≤ A * v := one_le_mul_of_one_le_of_one_le hA hv
    _ = z * (v / x) := by dsimp only [z]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) hz₀.le
  have hconst : 6 * L ≤ (6 * L / c) * (δ ^ ρ * Q * B) := calc
    _ ≤ (6 * L) * (z * B) := le_mul_of_one_le_right (by positivity) hzB
    _ ≤ (6 * L) * (δ ^ ρ * Q / c * B) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hzQ hB) (by positivity)
    _ = _ := by ring
  have htrial : scPairWeight ρ (s / n) y * Q + z * max 1 ((s / n) ^ ((1 - ρ) / 4)) ≤
      (4 + 2 / c) * (δ ^ ρ * Q) := calc
    _ ≤ 4 * δ ^ ρ * Q + z * 2 :=
      add_le_add (mul_le_mul_of_nonneg_right hweight hQ.le) (mul_le_mul_of_nonneg_left hm hz₀.le)
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right hzQ (by norm_num : (0 : ℝ) ≤ 2)
      linarith only [hh, show (4 + 2 / c) * (δ ^ ρ * Q) =
        4 * δ ^ ρ * Q + δ ^ ρ * Q / c * 2 by ring]
  have hshape' := mul_le_mul_of_nonneg_left hy (show 0 ≤ 2 * Q by positivity)
  have htrial' := mul_le_mul_of_nonneg_left htrial (show 0 ≤ D * B by positivity)
  change D * B * _ + _ ≤ 2 * θ * δ * Q + _
  linarith only [hshape, hshape', htrial', hconst, show
    2 * θ * δ * Q + (D * (4 + 2 / c) + 6 * L / c) * δ ^ ρ * Q * B =
      2 * Q * (θ * δ) + D * B * ((4 + 2 / c) * (δ ^ ρ * Q)) +
        (6 * L / c) * (δ ^ ρ * Q * B) by ring]

end FPPLattice
