/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntNomeetFrame
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Physical entrance and terminal offers

Distance to an interval is the sum of its two one-sided distances. For two
ordered intervals their distance difference is nondecreasing. The signed
perturbations in `intrinsic.tex`, lines 307–311, make the offer difference
strictly increasing even outside the interval between the entrances.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter CurvatureVariance CurvatureVariance.Infra.FPP
open scoped ENNReal NNReal Topology

namespace FPPLattice

private theorem int_nomeet_infDist_Icc {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    Metric.infDist x (Icc a b) = max (a - x) 0 + max (x - b) 0 := by
  rcases le_or_gt a x with hax | hxa
  · rcases le_or_gt x b with hxb | hbx
    · rw [Metric.infDist_zero_of_mem (show x ∈ Icc a b from ⟨hax, hxb⟩),
        max_eq_right (sub_nonpos.mpr hax), max_eq_right (sub_nonpos.mpr hxb), add_zero]
    · rw [max_eq_right (sub_nonpos.mpr hax), max_eq_left (sub_nonneg.mpr hbx.le), zero_add]
      apply le_antisymm
      · simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hbx.le)] using
          (Metric.infDist_le_dist_of_mem (show b ∈ Icc a b from ⟨hab, le_rfl⟩) (x := x))
      · apply (Metric.le_infDist (nonempty_Icc.mpr hab)).2
        intro y hy
        rw [Real.dist_eq]
        exact (sub_le_sub_left hy.2 x).trans (le_abs_self _)
  · rw [max_eq_left (sub_nonneg.mpr hxa.le),
      max_eq_right (sub_nonpos.mpr (hxa.le.trans hab)), add_zero]
    apply le_antisymm
    · simpa only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxa.le), neg_sub] using
        (Metric.infDist_le_dist_of_mem (show a ∈ Icc a b from ⟨le_rfl, hab⟩) (x := x))
    · apply (Metric.le_infDist (nonempty_Icc.mpr hab)).2
      intro y hy
      rw [Real.dist_eq, abs_sub_comm]
      exact (sub_le_sub_right hy.1 x).trans (le_abs_self _)

private theorem int_nomeet_right_ramp_sub {b e : ℝ} (hbe : b ≤ e) (x : ℝ) :
    max (x - b) 0 - max (x - e) 0 = min (max (x - b) 0) (e - b) := by
  rcases le_or_gt x e with hxe | hex
  · rw [max_eq_right (sub_nonpos.mpr hxe), sub_zero,
      min_eq_left (max_le (sub_le_sub_right hxe b) (sub_nonneg.mpr hbe))]
  · have hb := sub_nonneg.mpr (hbe.trans hex.le)
    rw [max_eq_left hb, max_eq_left (sub_nonneg.mpr hex.le),
      min_eq_right (sub_le_sub_right hex.le b)]
    ring

private theorem int_nomeet_infDist_sub_mono {a b d e : ℝ}
    (hab : a ≤ b) (hbd : b < d) (hde : d ≤ e) :
    Monotone (fun x : ℝ => Metric.infDist x (Icc a b) - Metric.infDist x (Icc d e)) := by
  have had := hab.trans hbd.le
  have hbe := hbd.le.trans hde
  have hleft (x : ℝ) :
      max (a - x) 0 - max (d - x) 0 = -min (max (d - x) 0) (d - a) := by
    have hr := int_nomeet_right_ramp_sub (neg_le_neg had) (-x)
    rw [neg_sub_neg, neg_sub_neg, neg_sub_neg] at hr
    linarith only [hr]
  intro x y hxy
  change Metric.infDist x (Icc a b) - Metric.infDist x (Icc d e) ≤
    Metric.infDist y (Icc a b) - Metric.infDist y (Icc d e)
  rw [int_nomeet_infDist_Icc hab, int_nomeet_infDist_Icc hde,
      int_nomeet_infDist_Icc hab, int_nomeet_infDist_Icc hde]
  have hl := min_le_min_right (d - a) (max_le_max_right 0 (sub_le_sub_left hxy d))
  have hr := min_le_min_right (e - b) (max_le_max_right 0 (sub_le_sub_right hxy b))
  have hl' : max (a - x) 0 - max (d - x) 0 ≤ max (a - y) 0 - max (d - y) 0 := by
    rw [hleft, hleft]
    exact neg_le_neg hl
  have hr' : max (x - b) 0 - max (x - e) 0 ≤ max (y - b) 0 - max (y - e) 0 := by
    rw [int_nomeet_right_ramp_sub hbe, int_nomeet_right_ramp_sub hbe]
    exact hr
  linarith only [hl', hr']

/-- The distance contribution has Lipschitz bound `M / q` in physical height. -/
private theorem int_nomeet_distance_increment {q M : ℝ} (hq : 0 < q) (hM : 0 ≤ M)
    (Y : Set ℝ) (s x y : ℝ) :
    |q * M * Metric.infDist ((x - s) / q ^ 2) Y -
      q * M * Metric.infDist ((y - s) / q ^ 2) Y| ≤ (M / q) * |x - y| := by
  have h :=
    (Metric.lipschitz_infDist_pt (s := Y)).dist_le_mul ((x - s) / q ^ 2) ((y - s) / q ^ 2)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, ← sub_div,
    sub_sub_sub_cancel_right, abs_div, abs_of_pos (pow_pos hq 2)] at h
  rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg hq.le hM)]
  calc
    _ ≤ q * M * (|x - y| / q ^ 2) := mul_le_mul_of_nonneg_left h (mul_nonneg hq.le hM)
    _ = _ := by field_simp [hq.ne']

private theorem int_nomeet_offer_increment {p c q M : ℝ}
    (hq : 0 < q) (hM : 0 ≤ M) (Y : Set ℝ) (s x y : ℝ) :
    |(p * x + q * M * Metric.infDist ((x - s) / q ^ 2) Y + c * x) -
      (p * y + q * M * Metric.infDist ((y - s) / q ^ 2) Y + c * y)| ≤
      (|p| + M / q + |c|) * |x - y| := by
  have hdist := int_nomeet_distance_increment hq hM Y s x y
  let D := fun z : ℝ => q * M * Metric.infDist ((z - s) / q ^ 2) Y
  change |(p * x + D x + c * x) - (p * y + D y + c * y)| ≤ _
  rw [show (p * x + D x + c * x) - (p * y + D y + c * y) =
    (p * (x - y) + (D x - D y)) + c * (x - y) by ring]
  calc
    _ ≤ |p * (x - y) + (D x - D y)| + |c * (x - y)| := abs_add_le _ _
    _ ≤ (|p * (x - y)| + |D x - D y|) + |c * (x - y)| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (|p| + M / q + |c|) * |x - y| := by
      rw [abs_mul, abs_mul, add_mul, add_mul]
      exact add_le_add (add_le_add le_rfl hdist) le_rfl

/-- Scalar margin and distance bounds suffice for the physical offer conditions. -/
theorem int_nomeet_competition_offers (μ : PtNorm 1) (n : ℕ+)
    (t γ h ξ M κ η : ℝ) (Y : Set ℝ) (a b d e : ℝ)
    (hab : a ≤ b) (hbd : b < d) (hde : d ≤ e) (hM : 0 ≤ M)
    (hq : 0 < scaleR μ (n : ℕ) t)
    (hp : |intNomeetTilt μ n t γ| ≤ μ.val (pt2 0 1) - 4 * κ)
    (hη : M / scaleR μ (n : ℕ) t ≤ η)
    (hsmall : M / scaleR μ (n : ℕ) t + intNomeetPerturbation n ≤ 3 * κ) :
    let p := intNomeetTilt μ n t γ
    let K := intNomeetCompetition μ n t γ h ξ M 0 (Icc a b) (Icc d e) Y
    (∀ i j : ℤ, |(K.F i + p * i) - (K.F j + p * j)| ≤ η * |(i : ℝ) - j|) ∧
      PowOrderedOffers μ κ K.I₁ K.I₂ K.G₁ K.G₂ K.F := by
  let p := intNomeetTilt μ n t γ
  let q := scaleR μ (n : ℕ) t
  let ε := intNomeetPerturbation n
  let N := intNomeetLength n h
  let A : ℤ := (intNomeetCutoff n ξ : ℤ)
  let K := intNomeetCompetition μ n t γ h ξ M 0 (Icc a b) (Icc d e) Y
  have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  have hε : 0 < ε := inv_pos.mpr (pow_pos hn 4)
  have hc : |p| + M / q + ε ≤ μ.val (pt2 0 1) - κ := by
    linarith only [hp, hsmall]
  have hres (i j : ℤ) :
      |(K.F i + p * i) - (K.F j + p * j)| ≤ (M / q) * |(i : ℝ) - j| := by
    have hdiff :
        (K.F i + p * i) - (K.F j + p * j) =
          q * M * Metric.infDist (((i : ℝ) - t * N) / q ^ 2) Y -
            q * M * Metric.infDist (((j : ℝ) - t * N) / q ^ 2) Y := by
      dsimp only [K, intNomeetCompetition, powCompetition]
      change
        (-(N : ℝ) * slopeCost μ t - p * ((i : ℝ) - t * N) +
          q * M * Metric.infDist (((i : ℝ) - t * N) / q ^ 2) Y + p * i) -
        (-(N : ℝ) * slopeCost μ t - p * ((j : ℝ) - t * N) +
          q * M * Metric.infDist (((j : ℝ) - t * N) / q ^ 2) Y + p * j) = _
      ring
    rw [hdiff]
    exact int_nomeet_distance_increment hq hM Y (t * N) i j
  change (∀ i j : ℤ, |(K.F i + p * i) - (K.F j + p * j)| ≤ η * |(i : ℝ) - j|) ∧ _
  refine ⟨fun i j => (hres i j).trans (mul_le_mul_of_nonneg_right hη (abs_nonneg _)), ?_⟩
  change PowOrderedOffers μ κ K.I₁ K.I₂ K.G₁ K.G₂ K.F
  refine ⟨?_, Or.inr ⟨-A, A, ?_, ?_, rfl, ?_, ?_, ?_⟩⟩
  · intro i j
    rw [show K.F i - K.F j = ((K.F i + p * i) - (K.F j + p * j)) -
      p * ((i : ℝ) - j) by ring]
    calc
      _ ≤ |(K.F i + p * i) - (K.F j + p * j)| + |p * ((i : ℝ) - j)| :=
        abs_sub _ _
      _ ≤ (M / q + |p|) * |(i : ℝ) - j| := by
        rw [add_mul, abs_mul]
        exact add_le_add (hres i j) le_rfl
      _ ≤ (μ.val (pt2 0 1) - κ) * |(i : ℝ) - j| :=
        mul_le_mul_of_nonneg_right (by linarith only [hc, hε]) (abs_nonneg _)
  · have hA : 0 ≤ A := Int.natCast_nonneg _
    exact (neg_nonpos.mpr hA).trans hA
  · simp only [K, intNomeetCompetition, powCompetition, Int.natCast_zero, add_zero, A]
  · intro i _ j _ hij
    have hij' : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    have hcoord : (i : ℝ) / q ^ 2 ≤ (j : ℝ) / q ^ 2 :=
      div_le_div_of_nonneg_right hij'.le (sq_nonneg _)
    have hdist := int_nomeet_infDist_sub_mono hab hbd hde hcoord
    have hd := mul_le_mul_of_nonneg_left hdist (mul_nonneg hq.le hM)
    have hlin := mul_lt_mul_of_pos_left hij' hε
    have hdiff (k : ℤ) : K.G₁ k - K.G₂ k =
        q * M * (Metric.infDist ((k : ℝ) / q ^ 2) (Icc a b) -
          Metric.infDist ((k : ℝ) / q ^ 2) (Icc d e)) + 2 * (ε * k) := by
      dsimp only [K, intNomeetCompetition, powCompetition]
      change (p * k + q * M * Metric.infDist ((k : ℝ) / q ^ 2) (Icc a b) + ε * k) -
        (p * k + q * M * Metric.infDist ((k : ℝ) / q ^ 2) (Icc d e) - ε * k) = _
      ring
    change K.G₁ i - K.G₂ i < K.G₁ j - K.G₂ j
    rw [hdiff, hdiff]
    linarith only [hd, hlin]
  · intro i j
    have h := int_nomeet_offer_increment (p := p) (c := ε) hq hM (Icc a b) 0 i j
    rw [sub_zero, sub_zero, abs_of_pos hε] at h
    exact h.trans (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
  · intro i j
    have h := int_nomeet_offer_increment (p := p) (c := -ε) hq hM (Icc d e) 0 i j
    rw [sub_zero, sub_zero, neg_mul, neg_mul, ← sub_eq_add_neg, ← sub_eq_add_neg,
      abs_neg, abs_of_pos hε] at h
    exact h.trans (mul_le_mul_of_nonneg_right hc (abs_nonneg _))

end FPPLattice
