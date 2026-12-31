/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntCaps.Chain
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rounded link estimates for intrinsic caps

Use the pair tail with comparison width `Q²`. This turns the bounded
physical rounding discrepancy into a bounded additive term in the link tail.
-/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory
open scoped ENNReal

theorem intCaps_abs_secant_add_le (μ : PtNorm 1) {n w Q t : ℝ} (hn : 0 < n) (hw : 0 < w)
    (heq : n * secondDiff μ t (w / n) = Q) :
    |symmSecant μ t (w / n)| + Q / w ≤ μ.val (pt2 0 1) := by
  let u := w / n
  have hu : 0 < u := div_pos hw hn
  have hp := (le_abs_self (slopeCost μ (t + u) - slopeCost μ t)).trans
    (abs_slopeCost_sub_le μ (t + u) t)
  have hm := (le_abs_self (slopeCost μ (t - u) - slopeCost μ t)).trans
    (abs_slopeCost_sub_le μ (t - u) t)
  rw [add_sub_cancel_left, abs_of_pos hu] at hp
  rw [sub_sub_cancel_left, abs_neg, abs_of_pos hu] at hm
  have hratio : secondDiff μ t u / u = Q / w := by
    change secondDiff μ t (w / n) / (w / n) = _
    rw [div_div_eq_mul_div, mul_comm _ n, heq]
  change |symmSecant μ t u| + Q / w ≤ _
  rw [← hratio, ← le_sub_iff_add_le, abs_le]
  have hplus : symmSecant μ t u + secondDiff μ t u / u =
      (slopeCost μ (t + u) - slopeCost μ t) / u := by
    unfold symmSecant secondDiff
    field_simp
    ring
  have hminus : -symmSecant μ t u + secondDiff μ t u / u =
      (slopeCost μ (t - u) - slopeCost μ t) / u := by
    unfold symmSecant secondDiff
    field_simp
    ring
  constructor
  · linarith only [(div_le_iff₀ hu).mpr hm, hminus]
  · linarith only [(div_le_iff₀ hu).mpr hp, hplus]

private theorem intCaps_pair_weight_le {Q w t s k n y : ℝ} (hQ : 0 < Q) (hw : 0 < w)
    (hsn : 0 ≤ s / n) (hwQ : w ≤ Q ^ 2) (hr : |k - t * s - w * y| ≤ 3) :
    Q * (intTimeFactor (s / n) + Real.sqrt (|(k - t * s) / Q ^ 2|)) ≤
      2 * (scPairWeight (1 / 10) (s / n) y * Q + max 1 ((s / n) ^ ((1 - (1 / 10 : ℝ)) / 4))) := by
  rw [abs_div, abs_of_nonneg (sq_nonneg Q), Real.sqrt_div (abs_nonneg _), Real.sqrt_sq hQ.le]
  have ht : intTimeFactor (s / n) ≤ scTimeFactor (1 / 10) (s / n) := by
    unfold intTimeFactor scTimeFactor
    split_ifs with h
    · exact le_rfl
    · rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) (by norm_num)
  have he : |k - t * s| ≤ 3 + Q ^ 2 * |y| := calc
    _ ≤ |k - t * s - w * y| + |w * y| := by
      simpa only [sub_add_cancel] using abs_add_le (k - t * s - w * y) (w * y)
    _ ≤ _ := by
      rw [abs_mul, abs_of_pos hw]
      exact add_le_add hr (mul_le_mul_of_nonneg_right hwQ (abs_nonneg _))
  have hsqrt : Real.sqrt |k - t * s| ≤ Q * Real.sqrt |y| + 2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, he.trans ?_⟩
    have hcross := mul_nonneg hQ.le (Real.sqrt_nonneg |y|)
    nlinarith only [Real.sq_sqrt (abs_nonneg y), hcross]
  have hmax : 1 ≤ max 1 ((s / n) ^ ((1 - (1 / 10 : ℝ)) / 4)) := le_max_left _ _
  have hprod := mul_le_mul_of_nonneg_right hmax (Real.sqrt_nonneg |y|)
  have hnonneg : 0 ≤ scTimeFactor (1 / 10) (s / n) := by
    unfold scTimeFactor
    split <;> exact Real.rpow_nonneg hsn _
  rw [mul_add, mul_div_cancel₀ _ hQ.ne', scPairWeight]
  calc
    _ ≤ Q * scTimeFactor (1 / 10) (s / n) + (Q * Real.sqrt |y| + 2) :=
      add_le_add (mul_le_mul_of_nonneg_left ht hQ.le) hsqrt
    _ ≤ Q * scTimeFactor (1 / 10) (s / n) +
        (Q * (max 1 ((s / n) ^ ((1 - (1 / 10 : ℝ)) / 4)) * Real.sqrt |y|) +
          2 * max 1 ((s / n) ^ ((1 - (1 / 10 : ℝ)) / 4))) := by
      have htwo := mul_le_mul_of_nonneg_left hmax (by norm_num : (0 : ℝ) ≤ 2)
      rw [mul_one] at htwo
      exact add_le_add le_rfl (add_le_add
        (mul_le_mul_of_nonneg_left (by simpa only [one_mul] using hprod) hQ.le) htwo)
    _ ≤ _ := by
      have h := mul_nonneg hQ.le (add_nonneg hnonneg
        (mul_nonneg (zero_le_one.trans hmax) (Real.sqrt_nonneg |y|)))
      linarith only [h]

theorem intCaps_link_tail {P : Measure (Config 1)} (μ : PtNorm 1)
    {n : ℕ} {t w Q D L a θ : ℝ} (ht : |t| ≤ 1) (hw : 0 < w)
    (hwn : w ≤ n) (hwQ : w ≤ Q ^ 2) (hQ : 0 < Q) (hD : 0 < D)
    (ha : 0 < a) (hθ : θ ≤ 1 / 8)
    (htail : ∀ i j : ℤ, ∀ m : ℕ, 1 ≤ m → ∀ k : ℤ, |(k : ℝ) / m| ≤ 2 →
      ∀ u : ℝ, 1 ≤ u →
      P {ω | D * Q * u ^ 2 * (intTimeFactor ((m : ℝ) / n) +
          Real.sqrt (|(k - t * m) / Q ^ 2|)) <
        |(passageTime ω (vtx i j) (vtx (i + m) (j + k)) : ℝ) -
          m * slopeCost μ ((k : ℝ) / m)|} ≤ ENNReal.ofReal (Real.exp (-u)))
    (hthreshold : ∀ j : ℕ, ∀ s k y u : ℝ, 1 ≤ u → 32 ≤ (n : ℝ) * scCellScale a j →
      (n : ℝ) * scCellScale a j / 4 ≤ s → s ≤ 2 * n * scCellScale a j →
      |y| ≤ θ * scCellScale a j → |k - t * s - w * y| ≤ 3 →
      (2 * D) * scCellTail 1 u *
          (scPairWeight (1 / 10) (s / n) y * Q + max 1 ((s / n) ^ ((1 - (1 / 10 : ℝ)) / 4))) +
        (s * slopeCost μ (k / s) -
          (s * slopeCost μ t + symmSecant μ t (w / n) * (k - t * s))) ≤
        2 * θ * scCellScale a j * Q + L * (scCellScale a j) ^ (1 / 10 : ℝ) * Q * scCellTail 1 u)
    (o : Vertex 1) (back : Bool) (j : ℕ) (p z : Vertex 1) (y u : ℝ) (hu : 1 ≤ u)
    (hj : 32 ≤ (n : ℝ) * scCellScale a j)
    (hgeom : intCapsEdgeFits n t w θ (scCellScale a j) (z - p) y) :
    P {ω | 2 * θ * scCellScale a j * Q +
        L * (scCellScale a j) ^ (1 / 10 : ℝ) * Q * scCellTail 1 u <
      intCapsCost μ t (symmSecant μ t (w / n)) o back ω p z} ≤ ENNReal.ofReal (Real.exp (-u)) := by
  obtain ⟨hs, hs', hy, hr, _⟩ := hgeom
  let d := z - p
  let s := d.1.toNat
  let k := d.2 0
  let l := if back then intCapsPlace o back z else intCapsPlace o back p
  have hdpos : 8 ≤ (d.1 : ℝ) := by linarith only [hs, hj]
  have hdpos' : 8 ≤ d.1 := by exact_mod_cast hdpos
  have his : (s : ℤ) = d.1 := Int.toNat_of_nonneg (by omega)
  have hsr : (s : ℝ) = d.1 := by exact_mod_cast his
  have hsNat : 1 ≤ s := by omega
  have hs₀ : 0 < (s : ℝ) := by positivity
  have hd : vtx s k = d := by rw [his, scCell_vtx_self]
  have hr' : |(k : ℝ) - t * s - w * y| ≤ 3 := by rw [hsr]; exact hr
  have hδ := (scCellScale_pos ha j).le
  have hwy : w * |y| ≤ (s : ℝ) / 2 := by
    have h := mul_le_mul_of_nonneg_left (hy.trans (mul_le_mul_of_nonneg_right hθ hδ)) hw.le
    have hw' := mul_le_mul_of_nonneg_right hwn (show 0 ≤ 1 / 8 * scCellScale a j by positivity)
    rw [← hsr] at hs
    linarith only [h, hw', hs]
  have hk : |(k : ℝ) / s| ≤ 2 := by
    rw [abs_div, abs_of_pos hs₀, div_le_iff₀ hs₀]
    have h := abs_add_le ((k : ℝ) - t * s - w * y) (t * s + w * y)
    rw [show (k : ℝ) - t * s - w * y + (t * s + w * y) = k by ring] at h
    have h' := abs_add_le (t * (s : ℝ)) (w * y)
    rw [abs_mul, abs_mul, abs_of_pos hs₀, abs_of_pos hw] at h'
    have h8 : 8 ≤ (s : ℝ) := hsr.symm ▸ hdpos
    linarith only [h, h', hr', hwy, h8, mul_le_mul_of_nonneg_right ht hs₀.le]
  have hpass (ω : Config 1) : passageTime ω (intCapsPlace o back p) (intCapsPlace o back z) =
      passageTime ω (vtx l.1 (l.2 0)) (vtx (l.1 + s) (l.2 0 + k)) := by
    rw [scCell_vtx_self]
    have htarget : vtx (l.1 + s) (l.2 0 + k) = l + vtx s k := by
      apply Prod.ext
      · rfl
      · funext i
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        rfl
    rw [htarget, hd]
    exact intCaps_passage_eq o back ω p z
  have hlin : scLinear μ t (symmSecant μ t (w / n)) (z - p) =
      (s : ℝ) * slopeCost μ t + symmSecant μ t (w / n) * ((k : ℝ) - t * s) := by
    unfold scLinear
    rw [hsr]
  have hwt := intCaps_pair_weight_le hQ hw (by positivity : 0 ≤ (s : ℝ) / n) hwQ hr'
  have hscaled := mul_le_mul_of_nonneg_left hwt (show 0 ≤ D * u ^ 2 by positivity)
  have htail' : scCellTail 1 u = u ^ 2 := by
    rw [scCellTail, div_one, max_eq_right (by nlinarith only [hu, sq_nonneg (u - 1)])]
  have hbound := hthreshold j s k y u hu hj (hsr.symm ▸ hs) (hsr.symm ▸ hs') hy hr'
  rw [htail'] at hbound
  refine (measure_mono fun ω hω => ?_).trans (htail l.1 (l.2 0) s hsNat k hk u hu)
  change _ < intCapsCost μ t (symmSecant μ t (w / n)) o back ω p z at hω
  rw [intCapsCost, hpass, hlin, htail'] at hω
  have habs := le_abs_self ((passageTime ω (vtx l.1 (l.2 0))
    (vtx (l.1 + s) (l.2 0 + k)) : ℝ) - (s : ℝ) * slopeCost μ ((k : ℝ) / s))
  change D * Q * u ^ 2 * _ < _
  linarith only [hω, habs, hbound, hscaled, show
    D * Q * u ^ 2 * (intTimeFactor ((s : ℝ) / n) + Real.sqrt (|(k - t * s) / Q ^ 2|)) =
      (D * u ^ 2) * (Q * (intTimeFactor ((s : ℝ) / n) + Real.sqrt (|(k - t * s) / Q ^ 2|))) by ring,
    show (D * u ^ 2) * (2 * (scPairWeight (1 / 10) ((s : ℝ) / n) y * Q +
      max 1 (((s : ℝ) / n) ^ ((1 - (1 / 10 : ℝ)) / 4)))) =
        (2 * D) * u ^ 2 * (scPairWeight (1 / 10) ((s : ℝ) / n) y * Q +
          max 1 (((s : ℝ) / n) ^ ((1 - (1 / 10 : ℝ)) / 4))) by ring]

end FPPLattice
