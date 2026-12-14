/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Profiles.TreeGeometry
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Profiles.Tree
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-! # Rectangle geometry for the two-sided chord comparison

The diameter controls the longitudinal coordinates, and the distance to the
chord controls the quadratic correction in the length comparison.
-/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric
open scoped RealInnerProductSpace

namespace FPPFluctuations.Cells

open IsotropicVariance.Paper.Proofs.Profiles

theorem rect_center_mem {I : Set (Pt 1)} {p : Pt 1} (hI : IsRectBox I p) : p ∈ I := by
  obtain ⟨g, r₀, r, hr₀, hr, hg, rfl⟩ := hI
  refine ⟨0, ⟨by simpa using hr₀, fun j => by simpa using hr j⟩, hg⟩

private theorem rect_chord_line_eq_range {p q e : Pt 1} {s : ℝ} (hs : 0 < s)
    (heq : q - p = s • e) :
    (line[ℝ, p, q] : Set (Pt 1)) = range (fun r : ℝ => p + r • e) := by
  ext z
  change z ∈ line[ℝ, p, q] ↔ _
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  have hl (r : ℝ) : AffineMap.lineMap p q r = p + (r * s) • e := by
    change r • (q - p) + p = _
    rw [heq, smul_smul, add_comm]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r * s, (hl r).symm⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r / s, by rw [hl, div_mul_cancel₀ _ hs.ne']⟩

theorem rect_perp_le_of_infDist {p q z e : Pt 1} {s w : ℝ} (hs : 0 < s) (he : ‖e‖ = 1)
    (heq : q - p = s • e) (hw : infDist z (line[ℝ, p, q] : Set (Pt 1)) ≤ w) :
    ‖perp e (z - p)‖ ≤ w := by
  rw [rect_chord_line_eq_range hs heq] at hw
  exact (norm_perp_le_infDist he p z).trans hw

theorem rect_perp_neg_dir (e z : Pt 1) : perp (-e) z = perp e z := by
  simp only [perp, inner_neg_right, smul_neg, neg_smul, neg_neg]

theorem rect_perp_sub_center {a p e z : Pt 1} {t : ℝ} (he : ‖e‖ = 1)
    (ha : a + t • e = p) : perp e (z - a) = perp e (z - p) := by
  have h : z - a = (z - p) + t • e := by rw [← ha]; abel
  rw [h, perp_add, perp_smul, perp_self he, smul_zero, add_zero]

theorem rect_chord_excess {p q u v e : Pt 1} {s w : ℝ}
    (hs : 0 < s) (he : ‖e‖ = 1) (heq : q - p = s • e)
    (hu : dist u p ≤ s / 128) (hv : dist v q ≤ s / 128)
    (hpu : ‖perp e (u - p)‖ ≤ w) (hpv : ‖perp e (v - q)‖ ≤ w) :
    dist u v - ⟪v - u, e⟫ ≤ 4 * w ^ 2 / s := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have heq' : v - u = (v - q) - (u - p) + (q - p) := by abel
  have hin : s / 2 ≤ ⟪v - u, e⟫ := by
    have hu' := abs_real_inner_le_norm (u - p) e
    have hv' := abs_real_inner_le_norm (v - q) e
    rw [he, mul_one, ← dist_eq_norm] at hu' hv'
    rw [heq', inner_add_left, inner_sub_left, heq, real_inner_smul_left, hee, mul_one]
    linarith only [(abs_le.mp (hu'.trans hu)).2, (abs_le.mp (hv'.trans hv)).1, hs]
  have hperp : ‖perp e (v - u)‖ ≤ 2 * w := by
    rw [heq', perp_add, perp_sub, heq, perp_smul, perp_self he, smul_zero, add_zero]
    exact (norm_sub_le _ _).trans (by linarith only [hpu, hpv])
  have hpos : 0 < ⟪v - u, e⟫ := (by positivity : 0 < s / 2).trans_le hin
  rw [dist_comm, dist_eq_norm]
  refine (norm_sub_inner_le he hpos).trans ?_
  calc
    ‖perp e (v - u)‖ ^ 2 / (2 * ⟪v - u, e⟫) ≤ (2 * w) ^ 2 / (2 * ⟪v - u, e⟫) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hperp 2) (by positivity)
    _ ≤ (2 * w) ^ 2 / s := div_le_div_of_nonneg_left (sq_nonneg _) hs (by linarith only [hin])
    _ = 4 * w ^ 2 / s := by ring

end FPPFluctuations.Cells
