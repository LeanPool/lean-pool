/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.PhysicalRoofQuantileExistence
public import LeanPool.FermiWindowDepletion.C181Broader.ActualWeightedRoofCuts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Physical Roof Quantile Order -/

public section
noncomputable section
open Set MeasureTheory
open scoped Pointwise
namespace C181Broader

private def lowBody {d : ℕ} (K : Set ((Fin d → ℝ) × ℝ))
    (u : ((Fin d → ℝ) × ℝ) →L[ℝ] ℝ) (t : ℝ) := K ∩ (u ⁻¹' Iic t)

private theorem lowMass {d : ℕ} (K : Set ((Fin d → ℝ) × ℝ))
    (u : ((Fin d → ℝ) × ℝ) →L[ℝ] ℝ) (t : ℝ) :
    (volume (lowBody K u t)).toReal = roofCutMass K u t := by
  rw [roofCutMass, measureReal_restrict_apply (u.continuous.measurable measurableSet_Iic)]
  rw [lowBody, inter_comm];rfl

private theorem compact_low {d : ℕ} {K : Set ((Fin d → ℝ) × ℝ)} (kc : IsCompact K)
    (u : ((Fin d → ℝ) × ℝ) →L[ℝ] ℝ) (t : ℝ) : IsCompact (lowBody K u t) :=
  kc.inter_right (isClosed_Iic.preimage u.continuous)

/-- Quantitative interpolation at real PROBE thresholds. It implies no plateaus
at intermediate masses and local inverse-quantile Lipschitz on compact interiors;
input sets are literally closed cuts of a single real compact body. -/
theorem actual_cut_root_interpolate {d : ℕ} (K : Set ((Fin d → ℝ) × ℝ)) (kc : IsCompact K)
    (cv : Convex ℝ K) (u : ((Fin d → ℝ) × ℝ) →L[ℝ] ℝ) (x y : ℝ) {a b : ℝ}
    (ap : 0 < a) (bp : 0 < b) (ab : a + b = 1)
    (xp : 0 < roofCutMass K u x) (yp : 0 < roofCutMass K u y) :
    a * (roofCutMass K u x)^((d : ℝ) + 1)⁻¹ + b * (roofCutMass K u y)^((d : ℝ) + 1)⁻¹ ≤
      (roofCutMass K u (a * x + b * y))^((d : ℝ) + 1)⁻¹ := by
  have inc : a • lowBody K u x + b • lowBody K u y ⊆ lowBody K u (a * x + b * y) := by
    rintro _ ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨cv hs.1 ht.1 ap.le bp.le ab, ?_⟩
    change u (a • s + b • t) ≤ a * x + b * y
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hs.2 ap.le) (mul_le_mul_of_nonneg_left ht.2 bp.le)
  simpa only [lowMass] using actual_weighted_roof_volume_BM a b ap bp
    (lowBody K u x) (lowBody K u y) (lowBody K u (a * x + b * y))
    (compact_low kc u x) (compact_low kc u y) (compact_low kc u _)
    (by rwa [lowMass]) (by rwa [lowMass]) inc

private theorem mass_mono {d : ℕ} (K : Set ((Fin d → ℝ) × ℝ)) (kc : IsCompact K)
    (u : ((Fin d → ℝ) × ℝ) →L[ℝ] ℝ) : Monotone (roofCutMass K u) := by
  intro x y h
  rw [← lowMass, ← lowMass]
  exact ENNReal.toReal_mono (compact_low kc u y).measure_ne_top
    (measure_mono (Set.inter_subset_inter_right _ (preimage_mono (Iic_subset_Iic.mpr h))))

/-- There are no flat CDF branches at an interior mass, without assuming that
the boundary section has a positive sectional density. -/
theorem roofCutMass_strict_interior {d : ℕ} (K : Set ((Fin d → ℝ) × ℝ)) (kc : IsCompact K)
    (kn : K.Nonempty) (cv : Convex ℝ K) (u : ((Fin d → ℝ) × ℝ) →L[ℝ] ℝ) {x y : ℝ}
    (xy : x < y) (xp : 0 < roofCutMass K u x) (yn : roofCutMass K u y < volume.real K) :
    roofCutMass K u x < roofCutMass K u y := by
  obtain ⟨w, _, top⟩ := kc.exists_isMaxOn kn u.continuous.continuousOn
  let T := max y (u w) + 1
  have yt : y < T := (le_max_left y _).trans_lt (lt_add_one _)
  have full : roofCutMass K u T = volume.real K := by
    have leT : u w ≤ T := (le_max_right y _).trans (le_add_of_nonneg_right zero_le_one)
    rw [roofCutMass, measureReal_restrict_apply (u.continuous.measurable measurableSet_Iic),
      inter_eq_right.mpr (fun s hs => (top hs).trans leT)]
  let b := (y-x) / (T-x)
  have tx : 0 < T-x := sub_pos.mpr (xy.trans yt)
  have bp : 0 < b := div_pos (sub_pos.mpr xy) tx
  have b1 : b < 1 := (div_lt_one tx).mpr (sub_lt_sub_right yt x)
  have pt : (1-b) * x + b * T = y := by
    have id : b * (T-x)=y-x := div_mul_cancel₀ (y-x) tx.ne'
    linarith only [id]
  let r := ((d : ℝ) + 1)⁻¹
  have rp : 0 < r := by dsimp only [r];positivity
  have below : roofCutMass K u x < volume.real K := (mass_mono K kc u xy.le).trans_lt yn
  have weak := actual_cut_root_interpolate K kc cv u x T (sub_pos.mpr b1) bp (by ring) xp
    (by rw [full]; exact xp.trans below)
  rw [pt, full] at weak
  change (1-b) * (roofCutMass K u x)^r + b * (volume.real K)^r ≤ (roofCutMass K u y)^r at weak
  have gap := mul_pos bp (sub_pos.mpr (Real.rpow_lt_rpow xp.le below rp))
  by_contra no
  have rev := Real.rpow_le_rpow (xp.le.trans (mass_mono K kc u xy.le)) (le_of_not_gt no) rp.le
  linarith only [weak, gap, rev]

end C181Broader
