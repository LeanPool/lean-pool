/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq21ActualRoofUniformCompact
public import LeanPool.FermiWindowDepletion.C181Broader.ActualRoofHomothetyConverse
import LeanPool.FermiWindowDepletion.C181Broader.ActualWeightedRoofCuts
import Mathlib.Tactic.Ring

/-! # Eq21 Actual Roof BM Readback -/

public section
noncomputable section
open Set MeasureTheory
open scoped Pointwise

namespace C181Broader

/-- The genuine compact-roof equality theorem descends to positive
homothety of the original projected bodies. The factor two is the
literal pressure-to-roof conversion in Appendix A.4. This consumes
proved volumes and inclusion; it does not assert their torus producer. -/
theorem eq21_actual_pressure_roof_roots_of_limits {d : ℕ}
    (F G : Set (Fin d → ℝ)) (K L W : Set ((Fin d → ℝ) × ℝ))
    (hK : IsCompact K) (hL : IsCompact L) (hW : IsCompact W)
    (hKc : Convex ℝ K) (hLc : Convex ℝ L)
    (hKF : Prod.fst '' K = F) (hLG : Prod.fst '' L = G)
    (hAdd : K + L ⊆ W) (p q r : ℝ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hVp : volume.real K = p / 2) (hVq : volume.real L = q / 2) (hVr : volume.real W = r / 2) :
    let e := ((d : ℝ) + 1)⁻¹
    (p^e + q^e ≤ r^e) ∧
      (p^e + q^e = r^e → ∃ (t : Fin d → ℝ) (b : ℝ), 0 < b ∧ G = (fun x => b • x + t) '' F) ∧
      ((¬ ∃ (t : Fin d → ℝ) (b : ℝ), 0 < b ∧ G = (fun x => b • x + t) '' F) → p^e + q^e < r^e) :=
        by
  dsimp only
  let e : ℝ := ((d : ℝ) + 1)⁻¹
  have hk : 0 < volume.real K := by rw [hVp]; exact div_pos hp (by norm_num)
  have hl : 0 < volume.real L := by rw [hVq]; exact div_pos hq (by norm_num)
  have hw : 0 < volume.real W := by rw [hVr]; exact div_pos hr (by norm_num)
  have hA : (1 : ℝ) • K + (1 : ℝ) • L ⊆ W := by simpa only [one_smul] using hAdd
  have hB : (volume.real K)^e + (volume.real L)^e ≤ (volume.real W)^e := by
    change (volume K).toReal ^ ((d : ℝ) + 1)⁻¹ + (volume L).toReal ^ ((d : ℝ) + 1)⁻¹ ≤
      (volume W).toReal ^ ((d : ℝ) + 1)⁻¹
    simpa only [one_mul] using
      (actual_weighted_roof_volume_BM 1 1 zero_lt_one zero_lt_one K L W hK hL hW hk hl hA)
  have hX (v : ℝ) (hv : 0 ≤ v) : v^e = (2 : ℝ)^e * (v / 2)^e := calc
    v^e = (2 * (v / 2))^e := congrArg (fun x : ℝ => x^e) (by ring)
    _ = (2 : ℝ)^e * (v / 2)^e :=
      Real.mul_rpow (by norm_num) (div_nonneg hv (by norm_num))
  have hp2 : p^e = (2 : ℝ)^e * (volume.real K)^e := by rw [hVp]; exact hX p hp.le
  have hq2 : q^e = (2 : ℝ)^e * (volume.real L)^e := by rw [hVq]; exact hX q hq.le
  have hr2 : r^e = (2 : ℝ)^e * (volume.real W)^e := by rw [hVr]; exact hX r hr.le
  have hc : 0 < (2 : ℝ)^e := Real.rpow_pos_of_pos (by norm_num) _
  change (p^e + q^e ≤ r^e) ∧ _
  have hle : p^e + q^e ≤ r^e := by
    rw [hp2, hq2, hr2, ← mul_add]
    exact mul_le_mul_of_nonneg_left hB hc.le
  have hEq : p^e + q^e = r^e →
      ∃ (t : Fin d → ℝ) (b : ℝ), 0 < b ∧ G = (fun x => b • x + t) '' F := by
    intro h
    rw [hp2, hq2, hr2, ← mul_add] at h
    have h' : (volume.real K)^e + (volume.real L)^e = (volume.real W)^e :=
      mul_left_cancel₀ hc.ne' h
    obtain ⟨b, v, hb, hv⟩ :=
      actual_roof_positive_homothety_of_equal_BM K L W hK hL hW hKc hLc hk hl hw hAdd h'
    exact eq21_actual_roof_homothety_projects K L F G hKF hLG hb v hv
  exact ⟨hle, hEq, fun hnot => lt_of_le_of_ne hle (fun he => hnot (hEq he))⟩

end C181Broader
