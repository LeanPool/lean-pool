/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntLocalCaps.Window
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Uniform strip-comparison budgets for segments of length between the
reference length and a fixed multiple of it. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

/-- All lattice heights in a transverse band belong to this finite interval.
The final filter retains exactly the heights in the band. -/
@[expose] noncomputable def intCapsBand (t w : ℝ) (hw : 0 < w) (a : ℤ) (s ε : ℝ) : Finset ℤ :=
  (Finset.Icc ⌊(s - ε) * w + t * a⌋ ⌊(s + ε) * w + t * a⌋).filter
    (fun u => |intSpace t w hw a u - s| ≤ ε)

theorem intCaps_mem_band {t w : ℝ} {hw : 0 < w} {a i : ℤ} {s ε : ℝ} :
    i ∈ intCapsBand t w hw a s ε ↔ |intSpace t w hw a i - s| ≤ ε := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => ?_⟩
  have hh := abs_le.mp h
  rw [intCaps_space] at hh
  have hl : (s - ε) * w + t * a ≤ i := by
    have hh' := (le_div_iff₀ hw).mp (by linarith only [hh.1] :
      s - ε ≤ ((i : ℝ) - t * a) / w)
    linarith only [hh']
  have hu : (i : ℝ) ≤ (s + ε) * w + t * a := by
    have hh' := (div_le_iff₀ hw).mp (by linarith only [hh.2] :
      ((i : ℝ) - t * a) / w ≤ s + ε)
    linarith only [hh']
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, h⟩
  · exact Int.floor_le_iff.mpr (by linarith only [hl])
  · exact Int.le_floor.mpr hu

theorem intCaps_card_band {t w : ℝ} {hw : 0 < w} (a : ℤ) (s : ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) {n : ℕ} (hn : 1 ≤ n) (hwn : w ≤ n) :
    (intCapsBand t w hw a s ε).card ≤ 4 * n := by
  refine (Finset.card_filter_le _ _).trans (intCaps_card_floor_interval _ _ _ ?_ ?_)
  · have hh := mul_le_mul_of_nonneg_right (show s - ε ≤ s + ε by linarith only [hε]) hw.le
    linarith only [hh]
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hh := (mul_le_mul_of_nonneg_right hε₁ hw.le).trans (by simpa only [one_mul] using hwn)
    push_cast
    linarith only [hn', hh]

theorem intCaps_eventually_comparison {C Cp k D : ℝ} (hC : 0 < C) (_hCp : 0 < Cp)
    (hk : 0 < k) (hD : 1 ≤ D) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ m : ℕ, n ≤ m → (m : ℝ) ≤ 2 * D * n →
      C * Real.log m ^ C ≤ k * (n : ℝ) ^ (1 / 10 : ℝ) ∧
        (4 * n : ℝ≥0∞) * ENNReal.ofReal (Cp * (m : ℝ) ^ (-2 : ℝ)) ≤ ENNReal.ofReal (1 / 8) := by
  let c := (2 * D) ^ (1 / 10 : ℝ)
  have hc : 0 < c := Real.rpow_pos_of_pos (by linarith only [hD]) _
  have hb := ((isLittleO_log_rpow_rpow_atTop C (by norm_num : (0 : ℝ) < 1 / 10)).const_mul_left
  C).bound
    (div_pos hk hc)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hb
  obtain ⟨j, hj⟩ := exists_nat_ge (max M (32 * Cp))
  refine ⟨max 2 j, le_max_left _ _, fun n hn m hnm hm => ?_⟩
  have hn₂ : 2 ≤ n := (le_max_left _ _).trans hn
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have hm₁ := hn₁.trans hnm'
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast (le_max_right 2 j |>.trans hn)
  have hlog := hM m ((le_max_left _ _).trans (hj.trans (hjn.trans hnm')))
  have hlog' : C * Real.log m ^ C ≤ k / c * (m : ℝ) ^ (1 / 10 : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC.le (Real.rpow_nonneg
      (Real.log_nonneg hm₁) _)), abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hm₁) _)] using
      hlog
  constructor
  · calc
      _ ≤ k / c * (m : ℝ) ^ (1 / 10 : ℝ) := hlog'
      _ ≤ k / c * (2 * D * n) ^ (1 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hm (by norm_num))
          (div_nonneg hk.le hc.le)
      _ = _ := by
        rw [Real.mul_rpow (by linarith only [hD]) (Nat.cast_nonneg _), ← mul_assoc]
        change k / c * c * (n : ℝ) ^ (1 / 10 : ℝ) = _
        rw [div_mul_cancel₀ _ hc.ne']
  · have hmpos : (0 : ℝ) < m := zero_lt_one.trans_le hm₁
    have hnpos : (0 : ℝ) < n := zero_lt_one.trans_le hn₁
    have hCp' : 32 * Cp ≤ n := (le_max_right _ _).trans (hj.trans hjn)
    rw [Real.rpow_neg hmpos.le, Real.rpow_two, ← ENNReal.ofReal_natCast n,
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hsq := pow_le_pow_left₀ hnpos.le hnm' 2
    have hcn : 4 * (n : ℝ) * Cp ≤ (m : ℝ) ^ 2 / 8 := by
      have hh := mul_le_mul_of_nonneg_right hCp' hnpos.le
      nlinarith only [hh, hsq]
    rw [← mul_assoc, ← div_eq_mul_inv]
    apply (div_le_iff₀ (sq_pos_of_pos hmpos)).mpr
    linarith only [hcn]

end FPPLattice

end
