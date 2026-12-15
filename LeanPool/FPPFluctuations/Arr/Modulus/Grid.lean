/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Arr.Defs
public import LeanPool.FPPFluctuations.Cells.Defs
import LeanPool.FPPFluctuations.Tube.Cover
import LeanPool.FPPFluctuations.Tube.Geometry
import LeanPool.FPPFluctuations.Tube.Scales
import Mathlib.Data.Int.Interval
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Finite vertical grids for the prelimit modulus -/

@[expose] public section

noncomputable section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Set
open FPPFluctuations.Cells FPPFluctuations.Record FPPFluctuations.Strip FPPFluctuations.Tube
open scoped ENNReal

namespace FPPFluctuations.Arr

/-- Grid labels for covering the scaled interval `[-R,R]` at mesh `k`. -/
def modulusGrid (R k : ℝ) : Finset ℤ :=
  Finset.Icc (-⌈R / k + 1⌉) ⌈R / k + 1⌉

theorem modulus_grid_center {R k : ℝ} (hk : 0 < k) (i : modulusGrid R k) :
    |(i.val : ℝ) * k| ≤ R + 2 * k := by
  have hi := Finset.mem_Icc.mp i.property
  have hc := Int.ceil_lt_add_one (R / k + 1)
  have hlo : -(⌈R / k + 1⌉ : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hi.1
  have hhi : (i.val : ℝ) ≤ (⌈R / k + 1⌉ : ℝ) := by exact_mod_cast hi.2
  rw [abs_mul, abs_of_pos hk]
  calc
    _ ≤ (⌈R / k + 1⌉ : ℝ) * k := mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hlo, hhi⟩) hk.le
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_right hc.le hk.le
      rw [add_mul, add_mul, div_mul_cancel₀ _ hk.ne'] at this
      linarith

theorem modulus_grid_cover {R k W t x : ℝ} (hk : 0 < k) (hW : 0 ≤ W) (hx : |x| ≤ R)
    {w : ℝ} (hw : k * W ≤ w) :
    ∃ i : modulusGrid R k, pt t (x * W) ∈ vseg t ((i.val : ℝ) * k * W) w := by
  obtain ⟨i, hi⟩ := tube_floor_cell x hk
  have hix : |(i : ℝ) * k| ≤ R + k / 2 := by
    have h' := abs_add_le ((i : ℝ) * k - x) x
    rw [sub_add_cancel, abs_sub_comm] at h'
    linarith only [h', hi, hx]
  have hb : |(i : ℝ)| ≤ R / k + 1 := by
    rw [abs_mul, abs_of_pos hk] at hix
    rw [← div_self hk.ne', ← add_div, le_div_iff₀ hk]
    linarith only [hk, hix]
  have hi' : i ∈ modulusGrid R k := by
    have h := abs_le.mp (hb.trans (Int.le_ceil _))
    apply Finset.mem_Icc.mpr
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  refine ⟨⟨i, hi'⟩, tube_lon_pt _ _, ?_⟩
  rw [tube_trv_pt, ← sub_mul, abs_mul, abs_of_nonneg hW]
  exact (mul_le_mul_of_nonneg_right hi hW).trans (by linarith only [hw])

theorem modulus_grid_card_le {R k : ℝ} (hR : 0 ≤ R) (hk : 0 < k) (hk₁ : k ≤ 1) :
    (Fintype.card (modulusGrid R k) : ℝ) ≤ (2 * R + 5) / k := by
  classical
  have hc : 0 ≤ ⌈R / k + 1⌉ := Int.ceil_nonneg (by positivity)
  have he : ((modulusGrid R k).card : ℤ) = 2 * ⌈R / k + 1⌉ + 1 := by
    rw [modulusGrid, Int.card_Icc, Int.toNat_of_nonneg (by omega)]
    omega
  rw [Fintype.card_coe]
  have hcard : ((modulusGrid R k).card : ℝ) = 2 * (⌈R / k + 1⌉ : ℝ) + 1 := by
    exact_mod_cast he
  rw [hcard, le_div_iff₀ hk]
  have h := mul_le_mul_of_nonneg_right (Int.ceil_lt_add_one (R / k + 1)).le hk.le
  rw [add_mul, add_mul, div_mul_cancel₀ _ hk.ne', one_mul] at h
  nlinarith only [h, hk₁]

theorem modulus_measure_iUnion_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (E : ι → Set Ω) {b : ℝ}
    (h : ∀ i, P (E i) ≤ ENNReal.ofReal b) :
    P (⋃ i, E i) ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * b) := by
  calc
    _ ≤ ∑' i, P (E i) := measure_iUnion_le _
    _ ≤ ∑' _ : ι, ENNReal.ofReal b := tsum_le_tsum h
    _ = _ := by
      rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

theorem modulus_trialW_bounds {s L A k D : ℝ} (hL : 0 < L) (hA : 0 < A)
    (hk : 0 < k) (hk₁ : k ≤ 1) (hD : 1 ≤ D)
    (hs : k * L ≤ s) (hDs : s ≤ D * L) :
    k * arrW L A ≤ trialW L A s ∧ trialW L A s ≤ D * arrW L A := by
  have hkL : 0 < k * L := mul_pos hk hL
  have hq : 0 ≤ rhoExp := by norm_num [rhoExp]
  have hr : rhoExp ≤ 1 := by norm_num [rhoExp]
  have hqk : k * A ≤ trialQ L A (k * L) := by
    unfold trialQ
    rw [mul_div_cancel_right₀ _ hL.ne']
    apply mul_le_mul_of_nonneg_right _ hA.le
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hk hk₁ hr
  have hWk : k * arrW L A ≤ trialW L A (k * L) := by
    have he : k * arrW L A = Real.sqrt ((k * L) * (k * A)) := by
      rw [arrW, show (k * L) * (k * A) = k ^ 2 * (L * A) by ring,
        Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk.le]
    rw [he]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hqk hkL.le)
  have hratio : s ≤ (D / k) * (k * L) := by
    convert hDs using 1
    field_simp [hk.ne']
  have hratio₁ : 1 ≤ D / k := (one_le_div hk).mpr (hk₁.trans hD)
  refine ⟨hWk.trans (tube_trial_scale_compare hL hA.le hkL.le hs hratio hratio₁).2.2, ?_⟩
  have hs₀ : 0 ≤ s := hkL.le.trans hs
  have hQ : trialQ L A s ≤ D * A := by
    unfold trialQ
    apply mul_le_mul_of_nonneg_right _ hA.le
    refine (Real.rpow_le_rpow (div_nonneg hs₀ hL.le) ((div_le_iff₀ hL).mpr hDs) hq).trans ?_
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hD hr
  have he : D * arrW L A = Real.sqrt ((D * L) * (D * A)) := by
    rw [arrW, show (D * L) * (D * A) = D ^ 2 * (L * A) by ring,
      Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq (zero_le_one.trans hD)]
  rw [trialW, he]
  exact Real.sqrt_le_sqrt (by
    calc
      s * trialQ L A s ≤ (D * L) * (D * A) :=
        mul_le_mul hDs hQ (mul_nonneg (Real.rpow_nonneg (div_nonneg hs₀ hL.le) _) hA.le) (by
          positivity)
      _ = _ := by ring)

theorem modulus_arrW_le {L A a : ℝ} (hL : 0 < L) (hA : A ≤ a ^ 2 * L) (ha : 0 ≤ a) :
    arrW L A ≤ a * L := by
  rw [arrW, ← Real.sqrt_sq (mul_nonneg ha hL.le)]
  exact Real.sqrt_le_sqrt (by nlinarith only [mul_le_mul_of_nonneg_left hA hL.le])

end FPPFluctuations.Arr
