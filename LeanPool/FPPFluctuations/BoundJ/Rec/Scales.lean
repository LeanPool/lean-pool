/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.BoundJ.Defs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

/-! Scale and radius estimates for the contact-mass recurrence. -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric
open scoped ENNReal

namespace FPPFluctuations.BoundJ

open Strip

/-- Enlarging the contact radius preserves the time bound and both strict witnesses. -/
theorem rec_isContact_mono {m M h H c : ℝ} {Fr : Frame m M} {p : ℤ × ℤ}
    (hH : h ≤ H) (hp : Fr.IsContact h c p) : Fr.IsContact H c p := by
  obtain ⟨hp, ht, ⟨x, hx, hxp, hA⟩, ⟨y, hy, hyp, hB⟩⟩ := hp
  exact ⟨hp, ht.trans (add_le_add_right hH _),
    ⟨x, hx, hxp.trans hH, hA⟩, ⟨y, hy, hyp.trans hH, hB⟩⟩

/-- The selected scales have distinct integer parts, which gives a polynomial count. -/
theorem rec_card_selected_le {X : Setting 1} {h : ℝ} {I : Finset ℝ}
    (hh : 2 ≤ h) (hI : IsSelected X h I) : (I.card : ℝ) ≤ 2 * h ^ (4000 : ℝ) := by
  have hh1 : 1 ≤ h := by linarith
  have hscale : ∀ s ∈ I, 1 ≤ s := fun s hs =>
    (Real.one_le_rpow hh1 (by norm_num)).trans (hI.1 s hs).2.1
  have hsep : ∀ s ∈ I, ∀ t ∈ I, s < t → ⌊s⌋₊ < ⌊t⌋₊ := by
    intro s hs t ht hst
    have hgap : s + 1 ≤ t := by linarith only [hscale s hs, hI.2 s hs t ht hst]
    apply Nat.lt_of_succ_le
    apply Nat.le_floor
    rw [Nat.cast_succ]
    exact (add_le_add_left (Nat.floor_le (zero_le_one.trans (hscale s hs))) 1).trans hgap
  have hcard : I.card ≤ (Finset.range (⌊h ^ (4000 : ℝ)⌋₊ + 1)).card :=
    Finset.card_le_card_of_injOn (fun s : ℝ => ⌊s⌋₊)
      (fun s hs => Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hI.1 s hs).2.2)))
      (fun s hs t ht heq => le_antisymm (le_of_not_gt fun h => (hsep t ht s hs h).ne heq.symm)
        (le_of_not_gt fun h => (hsep s hs t ht h).ne heq))
  rw [Finset.card_range] at hcard
  have hcast : (I.card : ℝ) ≤ (⌊h ^ (4000 : ℝ)⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
  linarith only [hcast, Nat.floor_le (Real.rpow_nonneg (by positivity : 0 ≤ h) 4000),
    Real.one_le_rpow hh1 (by norm_num : (0 : ℝ) ≤ 4000)]

/-- A fixed logarithmic number of units is eventually bounded by the square of the radius. -/
theorem rec_unitsK_le {A h : ℝ} (hA : 1 ≤ A) (hh : 1 ≤ h) (hAh : A + 1 ≤ h) :
    (unitsK A h : ℝ) ≤ h ^ 2 := by
  have hlog := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hh)
  have hceil := (Nat.ceil_lt_add_one
    (mul_nonneg (zero_le_one.trans hA) (Real.log_nonneg hh))).le
  change (unitsK A h : ℝ) ≤ _
  unfold unitsK
  nlinarith only [hceil, mul_le_mul_of_nonneg_left hlog (zero_le_one.trans hA),
    mul_le_mul_of_nonneg_right hAh (zero_le_one.trans hh), hA, hh]

/-- The reciprocal probability threshold grows polynomially in the contact radius. -/
theorem rec_inv_threshold_le {p A h : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hA : 1 ≤ A) (hh : 1 ≤ h) :
    (ENNReal.ofReal (p ^ unitsK A h / 2))⁻¹ ≤
      ENNReal.ofReal ((2 / p) * h ^ (A * Real.log (1 / p))) := by
  have hceil : (unitsK A h : ℝ) ≤ A * Real.log h + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (zero_le_one.trans hA) (Real.log_nonneg hh))).le
  have hpow := Real.rpow_le_rpow_of_exponent_ge hp hp1 hceil
  rw [Real.rpow_natCast, Real.rpow_add hp, Real.rpow_one] at hpow
  have heq : p ^ (A * Real.log h) * h ^ (A * Real.log (1 / p)) = 1 := by
    rw [Real.rpow_def_of_pos hp, Real.rpow_def_of_pos (zero_lt_one.trans_le hh),
      Real.log_div one_ne_zero hp.ne', Real.log_one, zero_sub, ← Real.exp_add]
    convert Real.exp_zero using 2
    ring
  have hhpow : 0 < h ^ (A * Real.log (1 / p)) := Real.rpow_pos_of_pos (zero_lt_one.trans_le hh) _
  have hpos : 0 < p ^ unitsK A h / 2 := by positivity
  rw [← ENNReal.ofReal_inv_of_pos hpos]
  apply ENNReal.ofReal_le_ofReal
  rw [inv_eq_one_div, div_le_iff₀ hpos]
  have hmul := mul_le_mul_of_nonneg_right hpow hhpow.le
  have hprod : p ≤ p ^ unitsK A h * h ^ (A * Real.log (1 / p)) := by
    calc
      p = (p ^ (A * Real.log h) * h ^ (A * Real.log (1 / p))) * p := by rw [heq, one_mul]
      _ = p ^ (A * Real.log h) * p * h ^ (A * Real.log (1 / p)) := by ring
      _ ≤ _ := hmul
  calc
    1 ≤ (p ^ unitsK A h * h ^ (A * Real.log (1 / p))) / p :=
      (le_div_iff₀ hp).mpr (by simpa only [one_mul] using hprod)
    _ = _ := by ring

end FPPFluctuations.BoundJ
