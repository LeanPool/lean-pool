/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ObservedStorage

/-! # Maximum uncoded fair-command posterior after revealing the exact held charge -/

@[expose] public section

noncomputable section
namespace C200.Physical.Patch.Array
open U3 Finset
open scoped ENNReal
/-- Probability of a single-site parity class; no rotor values are truncated. -/
def parityMass (w : ℤ → ℝ≥0∞) (j : ZMod 2) : ℝ≥0∞ :=
  epush w (fun n => (n : ZMod 2)) j

/-- Largest folded parity mass of one input site. -/
def parityPeak (w : ℤ → ℝ≥0∞) : ℝ≥0∞ :=
  max (parityMass w 0) (parityMass w 1)

private theorem dbl_inj (d : ℕ) : Function.Injective (doubleLift d) :=
  by
  intro x y eq
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective y
  simp only [doubleLift_int] at eq
  obtain ⟨k, h⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp eq
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mpr; use k
  push_cast at h ⊢
  rw [pow_succ] at h
  linarith

private theorem parity_le_peak (w : ℤ → ℝ≥0∞) (j : ZMod 2) : parityMass w j ≤ parityPeak w :=
  by
  fin_cases j <;>
    first
    | exact le_max_left ..
    | exact le_max_right ..

/-- The point mass of any full arithmetic charge falls exponentially in the
number of dry coordinates. Its base is the actual parity mass, not a chosen
lower bound on an adjacent-atom overlap. -/
theorem charge_atom_parity (w : ℤ → ℝ≥0∞) (norm : ∑' n, w n = 1) (d : ℕ) (y : G d) :
    integerCharge w d y ≤ (parityPeak w) ^ d := by
  classical
  induction d with
  | zero =>
    rw [pow_zero, ← integerCharge_norm w norm 0]
    exact single_le_sum (fun _ _ => zero_le) (mem_univ y)
  | succ d ih =>
    let π := ZMod.castHom (show 2 ∣ 2 ^ (d + 1) by simp [pow_succ]) (ZMod 2)
    have lπ (g : G d) : π (doubleLift d g) = 0 :=
      by
      obtain ⟨v, rfl⟩ := ZMod.intCast_surjective g
      rw [doubleLift_int, map_intCast, Int.cast_mul]; norm_num; left; decide
    have fπ (a : ℤ) : π ((F (d + 1) * a : ℤ) : G (d + 1)) = (a : ZMod 2) :=
      by
      rw [map_intCast, Int.cast_mul]
      have h : (F (d + 1) : ZMod 2) = 1 :=
        by
        apply (ZMod.intCast_eq_intCast_iff_dvd_sub (F (d + 1)) 1 2).mpr
        have := F_odd d
        change (2 : ℤ) ∣ 1 - F (d + 1); omega
      rw [h, one_mul]
    have selected (a : ℤ) :
      ∑ g : G d, (if ((F (d + 1) * a : ℤ) : G (d + 1)) = y - doubleLift d g then w a else 0) ≤
        if (a : ZMod 2) = π y then w a else 0 :=
      by
      by_cases ex : ∃ g : G d, ((F (d + 1) * a : ℤ) : G (d + 1)) = y - doubleLift d g
      · obtain ⟨g, e⟩ := ex
        have head : (a : ZMod 2) = π y := by
          simpa only [fπ, map_sub, lπ, sub_zero] using congrArg π e
        rw [ite_eq_left head, sum_eq_single g, ite_eq_left e]
        · intro b _ nb; rw [ite_eq_right]; intro h;
          exact nb (dbl_inj d (sub_right_inj.mp (h.symm.trans e)))
        · simp
      · push Not at ex; simp only [ex, ite_false, sum_const_zero, zero_le]
    rw [integerCharge_append, pow_succ (parityPeak w)]
    calc
      _ ≤ ∑ g : G d, parityPeak w ^ d * siteContribution w d (y - doubleLift d g) :=
        sum_le_sum fun g _ => mul_le_mul_left (ih g) _
      _ = parityPeak w ^ d * ∑ g : G d, siteContribution w d (y - doubleLift d g) := by
        rw [mul_sum]
      _ ≤ _ := by
        apply mul_le_mul_right
        unfold siteContribution epush
        rw [← tsum_fintype (L := .unconditional _), tsum_comm]
        apply le_trans _ (parity_le_peak w (π y))
        unfold parityMass epush
        apply tsum_le_tsum; intro a
        simp only [tsum_fintype]
        convert selected a using 1
        · apply sum_congr rfl; intro g _; split <;> simp_all only
        · split <;> simp_all only
end C200.Physical.Patch.Array
