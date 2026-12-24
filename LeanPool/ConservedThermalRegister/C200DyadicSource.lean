/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200DyadicNames

/-! # Exact odd-numerator source boxes and a derived bit-height bound -/

@[expose] public section

namespace C200.Coding.InnerBits.Parameter.Dyadic
open C200.Coding.Resource
/-- The two bracket numerators are provably odd even when the original position is negative.
Consequently every emitted numerator/denominator pair is already reduced. -/
theorem lowest_terms (f : ℕ → ℤ) (p : ℕ) (up : Bool) :
    (bound f p up).num = center (f (p + 2)) up ∧ (bound f p up).den = denom p :=
  by
  let n := center (f (p + 2)) up; let d := denom p
  have h : Odd n := by
    cases up
    · refine ⟨f (p + 2) - 2, ?_⟩; dsimp [n, center]; ring
    · refine ⟨f (p + 2) + 1, ?_⟩; dsimp [n, center]; ring
  have cp : n.natAbs.Coprime (d : ℤ).natAbs :=
    by
    rw [Int.natAbs_natCast]
    exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr (Int.natAbs_odd.mpr h))
  have dp : 0 < (d : ℤ) := by dsimp [d, denom]; positivity
  obtain hn := Rat.num_div_eq_of_coprime dp cp
  obtain hd := Rat.den_div_eq_of_coprime dp cp
  simp only [Int.cast_natCast] at hn hd
  refine ⟨hn, ?_⟩
  change ((n : ℚ) / (d : ℚ)).den = d
  exact_mod_cast hd
/-- The numerator and denominator widths in the real cold circuit follow from one signed
name approximation, including both guard bits and the parity-enforcing adjustment. -/
theorem bound_fit (f : ℕ → ℤ) {c : ℕ} (h : ∀ p, (f p).natAbs ≤ 2 ^ (p + c)) (p : ℕ)
    (up : Bool) : RFit (bound f p up) (p + c + 5) :=
  by
  obtain ⟨n, d⟩ := lowest_terms f p up
  constructor
  · rw [n]
    let g := f (p + 2)
    have b : g.natAbs ≤ 2 ^ (p + c) * 4 := by
      have e := h (p + 2)
      rwa [show p + 2 + c = p + c + 2 by omega, pow_add] at e
    have v : (center g up).natAbs ≤ 2 * g.natAbs + 3 :=
      by
      cases up
      · have s := Int.natAbs_sub_le (2 * g) 3;
        simpa only [center, Bool.false_eq_true, ite_false, Int.natAbs_mul] using
          (show _ ≤ 2 * g.natAbs + 3 from by simpa [Int.natAbs_mul] using s)
      · have s := Int.natAbs_add_le (2 * g) 3;
        simpa only [center, ite_true, Int.natAbs_mul] using
          (show _ ≤ 2 * g.natAbs + 3 from by simpa [Int.natAbs_mul] using s)
    have a : 0 < (2 : ℕ) ^ (p + c) := by positivity
    rw [pow_add (2 : ℕ) (p + c) 5]; change (center g up).natAbs ≤ 2 ^ (p + c) * 32; omega
  · rw [d]; exact Nat.pow_le_pow_right (by decide) (by omega)
private theorem box_fit_raw {fu fT : ℕ → ℤ} {c : ℕ} (a : ∀ p, (fu p).natAbs ≤ 2 ^ (p + c))
    (b : ∀ p, (fT p).natAbs ≤ 2 ^ (p + c)) (p : ℕ) : (box fu fT p).Fits (p + c + 5) :=
  ⟨bound_fit fu a p false, bound_fit fu a p true, bound_fit fT b p false,
    bound_fit fT b p true⟩
/-- A common fixed linear height follows for *every* requested precision of the paired,
specific physical parameters; there is no independent polynomial height premise. -/
theorem box_height {fu fT : ℕ → ℤ} {u T : ℝ} (hu : Names fu u) (ht : Names fT T) :
    ∃ A : ℕ, ∀ p, (box fu fT p).Fits (A * (p + 1) ^ 1) :=
  by
  obtain ⟨cU, hU⟩ := name_height hu; obtain ⟨cT, hT⟩ := name_height ht
  let c := max cU cT
  have hcu (p : ℕ) : (fu p).natAbs ≤ 2 ^ (p + c) :=
    (hU p).trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (le_max_left ..) _))
  have hct (p : ℕ) : (fT p).natAbs ≤ 2 ^ (p + c) :=
    (hT p).trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (le_max_right ..) _))
  refine ⟨c + 5, fun p => ?_⟩
  obtain ⟨lo, hi, tl, th⟩ := box_fit_raw hcu hct p
  have wd : p + c + 5 ≤ (c + 5) * (p + 1) ^ 1 := by rw [pow_one]; nlinarith
  exact ⟨lo.mono wd, hi.mono wd, tl.mono wd, th.mono wd⟩
end C200.Coding.InnerBits.Parameter.Dyadic
