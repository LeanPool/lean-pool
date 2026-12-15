/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.PrefixFactorial
public import Init.Data.Nat.PowMod
public import Mathlib.Data.ZMod.Basic

/-! # PrimeProductCheck

Part of the certified ternary Goldbach development. -/

@[expose] public section

namespace SmallGoldbach
open PrimeCoverage WideGoldbach

/-- A modular-power certificate for the product of a consecutive interval. -/
theorem rangeProduct_dvd_power {base exponent depth start size : ℕ}
    (h : Nat.powMod base exponent (rangeProduct depth start size) = 0) :
    rangeProduct depth start size ∣ base ^ exponent := by
  rw [Nat.powMod_def] at h
  exact Nat.dvd_of_mod_eq_zero h

/-- Join consecutive products and add their divisibility exponents. -/
theorem join_rangeProduct_dvd_power {base depth start size left right exponent : ℕ}
    (hexponent : left + right = exponent)
    (lower : rangeProduct depth start (size / 2) ∣ base ^ left)
    (upper : rangeProduct depth (start + size / 2) (size - size / 2) ∣ base ^ right) :
    rangeProduct (depth + 1) start size ∣ base ^ exponent := by
  rw [← hexponent, rangeProduct, pow_add]
  exact mul_dvd_mul lower upper

/-- One modular powering certificate is amortized over every row that uses M. -/
theorem factorial_dvd_power {d M e : Nat} (depth : Nat)
    (h : Nat.powMod M e (rangeProduct depth 1 d) = 0) : d.factorial ∣ M ^ e := by
  rw [Nat.powMod_def, factorial_of_product depth (rfl : rangeProduct depth 1 d = _)] at h
  exact Nat.dvd_of_mod_eq_zero h

private theorem reencode {bits M d e halo origin : Nat} (hM : d.factorial ∣ M ^ e)
    (r : Row) (hc : checkRow bits M d halo origin r = true) :
    ∃ v : Nat, checkRow bits d.factorial d halo origin {r with inv := v} = true := by
  let a := baseAt halo origin
  let ss := unpack r.count r.code
  let n := (entries a ss).prod
  obtain ⟨hprime, hcover⟩ := splitAnd hc
  by_cases ha : a = 3
  · refine ⟨r.inv, ?_⟩
    simpa only [checkRow, checkRowUsing, show baseAt halo origin = 3 from ha, ite_true] using hc
  · change (if a = 3 then _ else _ && decide ((M % n) * r.inv % n = 1 % n)) = true at hprime
    rw [ite_eq_right ha] at hprime
    obtain ⟨hbound, hres⟩ := splitAnd hprime
    have hmod : (M % n) * r.inv % n = 1 % n := of_decide_eq_true hres
    have hg := Nat.coprime_of_mul_modEq_one r.inv (a := M) (n := n)
      ((Nat.mod_mul_mod M r.inv n).symm.trans hmod)
    have hf := Nat.Coprime.coprime_dvd_left hM (hg.pow_left e)
    let v := ((d.factorial : ZMod n)⁻¹).val
    have hv : d.factorial * v % n = 1 % n := (ZMod.natCast_eq_natCast_iff' _ _ _).mp
      (by simpa only [Nat.cast_mul, Nat.cast_one] using ZMod.mul_val_inv hf)
    refine ⟨v, Bool.and_eq_true_iff.mpr ⟨?_, hcover⟩⟩
    change (if a = 3 then _ else _ && decide ((d.factorial % n) * v % n = 1 % n)) = true
    rw [ite_eq_right ha]
    exact Bool.and_eq_true_iff.mpr ⟨hbound, decide_eq_true ((Nat.mod_mul_mod _ _ _).trans hv)⟩

private theorem reencode_rows {bits M d e halo : Nat} (hM : d.factorial ∣ M ^ e)
    (rs : List Row) (lo : Nat) (hc : checkRows bits M d halo lo rs = true) :
    ∃ ws, span ws = span rs ∧ checkRows bits d.factorial d halo lo ws = true := by
  induction rs generalizing lo with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons r rs ih =>
    obtain ⟨hr, hrest⟩ := splitAnd hc
    obtain ⟨v, hv⟩ := reencode hM r hr
    obtain ⟨ws, hw, hh⟩ := ih _ hrest
    exact ⟨{r with inv := v} :: ws, by simp only [span, hw], Bool.and_eq_true_iff.mpr ⟨hv, hh⟩⟩

theorem checked_prime_product_interval {bits M d e halo lo hi : Nat} (hs : PrimeBitmap 3 bits)
    (hM : d.factorial ∣ M ^ e) (rs : List Row) (ho : 6 ≤ lo) (he : lo % 2 = 0)
    (hc : checkRows bits M d halo lo rs = true) (hl : hi ≤ lo + 2 * span rs) : Covered lo hi := by
  obtain ⟨ws, hw, hh⟩ := reencode_rows hM rs lo hc
  exact checked_interval hs rfl ws ho he hh (hw ▸ hl)

end SmallGoldbach
