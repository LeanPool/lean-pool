/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Ring

/-! # Integer Products

Support for the physical clock synchronization theorem. -/

public section
namespace C179Ax.IntegerProducts
open Finset
variable {k F ι : Type*} [CommRing k] [Field F] [Algebra k F] [CharZero F] [Fintype ι]

omit [CharZero F] [Fintype ι] in
/-- Multiplying the original exponentials with signed integral powers implements
exactly the corresponding differential linear combination; no branch of a logarithm. -/
theorem product_jet (d : Derivation k F F) (a z : ι → F) (m : ι → ℤ)
    (hn : ∀ i, z i ≠ 0) (hd : ∀ i, d (z i) = z i * a i) (s : Finset ι) :
    d (∏ i ∈ s, z i ^ m i)=(∏ i ∈ s, z i ^ m i)* (∑ i ∈ s, (m i : F)*a i) := by
  classical
  have hp i : d (z i ^ m i)=z i ^ m i * ((m i : F)*a i) := by
    rw [d.leibniz_zpow,hd,smul_eq_mul,zsmul_eq_mul,zpow_sub₀ (hn i),zpow_one]
    rw [←mul_assoc (z i^m i/z i) (z i) (a i), div_mul_cancel₀ _ (hn i)]
    ring
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,d.leibniz,ih,hp,smul_eq_mul,smul_eq_mul]
    ring

omit [CharZero F] in
/-- The same product identity for an arbitrary k-derivation, not necessarily
the ambient derivation satisfying the physical exponential ODE. -/
theorem product_log (d : Derivation k F F) (z : ι → F) (m : ι → ℤ)
    (hn : ∀ i, z i ≠ 0) :
    d (∏ i, z i^m i)/(∏ i, z i^m i) = ∑ i,(m i:F)*(d (z i)/z i) := by
  let a (i : ι) := d (z i)/z i
  have he (i) : d (z i)=z i*a i := by simp [a, mul_comm (z i), hn i]
  rw [product_jet d a z m hn he, mul_div_cancel_left₀ _ (prod_ne_zero_iff.mpr (fun i _ =>
    zpow_ne_zero _ (hn i)))]

omit [CharZero F] [Fintype ι] in
theorem integral_product_ode (d : Derivation k F F) (t z : ι → F) (m : ι → ℤ)
    (hn : ∀ i, z i ≠ 0) (hd : ∀ i, d (z i) = z i * d (t i)) (s : Finset ι) :
    d (∏ i ∈ s, z i ^ m i)=(∏ i ∈ s, z i ^ m i)* (∑ i ∈ s, (m i : F)*d (t i)) :=
  product_jet d (fun i => d (t i)) z m hn hd s

/-- Every nonzero integer row gives a genuinely moving rational-coordinate
candidate, under only the contradiction branch's rational independence modulo constants. -/
theorem selected_product_nonconstant (d : Derivation k F F) (t z : ι → F)
    (hn : ∀ i, z i ≠ 0) (hd : ∀ i, d (z i) = z i * d (t i))
    (hI : ∀ a : ι → ℚ, d (∑ i, (a i : F)*t i)=0 → ∀ i, a i=0)
    (m : ι → ℤ) (hm : ∃ i, m i≠0) : d (∏ i, z i ^ m i) ≠ 0 := by
  intro he
  rw [integral_product_ode d t z m hn hd] at he
  have hs := (mul_eq_zero.mp he).resolve_left
    (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hn i))
  have hv : d (∑ i, ((m i : ℚ) : F)*t i)=0 := by
    simpa only [Rat.cast_intCast,map_sum,d.leibniz,smul_eq_mul,d.map_intCast,mul_zero,add_zero]
      using hs
  obtain ⟨i,hi⟩ := hm
  exact hi (by exact_mod_cast hI (fun j => m j) hv i)
end C179Ax.IntegerProducts
