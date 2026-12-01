/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Complements and conjugate relators

The complement identity at ART.tex line 784 needs a conjugate on its right:
if `v = R⁻¹ * u`, then `u * v⁻¹ = R` and `v⁻¹ * u = u⁻¹ * R * u`.
These are group identities independent of the deferred paper definitions.
-/

@[expose] public section

namespace ART

/-- Reversing a complement operation uses the inverse relator. -/
theorem occurrence_eq_relator_mul_complement {G : Type*} [Group G] {R u v : G}
    (hv : v = R⁻¹ * u) : u = R * v := by
  rw [hv, mul_inv_cancel_left]

/-- Conjugating a power of a split period rotates that period. -/
theorem conjugate_split_period_pow {G : Type*} [Group G] (p q : G) (n : ℕ) :
    p⁻¹ * (p * q) ^ n * p = (q * p) ^ n := by
  induction n with
  | zero => simp only [pow_zero, mul_one, inv_mul_cancel]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    calc
      _ = (p⁻¹ * (p * q) ^ n * p) * (q * p) := by simp only [mul_assoc]
      _ = _ := by rw [ih]

/-- After removing the two short ends of a complement, its inverse replacement
uses the conjugate relator at the new left endpoint. This is the algebraic step
in the inverse-turn argument at ART.tex lines 1200--1207. -/
theorem inverse_complement_remainder_eq {G : Type*} [Group G] {R u v D E v' : G}
    (hv : v = R⁻¹ * u) (hrem : v = D * v' * E) :
    (D⁻¹ * R * D) * v' = D⁻¹ * u * E⁻¹ := by
  rw [occurrence_eq_relator_mul_complement hv, hrem]
  simp only [mul_assoc, mul_inv_cancel, mul_one]

/-- Reversing a retained complement between two triangular corrections
recovers the original quotient class. This is the group calculation in the
paper's inverse-turn lemma; it does not assume that the remainder is maximal. -/
theorem quotient_inverse_complement_context {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (p q d₁ d₂ d₃ e₁ e₂ e₃ R u v w : G)
    (hD : d₁ * d₂ * d₃⁻¹ ∈ N) (hE : e₁ * e₂ * e₃⁻¹ ∈ N)
    (hv : v = R⁻¹ * u) (hrem : v = d₂ * w * e₁) :
    QuotientGroup.mk' N (p * d₃ * (d₂⁻¹ * R * d₂) * w * e₃ * q) =
      QuotientGroup.mk' N (p * d₁ * u * e₂ * q) := by
  let f := QuotientGroup.mk' N
  have triangle (x y z : G) (h : x * y * z⁻¹ ∈ N) : f x * f y = f z := by
    have hz : f (x * y * z⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr h
    have hm := congrArg (fun t => t * f z) hz
    simpa only [map_mul, map_inv, mul_assoc, inv_mul_cancel, mul_one, one_mul] using hm
  have hD' := triangle d₁ d₂ d₃ hD
  have hE' := triangle e₁ e₂ e₃ hE
  have hleft : f (d₃ * d₂⁻¹) = f d₁ := by
    rw [map_mul, map_inv, ← hD']
    simp only [mul_assoc, mul_inv_cancel, mul_one]
  have hright : f (e₁⁻¹ * e₃) = f e₂ := by
    rw [map_mul, map_inv, ← hE']
    simp only [← mul_assoc, inv_mul_cancel, one_mul]
  have hinverse := inverse_complement_remainder_eq hv hrem
  change f _ = f _
  calc
    f (p * d₃ * (d₂⁻¹ * R * d₂) * w * e₃ * q) =
        f (p * d₃ * ((d₂⁻¹ * R * d₂) * w) * e₃ * q) := by simp only [mul_assoc]
    _ = f (p * d₃ * (d₂⁻¹ * u * e₁⁻¹) * e₃ * q) := by rw [hinverse]
    _ = f (p * (d₃ * d₂⁻¹) * u * (e₁⁻¹ * e₃) * q) := by simp only [mul_assoc]
    _ = f p * f (d₃ * d₂⁻¹) * f u * f (e₁⁻¹ * e₃) * f q := by
      rw [map_mul, map_mul, map_mul, map_mul]
    _ = f (p * d₁ * u * e₂ * q) := by rw [hleft, hright]; simp only [map_mul]

end ART
