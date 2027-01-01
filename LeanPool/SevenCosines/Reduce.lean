/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.SevenCosines.Signs
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.Tactic.Linarith

/-! # Reduction modulo a prime above two -/

@[expose] public section

namespace Sept
noncomputable section
open Ideal
variable {K E : Type} [Field K] [Field E]
/-- The integral closure of the integers in a field. -/
abbrev Ints (K : Type) [Field K] := ↥(integralClosure ℤ K)

theorem residue_exists (K : Type) [Field K] [CharZero K] :
    ∃ (E : Type) (_ : Field E) (_ : CharP E 2), Nonempty (Ints K →+* E) := by
  let P : Ideal ℤ := Ideal.span {2}
  have : P.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible
  obtain ⟨Q, hQ, hP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := Ints K) P
  let := Ideal.Quotient.field Q
  refine ⟨Ints K ⧸ Q, inferInstance, ?_, ⟨Ideal.Quotient.mk Q⟩⟩
  apply (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
  have H := (Ideal.mem_of_liesOver Q P 2).mp (Ideal.subset_span (by simp))
  have HH := Ideal.Quotient.eq_zero_iff_mem.mpr H
  rw [map_ofNat, map_ofNat] at HH
  exact HH

variable (f : Ints K →+* E)

/-- A representation of the residue of a field element using a denominator with nonzero residue. -/
def atTwo (x : K) (u : E) :=
  ∃ a b : Ints K, f b ≠ 0 ∧ x * (b : K) = a ∧ u * f b = f a

namespace atTwo
variable {f} {x y : K} {u v : E}
theorem unique (h : atTwo f x u) (g : atTwo f x v) : u = v := by
  obtain ⟨a, b, hb, ha, hu⟩ := h
  obtain ⟨c, d, hd, hc, hv⟩ := g
  have H : a * d = c * b := by
    apply Subtype.ext
    simp [← ha, ← hc]
    ring
  apply mul_right_cancel₀ (mul_ne_zero hb hd)
  rw [← mul_assoc, hu, mul_comm (f b), ← mul_assoc v, hv, ← map_mul, ← map_mul, H]

theorem of_int (f : Ints K →+* E) (x : Ints K) : atTwo f (x : K) (f x) :=
  ⟨x, 1, by simp, by simp, by simp⟩

theorem zero (f : Ints K →+* E) : atTwo f 0 0 := by simpa using of_int f 0
theorem one (f : Ints K →+* E) : atTwo f 1 1 := by simpa using of_int f 1

theorem nz (h : atTwo f x u) (hu : u ≠ 0) : x ≠ 0 :=
  fun hx ↦ hu ((hx ▸ h : atTwo f 0 u).unique (zero f))

theorem mul (h : atTwo f x u) (g : atTwo f y v) : atTwo f (x * y) (u * v) := by
  obtain ⟨a, b, hb, ha, hu⟩ := h
  obtain ⟨c, d, hd, hc, hv⟩ := g
  refine ⟨a * c, b * d, by rw [map_mul]; exact mul_ne_zero hb hd, ?_, ?_⟩
  · simp only [Subalgebra.coe_mul, ← ha, ← hc]; ring
  · rw [map_mul, map_mul, ← hu, ← hv]; ring

theorem add (h : atTwo f x u) (g : atTwo f y v) : atTwo f (x + y) (u + v) := by
  obtain ⟨a, b, hb, ha, hu⟩ := h
  obtain ⟨c, d, hd, hc, hv⟩ := g
  refine ⟨a * d + c * b, b * d, by rw [map_mul]; exact mul_ne_zero hb hd, ?_, ?_⟩
  · simp only [Subalgebra.coe_mul, Subalgebra.coe_add, ← ha, ← hc]; ring
  · rw [RingHom.map_add f, RingHom.map_mul f, RingHom.map_mul f, RingHom.map_mul f, ← hu,
    ← hv]; ring

theorem neg (h : atTwo f x u) : atTwo f (-x) (-u) := by
  obtain ⟨a, b, hb, ha, hu⟩ := h
  exact ⟨-a, b, hb, by simp [ha], by simp [hu]⟩

theorem sub (h : atTwo f x u) (g : atTwo f y v) : atTwo f (x - y) (u - v) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem inv (h : atTwo f x u) (hu : u ≠ 0) : atTwo f x⁻¹ u⁻¹ := by
  have hx := h.nz hu
  obtain ⟨a, b, hb, ha, he⟩ := h
  exact ⟨b, a, by rw [← he]; exact mul_ne_zero hu hb, by rw [← ha, inv_mul_cancel_left₀ hx],
    by rw [← he, inv_mul_cancel_left₀ hu]⟩

theorem pow (h : atTwo f x u) (n : ℕ) : atTwo f (x ^ n) (u ^ n) := by
  induction n with
  | zero => simpa using one f
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem root (f : Ints K →+* E) {n : ℕ} (hn : 0 < n) (h : x ^ n = 1) :
    ∃ u, atTwo f x u ∧ u ≠ 0 := by
  have hi : IsIntegral ℤ x := IsIntegral.of_pow hn (by rw [h]; exact isIntegral_one)
  let a : Ints K := ⟨x, hi⟩
  have hr : atTwo f x (f a) := of_int f a
  refine ⟨f a, hr, fun he ↦ ?_⟩
  have H := hr.pow n
  rw [h, he, zero_pow hn.ne'] at H
  exact zero_ne_one (H.unique (one f))

variable [CharP E 2]

theorem lift_one (h : atTwo f x 1) {n : ℕ} (hn : Odd n) (hx : x ^ n = 1) : x = 1 := by
  by_contra he
  have H : ∑ i ∈ Finset.range n, x ^ i = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr he)
    rw [geom_sum_mul, hx, sub_self]
  have hs (m : ℕ) : atTwo f (∑ i ∈ Finset.range m, x ^ i) (m : E) := by
    induction m with
    | zero => simpa using zero f
    | succ k ih => simpa [Finset.sum_range_succ] using ih.add (h.pow k)
  have heq := hs n
  rw [H] at heq
  have he' := heq.unique (zero f)
  obtain ⟨k, rfl⟩ := hn
  push_cast at he'
  grind

theorem lift_eq (h : atTwo f x u) (g : atTwo f y u) {n : ℕ}
    (hn : Odd n) (hx : x ^ n = 1) (hy : y ^ n = 1) : x = y := by
  have hu : u ≠ 0 := by
    intro he
    have H := h.pow n
    rw [hx, he, zero_pow hn.pos.ne'] at H
    exact zero_ne_one (H.unique (one f))
  have hr := h.mul (g.inv hu)
  rw [mul_inv_cancel₀ hu] at hr
  have he := hr.lift_one hn (by rw [mul_pow, inv_pow, hx, hy]; simp)
  exact (div_eq_one_iff_eq (g.nz hu)).mp (by rwa [div_eq_mul_inv])

end atTwo
end
end Sept
