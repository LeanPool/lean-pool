/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P9.Def
public import LeanPool.Dart.Proofs.RingProperties.P11.Def
public import LeanPool.Dart.Proofs.RingProperties.P178.Def

/-! # Database of Ring Theory logic entry 000582 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000582`: "ring is subdirectly irreducible AND ring is semiprime ===> ring is prime".

All three properties (`P178`, `P11`, `P9`) are `SymmetricRingProperty`s, so no sidedness enters.

Proof.  Subdirect irreducibility supplies the *monolith* `I`: a nonzero two-sided ideal contained
in every nonzero two-sided ideal.  Suppose `a * R * b = 0` with `a ≠ 0` and `b ≠ 0`.

* `K := {x | ∀ r, x * r * b = 0}` is a two-sided ideal (closure under left and right
  multiplication is just associativity) containing `a`, hence `K ≠ ⊥`, hence `I ≤ K`: every
  element of the monolith kills `b` on the right through `R`.
* `L := {y | ∀ z ∈ I, ∀ r, z * r * y = 0}` is likewise a two-sided ideal, and the previous step
  says `b ∈ L`, hence `L ≠ ⊥`, hence `I ≤ L`.

Now take `c ∈ I` nonzero.  From `c ∈ L` and `c ∈ I` we get `c * r * c = 0` for every `r`, so
semiprimeness forces `c = 0` — a contradiction.

The zero ring fails `P178` (there is no nonzero two-sided ideal at
all), so the implication is vacuous there. -/
@[dart_ring_theorem]
theorem T582 : P178 R ∧ P11 R → P9 R := by
  dsimp [P9, P11, P178]
  rintro ⟨⟨I, hI, hmin⟩, hsemi⟩ a b hab
  by_contra hcon
  push Not at hcon
  obtain ⟨ha, hb⟩ := hcon
  -- The right annihilator-style ideal `K` of `b`, containing `a`.
  set K : TwoSidedIdeal R := TwoSidedIdeal.mk' {x : R | ∀ r : R, x * r * b = 0}
    (by intro r; simp)
    (by intro x y hx hy r; simp only [Set.mem_ofPred_eq] at hx hy ⊢; rw [add_mul, add_mul, hx, hy,
      add_zero])
    (by intro x hx r; simp only [Set.mem_ofPred_eq] at hx ⊢; rw [neg_mul, neg_mul, hx, neg_zero])
    (by intro x y hy r; simp only [Set.mem_ofPred_eq] at hy ⊢
        rw [mul_assoc, mul_assoc, ← mul_assoc y r b, hy, mul_zero])
    (by intro x y hx r; simp only [Set.mem_ofPred_eq] at hx ⊢
        rw [mul_assoc x y r, hx]) with hK
  have haK : a ∈ K := by rw [hK, TwoSidedIdeal.mem_mk']; exact hab
  have hIK : I ≤ K := hmin K (fun hc ↦ by
    have : a ∈ (⊥ : TwoSidedIdeal R) := hc ▸ haK
    exact ha this)
  -- The ideal `L` of elements killed by the whole monolith.
  set L : TwoSidedIdeal R := TwoSidedIdeal.mk' {y : R | ∀ z ∈ I, ∀ r : R, z * r * y = 0}
    (by intro z _ r; simp)
    (by intro x y hx hy z hz r; simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [mul_add, hx z hz r, hy z hz r, add_zero])
    (by intro x hx z hz r; simp only [Set.mem_ofPred_eq] at hx ⊢
        rw [mul_neg, hx z hz r, neg_zero])
    (by intro x y hy z hz r; simp only [Set.mem_ofPred_eq] at hy ⊢
        rw [← mul_assoc, mul_assoc z r x, hy z hz (r * x)])
    (by intro x y hx z hz r; simp only [Set.mem_ofPred_eq] at hx ⊢
        rw [← mul_assoc, hx z hz r, zero_mul]) with hL
  have hbL : b ∈ L := by
    rw [hL, TwoSidedIdeal.mem_mk']
    intro z hz r
    exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ z).mp (hIK hz) r
  have hIL : I ≤ L := hmin L (fun hc ↦ by
    have : b ∈ (⊥ : TwoSidedIdeal R) := hc ▸ hbL
    exact hb this)
  -- A nonzero element of the monolith annihilates itself, contradicting semiprimeness.
  obtain ⟨c, hcI, hc⟩ : ∃ c : R, c ∈ I ∧ c ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hI (eq_bot_iff.2 fun x hx ↦ hcon x hx)
  exact hc (hsemi c fun r ↦ (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ c).mp (hIL hcI) c hcI r)

end DartLean
