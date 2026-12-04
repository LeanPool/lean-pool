/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P3.Def
public import LeanPool.Dart.Proofs.RingProperties.P17.Def

/-! # Database of Ring Theory logic entry 000019 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000019`: "ring is simple ===> ring is fully prime".

Both `P3` (simple) and `P17` (fully prime) are `SymmetricRingProperty`s, so the statement needs no
`.left`/`.right` qualification.

In a simple ring the only proper two-sided ideal is `⊥`, so "every proper ideal is prime" reduces
to "`R` itself is a prime ring" (`P9` of `R ⧸ ⊥`, which `prime_quotient_iff` turns into the
elementwise condition `a R b = 0 → a = 0 ∨ b = 0`). That in turn holds in any simple ring: the set
`K = {x | ∀ r, x * r * b = 0}` is a two-sided ideal containing `a`, so if `a ≠ 0` then `K ≠ ⊥`,
hence `K = ⊤`, hence `1 ∈ K` and `b = 1 * 1 * b = 0`. -/
@[dart_ring_theorem]
theorem T19 : P3 R → P17 R := by
  dsimp [P3, P17]
  intro h I hI
  have hbot : I = ⊥ := (h.simple.eq_bot_or_eq_top I).resolve_right hI
  subst hbot
  refine (prime_quotient_iff _).mpr ?_
  intro a b hab
  simp only [TwoSidedIdeal.mem_bot] at hab ⊢
  by_cases ha : a = 0
  · exact Or.inl ha
  refine Or.inr ?_
  -- The right annihilator of `b` "with a free slot", as a two-sided ideal.
  set K : TwoSidedIdeal R := TwoSidedIdeal.mk' {x : R | ∀ r : R, x * r * b = 0}
    (by simp)
    (by
      intro x y hx hy r
      simp only [Set.mem_ofPred_eq] at hx hy
      simp [add_mul, hx r, hy r])
    (by
      intro x hx r
      simp only [Set.mem_ofPred_eq] at hx
      simp [neg_mul, hx r])
    (by
      intro x y hy r
      simp only [Set.mem_ofPred_eq] at hy ⊢
      rw [mul_assoc, mul_assoc, ← mul_assoc y r b, hy r, mul_zero])
    (by
      intro x y hx r
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [mul_assoc x y r, hx (y * r)]) with hK
  have haK : a ∈ K := by
    rw [hK, TwoSidedIdeal.mem_mk']
    exact hab
  have hKtop : K = ⊤ := by
    refine (h.simple.eq_bot_or_eq_top K).resolve_left fun hc ↦ ha ?_
    rw [hc, TwoSidedIdeal.mem_bot] at haK
    exact haK
  have h1 : (1 : R) ∈ K := by simp [hKtop]
  rw [hK, TwoSidedIdeal.mem_mk'] at h1
  simpa using h1 1

end DartLean
