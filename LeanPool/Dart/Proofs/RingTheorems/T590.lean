/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.RingProperties.P8.Def
public import LeanPool.Dart.RingProperties.P54.Def
public import LeanPool.Dart.Proofs.RingProperties.P178.Def
public import Mathlib.RingTheory.Ideal.Span

/-! # Database of Ring Theory logic entry 000590 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000590`: "ring is commutative AND ring is subdirectly irreducible AND ring is domain
===> ring is field".

All four properties are `SymmetricRingProperty`s (side code 0), so no `.left`/`.right` appears.

Proof: let `m ≠ 0` be an element of the monolith `I` (the nonzero two-sided ideal contained in
every nonzero two-sided ideal). For every `a ≠ 0` the principal ideal `(a)` is a nonzero
(two-sided, by commutativity) ideal, so `I ≤ (a)` and in particular `m` is divisible by `a`.
Applying this to `a = m * m` (nonzero since `R` is a domain) gives `b` with `b * m * m = m`, and
cancelling `m` shows `b * m = 1`: the monolith element `m` is a *unit*. Now for arbitrary `a ≠ 0`,
writing `m = c * a` gives `(b * c) * a = 1`, so every nonzero element is invertible. -/
@[dart_ring_theorem]
theorem T590 : P1 R ∧ P178 R ∧ P8 R → P54 R := by
  dsimp [P1, P178, P8, P54]
  rintro ⟨hcomm, ⟨I, hI, hmin⟩, hdom⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hinj : Function.Injective (TwoSidedIdeal.asIdeal (R := R)) := fun a b h =>
    TwoSidedIdeal.orderIsoIsTwoSided.injective (Subtype.ext h)
  have hIne : I.asIdeal ≠ ⊥ := fun hc => hI (hinj (by rw [hc, TwoSidedIdeal.bot_asIdeal]))
  obtain ⟨m, hmI, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hIne
  rw [TwoSidedIdeal.mem_asIdeal] at hmI
  -- every nonzero element divides the monolith element `m`
  have hdvd : ∀ a : R, a ≠ 0 → ∃ b : R, b * a = m := by
    intro a ha
    have hane : (Ideal.span {a}).toTwoSided ≠ ⊥ := by
      intro hc
      refine ha ?_
      have : a ∈ (Ideal.span {a}).toTwoSided :=
        Ideal.mem_toTwoSided.mpr (Ideal.subset_span rfl)
      rw [hc, TwoSidedIdeal.mem_bot] at this
      exact this
    have hmem : m ∈ Ideal.span {a} := Ideal.mem_toTwoSided.mp (hmin _ hane hmI)
    exact Ideal.mem_span_singleton'.mp hmem
  -- `m` divides `m * m`, and cancelling makes `m` a unit
  obtain ⟨b, hb⟩ := hdvd (m * m) (mul_ne_zero hm0 hm0)
  have hbm : b * m = 1 := mul_right_cancel₀ hm0 (by rw [mul_assoc, hb, one_mul])
  refine ⟨exists_pair_ne R, mul_comm, fun {a} ha => ?_⟩
  obtain ⟨c, hc⟩ := hdvd a ha
  exact ⟨b * c, by rw [mul_comm a (b * c), mul_assoc, hc, hbm]⟩

end DartLean
