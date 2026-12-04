/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P178.Def
public import LeanPool.Dart.Proofs.RingProperties.P38.Def

/-! # Database of Ring Theory logic entry 000579 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- The set `{x | e * x = x}` of a central idempotent `e`, as a two-sided ideal. It is the
Peirce component `eR = Re`. -/
private def centralIdemIdeal (e : R) (hc : ∀ x : R, e * x = x * e) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {x : R | e * x = x}
    (by simp)
    (fun {x y} hx hy => by
      simp only [Set.mem_ofPred_eq] at hx hy ⊢; rw [mul_add, hx, hy])
    (fun {x} hx => by simp only [Set.mem_ofPred_eq] at hx ⊢; rw [mul_neg, hx])
    (fun {x y} hy => by
      simp only [Set.mem_ofPred_eq] at hy ⊢
      rw [← mul_assoc, hc, mul_assoc, hy])
    (fun {x y} hx => by
      simp only [Set.mem_ofPred_eq] at hx ⊢; rw [← mul_assoc, hx])

/-- The complementary Peirce component `(1 - e)R = {x | e * x = 0}`, as a two-sided ideal. -/
private def centralIdemCompl (e : R) (hc : ∀ x : R, e * x = x * e) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {x : R | e * x = 0}
    (by simp)
    (fun {x y} hx hy => by
      simp only [Set.mem_ofPred_eq] at hx hy ⊢; rw [mul_add, hx, hy, add_zero])
    (fun {x} hx => by simp only [Set.mem_ofPred_eq] at hx ⊢; rw [mul_neg, hx, neg_zero])
    (fun {x y} hy => by
      simp only [Set.mem_ofPred_eq] at hy ⊢
      rw [← mul_assoc, hc, mul_assoc, hy, mul_zero])
    (fun {x y} hx => by
      simp only [Set.mem_ofPred_eq] at hx ⊢; rw [← mul_assoc, hx, zero_mul])

/-- DART `LOG_000579` (`app = "ring"`, `active = true`, `variety = 0`):
*"ring is subdirectly irreducible `===>` ring is directly irreducible"*.

Both `PROP_000178` (subdirectly irreducible) and `PROP_000038` (directly irreducible) carry
side code `0` and are `SymmetricRingProperty`s, so there is no sidedness bookkeeping.

Unfolded, the claim is: if `R` has a *monolith* — a nonzero two-sided ideal `I` contained in
every nonzero two-sided ideal — then every central idempotent `e` is `0` or `1`.

The proof is the classical one. A central idempotent `e ∉ {0, 1}` splits `R` into its two
Peirce components `A = {x | e * x = x}` and `B = {x | e * x = 0}`, both two-sided ideals
(centrality is exactly what makes them closed under multiplication on both sides). `A ≠ ⊥`
because `e ∈ A` and `e ≠ 0`; `B ≠ ⊥` because `1 - e ∈ B` and `e ≠ 1`. The monolith `I` is then
contained in both, and `A ⊓ B = ⊥` (`x ∈ A ∩ B` gives `x = e * x = 0`), forcing `I = ⊥` —
contradiction.

Nothing extra is needed for the zero ring: there `P178` is already false (no two-sided ideal is
`≠ ⊥`), so the implication holds vacuously. -/
@[dart_ring_theorem]
theorem T579 : P178 R → P38 R := by
  dsimp only [P178, P38, SymmetricRingProperty.coe_apply]
  rintro ⟨I, hI, hmin⟩ e he hc
  by_contra hcon
  push Not at hcon
  obtain ⟨he0, he1⟩ := hcon
  have hA : centralIdemIdeal e hc ≠ ⊥ := by
    intro h
    refine he0 ?_
    have hmem : e ∈ centralIdemIdeal e hc := by
      simpa [centralIdemIdeal] using he.eq
    rw [h, TwoSidedIdeal.mem_bot] at hmem
    exact hmem
  have hB : centralIdemCompl e hc ≠ ⊥ := by
    intro h
    have hmem : (1 : R) - e ∈ centralIdemCompl e hc := by
      simp only [centralIdemCompl, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq, mul_sub, mul_one,
        he.eq, sub_self]
    rw [h, TwoSidedIdeal.mem_bot, sub_eq_zero] at hmem
    exact he1 hmem.symm
  refine hI (le_bot_iff.mp fun x hx => ?_)
  have hxA : x ∈ centralIdemIdeal e hc := hmin _ hA hx
  have hxB : x ∈ centralIdemCompl e hc := hmin _ hB hx
  simp only [centralIdemIdeal, centralIdemCompl, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq]
    at hxA hxB
  rw [TwoSidedIdeal.mem_bot]
  exact hxA.symm.trans hxB

end DartLean
