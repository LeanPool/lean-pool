/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Radicals.Levitzki
public import Mathlib.RingTheory.SimpleRing.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-!
# Simple rings: `R a R = R`, with an explicit finite sum

The workhorse fact about a simple ring `R` is that for every `a ≠ 0` the two-sided ideal `R a R`
is everything, so `1 = ∑ᵢ sᵢ a tᵢ` for *finitely many* `sᵢ, tᵢ`.  Mathlib states simplicity as
`IsSimpleOrder (TwoSidedIdeal R)` and offers `IsSimpleRing.one_mem_of_ne_zero_mem`, but it has no
usable `TwoSidedIdeal.span` membership description, so the finite sum has to be produced by hand:
`R a R` is built as the *left* ideal spanned by `a * R` (already available as
`DartLean.Levitzki.mulRightIdeal`, which is proved there to absorb multiplication on the right),
repackaged as a `TwoSidedIdeal`, and the finite sum is read off with `Submodule.mem_span_set'`.

* `DartLean.SimpleRing.twoSidedSpan` — `R a R` as a `TwoSidedIdeal`;
* `DartLean.SimpleRing.exists_sum_mul_mul_eq_one` — `a ≠ 0` in a simple ring gives
  `∑ i, s i * a * t i = 1`.
* `DartLean.SimpleRing.ringEquivQuotientOfNeTop` — a simple ring modulo any proper two-sided
  ideal is ring-isomorphic to itself (the ideal is forced to be `⊥`).
-/

@[expose] public section



universe u

namespace DartLean

namespace SimpleRing

variable {R : Type u} [Ring R]

/-- The two-sided ideal `R a R`, as a `TwoSidedIdeal`.  Its carrier is the left ideal spanned by
`a * R`, which is already two-sided. -/
def twoSidedSpan (a : R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' (Levitzki.mulRightIdeal a : Set R)
    (Submodule.zero_mem _)
    (fun hx hy => Submodule.add_mem _ hx hy)
    (fun hx => Submodule.neg_mem _ hx)
    (fun hy => Ideal.mul_mem_left _ _ hy)
    (fun hx => Levitzki.mulRightIdeal_mul_mem hx _)

theorem mem_twoSidedSpan_self (a : R) : a ∈ twoSidedSpan a := by
  rw [twoSidedSpan, TwoSidedIdeal.mem_mk']
  exact Levitzki.mem_mulRightIdeal_self a

/-- **In a simple ring, `R a R = R` for every `a ≠ 0`**, in the explicit form that is actually
usable: `1` is a *finite* sum `∑ i, s i * a * t i`. -/
theorem exists_sum_mul_mul_eq_one [IsSimpleRing R] {a : R} (ha : a ≠ 0) :
    ∃ (n : ℕ) (s t : Fin n → R), ∑ i, s i * a * t i = 1 := by
  classical
  have h1 : (1 : R) ∈ twoSidedSpan a :=
    IsSimpleRing.one_mem_of_ne_zero_mem _ ha (mem_twoSidedSpan_self a)
  rw [twoSidedSpan, TwoSidedIdeal.mem_mk'] at h1
  simp only [SetLike.mem_coe, Levitzki.mulRightIdeal] at h1
  obtain ⟨n, f, g, hg⟩ := Submodule.mem_span_set'.mp h1
  choose t ht using fun i : Fin n => (g i).property
  refine ⟨n, f, t, ?_⟩
  rw [← hg]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, ← ht i, mul_assoc]

/-- **A simple ring modulo any proper two-sided ideal is isomorphic to itself.** Every proper
two-sided ideal of a simple ring is `⊥` (`IsSimpleOrder.eq_bot_or_eq_top`), so the quotient map by
it is injective (as well as always surjective), giving a `RingEquiv` back to `R`.

Pulled out of `DartLean/Slop/RingProperties/P2/Meta.lean` and `.../P3/Meta.lean`, which both
proved this same fact inline for `MP4` (metaproperty "passes to quotient rings"): a division ring
(`P2`) is simple (`DivisionRing.isSimpleRing`), and a simple ring (`P3`) trivially so. Any other
`P_<n>` whose predicate implies `IsSimpleRing` can reuse this directly for its own `MP4_P_<n>`. -/
noncomputable def ringEquivQuotientOfNeTop [IsSimpleRing R] (I : TwoSidedIdeal R) (hI : I ≠ ⊤) :
    R ≃+* I.ringCon.Quotient := by
  have hbot : I = ⊥ := (IsSimpleRing.simple.eq_bot_or_eq_top I).resolve_right hI
  subst hbot
  have hinj : Function.Injective (⊥ : TwoSidedIdeal R).ringCon.mk' :=
    (TwoSidedIdeal.ker_eq_bot _).mp (TwoSidedIdeal.ker_ringCon_mk' ⊥)
  exact RingEquiv.ofBijective _ ⟨hinj, RingCon.mk'_surjective _⟩

end SimpleRing

end DartLean
