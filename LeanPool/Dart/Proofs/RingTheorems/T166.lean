/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P104.Def
public import LeanPool.Dart.RingProperties.P40.Def
public import LeanPool.Dart.Proofs.RingTheorems.T100120

/-! # Database of Ring Theory logic entry 000166 -/

@[expose] public section

universe u

namespace DartLean

namespace T166Aux

variable {R : Type u} [Ring R]

/-- For `e : R`, the principal left ideal `R * e`, presented as `{y | y * e = y}`.

For an *idempotent* `e` the two descriptions agree: `r * e` is fixed by right multiplication
by `e`, and conversely `y * e = y` exhibits `y` as a right multiple of `e`.  Using the
"fixed point" description avoids having to reason about `Submodule.span` membership. -/
def rIdeal (e : R) : Ideal R where
  carrier := {y | y * e = y}
  add_mem' {y z} hy hz := by
    simp only [Set.mem_ofPred_eq] at *
    rw [add_mul, hy, hz]
  zero_mem' := by simp
  smul_mem' r y hy := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at *
    rw [mul_assoc, hy]

theorem mem_rIdeal {e y : R} : y ∈ rIdeal e ↔ y * e = y := Iff.rfl

theorem self_mem_rIdeal {e : R} (he : IsIdempotentElem e) : e ∈ rIdeal e := he.eq

/-- `R(1-e)` and `Re` are complementary: they intersect trivially. -/
theorem rIdeal_inf_eq_bot {e : R} : rIdeal (1 - e) ⊓ rIdeal e = (⊥ : Ideal R) := by
  refine le_bot_iff.mp fun y hy => ?_
  obtain ⟨h1', h2'⟩ := hy
  have h1 : y * (1 - e) = y := h1'
  have h2 : y * e = y := h2'
  have hye : y * e = 0 := by
    rw [mul_sub, mul_one] at h1
    exact sub_eq_self.mp h1
  rw [Submodule.mem_bot, ← h2, hye]

/-- `R(1-e)` and `Re` are complementary: they span everything (this uses idempotency). -/
theorem rIdeal_sup_eq_top {e : R} (he : IsIdempotentElem e) :
    rIdeal e ⊔ rIdeal (1 - e) = (⊤ : Ideal R) := by
  refine eq_top_iff.mpr fun y _ => ?_
  rw [Submodule.mem_sup]
  refine ⟨y * e, ?_, y * (1 - e), ?_, by noncomm_ring⟩
  · rw [mem_rIdeal, mul_assoc, he.eq]
  · rw [mem_rIdeal, mul_assoc, he.one_sub.eq]

/-- The heart of `LOG_000166`.  If the lattice of left ideals of `R` is distributive then for
every idempotent `e` and every `x`, `x * e = e * x * e`.

Proof: put `a := (1 - e) * x * e`, so `a * e = a`, `e * a = 0`, `a * a = 0`, and `f := e + a`
is again idempotent with `f * e = f` and `e * f = e`.  Those two identities give `Rf = Re`, so
`R(1-e)` and `R(1-f)` are both complements of `Re` in the lattice of left ideals.  In a
*distributive* lattice complements are unique, whence `R(1-f) ≤ R(1-e)`; applying this to the
element `1 - f` itself gives `(1 - f) * e = 0`, i.e. `f = e`, i.e. `a = 0`. -/
theorem central_left (hdist : ∀ I J K : Ideal R, I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K))
    (e : R) (he : IsIdempotentElem e) (x : R) : x * e = e * x * e := by
  obtain ⟨a, ha⟩ : ∃ a : R, a = (1 - e) * x * e := ⟨_, rfl⟩
  obtain ⟨f, hfdef⟩ : ∃ f : R, f = e + a := ⟨_, rfl⟩
  have he1 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  have hae : a * e = a := by rw [ha, mul_assoc, he.eq]
  have hea : e * a = 0 := by
    rw [ha]
    calc e * ((1 - e) * x * e) = e * (1 - e) * x * e := by noncomm_ring
      _ = 0 := by rw [he1]; noncomm_ring
  have haa : a * a = 0 := by
    rw [ha]
    calc (1 - e) * x * e * ((1 - e) * x * e)
        = (1 - e) * x * (e * (1 - e)) * x * e := by noncomm_ring
      _ = 0 := by rw [he1]; noncomm_ring
  have hfe : f * e = f := by rw [hfdef, add_mul, he.eq, hae]
  have hef : e * f = e := by rw [hfdef, mul_add, he.eq, hea, add_zero]
  have hff : f * f = f := by
    rw [hfdef]
    calc (e + a) * (e + a) = e * e + e * a + (a * e + a * a) := by noncomm_ring
      _ = e + a := by rw [he.eq, hea, hae, haa]; abel
  have hf : IsIdempotentElem f := hff
  -- `Rf = Re`
  have hfe_ideal : rIdeal f = rIdeal e := by
    ext y
    simp only [mem_rIdeal]
    constructor
    · intro hy; rw [← hy, mul_assoc, hfe]
    · intro hy; rw [← hy, mul_assoc, hef]
  -- uniqueness of complements in a distributive lattice
  have hd := hdist (rIdeal (1 - f)) (rIdeal e) (rIdeal (1 - e))
  rw [rIdeal_sup_eq_top he, inf_top_eq, ← hfe_ideal, rIdeal_inf_eq_bot, bot_sup_eq] at hd
  have hmem : (1 - f) * (1 - e) = 1 - f := by
    have h0 : (1 - f) ∈ rIdeal (1 - f) := self_mem_rIdeal hf.one_sub
    rw [hd] at h0
    exact (Submodule.mem_inf.mp h0).2
  -- `(1 - f) * e = 0`, i.e. `f = e`, i.e. `a = 0`
  have hfe0 : (1 - f) * e = 0 := by
    rw [mul_sub, mul_one] at hmem
    exact sub_eq_self.mp hmem
  have hef0 : e - f = 0 := by rw [sub_mul, one_mul, hfe] at hfe0; exact hfe0
  have ha0 : a = 0 := by
    have hfe' : e = e + a := by rw [← hfdef]; exact (sub_eq_zero.mp hef0)
    simpa using hfe'.symm
  have hzero : (1 - e) * x * e = 0 := by rw [← ha, ha0]
  have hsub : x * e - e * x * e = 0 := by rw [← hzero]; noncomm_ring
  exact sub_eq_zero.mp hsub

end T166Aux

variable {R : Type u} [Ring R]

/-- DART `LOG_000166`: *"ring is distributive on the left or right ===> ring is Abelian."*

DART records the hypothesis with side code `4` ("on the left **or** right"), i.e. a genuine
disjunction of the two one-sided readings of `PROP_000104` (the ideal lattice is distributive).
`PROP_000104` is `symmetric: false` in DART, so `P104` is a plain `RingProperty` and the
hypothesis is spelled out as `P104.left R ∨ P104.right R`.

The conclusion `PROP_000040` (Abelian) *is* symmetric — `P40 : SymmetricRingProperty` — so the
disjunction collapses: the left branch is `DartLean.P40_of_distrib`, and the right branch is
`DartLean.P40_of_distrib` instantiated at `Rᵐᵒᵖ` (`P104.right R` is by definition `P104.left
    Rᵐᵒᵖ`),
transported back along `SymmetricRingProperty.symmetric_iff`. -/
@[dart_ring_theorem]
theorem T166 : P104.left R ∨ P104.right R → P40 R := by
  rintro (h | h)
  · exact DartLean.P40_of_distrib h
  · exact (SymmetricRingProperty.symmetric_iff R P40).mpr (DartLean.P40_of_distrib (R := Rᵐᵒᵖ) h)

end DartLean
