/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P96.Def
public import LeanPool.Dart.RingProperties.P41.Def

/-! # Database of Ring Theory logic entry 000469 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- The left half of DART `LOG_000469`: a **left quasi-duo** ring is Dedekind finite.

`P96.left R` says every maximal *left* ideal of `R` is two-sided. Suppose `x * y = 1`. It
suffices to show that `x` has a *left* inverse `z`, because then
`z = z * (x * y) = (z * x) * y = y`, so `y * x = z * x = 1`. If `x` had no left inverse the
principal left ideal `Ideal.span {x} = R * x` would be proper, hence contained in a maximal
left ideal `M` (Krull). Quasi-duo makes `M` two-sided, and `x ∈ M`, so `1 = x * y ∈ M` —
contradicting `M ≠ ⊤`. -/
theorem T469_of_left (h : P96.left R) : IsDedekindFiniteMonoid R := by
  dsimp [P96] at h
  refine ⟨fun {x y} hxy ↦ ?_⟩
  -- `Ideal.span {x}` is all of `R`, i.e. `x` has a left inverse.
  have hspan : Ideal.span ({x} : Set R) = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    have hxM : x ∈ M := hle (Ideal.subset_span rfl)
    have h1 : (1 : R) ∈ M := hxy ▸ h M hM x hxM y
    exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr h1)
  have h1 : (1 : R) ∈ Ideal.span ({x} : Set R) := hspan ▸ Submodule.mem_top
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp h1
  have hzy : z = y := by
    calc z = z * (x * y) := by rw [hxy, mul_one]
      _ = (z * x) * y := (mul_assoc _ _ _).symm
      _ = y := by rw [hz, one_mul]
  rw [← hzy, hz]

/-- DART `LOG_000469`: *"ring is quasi-duo on the left or right ===> ring is Dedekind finite."*

DART records the hypothesis `PROP_000096` (quasi-duo) with side code `4` ("on the left **or**
right"), i.e. a genuine *disjunction* of the two one-sided readings — not the `L&R`
conjunction (side code `1`). DART marks `PROP_000096` `symmetric: false`, so `P96` is a plain
`RingProperty` and the hypothesis is spelled `P96.left R ∨ P96.right R` (compare `T112`).

The conclusion `PROP_000041` (Dedekind finite) *is* symmetric — `P41 : SymmetricRingProperty` —
which is what lets the disjunction collapse: the left branch is `T469_of_left`, and the right
branch is `T469_of_left` instantiated at `Rᵐᵒᵖ` (`P96.right R` is by definition `P96.left Rᵐᵒᵖ`),
transported back along `SymmetricRingProperty.symmetric_iff`. Note that this makes the rule
genuinely *disjunctive*: one side of quasi-duo already forces the two-sided conclusion.

The proof is Krull's theorem plus
the observation that a two-sided maximal left ideal cannot contain a right-invertible element.
The ring need not be commutative, Noetherian, or nontrivial. -/
@[dart_ring_theorem]
theorem T469 : (P96.left R ∨ P96.right R) → P41 R := by
  rintro (h | h)
  · exact T469_of_left h
  · exact (P41.symmetric_iff R).mpr (T469_of_left (R := Rᵐᵒᵖ) h)

end DartLean
