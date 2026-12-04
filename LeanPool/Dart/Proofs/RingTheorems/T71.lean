/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P23.Def
public import LeanPool.Dart.RingProperties.P76.Def
public import LeanPool.Dart.Proofs.RingProperties.P77.Def
public import LeanPool.Dart.Proofs.Distributive.ChainRing

/-! # Database of Ring Theory logic entry 000071 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- `LOG_000071` (`variety = 1`, `app = "ring"`, `active = true`):
"ring is uniserial ring on the right **<==>** ring is local **AND** ring is serial on the right".

Raw DART: `hyps = ring_deduced("has", 3, 76)`,
`concs = ring_deduced("has", 0, 23) AND ring_deduced("has", 3, 77)`. Side code `3` = "on the
right" for both `PROP_000076` (uniserial) and `PROP_000077` (serial); side code `0` for
`PROP_000023` (local), which DART flags `symmetric` and which is a `SymmetricRingProperty` here.
The two chiral properties occur on the *same* side, so this repo's left-handed convention
applies uniformly: the rule is stated as `P76.left R ↔ P23 R ∧ P77.left R` over Mathlib's
`Ideal R` (the *left*-ideal lattice). DART's literal right-handed reading is this theorem
instantiated at `R := Rᵐᵒᵖ`, since `P.right S` is by definition `P.left Sᵐᵒᵖ`.

## Mathematical content

* **(→) local.** If the left ideals are a chain then every idempotent is trivial
  (`DartLean.isIdempotentElem_eq_zero_or_one_of_chain`: `Re` and `R(1-e)` are complementary, hence
  comparable, hence one is zero), so left-invertible elements are units
  (`DartLean.isUnit_of_mul_eq_one_of_chain`). Given `a + b = 1`,
  comparability of `Ra` and `Rb` writes one of them as a multiple of the other, e.g. `a = r * b`,
  whence `(r + 1) * b = 1` and `b` is a unit. That is exactly
  `IsLocalRing.isUnit_or_isUnit_of_add_one`.
* **(→) serial.** Immediate: take the one-summand decomposition `R = R` (index type `PUnit`,
  `f _ = ⊤`); its "submodules are linearly ordered" clause is literally the uniserial hypothesis.
* **(←).** Let `R = ⨁ fᵢ` be a serial decomposition. For each `i`, `f i` and `g := ⨆_{j ≠ i} f j`
  are complementary left ideals, so writing `1 = e + y` with `e ∈ f i`, `y ∈ g` makes `e`
  idempotent (`e - e² = e * y ∈ f i ⊓ g = ⊥`). A local ring has only the trivial idempotents, so
  each `f i` is `⊥` or `⊤`; not all can be `⊥` (that would force `1 = 0`), so some `f i = ⊤` and
  the chain clause for that summand says exactly that *all* left ideals are comparable.

## Extra hypothesis: `[Nontrivial R]` (DART does not state it)

The forward direction is **false for the zero ring** as the two sides are formalized here: `P76`
("the ideals are linearly ordered") holds vacuously for `R = 0`, whose ideal lattice is a
singleton, whereas `P23` is Mathlib's `IsLocalRing`, which *extends* `Nontrivial` (the zero ring
is not local — it has no maximal ideal). So `R = 0` is a genuine counterexample to the
unrestricted left-to-right implication, and `[Nontrivial R]` is assumed here and flagged rather
than smuggled in silently. This is the same zero-ring boundary case already documented for
`LOG_000072` in `DartLean/Slop/RingTheorems/T72.lean`; DART carries no zero-ring example,
so this is a boundary case its data never exercises rather than a substantive error. The
backward direction needs no such assumption of its own — `P23 R` supplies `Nontrivial R`. -/
@[dart_ring_theorem]
theorem T71 [Nontrivial R] : P76.left R ↔ P23 R ∧ P77.left R := by
  dsimp [P76, P23, P77]
  constructor
  · intro hchain
    refine ⟨?_, ?_⟩
    · refine { __ := ‹Nontrivial R›, isUnit_or_isUnit_of_add_one := ?_ }
      intro a b hab
      rcases hchain (Ideal.span {a}) (Ideal.span {b}) with hle | hle
      · right
        obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
          (hle (Submodule.mem_span_singleton_self a))
        refine isUnit_of_mul_eq_one_of_chain (hchain := hchain) (u := r + 1) ?_
        rw [add_mul, one_mul, ← smul_eq_mul, hr]
        exact hab
      · left
        obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
          (hle (Submodule.mem_span_singleton_self b))
        refine isUnit_of_mul_eq_one_of_chain (hchain := hchain) (u := r + 1) ?_
        rw [add_mul, one_mul, ← smul_eq_mul, hr]
        rw [add_comm] at hab
        exact hab
    · refine ⟨PUnit, fun _ => ⊤, ?_, ?_, ?_⟩
      · intro i
        have hji : ∀ j : PUnit, j = i := fun j => Subsingleton.elim j i
        simp [hji]
      · exact iSup_const
      · intro _ J K _ _
        exact hchain J K
  · rintro ⟨hlocal, ι, f, hindep, hsup, hchainf⟩
    have : IsLocalRing R := hlocal
    have key : ∀ i, f i = ⊥ ∨ f i = ⊤ := by
      intro i
      have hcodis : f i ⊔ (⨆ (j) (_ : j ≠ i), f j) = ⊤ := by
        rw [← iSup_split_single f i, hsup]
      have hdis : Disjoint (f i) (⨆ (j) (_ : j ≠ i), f j) := hindep i
      have h1 : (1 : R) ∈ f i ⊔ (⨆ (j) (_ : j ≠ i), f j) := by rw [hcodis]; trivial
      obtain ⟨e, he, y, hy, hxy⟩ := Submodule.mem_sup.mp h1
      have hey : e - e * e = e * y := by
        have h2 : e * e + e * y = e := by rw [← mul_add, hxy, mul_one]
        rw [eq_comm, eq_sub_iff_add_eq, add_comm]
        exact h2
      have hidem : e * e = e := by
        have hmem : e - e * e ∈ f i ⊓ (⨆ (j) (_ : j ≠ i), f j) := by
          refine ⟨sub_mem he (Ideal.mul_mem_left _ _ he), ?_⟩
          rw [hey]
          exact Ideal.mul_mem_left _ _ hy
        rw [hdis.eq_bot] at hmem
        exact (sub_eq_zero.mp (by simpa using hmem)).symm
      rcases IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing hidem with h0 | h1'
      · left
        have hy1 : (1 : R) ∈ (⨆ (j) (_ : j ≠ i), f j) := by
          rw [h0, zero_add] at hxy
          rwa [← hxy]
        have htop : (⨆ (j) (_ : j ≠ i), f j) = ⊤ := Ideal.eq_top_iff_one _ |>.mpr hy1
        rw [htop] at hdis
        exact disjoint_top.mp hdis
      · right
        exact Ideal.eq_top_iff_one _ |>.mpr (h1' ▸ he)
    obtain ⟨i, hi⟩ : ∃ i, f i = ⊤ := by
      by_contra hc
      push Not at hc
      have hall : ∀ i, f i = ⊥ := fun i => (key i).resolve_right (hc i)
      have hbot : (⊤ : Ideal R) = ⊥ := by
        rw [← hsup]
        simp [hall]
      have h1 : (1 : R) ∈ (⊥ : Ideal R) := hbot ▸ Submodule.mem_top
      simp at h1
    intro I J
    exact hchainf i I J (by rw [hi]; exact le_top) (by rw [hi]; exact le_top)

end DartLean
