/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.RingProperties.P65.Def
public import LeanPool.Dart.Proofs.RingProperties.P93.Def

/-! # Database of Ring Theory logic entry 000187 -/

@[expose] public section

universe u

namespace DartLean

namespace T187Aux

variable {R : Type*} [CommRing R] [Nontrivial R]

/-- Over a *commutative* nontrivial ring, a free ideal has at most one basis vector: two distinct
basis vectors `x = b i` and `y = b j` satisfy the relation `y • x - x • y = 0` (this is exactly
where commutativity enters), whose coefficients `y, x` are nonzero because basis vectors are. -/
theorem T187_subsingleton_basis {I : Ideal R} {ι : Type*} (b : Module.Basis ι R I) :
    Subsingleton ι := by
  refine ⟨fun i j => ?_⟩
  by_contra hij
  have hj : ((b j : I) : R) ≠ 0 := by
    simpa using fun h => (b.ne_zero j) (Subtype.ext h)
  have hsmul : ((b j : I) : R) • b i = ((b i : I) : R) • b j := by
    apply Subtype.ext
    simp only [Submodule.coe_smul, smul_eq_mul]
    exact mul_comm _ _
  have hrepr : Finsupp.single i ((b j : I) : R) = Finsupp.single j ((b i : I) : R) := by
    have := congrArg b.repr hsmul
    simpa [Module.Basis.repr_self, Finsupp.smul_single] using this
  have h2 := DFunLike.congr_fun hrepr i
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij] at h2
  exact hj h2

/-- A free ideal of a commutative nontrivial ring is principal: by `T187_subsingleton_basis` its
basis has at most one element, and an ideal spanned by (at most) one basis vector is principal. -/
theorem T187_isPrincipal_of_free (hfree : ∀ I : Ideal R, Module.Free R I) (I : Ideal R) :
    Submodule.IsPrincipal I := by
  have := hfree I
  set ι := Module.Free.ChooseBasisIndex R I with hι
  set b : Module.Basis ι R I := Module.Free.chooseBasis R I with hb
  have hsub : Subsingleton ι := T187_subsingleton_basis b
  rcases isEmpty_or_nonempty ι with he | hne
  · -- no basis vectors: `I = ⊥`
    refine ⟨0, ?_⟩
    rw [Submodule.span_zero_singleton]
    refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
    have : b.repr ⟨x, hx⟩ = 0 := Finsupp.ext fun k => isEmptyElim k
    have hx0 : (⟨x, hx⟩ : I) = 0 := by
      have := congrArg b.repr.symm this
      simpa using this
    exact congrArg Subtype.val hx0
  · -- exactly one basis vector: `I = R ∙ (b i)`
    obtain ⟨i⟩ := hne
    have : Unique ι := uniqueOfSubsingleton i
    refine ⟨((b i : I) : R), ?_⟩
    apply le_antisymm
    · intro x hx
      have hsum := b.sum_repr ⟨x, hx⟩
      rw [Finset.univ_unique] at hsum
      simp only [Finset.sum_singleton] at hsum
      refine Submodule.mem_span_singleton.mpr ⟨b.repr ⟨x, hx⟩ default, ?_⟩
      have := congrArg (fun y : I => (y : R)) hsum
      simpa [Subsingleton.elim (default : ι) i] using this
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact (b i).property

omit [Nontrivial R] in
/-- If every ideal of a commutative ring `R` is free, then `R` has no zero divisors.

Given `a * b = 0` with `b ≠ 0`, the ideal `R ∙ b` is free and nonzero, so it has a basis vector
`x`; writing `x = d * b` gives `a • x = d * (a * b) = 0`, and a basis vector is annihilated only
by `0`, so `a = 0`. -/
theorem T187_noZeroDivisors (hfree : ∀ I : Ideal R, Module.Free R I) : NoZeroDivisors R := by
  constructor
  intro a b hab
  by_contra hcon
  push Not at hcon
  obtain ⟨ha, hb⟩ := hcon
  set I : Ideal R := Ideal.span {b} with hI
  have hbI : b ∈ I := Ideal.subset_span rfl
  have := hfree I
  set ι := Module.Free.ChooseBasisIndex R I with hι
  set bas : Module.Basis ι R I := Module.Free.chooseBasis R I with hbas
  have hne : Nonempty ι := by
    by_contra he
    rw [not_nonempty_iff] at he
    have hrepr : bas.repr ⟨b, hbI⟩ = 0 := Finsupp.ext fun k => isEmptyElim k
    have hb0 : (⟨b, hbI⟩ : I) = 0 := by
      have := congrArg bas.repr.symm hrepr
      simpa using this
    exact hb (congrArg Subtype.val hb0)
  obtain ⟨i⟩ := hne
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (bas i).property
  have hax : a • bas i = 0 := by
    apply Subtype.ext
    simp only [Submodule.coe_smul, smul_eq_mul, ZeroMemClass.coe_zero, ← hd]
    calc a * (d * b) = d * (a * b) := by ring
      _ = 0 := by rw [hab, mul_zero]
  have h2 : (Finsupp.single i a : ι →₀ R) = 0 := by
    have := congrArg bas.repr hax
    simpa [Finsupp.smul_single] using this
  exact ha (by simpa using DFunLike.congr_fun h2 i)

end T187Aux

variable {R : Type u} [Ring R]

/-- The core of DART `LOG_000187`, on the left: a **commutative** free ideal ring is a principal
ideal domain.

`P93.left R` unfolds to `(∀ I : Ideal R, Module.Free R I) ∧ InvariantBasisNumber R`.  The `IBN`
conjunct (DART's own `PROP_000044`, formalizing fir's "of unique rank" clause) is used *only* to
supply `Nontrivial R` (`nontrivial_of_invariantBasisNumber`) — without it the zero ring would
vacuously have all ideals free while failing `IsDomain`, which needs `Nontrivial`.  Everything
else is:

* **principal**: a basis of a free ideal of a commutative ring is a subsingleton, since two
  distinct basis vectors `x, y` satisfy the nontrivial relation `y • x = x • y`
  (`T187Aux.T187_subsingleton_basis`); an ideal with a ≤1-element basis is principal.
* **domain**: `a * b = 0` with `b ≠ 0` forces `a = 0`, because a basis vector `x` of the nonzero
  free ideal `R ∙ b` is of the form `d * b`, hence killed by `a`
  (`T187Aux.T187_noZeroDivisors`).

Note that the "commutative fir ⟹ PID" direction does *not* need any Ore/rank machinery: over a
commutative ring the Ore condition of `LOG_000051` is automatic. -/
theorem T187_of_left (hcomm : IsMulCommutative R) (h : P93.left R) : P65.left R := by
  dsimp [P93, P65] at h ⊢
  obtain ⟨hfree, hibn⟩ := h
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  have : Nontrivial R := inferInstance
  have : NoZeroDivisors R := T187Aux.T187_noZeroDivisors hfree
  have hdom : IsDomain R := { }
  exact ⟨hdom, ⟨fun I => T187Aux.T187_isPrincipal_of_free hfree I⟩⟩

/-- DART `LOG_000187` (`app = "ring"`, `active = true`, `variety = 0`):

> "ring is commutative AND ring is free ideal ring on the left or right **===>** ring is principal
> ideal domain on the left and right"

Raw DART: `hyps = ring_deduced("has", 0, 1) AND ring_deduced("has", 4, 93)`,
`concs = ring_deduced("has", 1, 65)`.  Side code `4` on `PROP_000093` is the genuine *disjunction*
"on the left or right" (cf. `LOG_000067`), and side code `1` on `PROP_000065` is the `L&R`
conjunction, so the faithful statement is

`P1 R ∧ (P93.left R ∨ P93.right R) → P65.left R ∧ P65.right R`.

Both branches of the disjunction and both halves of the conclusion collapse onto `T187_of_left`
via `RingProperty.left_iff_right_of_isMulCommutative`, i.e. the canonical
`RingEquiv.toOpposite R : R ≃+* Rᵐᵒᵖ` available once `R` is commutative (`P93` and `P65` are both
plain, non-symmetric `RingProperty`s, so this transport has to be done by hand rather than
through `SymmetricRingProperty.symmetric`).

## Extra hypotheses

The `InvariantBasisNumber` half of `P93` is load bearing: it is what rules out the zero ring,
which otherwise satisfies "every ideal is free" but is not a domain.  (It is part of the standard
definition of a fir, "free of unique rank", that `P93` encodes.)  The statement would be false
for the weaker reading "all ideals free". -/
@[dart_ring_theorem]
theorem T187 : P1 R ∧ (P93.left R ∨ P93.right R) → P65.left R ∧ P65.right R := by
  rintro ⟨hcomm, hfir⟩
  have hcomm' : IsMulCommutative R := hcomm
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm'
  have hleft : P65.left R := by
    rcases hfir with h | h
    · exact T187_of_left hcomm' h
    · -- `P93.right R` is `P93.left Rᵐᵒᵖ`; solve there and transport back to the left of `R`.
      exact (RingProperty.left_iff_right_of_isMulCommutative (P := P65) hcomm').mpr
        (T187_of_left (R := Rᵐᵒᵖ) (P1.symmetric hcomm') h)
  exact ⟨hleft, RingProperty.right_of_isMulCommutative (P := P65) hcomm' hleft⟩

end DartLean
