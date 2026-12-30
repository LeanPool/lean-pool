/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.RingProperties.P5.Def
public import LeanPool.Dart.Proofs.Injectivity.PCI
public import LeanPool.Dart.Proofs.RingProperties.P147.Def
public import LeanPool.Dart.Proofs.RingTheorems.T384

/-! # Database of Ring Theory logic entry 000407 -/

@[expose] public section

universe u

namespace DartLean

/-- **A commutative left PCI domain is a field** — every nonzero element is a unit.

This is the part of `LOG_000407` that needs no classification theorem at all, and it is what rules
out the obvious would-be counterexamples: `ℤ` is a commutative Noetherian domain with
`J(ℤ) = 0` (so it is not excluded by the V-ring conjunct of PCI,
    `sInf_coatoms_eq_bot_of_isLeftPCIRing`),
yet it is not PCI, because `ℤ ⧸ (n)` is not a divisible — hence not an injective — `ℤ`-module.

Proof.  Let `a ≠ 0` be a non-unit and put `I = (a)`.  Then `I ≠ ⊤`, and `I` annihilates `R ⧸ I`.
`R ⧸ I` is a *proper* cyclic: an `R`-linear `e : (R ⧸ I) ≃ₗ[R] R` would give
`a * e ⟦1⟧ = e (a • ⟦1⟧) = e 0 = 0`, so `e ⟦1⟧ = 0` (domain, `a ≠ 0`), so `⟦1⟧ = 0` and `I = ⊤`.
So PCI makes `R ⧸ I` injective, and Baer's criterion applies.  Because `R` is a domain,
`f : R →ₗ[R] R`, `r ↦ r * a`, is injective with range `I`, so `⟦-⟧ ∘ f⁻¹ : I →ₗ[R] R ⧸ I` is a
map out of a left ideal sending `a ↦ ⟦1⟧`; extending it to `g' : R →ₗ[R] R ⧸ I` gives
`⟦1⟧ = g' a = a • g' 1 = 0` since `a ∈ I` annihilates `R ⧸ I`.  Hence `I = ⊤`, contradiction. -/
theorem isUnit_of_isLeftPCIRing_of_isDomain {R : Type u} [CommRing R] [IsDomain R]
    (h : IsLeftPCIRing R) : ∀ a : R, a ≠ 0 → IsUnit a := by
  intro a ha
  by_contra hnu
  set I : Ideal R := Ideal.span {a} with hI
  have hamem : a ∈ I := Ideal.subset_span rfl
  have hIne : I ≠ ⊤ := fun htop => hnu (Ideal.span_singleton_eq_top.mp htop)
  have hann : ∀ y : R ⧸ I, a • y = 0 := by
    intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact (Submodule.Quotient.mk_eq_zero I).mpr (I.mul_mem_right r hamem)
  have hone : (Ideal.Quotient.mk I 1) ≠ 0 := by
    intro h0
    exact hIne ((Ideal.eq_top_iff_one I).mpr ((Submodule.Quotient.mk_eq_zero I).mp h0))
  have hproper : ¬ Nonempty ((R ⧸ I) ≃ₗ[R] R) := by
    rintro ⟨e⟩
    have h1 : a • (Ideal.Quotient.mk I 1) = 0 := hann _
    have h2 : a * e (Ideal.Quotient.mk I 1) = 0 := by
      have := congrArg e h1
      rwa [map_smul, map_zero, smul_eq_mul] at this
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact ha h3
    · exact hone (by simpa using (e.map_eq_zero_iff).mp h3)
  have hbaer : Module.Baer R (R ⧸ I) := Module.Baer.of_injective (h I hproper)
  set f : R →ₗ[R] R := LinearMap.toSpanSingleton R R a with hf
  have hfinj : Function.Injective f := by
    intro x y hxy
    simp only [hf, LinearMap.toSpanSingleton_apply, smul_eq_mul] at hxy
    exact mul_right_cancel₀ ha hxy
  set e : R ≃ₗ[R] (LinearMap.range f) := LinearEquiv.ofInjective f hfinj with he
  obtain ⟨g', hg'⟩ := hbaer (LinearMap.range f) (I.mkQ ∘ₗ e.symm.toLinearMap)
  have hamem' : a ∈ LinearMap.range f := ⟨1, by simp [hf]⟩
  have h1 := hg' a hamem'
  have hval : e.symm ⟨a, hamem'⟩ = 1 := by
    have hea : e 1 = ⟨a, hamem'⟩ := by
      apply Subtype.ext
      simp [he, hf]
    rw [← hea, e.symm_apply_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hval] at h1
  have h2 : g' a = a • g' 1 := by
    conv_lhs => rw [show a = a • (1 : R) by simp]
    rw [LinearMap.map_smul]
  rw [h2, hann] at h1
  exact hone (by simpa using h1.symm)

variable {R : Type u} [Ring R]

/-- The one-sided core of `LOG_000407`: **a commutative left PCI ring is semisimple.**

The dichotomy used here is elementary and *does not* go through Damiano's classification.

* If `R` is **not** a domain, pick `a * b = 0` with `a, b ≠ 0`.  Then
  `selfInjective_of_isLeftPCIRing_of_mul_eq_zero` splits `R` into two injective summands — `R ∙ b`
  is `R ⧸ ann b`, a proper cyclic because `ann b ∋ a` is nonzero, and its complement is
  `R ⧸ R ∙ b`, a proper cyclic because `R ∙ b ∋ b` is nonzero — so `R` is **self-injective**.
  Every cyclic module is then injective and `isSemisimpleRing_of_isLeftPCIRing_of_selfInjective`
  (i.e. Osofsky's theorem) finishes.
* If `R` **is** a domain, `isUnit_of_isLeftPCIRing_of_isDomain` makes it a field, which is
  semisimple by `isSemisimpleRing_of_forall_isUnit`.

(For a commutative ring "proper cyclic" is exactly "`R ⧸ I` with `I ≠ 0`", since `I` annihilates
`R ⧸ I`: `eq_bot_of_quotient_linearEquiv_self`.) -/
theorem T407_of_left [IsMulCommutative R] (h : P147.left R) : P5 R := by
  let _ : CommRing R := IsMulCommutative.instCommRing
  rcases subsingleton_or_nontrivial R with _ | hnt
  · exact show IsSemisimpleRing R from inferInstance
  by_cases hzd : ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0
  · obtain ⟨a, b, ha, hb, hab⟩ := hzd
    exact isSemisimpleRing_of_isLeftPCIRing_of_selfInjective h
      (selfInjective_of_isLeftPCIRing_of_mul_eq_zero h ha hb hab)
  · push Not at hzd
    have : NoZeroDivisors R :=
      ⟨fun {a b} hab ↦ by
        by_contra hcon
        push Not at hcon
        exact hzd a b hcon.1 hcon.2 hab⟩
    have : IsDomain R := { }
    exact isSemisimpleRing_of_forall_isUnit (isUnit_of_isLeftPCIRing_of_isDomain h)

/-- DART `LOG_000407`: *"ring is PCI ring on the left or right AND ring is commutative ===> ring
is semisimple."*

**Sides.**  `PROP_000147` (PCI) carries side code `4`, "on the left or right", i.e. a genuine
*disjunction* `P147.left R ∨ P147.right R` (`P147` is `symmetric : false` in DART);
`PROP_000001` (commutative) carries side `0` and is symmetric, as does the conclusion
`PROP_000005` (semisimple).  The disjunction collapses because the conclusion is symmetric: the
right disjunct is `T407_of_left` at `Rᵐᵒᵖ` (`P147.right R` is by definition `P147.left Rᵐᵒᵖ`,
and `Rᵐᵒᵖ` is commutative when `R` is), transported back by `P5.symmetric_iff`.  For a
*commutative* ring the two disjuncts are of course equivalent anyway.

**Fully proved, no classical inputs.**  `#print axioms DartLean.T407` is
`[propext, Classical.choice, Quot.sound]`.  It does *not* depend on `Damiano.thm1`.

**Where the finiteness comes from.**  The other consequences of PCI in
`DartLean/Slop/Injectivity/PCI.lean` are "every simple module is injective" and "`R` is a V ring"
(`J(R) = 0`).  Those are *not* enough: for a commutative ring they give (via
`isUnit_of_isLeftPCIRing_of_isDomain` applied to `R ⧸ P`) that every prime is maximal and that `R`
is reduced, hence von Neumann regular — and `∏_{i ∈ ℕ} k` is commutative von Neumann regular and
not semisimple.  The finiteness input is supplied by **Osofsky's theorem**
(`DartLean/Slop/Injectivity/Osofsky.lean`), reached here because a commutative PCI ring with a
    zero divisor is
forced to be self-injective. -/
@[dart_ring_theorem]
theorem T407 : (P147.left R ∨ P147.right R) ∧ P1 R → P5 R := by
  rintro ⟨hpci, hcomm⟩
  have _ : IsMulCommutative R := hcomm
  rcases hpci with h | h
  · exact T407_of_left h
  · have _ : IsMulCommutative Rᵐᵒᵖ := (P1.symmetric_iff R).mp hcomm
    exact (P5.symmetric_iff R).mpr (T407_of_left (R := Rᵐᵒᵖ) h)

end DartLean
