/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P5.Def
public import LeanPool.Dart.RingProperties.P80.Def
public import LeanPool.Dart.Proofs.Injectivity.PCI
public import LeanPool.Dart.Proofs.RingProperties.P147.Def

/-! # Database of Ring Theory logic entry 000384 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- **A ring whose nonzero elements are all units is semisimple.**  Every nonzero left ideal
contains a unit, hence contains `1`, hence is `⊤`; so `Submodule R R` is a simple order, i.e.
`IsSimpleModule R R`, and a simple module over itself makes `R` a semisimple ring. -/
theorem isSemisimpleRing_of_forall_isUnit [Nontrivial R] (hunit : ∀ a : R, a ≠ 0 → IsUnit a) :
    IsSemisimpleRing R := by
  have hsimple : IsSimpleOrder (Submodule R R) := by
    refine ⟨fun I => ?_⟩
    by_cases hI : I = ⊥
    · exact Or.inl hI
    · right
      obtain ⟨a, haI, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
      obtain ⟨u, rfl⟩ := hunit a ha
      exact (Ideal.eq_top_iff_one I).mpr (by simpa using I.smul_mem (↑u⁻¹ : R) haI)
  have : IsSimpleModule R R := ⟨⟩
  infer_instance

/-- **A self-injective domain is a division ring** (hence a semisimple ring).

This is the elementary half of `LOG_000384`, and it needs neither PCI nor Damiano.  Let `a ≠ 0`.
Because `R` is a domain, `f : R →ₗ[R] R`, `r ↦ r * a`, is injective, so `LinearMap.range f = R ∙ a`
is a left ideal isomorphic to `R` and `e.symm : (R ∙ a) ≃ₗ[R] R` is a linear map out of a left
ideal sending `a ↦ 1`.  Baer's criterion (`Module.Baer.of_injective`, available because `R` is
injective over itself) extends it to `g' : R →ₗ[R] R`, and `R`-linearity gives
`1 = g' a = a • g' 1 = a * g' 1`.  In a domain a right inverse is a two-sided inverse
(`a * (c * a - 1) = (a * c) * a - a = 0`), so `a` is a unit.  A ring whose nonzero elements are all
units has `IsSimpleOrder (Submodule R R)`, i.e. `IsSimpleModule R R`, hence is semisimple. -/
theorem isSemisimpleRing_of_isDomain_of_injective [IsDomain R] (h : Module.Injective R R) :
    IsSemisimpleRing R := by
  have hbaer : Module.Baer R R := Module.Baer.of_injective h
  have hunit : ∀ a : R, a ≠ 0 → IsUnit a := by
    intro a ha
    set f : R →ₗ[R] R := LinearMap.toSpanSingleton R R a with hf
    have hfinj : Function.Injective f := by
      intro x y hxy
      simp only [hf, LinearMap.toSpanSingleton_apply, smul_eq_mul] at hxy
      exact mul_right_cancel₀ ha hxy
    set e : R ≃ₗ[R] (LinearMap.range f) := LinearEquiv.ofInjective f hfinj with he
    obtain ⟨g', hg'⟩ := hbaer (LinearMap.range f) e.symm.toLinearMap
    have hamem : a ∈ LinearMap.range f := ⟨1, by simp [hf]⟩
    have h1 := hg' a hamem
    simp only [LinearEquiv.coe_toLinearMap] at h1
    have hval : e.symm ⟨a, hamem⟩ = 1 := by
      have hea : e 1 = ⟨a, hamem⟩ := by
        apply Subtype.ext
        simp [he, hf]
      rw [← hea, e.symm_apply_apply]
    rw [hval] at h1
    have hac : a * g' 1 = 1 := by
      have h2 : g' a = a • g' 1 := by
        conv_lhs => rw [show a = a • (1 : R) by simp]
        rw [LinearMap.map_smul]
      rw [h2] at h1
      simpa using h1
    have hca : g' 1 * a = 1 := by
      have h4 : a * (g' 1 * a - 1) = 0 := by
        rw [mul_sub, ← mul_assoc, hac, one_mul, mul_one, sub_self]
      rcases mul_eq_zero.mp h4 with h3 | h3
      · exact absurd h3 ha
      · exact sub_eq_zero.mp h3
    exact ⟨⟨a, g' 1, hac, hca⟩, rfl⟩
  exact isSemisimpleRing_of_forall_isUnit hunit

/-- DART `LOG_000384`: *"ring is PCI ring on the right AND ring is self-injective on the right
===> ring is semisimple."*

**Sides.**  Both hypotheses carry side code `3` ("on the right"), so they are `P147.right R` and
`P80.right R`; the conclusion `PROP_000005` (semisimple) carries side `0` and is symmetric.
`P147.right R` is by definition `IsLeftPCIRing Rᵐᵒᵖ` and `P80.right R` is
`Module.Injective Rᵐᵒᵖ Rᵐᵒᵖ`, so `DartLean.isSemisimpleRing_of_isLeftPCIRing_of_selfInjective`
    applies verbatim at `Rᵐᵒᵖ`, and
`P5.symmetric_iff` transports the conclusion back.

**Fully proved, no classical inputs.**  `#print axioms DartLean.T384` is
`[propext, Classical.choice, Quot.sound]`.  In particular this rule does *not* depend on
`Damiano.thm1` at all.

**This is DART's own route.**  DART cites `CITE_000210` = "Theorem p 649" of the same publication
it cites for `LOG_000383` ("semisimple ⟹ PCI on the left and right"), i.e. Osofsky's *Rings all of
whose finitely generated modules are injective*, Pacific J. Math. **14** (1964), 645–650.  PCI
makes every *proper* cyclic injective and self-injectivity covers the one remaining cyclic
(`R ⧸ I ≃ₗ R`), so *every* cyclic left module is injective, and **Osofsky's theorem**
(`isSemisimpleRing_of_forall_cyclic_injective`, `DartLean/Slop/Injectivity/Osofsky.lean`) says
    such a ring is
semisimple.

`isSemisimpleRing_of_isDomain_of_injective` above ("a self-injective domain is a division ring")
is no longer on the proof path; it is kept because it is the sharp statement of what
self-injectivity does to the *domain* branch of Damiano's dichotomy, and is used nowhere else. -/
@[dart_ring_theorem]
theorem T384 : P147.right R ∧ P80.right R → P5 R := by
  rintro ⟨hpci, hinj⟩
  exact (P5.symmetric_iff R).mpr (DartLean.isSemisimpleRing_of_isLeftPCIRing_of_selfInjective (R
    := Rᵐᵒᵖ) hpci hinj)

end DartLean
