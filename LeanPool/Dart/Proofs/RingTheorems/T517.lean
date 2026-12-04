/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P79.Def
public import LeanPool.Dart.Proofs.RingProperties.P168.Def
public import LeanPool.Dart.Proofs.Valuation.AlmostMaximal
public import LeanPool.Dart.Proofs.Valuation.FGCStructure

/-! # Database of Ring Theory logic entry 000517 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]


/-- The FPF conclusion, in `P79`'s shape, from a single `φ : M →ₗ[R] R` hitting `1`. -/
theorem fpf_of_exists_dual_eq_one {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M]
    [Module R M] (h : ∃ (m : M) (φ : M →ₗ[R] R), φ m = 1) :
    ∃ (n : ℕ) (f : (Fin n → M) →ₗ[R] R), Function.Surjective f := by
  obtain ⟨m, φ, hφ⟩ := h
  refine ⟨1, φ.comp (LinearMap.proj 0), fun r => ⟨fun _ => r • m, ?_⟩⟩
  simp [hφ]

/-- **`T517` for local FGC rings** (Faith, Remark (2) p. 111, in the case where his chain
`I₁ ⊆ ⋯ ⊆ Iₙ` is free): a local FGC ring is FPF. -/
theorem T517_left_of_isLocalRing {R : Type u} [CommRing R] [IsLocalRing R] (hR : IsFGCRing R) :
    ∀ (M : Type u) [AddCommGroup M] [Module R M], Module.Finite R M → FaithfulSMul R M →
      ∃ (n : ℕ) (f : (Fin n → M) →ₗ[R] R), Function.Surjective f := by
  intro M _ _ _ _
  exact fpf_of_exists_dual_eq_one (hR.exists_dual_eq_one_of_isLocalRing M)

/-- **`T517` for FGC domains** (= almost maximal Bézout domains; type (II) of Faith's FGC
Classification Theorem 5.11, and in particular every PID): an FGC domain is FPF, notably *without*
    the structure theory: over a domain, finitely many nonzero ideals cannot have
zero intersection. -/
theorem T517_left_of_isDomain {R : Type u} [CommRing R] [IsDomain R] (hR : IsFGCRing R) :
    ∀ (M : Type u) [AddCommGroup M] [Module R M], Module.Finite R M → FaithfulSMul R M →
      ∃ (n : ℕ) (f : (Fin n → M) →ₗ[R] R), Function.Surjective f := by
  intro M _ _ _ _
  exact fpf_of_exists_dual_eq_one (hR.exists_dual_eq_one_of_isDomain M)

/-! ## Where the content now lives

`T517` is now proved from the FGC **structure theorem** (Brandal, LNM 723, Main Theorem 9.1),
which `DartLean/Slop/Valuation/FGCStructure.lean` states as `IsFGCRing.factor_induction` — now
    fully proved
(both of Vámos's Lemmas 9 and 12 are discharged in `DartLean/Slop/Valuation/FGCWaist.lean`).  The
    passage
from it to this rule is `IsFGCRing.hasFaithfulSummand`, proved there: the three
indecomposable types all have Vámos's faithful-summand property
(`Vamos.hasFaithfulSummand_of_isAlmostMaximalValuation`,
    `Vamos.hasFaithfulSummand_of_isBezout_domain`,
`Torch.hasFaithfulSummand`) and the property is closed under binary products and ring isomorphism.

An **equivalent, purely ideal-theoretic** form of this rule:

> for finitely many ideals `Aᵢ` of an FGC ring with `⋂ᵢ Aᵢ = 0`, one has `∑ᵢ Ann(Aᵢ) = R`.

Since `Hom(R ⧸ A, R) ≅ Ann A`, that sum is the trace ideal of `M = ⨁ᵢ R ⧸ Aᵢ`, so over an FGC
ring — where every f.g. module is such a sum — it is exactly "every f.g. faithful module is a
generator".  Its **finitely generated** case is Jensen's theorem for FGC rings.  The
non-finitely-generated case is *not* reachable by localization — over a general Bézout, indeed von
Neumann regular, ring "`A` localizes to `0` at `𝔪`" does **not** imply "`Ann A ⊄ 𝔪`" (the Boolean
ring of finite-or-cofinite subsets of `ℕ` is the counterexample) — which is why the FGC hypothesis
has to be consumed globally, through the structure theory of
    `DartLean/Slop/Valuation/FGCStructure.lean` /
`DartLean/Slop/Valuation/FGCWaist.lean` (Vámos Theorem B, fully closed).
-/

/-- An FGC ring is FPF (left-handed half), from `IsFGCRing.hasFaithfulSummand`. -/
theorem T517_left (hfgc : P168 R) : P79.left R := by
  obtain ⟨hcomm, hfgc⟩ := hfgc
  let _ : CommRing R := IsMulCommutative.instCommRing
  intro M _ _ hfin hfaith
  have : Module.Finite R M := hfin
  have : FaithfulSMul R M := hfaith
  obtain ⟨φ, hsurj⟩ := IsFGCRing.hasFaithfulSummand hfgc M hfin (fun r hr => by
    have hmem : r ∈ Module.annihilator R M := Module.mem_annihilator.mpr hr
    rw [Module.annihilator_eq_bot.mpr ‹FaithfulSMul R M›, Ideal.mem_bot] at hmem
    exact hmem)
  obtain ⟨m, hm⟩ := hsurj 1
  exact fpf_of_exists_dual_eq_one ⟨m, φ, hm⟩

/-- DART `LOG_000517`: *"ring is FGC `===>` ring is finitely pseudo-Frobenius on the left and
right."*

**Handedness.** `PROP_000168` (FGC) has side `0` and `P168` is a `SymmetricRingProperty`, so the
hypothesis is `P168 R`.  `PROP_000079` (FPF) has side `1` ("on the left and right"), spelled
`P79.left R ∧ P79.right R`.

**The two-sided conclusion is redundant.** `P168` is built with
`SymmetricRingProperty.ofCommRingProperty`, i.e. an FGC ring is commutative by definition here, so
`R ≃+* Rᵐᵒᵖ` and `P79.left R ↔ P79.right R` (`RingProperty.right_of_isMulCommutative`).  Worth
flagging upstream: the "left and right" in this row carries no extra information.

**Mathematical content** (Faith–Page, *FPF Ring Theory*, LMS 88, Ch. 3): every FGC ring is FPF. -/
@[dart_ring_theorem]
theorem T517 : P168 R → P79.left R ∧ P79.right R := by
  intro hfgc
  have hcomm : IsMulCommutative R := hfgc.elim fun h _ => h
  exact ⟨T517_left hfgc, RingProperty.right_of_isMulCommutative hcomm (T517_left hfgc)⟩

end DartLean
