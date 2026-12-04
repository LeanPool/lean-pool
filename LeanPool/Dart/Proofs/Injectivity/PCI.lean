/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Modules.Coherent
public import LeanPool.Dart.Proofs.Socle.ModuleSocle
public import LeanPool.Dart.Proofs.QuasiFrobenius.OsofskyPF
public import LeanPool.Dart.Proofs.Injectivity.QuotientInjective
public import LeanPool.Dart.Proofs.Regular.RegularIdeal
public import LeanPool.Dart.Proofs.Socle.VRing
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective
public import TauCeti.RingTheory.SimpleModule.Basic

/-! # PCI rings (*proper cyclics are injective*)

DART's `PROP_000147`.  This file is the
shared theory behind `T382` (`LOG_000382`), `T384` (`LOG_000384`), `T407` (`LOG_000407`) and
`T594` (`LOG_000594`).

## What is actually proved here

* `injective_of_isLeftPCIRing_of_isSimpleModule` — over a left PCI ring **every simple cyclic
  left module is injective**.  The only subtlety is the degenerate branch: if `R ⧸ I` happens to
  be isomorphic to `R` then the PCI hypothesis says nothing, but `R ⧸ I` simple then makes `R`
  a simple module over itself, i.e. `R` is semisimple, and *every* module is injective.
* `sInf_coatoms_eq_bot_of_isLeftPCIRing` — **a left PCI ring is a left V ring**, in the
  `P75` spelling `rad M = 0` for every module `M`.  This is Faith, *Rings and Things* 3.19A, and
  it is the one conjunct of `LOG_000382` that does not need Damiano's theorem at all.  The proof
  is the classical one: pick `N` maximal with respect to `x ∉ N` (`exists_maximal_notMem`), note
  that `R ∙ xBar` is then the *smallest* nonzero submodule of `M ⧸ N` and in particular simple, use
  the previous item to make it injective, hence a direct summand, hence — being contained in
  every nonzero submodule — all of `M ⧸ N`.  So `N` is a coatom avoiding `x`.
* `isLeftCoherentRing_of_isNoetherianRing` — left Noetherian ⟹ left coherent (DART's
  `LOG_000011` = `T11`, restated on plain predicates so it can be used at `Rᵐᵒᵖ`).
* `isSemisimpleRing_of_isLeftPCIRing_of_selfInjective` — **a left PCI, left self-injective ring is
  semisimple**, and its packaging `isSemisimpleRing_iff_selfInjective_of_isLeftPCIRing`.  This is
  DART's own route for `LOG_000384` (Osofsky): PCI covers the proper cyclics, self-injectivity
  covers the one remaining cyclic, and **Osofsky's theorem**
  (`isSemisimpleRing_of_forall_cyclic_injective`, `DartLean/Slop/Injectivity/Osofsky.lean`)
    finishes.  It
  closes `T384` outright, with no appeal to Damiano.
* `selfInjective_of_isLeftPCIRing_of_mul_eq_zero` — **a commutative left PCI ring with a zero
  divisor is self-injective** (with `eq_bot_of_quotient_linearEquiv_self`, "over a commutative ring
  `R ⧸ I ≃ₗ R` forces `I = 0`", and `injective_quotient_of_ne_bot_of_isLeftPCIRing`).  Together
  with the previous item this closes `T407` outright, again with no appeal to Damiano.
* `isSemisimpleRing_quotient_of_isLeftPCIRing` — **every quotient of a left PCI ring by a nonzero
  two-sided ideal is semisimple**.  This is the opening step of Faith, *When are proper cyclics
  injective?*, Pacific J. Math. **45** (1973), Proposition 2.  It combines
  `eq_bot_of_le_of_quotient_linearEquiv_self` ("a cyclic killed by a nonzero two-sided ideal is a
  *proper* cyclic"), the scalar-restriction plumbing of
`DartLean/Slop/Injectivity/QuotientInjective.lean`
  (`cyclicEquivQuotient`, `injective_quotient_of_injective`) and Osofsky's theorem.
* `isSemisimpleRing_of_isLeftPCIRing_of_mul_eq_bot` — **a left PCI ring is semisimple or prime**:
  if two nonzero two-sided ideals multiply to zero then `R` is semisimple.  (`J(R) = ⊥` kills their
  intersection, and then `R` embeds in the semisimple `R`-module `(R ⧸ A) × (R ⧸ B)`.)
* `isVonNeumannRegular_or_isSimpleRing_of_isLeftPCIRing` — **a left PCI ring is von Neumann
  regular or simple**.  This is Faith, *When are proper cyclics injective?*, Pacific J. Math. **45**
  (1973), **Proposition 2** (= Cozzens–Faith 6.13), mirrored, and it is proved here *without*
  the Brown–McCoy maximal regular ideal that Faith invokes: a two-sided ideal `B` with
  `⊥ < B < ⊤` is a regular ideal (`regularIdeal_of_isLeftPCIRing`, via Faith's Lemma 1
  `exists_ne_zero_mul_eq_zero_of_isLeftPCIRing` and the injectivity of `R ∙ y`), `R ⧸ B` is
  semisimple hence regular, and regularity lifts along a regular ideal
  (`isVonNeumannRegular_of_quotient`, `DartLean/Slop/Regular/RegularIdeal.lean`).
* `le_of_quotient_linearEquiv_self_of_isLeftPCIRing` — Faith's **Lemma 11**: over a left PCI ring,
  a left ideal `I` with `R ⧸ I ≃ₗ[R] R` is contained in every nonzero two-sided ideal.
* `isSemisimpleRing_of_isLeftPCIRing_of_vonNeumannRegular(_of_sInf_eq_bot)` — Faith's
  **Proposition 12, case (1)**: a von Neumann regular left PCI ring whose nonzero two-sided ideals
  intersect in `⊥` is semisimple.
* `injective_quotient_of_one_sub_mem_of_isLeftPCIRing` — **`R ∙ e` is completely injective** when
  `e` lies in a proper two-sided ideal: every `R ⧸ J` with `1 - e ∈ J` is injective.  This is the
  hypothesis of Faith's **Lemma 10**.
* `isSemisimpleRing_or_quotient_span_linearEquiv_self_of_isLeftPCIRing` — for `y` in a proper
  two-sided ideal, either `R` is semisimple or `R ⧸ R ∙ y ≃ₗ R` (so `R ≃ₗ R ∙ y ⊕ R`, and `R` is
  not Dedekind finite); and its consequence `le_of_isTwoSided_of_isLeftPCIRing` — **a
  non-semisimple left PCI ring has at most one proper nonzero two-sided ideal.**
* `isSemisimpleRing_corner_of_isLeftPCIRing` — **Faith's Lemma 10**: for a von Neumann regular
  left PCI ring and an idempotent `e` in a proper two-sided ideal, the corner ring `eRe` is
  semisimple.  The corner machinery is `DartLean/Slop/Matrix/Corner.lean`.
* `exists_isAtom_of_isLeftPCIRing` — the payload of Lemma 10 that Faith's Proposition 12 case (2)
  consumes: a von Neumann regular left PCI ring with a proper nonzero two-sided ideal has a
  **minimal left ideal**.
* `surjective_of_span_singleton_eq_top_of_isLeftPCIRing` /
  `isSemisimpleRing_of_isLeftPCIRing_of_cyclic_injectiveHull` — **a left PCI ring with nonzero
  socle whose injective hull is cyclic is semisimple**.  This is the endgame of Faith's
  Proposition 12 case (2), and it is proved here *without* the Johnson–Utumi ring structure on
  `E(R)` that Faith uses: the only thing his argument needs from that ring structure is
  `soc E(R) = soc R`, which is pure module theory (`DartLean/Slop/Socle/ModuleSocle.lean`).
* `isEssential_of_isTwoSided_of_isLeftPCIRing` — in a non-semisimple left PCI ring every nonzero
  two-sided ideal is an **essential** left ideal (Faith's "`R` is prime").
* `nonempty_linearEquiv_of_isSimpleModule_of_isLeftPCIRing` / `isIsotypic_of_isLeftPCIRing` — all
  minimal left ideals of a non-semisimple left PCI ring are **isomorphic**.
* `not_fg_socle_of_isLeftPCIRing` — the socle of a non-semisimple left PCI ring is **not finitely
  generated**.
* `isSemisimpleRing_of_isLeftPCIRing_of_socle_ne_bot` — **Faith's Proposition 12, case (2)**: a
  left PCI ring with nonzero socle is semisimple; equivalently `socle_eq_bot_of_isLeftPCIRing`.
* `isSemisimpleRing_or_isSimpleRing_of_isLeftPCIRing` — **a left PCI ring is semisimple or
  simple**.  This is Faith's Theorem 14 minus the identification of the simple case as a
  semihereditary domain, and it settles the first disjunct of `Damiano.thm1` together with the
  `IsSimpleRing` conjunct of the second.
* `selfInjective_of_isSimpleRing_of_injective_ideal` — **Faith's Proposition 13, case (1)**: a
  simple ring with a nonzero injective left ideal `A` is left self-injective, because `A` is then
  a generator (its trace ideal is two-sided and nonzero, hence `⊤`) and `_R R` is a retract of a
  finite power of `A`.
* `false_of_surjective_prod_of_isLeftPCIRing` — **a non-semisimple left PCI ring is
  Dedekind-finite**: there is no surjection `R ↠ R × V` with `V` simple, because `R × V` would be
  a cyclic module which is neither `≃ₗ R` (its socle is nonzero, but `soc R = ⊥`) nor injective
  (`_R R` is a retract of it, and a self-injective PCI ring is semisimple).  This supplies the
  step that Faith's Proposition 13, case (3) asserts but does not prove.
* `isDomain_of_isLeftPCIRing_of_forall_ideal_not_injective` — **Faith's Proposition 13, case
  (3)**: a non-semisimple left PCI ring with **no nonzero injective left ideal is a domain**.
  Note that this bypasses Faith's Proposition 8 (and with it the Johnson–Utumi theorem) entirely:
  Faith only uses the trichotomy of Proposition 8 to *reach* case (3), but the argument of case
  (3) needs nothing beyond "no nonzero injective left ideal".
* `eq_bot_of_quotient_linearEquiv_self_of_isDomain` / `injective_quotient_of_ne_bot_of_isDomain` —
  over a **domain** `R ⧸ I ≃ₗ R` forces `I = ⊥`, so a left PCI domain has `R ⧸ I` injective for
  every nonzero left ideal `I`.
* `projective_of_fg_of_isLeftPCIRing_of_isDomain` — **Faith's Proposition 5**: a left PCI domain
  is left **semihereditary**.  (Induction on the number of generators; the step splits `C = P + R∙a`
  either as a direct sum, when `C ⧸ P ≃ₗ R`, or off a complement `D` of the injective `C ⧸ P`
  inside `R ⧸ P`, when it is not, using `0 → P → C ⊕ D → R → 0`.)
* `Damiano.structure_of_isLeftPCIRing_of_isSimpleRing` — **Faith's Proposition 13**, assembled;
  its only remaining input is Damiano's Noetherian count.
* `isSemisimpleModule_of_isProperCyclicModule` — **Damiano's theorem, module form**, proved via
  the **Osofsky–Smith theorem** rather than Damiano's own almost-disjoint-family count: a cyclic
  module over a left PCI domain all of whose elements have nonzero annihilator is semisimple.
  This replaces Damiano's Proposition *and* Cozzens–Faith 6.17/6.20 outright.
* `Damiano.isSemisimpleModule_quotient_of_isEssential` — its ring-level corollary, unconditional:
  `R ⧸ I` is semisimple for every **essential** left ideal `I` of a left PCI domain.

* `Damiano.isEssential_of_ne_bot_of_isLeftPCIRing_of_isDomain` — **a left PCI domain is left
  Ore** (Cozzens–Faith 6.17 = Faith's Theorem 17), in the form "every nonzero left ideal is
  essential".  Proved here **without** Faith's route (Johnson–Utumi's ring structure on `E(R)`,
  flatness, `Q ⊗_R Q`, ring epimorphisms): the Osofsky–Smith argument is run on `R ⧸ I` for an
  arbitrary nonzero left ideal `I` (`hasFiniteUniformDimension_quotient_of_isLeftPCIRing`), which
  needs injectivity of a cyclic *submodule* only when that submodule contains a simple module —
  and over a domain the non-injective cyclic submodules are the copies of `_R R`, which have zero
  socle.  A non-Ore domain then contradicts finite uniform dimension
  (`inf_span_singleton_ne_bot_of_isLeftPCIRing_of_isDomain`).
* **`Damiano.thm1` is therefore fully proved**: Faith's 1973 paper and Damiano's 1979 theorem are
  formalized in full.

## References

* R. F. Damiano, *A right PCI ring is right Noetherian*, Proc. Amer. Math. Soc. **77** (1979),
  11–14.
* J. Cozzens and C. Faith, *Simple Noetherian Rings*, Cambridge Tracts 69, 1975; Chapter 6.
* B. L. Osofsky and P. F. Smith, *Cyclic modules whose quotient modules have all complement
  submodules direct summands*, J. Algebra **139** (1991), 342–354.
* C. Faith, *Rings and Things and a Fine Array of Twentieth Century Associative Algebra*,
  Math. Surveys Monogr. 65, AMS; 3.18A–C, 3.19A.
* S. K. Jain, T. Y. Lam and A. Leroy, *Ore extensions and V-domains*, Contemp. Math. **480**
  (2009), AMS; Remark 6.3.
-/

@[expose] public section

namespace DartLean

universe u



section Def

variable (R : Type u) [Ring R]

/-- A ring is **left PCI** if every *proper* cyclic left module — every `R ⧸ I` that is not
isomorphic to `R` itself — is injective.

This is definitionally `P147.left R` (and `IsLeftPCIRing Rᵐᵒᵖ` is definitionally `P147.right R`,
i.e. DART's *right* PCI). -/
def IsLeftPCIRing : Prop :=
  ∀ I : Ideal R, ¬ Nonempty ((R ⧸ I) ≃ₗ[R] R) → Module.Injective R (R ⧸ I)

end Def

section Basic

variable {R : Type u} [Ring R]

/-- A semisimple ring is left PCI: over a semisimple ring *every* module is injective. -/
theorem isLeftPCIRing_of_isSemisimpleRing [IsSemisimpleRing R] : IsLeftPCIRing R :=
  fun _ _ => Module.injective_of_isSemisimpleRing R _

/-- **Over a left PCI ring every simple cyclic left module is injective.**

If `R ⧸ I` is not isomorphic to `R` this is the PCI hypothesis.  Otherwise `R ⧸ I ≃ₗ R` is simple,
so `R` is a simple module over itself, hence a semisimple ring, and then every module is
injective. -/
theorem injective_of_isLeftPCIRing_of_isSimpleModule (h : IsLeftPCIRing R) {I : Ideal R}
    (hsimp : IsSimpleModule R (R ⧸ I)) : Module.Injective R (R ⧸ I) := by
  by_cases he : Nonempty ((R ⧸ I) ≃ₗ[R] R)
  · obtain ⟨e⟩ := he
    have : IsSimpleModule R R := IsSimpleModule.congr e.symm
    have : IsSemisimpleRing R := inferInstance
    exact Module.injective_of_isSemisimpleRing R _
  · exact h I he

end Basic

section VRing

variable {R : Type u} [Ring R]

/-- **A left PCI ring is a left V ring**, in the `P75` spelling: the radical of every left module
vanishes.  (Faith, *Rings and Things* 3.19A: "a right PCI ring is a right V-ring".)

This conjunct of `LOG_000382` needs *none* of Damiano's classification. -/
theorem sInf_coatoms_eq_bot_of_isLeftPCIRing (h : IsLeftPCIRing R)
    (M : Type u) [AddCommGroup M] [Module R M] :
    sInf {N : Submodule R M | IsCoatom N} = ⊥ := by
  rw [sInf_coatoms_eq_bot_iff]
  intro x hx
  obtain ⟨N, hxN, hNmax⟩ := exists_maximal_notMem (R := R) hx
  -- Work in the quotient `Q = M ⧸ N`.
  set π : M →ₗ[R] M ⧸ N := N.mkQ with hπ
  have hπsurj : Function.Surjective π := N.mkQ_surjective
  set x' : M ⧸ N := π x with hx'
  have hx'ne : x' ≠ 0 := by
    simpa [hx', hπ, Submodule.Quotient.mk_eq_zero] using hxN
  -- Every nonzero submodule of `Q` contains `x'`.
  have hπzero : ∀ y : M, y ∈ N → π y = 0 := by
    intro y hy
    simp [hπ, (Submodule.Quotient.mk_eq_zero N).2 hy]
  have key : ∀ T : Submodule R (M ⧸ N), T ≠ ⊥ → x' ∈ T := by
    intro T hT
    have hle : N ≤ T.comap π := fun y hy => by
      simp [Submodule.mem_comap, hπzero y hy]
    rcases eq_or_lt_of_le hle with heq | hlt
    · refine absurd ?_ hT
      rw [← Submodule.map_comap_eq_of_surjective hπsurj T, ← heq, eq_bot_iff]
      rintro _ ⟨z, hz, rfl⟩
      simp [hπzero z hz]
    · exact hNmax _ hlt
  -- `S = R ∙ x'` is the smallest nonzero submodule of `Q`, hence simple.
  set S : Submodule R (M ⧸ N) := Submodule.span R {x'} with hS
  have hx'S : x' ∈ S := Submodule.mem_span_singleton_self x'
  have hSne : S ≠ ⊥ := fun hb => hx'ne (by simpa [hb] using hx'S)
  have hSmin : ∀ T : Submodule R (M ⧸ N), T ≠ ⊥ → S ≤ T := by
    intro T hT
    rw [hS, Submodule.span_le, Set.singleton_subset_iff]
    exact key T hT
  have hSatom : IsAtom S := by
    refine ⟨hSne, fun T hT => ?_⟩
    by_contra hTb
    exact absurd (hSmin T hTb) (not_le_of_gt hT)
  have hSsimple : IsSimpleModule R S := isSimpleModule_iff_isAtom.2 hSatom
  -- `S` is a cyclic module, so PCI (plus simplicity) makes it injective.
  have hSinj : Module.Injective R S := by
    set f : R →ₗ[R] M ⧸ N := LinearMap.toSpanSingleton R (M ⧸ N) x' with hf
    have hrange : LinearMap.range f = S := (LinearMap.span_singleton_eq_range R (M ⧸ N) x').symm
    have e : (R ⧸ LinearMap.ker f) ≃ₗ[R] S :=
      (f.quotKerEquivRange).trans (LinearEquiv.ofEq _ _ hrange)
    have : IsSimpleModule R (R ⧸ LinearMap.ker f) := IsSimpleModule.congr e
    exact injective_of_linearEquiv e (injective_of_isLeftPCIRing_of_isSimpleModule h this)
  -- An injective submodule is a summand, and `S` meets every nonzero submodule, so `S = ⊤`.
  have hStop : S = ⊤ := by
    obtain ⟨S', hcompl⟩ := exists_isCompl_of_injective hSinj
    have hS'bot : S' = ⊥ := by
      by_contra hb
      have : x' ∈ S ⊓ S' := ⟨hx'S, key S' hb⟩
      rw [hcompl.inf_eq_bot] at this
      exact hx'ne (by simpa using this)
    have := hcompl.sup_eq_top
    rwa [hS'bot, sup_bot_eq] at this
  -- Hence `N` is a coatom.
  refine ⟨N, ⟨fun htop => hxN (htop ▸ Submodule.mem_top), fun P hP => ?_⟩, hxN⟩
  have hNP : N ≤ P := hP.le
  have hT : Submodule.map π P ≠ ⊥ := by
    obtain ⟨y, hyP, hyN⟩ := IsConcreteLE.exists_of_lt hP
    intro hb
    refine hyN ?_
    have hmem : π y ∈ Submodule.map π P := ⟨y, hyP, rfl⟩
    rw [hb, Submodule.mem_bot] at hmem
    exact (Submodule.Quotient.mk_eq_zero N).1 (by simpa [hπ] using hmem)
  have hmaptop : Submodule.map π P = ⊤ := by
    have := hSmin _ hT
    rw [hStop] at this
    exact top_le_iff.1 this
  refine top_le_iff.1 fun m _ => ?_
  have : π m ∈ Submodule.map π P := by rw [hmaptop]; exact Submodule.mem_top
  obtain ⟨p, hpP, hpm⟩ := this
  have : m - p ∈ N := by
    rw [← Submodule.Quotient.eq]
    exact hpm.symm
  simpa using P.add_mem (hNP this) hpP

end VRing

section Coherent

variable {R : Type u} [Ring R]

/-- **Left Noetherian ⟹ left coherent.**  Over a left Noetherian ring every finitely generated
module is finitely presented, so in particular every finitely generated left ideal is.

This is DART's `LOG_000011`, already formalized as `T11` in `RingTheorems/T11.lean`; it is
restated here in plain-predicate form (`IsNoetherianRing` / `IsLeftCoherentRing`) so that `T594`
can apply it at `Rᵐᵒᵖ` without importing another rule's module. -/
theorem isLeftCoherentRing_of_isNoetherianRing (h : IsNoetherianRing R) :
    IsLeftCoherentRing R := by
  have : IsNoetherianRing R := h
  exact (isLeftCoherentRing_iff R).mpr inferInstance

end Coherent

section Osofsky

variable {R : Type u} [Ring R]

/-- Over a left PCI ring that is *also* left self-injective, **every** cyclic left module is
injective: the proper cyclics by the PCI hypothesis, and a cyclic `R ⧸ I` that happens to be
isomorphic to `R` because `R` itself is injective. -/
theorem forall_cyclic_injective_of_isLeftPCIRing_of_selfInjective (h : IsLeftPCIRing R)
    (hinj : Module.Injective R R) (I : Ideal R) : Module.Injective R (R ⧸ I) := by
  by_cases he : Nonempty ((R ⧸ I) ≃ₗ[R] R)
  · exact injective_of_linearEquiv he.some.symm hinj
  · exact h I he

/-- **A left PCI, left self-injective ring is semisimple.**

This is DART's own route for `LOG_000384` (`CITE_000210` = Osofsky, *Rings all of whose finitely
generated modules are injective*, Pacific J. Math. **14** (1964), 645–650): PCI plus
self-injectivity makes *every* cyclic left module injective, and Osofsky's theorem
(`isSemisimpleRing_of_forall_cyclic_injective`, `DartLean/Slop/Injectivity/Osofsky.lean`) says
    such a ring is
semisimple.  **No part of Damiano's classification is used.** -/
theorem isSemisimpleRing_of_isLeftPCIRing_of_selfInjective (h : IsLeftPCIRing R)
    (hinj : Module.Injective R R) : IsSemisimpleRing R :=
  isSemisimpleRing_of_forall_cyclic_injective
    (forall_cyclic_injective_of_isLeftPCIRing_of_selfInjective h hinj)

/-- **For a left PCI ring, "semisimple" and "left self-injective" are the same condition.**

This pins down exactly what is left of the semisimple branch of `Damiano.thm1`: proving
"`R` is semisimple or `R` is a domain" for a left PCI ring is *equivalent* to proving "`R` is
left self-injective or `R` is a domain". -/
theorem isSemisimpleRing_iff_selfInjective_of_isLeftPCIRing (h : IsLeftPCIRing R) :
    IsSemisimpleRing R ↔ Module.Injective R R :=
  ⟨fun _ ↦ Module.injective_of_isSemisimpleRing R R,
    isSemisimpleRing_of_isLeftPCIRing_of_selfInjective h⟩

end Osofsky

section TwoSidedQuotient

variable {R : Type u} [Ring R]

/-- **A cyclic module killed by a nonzero two-sided ideal is proper.**

If `I` is a two-sided ideal contained in a left ideal `J`, then `I` annihilates `R ⧸ J`, so an
`R`-linear isomorphism `R ⧸ J ≃ₗ R` would make `I` annihilate `R`, i.e. `I = ⊥`.

This is the noncommutative generalization of `eq_bot_of_quotient_linearEquiv_self` (which is the
case `I = J`, `R` commutative), and it is what makes the PCI hypothesis usable: over *any* ring,
every left ideal containing a fixed nonzero two-sided ideal gives a **proper** cyclic. -/
theorem eq_bot_of_le_of_quotient_linearEquiv_self {I J : Ideal R} [I.IsTwoSided] (hIJ : I ≤ J)
    (e : (R ⧸ J) ≃ₗ[R] R) : I = ⊥ := by
  refine (Submodule.eq_bot_iff I).mpr fun x hx ↦ ?_
  obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective J (e.symm 1)
  have h0 : x • (e.symm 1) = 0 := by
    rw [← hr]
    have hmul : x • (Submodule.Quotient.mk r : R ⧸ J) = Submodule.Quotient.mk (x * r) := rfl
    rw [hmul, Submodule.Quotient.mk_eq_zero]
    exact hIJ (I.mul_mem_right r hx)
  have := congrArg e h0
  rwa [map_smul, e.apply_symm_apply, map_zero, smul_eq_mul, mul_one] at this

/-- Over a left PCI ring, `R ⧸ J` is injective for **every** left ideal `J` containing a nonzero
two-sided ideal. -/
theorem injective_quotient_of_le_of_isLeftPCIRing (h : IsLeftPCIRing R) {I J : Ideal R}
    [I.IsTwoSided] (hI : I ≠ ⊥) (hIJ : I ≤ J) : Module.Injective R (R ⧸ J) :=
  h J fun he ↦ hI (eq_bot_of_le_of_quotient_linearEquiv_self hIJ he.some)

/-- **Every proper quotient of a left PCI ring by a nonzero two-sided ideal is semisimple.**

This is the opening step of Faith, *When are proper cyclics injective?*, Pacific J. Math. **45**
(1973) 97–112, **Proposition 2** (= Cozzens–Faith, *Simple Noetherian Rings*, 6.13), mirrored to
the left.

Proof: let `Q = R ⧸ I` and let `J'` be a left ideal of `Q`.  The cyclic `Q`-module `Q ⧸ J'` is,
`R`-linearly, the cyclic `R`-module `R ⧸ J` for `J` the preimage of `J'`
(`cyclicEquivQuotient`), and `J ⊇ I ≠ ⊥`, so `R ⧸ J` is a **proper** cyclic
(`eq_bot_of_le_of_quotient_linearEquiv_self`) and the PCI hypothesis makes it `R`-injective.
Injectivity transfers along `R ↠ Q` for modules killed by `I` (`injective_quotient_of_injective`,
`DartLean/Slop/Injectivity/QuotientInjective.lean`), so *every* cyclic `Q`-module is
    `Q`-injective, and
**Osofsky's theorem** (`isSemisimpleRing_of_forall_cyclic_injective`) says `Q` is semisimple.

Note that no properness hypothesis on `I` is needed: for `I = ⊤` the quotient is the zero ring,
which is semisimple. -/
theorem isSemisimpleRing_quotient_of_isLeftPCIRing (h : IsLeftPCIRing R) {I : Ideal R}
    [I.IsTwoSided] (hI : I ≠ ⊥) : IsSemisimpleRing (R ⧸ I) := by
  refine isSemisimpleRing_of_forall_cyclic_injective fun J' ↦ ?_
  exact injective_quotient_of_injective
    (injective_of_linearEquiv (cyclicEquivQuotient J')
      (injective_quotient_of_le_of_isLeftPCIRing h hI (le_preimageIdeal J')))

/-- The `R`-module form of `isSemisimpleRing_quotient_of_isLeftPCIRing`: `R ⧸ I` is semisimple
*as an `R`-module* (`DartLean/Slop/Modules/QuotientModuleBridge.lean`: the two submodule lattices
    agree). -/
theorem isSemisimpleModule_quotient_of_isLeftPCIRing (h : IsLeftPCIRing R) {I : Ideal R}
    [I.IsTwoSided] (hI : I ≠ ⊥) : IsSemisimpleModule R (R ⧸ I) :=
  isSemisimpleModule_quotient_iff.1 (isSemisimpleRing_quotient_of_isLeftPCIRing h hI)

end TwoSidedQuotient

section Prime

variable {R : Type u} [Ring R]

/-- A left ideal `N` with `N · N = 0` lies in the Jacobson radical: for `x ∈ N` and any `y`,
`(y * x)² = y * (x * (y * x)) = 0`, so `1 - y * x` is invertible with inverse `1 + y * x`. -/
theorem le_ringJacobson_of_mul_self_eq_zero {N : Ideal R}
    (hN : ∀ a ∈ N, ∀ b ∈ N, a * b = 0) : N ≤ Ring.jacobson R := by
  intro x hx
  have : x ∈ Ideal.jacobson (⊥ : Ideal R) := by
    refine Ideal.mem_jacobson_iff.2 fun y => ⟨1 - y * x, ?_⟩
    have hyx : y * x ∈ N := N.mul_mem_left y hx
    have hsq : (y * x) * (y * x) = 0 := by
      rw [mul_assoc y x (y * x), hN x hx (y * x) hyx, mul_zero]
    have h1 : (1 - y * x) * y * x = y * x - y * x * (y * x) := by
      rw [sub_mul, one_mul, sub_mul, mul_assoc]
    have key : (1 - y * x) * y * x + (1 - y * x) - 1 = 0 := by
      rw [h1, hsq, sub_zero]
      abel
    rw [key]
    exact Submodule.zero_mem _
  rwa [Ideal.jacobson_bot] at this

/-- **A left PCI ring is semisimple or prime.**

If two *nonzero two-sided* ideals `A`, `B` of a left PCI ring `R` satisfy `A · B = 0`, then `R` is
semisimple.  Consequently a non-semisimple left PCI ring is a prime ring — the conclusion of the
first half of Faith, *When are proper cyclics injective?*, Pacific J. Math. **45** (1973),
**Proposition 2** (Faith gets the sharper "regular or simple"; primeness is the part that follows
from the semisimplicity of proper two-sided quotients alone).

Proof: `A ⊓ B` squares to zero, so it lies in `Ring.jacobson R = ⊥` (a left PCI ring is a left V
ring, `sInf_coatoms_eq_bot_of_isLeftPCIRing`), i.e. `A ⊓ B = ⊥`.  Hence `R` embeds `R`-linearly in
`(R ⧸ A) × (R ⧸ B)`, and both factors are semisimple `R`-modules by
`isSemisimpleModule_quotient_of_isLeftPCIRing`; a submodule of a semisimple module is
semisimple. -/
theorem isSemisimpleRing_of_isLeftPCIRing_of_mul_eq_bot (h : IsLeftPCIRing R) {A B : Ideal R}
    [A.IsTwoSided] [B.IsTwoSided] (hA : A ≠ ⊥) (hB : B ≠ ⊥)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a * b = 0) : IsSemisimpleRing R := by
  -- `A ⊓ B` squares to zero, and `J(R) = ⊥`.
  have hjac : Ring.jacobson R = ⊥ := sInf_coatoms_eq_bot_of_isLeftPCIRing h R
  have hinf : A ⊓ B = ⊥ :=
    le_bot_iff.1 (hjac ▸ le_ringJacobson_of_mul_self_eq_zero
      (fun a ha b hb => hAB a ha.1 b hb.2))
  -- `R ↪ (R ⧸ A) × (R ⧸ B)`, and the target is a semisimple `R`-module.
  have _ : IsSemisimpleModule R (R ⧸ A) := isSemisimpleModule_quotient_of_isLeftPCIRing h hA
  have _ : IsSemisimpleModule R (R ⧸ B) := isSemisimpleModule_quotient_of_isLeftPCIRing h hB
  have _ : IsSemisimpleModule R ((R ⧸ A) × (R ⧸ B)) := IsSemisimpleModule.prod
  refine IsSemisimpleModule.of_injective (A.mkQ.prod B.mkQ) (LinearMap.ker_eq_bot.1 ?_)
  rw [LinearMap.ker_prod, Submodule.ker_mkQ, Submodule.ker_mkQ]
  exact hinf

end Prime

section FaithProp2

variable {R : Type u} [Ring R]

/-- **An injective module is divisible by every left-regular element.**

If `z : R` is left regular (`r * z = 0 → r = 0`) then `r ↦ r * z` is an injective endomorphism of
`R`, so any `R`-linear map out of `R` extends along it; applying this to `r ↦ r • m` for `m : M`
and evaluating at `1` produces `m' : M` with `z • m' = m`.

This is the module-theoretic content of Faith, *When are proper cyclics injective?*, Pacific
J. Math. **45** (1973), Lemma 1 ("an injective module `E` is divisible by any right regular
element"), mirrored to the left. -/
theorem exists_smul_eq_of_injective {M : Type u} [AddCommGroup M] [Module R M]
    (hM : Module.Injective R M) {z : R} (hz : ∀ r : R, r * z = 0 → r = 0) (m : M) :
    ∃ m' : M, z • m' = m := by
  have hf : Function.Injective (LinearMap.toSpanSingleton R R z) := by
    intro r s hrs
    simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul] at hrs
    have hsub : (r - s) * z = 0 := by rw [sub_mul, hrs, sub_self]
    exact sub_eq_zero.1 (hz _ hsub)
  obtain ⟨g, hg⟩ := hM.out (LinearMap.toSpanSingleton R R z) hf (LinearMap.toSpanSingleton R M m)
  refine ⟨g 1, ?_⟩
  have h1 := hg 1
  simp only [LinearMap.toSpanSingleton_apply, one_smul] at h1
  rw [← h1, ← map_smul]
  congr 1
  simp

/-- **Faith's Lemma 1**, mirrored to the left: if `J` is a *proper* left ideal with `R ⧸ J`
injective, then no two-sided ideal `B ≤ J` contains a left-regular element.

Indeed `B` annihilates `R ⧸ J`, while an injective module is divisible by a left-regular element
(`exists_smul_eq_of_injective`), so a left-regular `z ∈ B` would force `R ⧸ J = 0`. -/
theorem exists_ne_zero_mul_eq_zero_of_le_of_injective {B J : Ideal R} [B.IsTwoSided]
    (hJ : J ≠ ⊤) (hinj : Module.Injective R (R ⧸ J)) (hBJ : B ≤ J) {z : R} (hz : z ∈ B) :
    ∃ r : R, r ≠ 0 ∧ r * z = 0 := by
  by_contra hcon
  push Not at hcon
  have hz' : ∀ r : R, r * z = 0 → r = 0 := fun r hr ↦ by
    by_contra hr0; exact hcon r hr0 hr
  obtain ⟨m', hm'⟩ := exists_smul_eq_of_injective hinj hz'
    (Submodule.Quotient.mk (1 : R) : R ⧸ J)
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective J m'
  have hzero : z • (Submodule.Quotient.mk r : R ⧸ J) = 0 := by
    have hmul : z • (Submodule.Quotient.mk r : R ⧸ J) = Submodule.Quotient.mk (z * r) := rfl
    rw [hmul, Submodule.Quotient.mk_eq_zero]
    exact hBJ (B.mul_mem_right r hz)
  rw [hzero] at hm'
  exact hJ ((Ideal.eq_top_iff_one J).2 ((Submodule.Quotient.mk_eq_zero J).1 hm'.symm))

/-- **A proper two-sided ideal of a left PCI ring contains no left-regular element.**

A left PCI ring is a left V ring, so the simple module `R ⧸ J` is injective for any maximal left
ideal `J ⊇ B`; then `exists_ne_zero_mul_eq_zero_of_le_of_injective` applies.  (Faith, *loc. cit.*,
the sentence "…and so by 1, a nonzero ideal `B` contains no right ideal isomorphic to `A`".) -/
theorem exists_ne_zero_mul_eq_zero_of_isLeftPCIRing (h : IsLeftPCIRing R) {B : Ideal R}
    [B.IsTwoSided] (hB : B ≠ ⊤) {z : R} (hz : z ∈ B) : ∃ r : R, r ≠ 0 ∧ r * z = 0 := by
  obtain ⟨J, hJmax, hBJ⟩ := Ideal.exists_le_maximal B hB
  have hsimp : IsSimpleModule R (R ⧸ J) := isSimpleModule_iff_isCoatom.2 hJmax.out
  exact exists_ne_zero_mul_eq_zero_of_le_of_injective hJmax.ne_top
    (injective_of_isLeftPCIRing_of_isSimpleModule h hsimp) hBJ hz

/-- Over a left PCI ring, every element of a **proper** two-sided ideal generates an *injective*
principal left ideal.

`R ∙ y ≃ₗ R ⧸ ann(y)`, and that cyclic module is proper: an isomorphism `R ⧸ ann(y) ≃ₗ R` would
exhibit a left-regular element of `R ∙ y ≤ B` (the image of `1`), contradicting
`exists_ne_zero_mul_eq_zero_of_isLeftPCIRing`.  So the PCI hypothesis applies. -/
theorem injective_span_singleton_of_isLeftPCIRing (h : IsLeftPCIRing R) {B : Ideal R}
    [B.IsTwoSided] (hB : B ≠ ⊤) {y : R} (hy : y ∈ B) :
    Module.Injective R (Ideal.span {y} : Ideal R) := by
  set g : R →ₗ[R] R := LinearMap.toSpanSingleton R R y with hg
  have hrange : LinearMap.range g = (Ideal.span {y} : Ideal R) :=
    (LinearMap.span_singleton_eq_range R R y).symm
  have hle : (Ideal.span {y} : Ideal R) ≤ B := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact hy
  have hproper : ¬ Nonempty ((R ⧸ LinearMap.ker g) ≃ₗ[R] R) := by
    rintro ⟨e⟩
    -- `ψ : R →ₗ[R] R` is injective with image inside `R ∙ y ≤ B`.
    set ψ : R →ₗ[R] R :=
      (LinearMap.range g).subtype ∘ₗ (e.symm.trans g.quotKerEquivRange).toLinearMap with hψ
    have hψinj : Function.Injective ψ :=
      Subtype.val_injective.comp (e.symm.trans g.quotKerEquivRange).injective
    set z : R := ψ 1 with hzdef
    have hzmem : z ∈ B :=
      hle (by rw [← hrange]; exact ((e.symm.trans g.quotKerEquivRange) 1).property)
    have hzreg : ∀ r : R, r * z = 0 → r = 0 := by
      intro r hr
      have hψr : ψ r = r • ψ 1 := by rw [← map_smul]; congr 1; simp
      have hψr0 : ψ r = 0 := by rw [hψr, smul_eq_mul, ← hzdef, hr]
      exact hψinj (by rw [hψr0, map_zero])
    obtain ⟨r, hrne, hrz⟩ := exists_ne_zero_mul_eq_zero_of_isLeftPCIRing h hB hzmem
    exact hrne (hzreg r hrz)
  exact injective_of_linearEquiv (g.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange))
    (h (LinearMap.ker g) hproper)

/-- **A proper two-sided ideal of a left PCI ring is von Neumann regular as a ring.**

For `y ∈ B` the left ideal `R ∙ y` is injective (`injective_span_singleton_of_isLeftPCIRing`),
hence a direct summand of `R`; writing `1 = e + k` along that splitting gives `y * e = y` with
`e = a * y ∈ R ∙ y`, i.e. `y * a * y = y`.

This is the step of Faith's Proposition 2 that reads "for any `y ≠ 0` in `B`, `yB` is injective,
hence a summand of `B` generated by an idempotent.  This implies that `B` is a regular ideal". -/
theorem regularIdeal_of_isLeftPCIRing (h : IsLeftPCIRing R) {B : Ideal R} [B.IsTwoSided]
    (hB : B ≠ ⊤) : ∀ y ∈ B, ∃ x : R, y * x * y = y := by
  intro y hy
  obtain ⟨K, hK⟩ := exists_isCompl_of_injective (injective_span_singleton_of_isLeftPCIRing h hB hy)
  have h1 : (1 : R) ∈ (Ideal.span {y} : Ideal R) ⊔ K := by
    rw [hK.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨e, he, k, hk, hek⟩ := Submodule.mem_sup.1 h1
  have hyk : y * k = 0 := by
    have hsum : y * e + y * k = y := by
      rw [← mul_add, hek, mul_one]
    have hmem₁ : y * k ∈ (Ideal.span {y} : Ideal R) := by
      have hyk' : y * k = y - y * e := by rw [eq_sub_iff_add_eq, add_comm]; exact hsum
      rw [hyk']
      exact Submodule.sub_mem _ (Ideal.mem_span_singleton_self y)
        (Submodule.smul_mem _ y he)
    have hmem₂ : y * k ∈ K := Submodule.smul_mem _ y hk
    have : y * k ∈ (Ideal.span {y} : Ideal R) ⊓ K := ⟨hmem₁, hmem₂⟩
    rw [hK.inf_eq_bot] at this
    simpa using this
  have hye : y * e = y := by
    have hsum : y * e + y * k = y := by rw [← mul_add, hek, mul_one]
    rwa [hyk, add_zero] at hsum
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 he
  exact ⟨a, by rw [mul_assoc, ← smul_eq_mul a y, ha, hye]⟩

/-- **Faith's Proposition 2, first half** (Faith, *When are proper cyclics injective?*, Pacific
J. Math. **45** (1973) 97–112, Proposition 2 = Cozzens–Faith, *Simple Noetherian Rings*, 6.13),
mirrored to the left:

> a left PCI ring is either von Neumann regular, or simple.

Faith's proof invokes the Brown–McCoy maximal regular ideal.  That detour is unnecessary: if `B`
is a two-sided ideal with `⊥ < B < ⊤`, then

* `B` is a regular ideal (`regularIdeal_of_isLeftPCIRing`), and
* `R ⧸ B` is semisimple (`isSemisimpleRing_quotient_of_isLeftPCIRing`), hence von Neumann regular,

so `R` itself is von Neumann regular by `isVonNeumannRegular_of_quotient`
(Goodearl, *Von Neumann Regular Rings*, Lemma 1.3).  Contrapositively, a non-regular left PCI ring
has no such `B`, i.e. is simple. -/
theorem isSimpleRing_of_forall_isTwoSided_eq_bot_or_top [Nontrivial R]
    (hdi : ∀ B : Ideal R, B.IsTwoSided → B = ⊥ ∨ B = ⊤) : IsSimpleRing R := by
  have hne : (⊥ : TwoSidedIdeal R) ≠ ⊤ := by
    intro hbt
    have h1 : (1 : R) ∈ (⊥ : TwoSidedIdeal R) := hbt ▸ TwoSidedIdeal.mem_top R
    exact one_ne_zero ((TwoSidedIdeal.mem_bot R).1 h1)
  have : Nontrivial (TwoSidedIdeal R) := ⟨⟨⊥, ⊤, hne⟩⟩
  have hinj : Function.Injective (TwoSidedIdeal.asIdeal (R := R)) := by
    intro A C hAC
    refine SetLike.ext' ?_
    rw [← TwoSidedIdeal.coe_asIdeal, ← TwoSidedIdeal.coe_asIdeal, hAC]
  refine ⟨⟨fun I ↦ ?_⟩⟩
  rcases hdi I.asIdeal inferInstance with hI | hI
  · exact Or.inl (hinj (by rw [hI, TwoSidedIdeal.bot_asIdeal]))
  · exact Or.inr (hinj (by rw [hI, TwoSidedIdeal.top_asIdeal]))

/-- **Faith's Proposition 2, first half** (Faith, *When are proper cyclics injective?*, Pacific
J. Math. **45** (1973) 97-112, Proposition 2 = Cozzens-Faith, *Simple Noetherian Rings*, 6.13),
mirrored to the left: a left PCI ring is either von Neumann regular, or simple.  (Docstring
above.) -/
theorem isVonNeumannRegular_or_isSimpleRing_of_isLeftPCIRing [Nontrivial R]
    (h : IsLeftPCIRing R) : IsVonNeumannRegular R ∨ IsSimpleRing R := by
  by_cases hdi : ∀ B : Ideal R, B.IsTwoSided → B = ⊥ ∨ B = ⊤
  · exact Or.inr (isSimpleRing_of_forall_isTwoSided_eq_bot_or_top hdi)
  · refine Or.inl ?_
    push Not at hdi
    obtain ⟨B, hBts, hBbot, hBtop⟩ := hdi
    have := hBts
    have : IsSemisimpleRing (R ⧸ B) := isSemisimpleRing_quotient_of_isLeftPCIRing h hBbot
    exact isVonNeumannRegular_of_quotient (regularIdeal_of_isLeftPCIRing h hBtop)
      (isVonNeumannRegular_of_isSemisimpleRing (R ⧸ B))

end FaithProp2

section FaithProp12

variable {R : Type u} [Ring R]

/-- **Faith's Lemma 11**, mirrored to the left (Faith, *When are proper cyclics injective?*,
Pacific J. Math. **45** (1973) 97–112, Lemma 11):

> if `R` is left PCI and `S` is a nonzero two-sided ideal, then every left ideal `I` admitting an
> isomorphism `R ⧸ I ≃ₗ[R] R` is contained in `S`.

Proof: put `x = e (1 + I)`, so that `e (r + I) = r * x`; surjectivity of `e` gives `y` with
`y * x = 1`, and `a ∈ I` gives `a * x = 0`.  Now `R ⧸ S` is semisimple
(`isSemisimpleRing_quotient_of_isLeftPCIRing`), hence Dedekind finite, so `x * y - 1 ∈ S`, and
`a = -a * (x * y - 1) ∈ S`.

Faith states this for `S ≠ 0, R`; the hypothesis `S ≠ ⊤` is not needed (for `S = ⊤` the
conclusion is trivial). -/
theorem le_of_quotient_linearEquiv_self_of_isLeftPCIRing (h : IsLeftPCIRing R) {S : Ideal R}
    [S.IsTwoSided] (hS : S ≠ ⊥) {I : Ideal R} (e : (R ⧸ I) ≃ₗ[R] R) : I ≤ S := by
  have hss : IsSemisimpleRing (R ⧸ S) := isSemisimpleRing_quotient_of_isLeftPCIRing h hS
  set x : R := e (Submodule.Quotient.mk 1) with hx
  have hmk : ∀ r : R, e (Submodule.Quotient.mk r) = r * x := by
    intro r
    have hsmul : (Submodule.Quotient.mk r : R ⧸ I) = r • (Submodule.Quotient.mk 1 : R ⧸ I) := by
      have : r • (Submodule.Quotient.mk 1 : R ⧸ I) = Submodule.Quotient.mk (r * 1) := rfl
      rw [this, mul_one]
    rw [hsmul, map_smul, ← hx, smul_eq_mul]
  obtain ⟨q, hq⟩ := e.surjective 1
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective I q
  have hyx : y * x = 1 := by rw [← hmk]; exact hq
  have hxy : (Ideal.Quotient.mk S) x * (Ideal.Quotient.mk S) y = 1 :=
    IsDedekindFiniteMonoid.mul_eq_one_symm (by rw [← map_mul, hyx, map_one])
  have hxy' : x * y - 1 ∈ S := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hxy, map_one, sub_self]
  intro a ha
  have hax : a * x = 0 := by
    have h0 : e (Submodule.Quotient.mk a) = 0 := by
      rw [(Submodule.Quotient.mk_eq_zero I).2 ha, map_zero]
    rw [hmk] at h0; exact h0
  have hrw : a = -(a * (x * y - 1)) := by
    rw [mul_sub, ← mul_assoc, hax, zero_mul, mul_one, zero_sub, neg_neg]
  rw [hrw]
  exact Submodule.neg_mem _ (S.mul_mem_left a hxy')

/-- **Faith's Proposition 12, case (1)**, mirrored to the left.

If `R` is left PCI and *every* cyclic module isomorphic to `R` is `R ⧸ ⊥` — which by Faith's
Lemma 11 (`le_of_quotient_linearEquiv_self_of_isLeftPCIRing`) happens as soon as the intersection
of all nonzero two-sided ideals of `R` is `⊥` — then a von Neumann regular `R` is semisimple.

Proof: the hypothesis makes `R ⧸ I` injective for **every** nonzero left ideal `I`.  If `R` has an
idempotent `e ∉ {0, 1}` then `R = R ∙ e ⊕ R ∙ (1 - e)` with `R ⧸ R ∙ e ≃ₗ R ∙ (1 - e)` and
`R ⧸ R ∙ (1 - e) ≃ₗ R ∙ e`, so both summands are injective and hence so is `R`; then
`isSemisimpleRing_of_isLeftPCIRing_of_selfInjective` applies.  If `R` has no nontrivial idempotent
then regularity makes every nonzero element left invertible, so `R` has no left ideals besides `⊥`
and `⊤` and is a simple, hence semisimple, module over itself.

Still missing from Faith's Proposition 12: his case (2) (`S ≠ ⊥`, `S` the intersection of all
nonzero two-sided ideals, which goes through his Lemma 10 to produce a nonzero socle) and his case
(3) (`R` simple, his Proposition 13). -/
theorem isSemisimpleRing_of_isLeftPCIRing_of_vonNeumannRegular [Nontrivial R]
    (h : IsLeftPCIRing R) (hreg : IsVonNeumannRegular R)
    (hbot : ∀ I : Ideal R, Nonempty ((R ⧸ I) ≃ₗ[R] R) → I = ⊥) : IsSemisimpleRing R := by
  have hinj : ∀ I : Ideal R, I ≠ ⊥ → Module.Injective R (R ⧸ I) :=
    fun I hI ↦ h I fun he ↦ hI (hbot I he)
  by_cases hidem : ∃ e : R, IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1
  · obtain ⟨e, hei, he0, he1⟩ := hidem
    have hcompl := isCompl_span_singleton_idempotent hei
    have hne : (Ideal.span {e} : Ideal R) ≠ ⊥ := by
      intro hb
      exact he0 (by simpa [hb] using Ideal.mem_span_singleton_self e)
    have hne' : (Ideal.span {1 - e} : Ideal R) ≠ ⊥ := by
      intro hb
      have : (1 : R) - e = 0 := by simpa [hb] using Ideal.mem_span_singleton_self (1 - e)
      exact he1 (sub_eq_zero.1 this).symm
    have h₁ : Module.Injective R (Ideal.span {1 - e} : Ideal R) :=
      injective_of_linearEquiv (Submodule.quotientEquivOfIsCompl _ _ hcompl) (hinj _ hne)
    have h₂ : Module.Injective R (Ideal.span {e} : Ideal R) :=
      injective_of_linearEquiv (Submodule.quotientEquivOfIsCompl _ _ hcompl.symm) (hinj _ hne')
    exact isSemisimpleRing_of_isLeftPCIRing_of_selfInjective h
      (injective_of_isCompl_of_injective hcompl h₂ h₁)
  · push Not at hidem
    have hleft : ∀ a : R, a ≠ 0 → ∃ b : R, b * a = 1 := by
      intro a ha
      obtain ⟨x, hxa⟩ := hreg a
      have hid : IsIdempotentElem (x * a) := by
        change x * a * (x * a) = x * a
        rw [mul_assoc x a (x * a), ← mul_assoc a x a, ← hxa]
      refine ⟨x, hidem _ hid ?_⟩
      intro h0
      exact ha (by rw [hxa, mul_assoc, h0, mul_zero])
    have hso : IsSimpleOrder (Submodule R R) := by
      refine ⟨fun I ↦ ?_⟩
      rcases eq_or_ne I ⊥ with rfl | hI
      · exact Or.inl rfl
      · refine Or.inr ((Ideal.eq_top_iff_one I).2 ?_)
        obtain ⟨a, haI, ha0⟩ := (Submodule.ne_bot_iff I).1 hI
        obtain ⟨b, hb⟩ := hleft a ha0
        have hmem : b * a ∈ I := by simpa [smul_eq_mul] using I.smul_mem b haI
        exact hb ▸ hmem
    have hsimp : IsSimpleModule R R := ⟨⟩
    exact inferInstance

end FaithProp12

section CompletelyInjective

variable {R : Type u} [Ring R]

/-- **`R ∙ e` is completely injective when `e` lies in a proper two-sided ideal.**

Precisely: if `B` is a proper two-sided ideal of a left PCI ring, `e ∈ B`, and `J` is *any* left
ideal containing `1 - e`, then `R ⧸ J` is injective.  For an idempotent `e` the left ideals
`J ⊇ R ∙ (1 - e)` are exactly the preimages of the submodules of `R ∙ e`, and
`R ⧸ J ≃ₗ (R ∙ e) ⧸ (J ⊓ R ∙ e)`, so this says every quotient of `R ∙ e` is injective — the
hypothesis "`eR` is completely injective" of Faith's Lemma 10 (Faith, *When are proper cyclics
injective?*, Pacific J. Math. **45** (1973) 97–112), mirrored to the left.

The proof is Faith's parenthetical remark: were `R ⧸ J ≃ₗ R`, writing the isomorphism as
`r + J ↦ r * s` and picking `w` with `w * s = 1`, the relation `(1 - e) * s = 0` gives
`(w * e) * s = 1`, so `w * e` is a left-regular element of `B` — which
`exists_ne_zero_mul_eq_zero_of_isLeftPCIRing` forbids.  So `R ⧸ J` is a *proper* cyclic. -/
theorem injective_quotient_of_one_sub_mem_of_isLeftPCIRing (h : IsLeftPCIRing R) {B : Ideal R}
    [B.IsTwoSided] (hB : B ≠ ⊤) {e : R} (he : e ∈ B) {J : Ideal R} (hJ : (1 : R) - e ∈ J) :
    Module.Injective R (R ⧸ J) := by
  refine h J ?_
  rintro ⟨ε⟩
  set s : R := ε (Submodule.Quotient.mk 1) with hs
  have hmk : ∀ r : R, ε (Submodule.Quotient.mk r) = r * s := by
    intro r
    have hsmul : (Submodule.Quotient.mk r : R ⧸ J) = r • (Submodule.Quotient.mk 1 : R ⧸ J) := by
      have hone : r • (Submodule.Quotient.mk 1 : R ⧸ J) = Submodule.Quotient.mk (r * 1) := rfl
      rw [hone, mul_one]
    rw [hsmul, map_smul, ← hs, smul_eq_mul]
  obtain ⟨q, hq⟩ := ε.surjective 1
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective J q
  have hws : w * s = 1 := by rw [← hmk]; exact hq
  have hes : (1 - e) * s = 0 := by
    have h0 : ε (Submodule.Quotient.mk (1 - e)) = 0 := by
      rw [(Submodule.Quotient.mk_eq_zero J).2 hJ, map_zero]
    rw [hmk] at h0; exact h0
  have hz : w * e * s = 1 := by
    have hrw : w * e * s = w * s - w * ((1 - e) * s) := by noncomm_ring
    rw [hrw, hes, mul_zero, sub_zero, hws]
  obtain ⟨r, hr0, hr⟩ :=
    exists_ne_zero_mul_eq_zero_of_isLeftPCIRing h hB (B.mul_mem_left w he)
  refine hr0 ?_
  calc r = r * (w * e * s) := by rw [hz, mul_one]
    _ = r * (w * e) * s := by rw [← mul_assoc]
    _ = 0 := by rw [hr, zero_mul]

/-- **A left PCI ring that is not semisimple is "infinite at every proper two-sided ideal":**
for every `y` in a proper two-sided ideal `B`, the cyclic module `R ⧸ R ∙ y` is isomorphic to `R`
itself, i.e. `R ≃ₗ (R ∙ y) ⊕ R`.

Indeed `R ∙ y` is injective (`injective_span_singleton_of_isLeftPCIRing`), hence a direct summand
`R = R ∙ y ⊕ K` with `K ≃ₗ R ⧸ R ∙ y`.  If `R ⧸ R ∙ y` were *not* isomorphic to `R`, the PCI
hypothesis would make it — and therefore `K` — injective, so `R` would be a sum of two injective
submodules, hence left self-injective, hence semisimple by
`isSemisimpleRing_of_isLeftPCIRing_of_selfInjective`. -/
theorem isSemisimpleRing_or_quotient_span_linearEquiv_self_of_isLeftPCIRing (h : IsLeftPCIRing R)
    {B : Ideal R} [B.IsTwoSided] (hB : B ≠ ⊤) {y : R} (hy : y ∈ B) :
    IsSemisimpleRing R ∨ Nonempty ((R ⧸ (Ideal.span {y} : Ideal R)) ≃ₗ[R] R) := by
  by_cases hc : Nonempty ((R ⧸ (Ideal.span {y} : Ideal R)) ≃ₗ[R] R)
  · exact Or.inr hc
  refine Or.inl ?_
  have hy' : Module.Injective R (Ideal.span {y} : Ideal R) :=
    injective_span_singleton_of_isLeftPCIRing h hB hy
  obtain ⟨K, hK⟩ := exists_isCompl_of_injective hy'
  have hKinj : Module.Injective R K :=
    injective_of_linearEquiv (Submodule.quotientEquivOfIsCompl _ _ hK) (h _ hc)
  exact isSemisimpleRing_of_isLeftPCIRing_of_selfInjective h
    (injective_of_isCompl_of_injective hK hy' hKinj)

/-- **A non-semisimple left PCI ring has at most one proper nonzero two-sided ideal.**

Combining the previous lemma with Faith's Lemma 11
(`le_of_quotient_linearEquiv_self_of_isLeftPCIRing`): if `B` is proper and `y ∈ B`, then
`R ⧸ R ∙ y ≃ₗ R`, so `R ∙ y` — and hence, `y` ranging over `B`, all of `B` — is contained in every
nonzero two-sided ideal `S`.  So every proper two-sided ideal is contained in every nonzero
two-sided ideal, and two proper nonzero two-sided ideals must coincide. -/
theorem le_of_isTwoSided_of_isLeftPCIRing (h : IsLeftPCIRing R) (hns : ¬ IsSemisimpleRing R)
    {B : Ideal R} [B.IsTwoSided] (hB : B ≠ ⊤) {S : Ideal R} [S.IsTwoSided] (hS : S ≠ ⊥) :
    B ≤ S := by
  intro y hy
  rcases isSemisimpleRing_or_quotient_span_linearEquiv_self_of_isLeftPCIRing h hB hy with
    hss | hne
  · exact absurd hss hns
  · exact le_of_quotient_linearEquiv_self_of_isLeftPCIRing h hS hne.some
      (Ideal.mem_span_singleton_self y)

/-- **Faith's Lemma 10 for left PCI rings**, mirrored to the left (Faith, *When are proper cyclics
injective?*, Pacific J. Math. **45** (1973) 97–112, Lemma 10):

> if `R` is a von Neumann regular left PCI ring and `e` is an idempotent lying in a *proper*
> two-sided ideal `B`, then the corner ring `eRe` is semisimple.

`injective_quotient_of_one_sub_mem_of_isLeftPCIRing` supplies the hypothesis "`R ∙ e` is completely
injective" — Faith's parenthetical "(e.g. if `e` is contained in a nonzero ideal `S ≠ R`)" — and
`Corner.isSemisimpleRing_of_forall_injective_quotient` (`DartLean/Slop/Matrix/Corner.lean`) does the
Morita-flavoured transfer plus Osofsky's theorem. -/
theorem isSemisimpleRing_corner_of_isLeftPCIRing (h : IsLeftPCIRing R)
    (hreg : IsVonNeumannRegular R) {B : Ideal R} [B.IsTwoSided] (hB : B ≠ ⊤) {e : R}
    (he : IsIdempotentElem e) (heB : e ∈ B) : IsSemisimpleRing he.Corner :=
  Corner.isSemisimpleRing_of_forall_injective_quotient he hreg
    fun _ hJ => injective_quotient_of_one_sub_mem_of_isLeftPCIRing h hB heB hJ

/-- **A von Neumann regular left PCI ring with a proper nonzero two-sided ideal has nonzero left
socle** — the conclusion of Faith's Lemma 10 that his Proposition 12, case (2) consumes.

Regularity turns a nonzero `y ∈ B` into a nonzero idempotent `e = z * y ∈ B`; the corner ring
`eRe` is then semisimple (`isSemisimpleRing_corner_of_isLeftPCIRing`), and
`Corner.exists_isAtom_span_singleton` converts a minimal left ideal of `eRe` into a minimal left
ideal of `R`. -/
theorem exists_isAtom_of_isLeftPCIRing (h : IsLeftPCIRing R) (hreg : IsVonNeumannRegular R)
    {B : Ideal R} [B.IsTwoSided] (hBtop : B ≠ ⊤) (hBbot : B ≠ ⊥) :
    ∃ x : R, x ≠ 0 ∧ IsAtom (Ideal.span {x} : Ideal R) := by
  obtain ⟨y, hyB, hy0⟩ := (Submodule.ne_bot_iff B).1 hBbot
  obtain ⟨z, hz⟩ := hreg y
  have hze : IsIdempotentElem (z * y) := by
    change z * y * (z * y) = z * y
    calc z * y * (z * y) = z * (y * z * y) := by noncomm_ring
      _ = z * y := by rw [← hz]
  have hzB : z * y ∈ B := B.mul_mem_left z hyB
  have hzne : z * y ≠ 0 := by
    intro h0
    refine hy0 ?_
    rw [hz, mul_assoc, h0, mul_zero]
  exact Corner.exists_isAtom_span_singleton hze hreg
    (isSemisimpleRing_corner_of_isLeftPCIRing h hreg hBtop hze hzB) hzne

/-- **In a non-semisimple left PCI ring every nonzero two-sided ideal is an essential left
ideal.**

This is the "`R` is prime, hence `S` is essential" step of Faith's Proposition 12, case (2).
If a nonzero left ideal `K` met `S` in `⊥` then `S · K ⊆ S ⊓ K = ⊥`, so `K` is contained in the
*right annihilator* `r(S) = {x | ∀ s ∈ S, s * x = 0}`, which for a two-sided `S` is itself a
two-sided ideal; `r(S) ≠ ⊥` and `S · r(S) = 0` then make `R` semisimple by
`isSemisimpleRing_of_isLeftPCIRing_of_mul_eq_bot` (Faith's "`R` is prime"). -/
theorem isEssential_of_isTwoSided_of_isLeftPCIRing (h : IsLeftPCIRing R)
    (hns : ¬ IsSemisimpleRing R) {S : Ideal R} [S.IsTwoSided] (hS : S ≠ ⊥) : IsEssential S := by
  intro K hK hbot
  refine hns ?_
  have : (rightAnnihilatorIdeal S).IsTwoSided :=
    ⟨fun b hx j hj => by rw [← mul_assoc, hx j hj, zero_mul]⟩
  have hKle : K ≤ rightAnnihilatorIdeal S := by
    intro k hk j hj
    have hmem : j * k ∈ S ⊓ K :=
      ⟨S.mul_mem_right k hj, by simpa [smul_eq_mul] using K.smul_mem j hk⟩
    rw [hbot] at hmem
    simpa using hmem
  have hB : rightAnnihilatorIdeal S ≠ ⊥ := fun hb => hK (le_bot_iff.1 (hb ▸ hKle))
  exact isSemisimpleRing_of_isLeftPCIRing_of_mul_eq_bot h hS hB fun _ ha _ hb => hb _ ha

end CompletelyInjective

section CyclicHull

variable {R : Type u} [Ring R]

/-- **The endgame of Faith's Proposition 12, case (2)**, mirrored to the left:

> if `R` is a left PCI ring with nonzero socle and `E` is *any* essential extension of `R` (as a
> left `R`-module) that happens to be **cyclic**, then `R = E`.

Concretely: `f : R →ₗ[R] E` is injective with essential range, `E = R ∙ u`; then `f` is onto.

Faith runs this step through the **ring** structure that Johnson and Utumi put on the injective
hull `E(R)` of a nonsingular ring: he needs `S = soc R` to be an ideal of `E(R)`, so that the
generator `x` of `E(R)` satisfies `x S ⊆ S`.  That is *not* necessary.  The only consequence of
the ring structure that his argument consumes is

* `soc E = f '' (soc R)`,

which is pure module theory: the image of `soc R` under any `R`-map lands in `soc E`
(`map_socle_le`), and conversely every simple submodule of `E` meets the essential
`range f`, hence lies in it, hence is the image of a simple submodule of `R`
(`socle_le_map_of_isEssential_range`).  See `DartLean/Slop/Socle/ModuleSocle.lean`.

The argument itself, with `S = socle R`:

1. `f r = r • f 1` and `f 1 = a • u` for some `a : R`, so `f c = (c * a) • u` for every `c`.
2. `S ∙ u ⊆ soc E = f '' S`.  Hence if `c * a ∈ S` then `f c = (c * a) • u ∈ f '' S`, and `f`
   being injective gives `c ∈ S`: **right multiplication by `a` is injective on `R ⧸ S`.**
3. `R ⧸ S` is semisimple (`isSemisimpleRing_quotient_of_isLeftPCIRing`), hence Artinian, so that
   injective endomorphism is onto: there is `a'` with `a' * a - 1 =: s ∈ S`.
4. `f a' = (a' * a) • u = u + s • u`, and `s • u = f t` with `t ∈ S`, so `u = f (a' - t)` lies in
   the range of `f`; as `u` generates `E`, `f` is onto. -/
theorem surjective_of_span_singleton_eq_top_of_isLeftPCIRing (h : IsLeftPCIRing R)
    (hsoc : Ring.socle R ≠ ⊥) {E : Type u} [AddCommGroup E] [Module R E] (f : R →ₗ[R] E)
    (hinj : Function.Injective f) (hess : IsEssential (LinearMap.range f)) {u : E}
    (hu : Submodule.span R {u} = ⊤) : Function.Surjective f := by
  -- Step 0: `soc E ≤ f '' (soc R)`, and hence `S ∙ u ⊆ f '' S`.
  have hsocE : TauCeti.socle R E ≤ Submodule.map f (Ring.socle R) := by
    rw [Ring.socle_eq]
    exact socle_le_map_of_isEssential_range hinj hess
  have hsmul : ∀ s : R, s ∈ Ring.socle R → ∃ t : R, t ∈ Ring.socle R ∧ f t = s • u := by
    intro s hs
    have h1 : s • u ∈ Submodule.map (LinearMap.toSpanSingleton R E u) (Ring.socle R) :=
      ⟨s, hs, rfl⟩
    have h2 : Submodule.map (LinearMap.toSpanSingleton R E u) (Ring.socle R)
        ≤ Submodule.map f (Ring.socle R) := by
      refine le_trans ?_ hsocE
      rw [Ring.socle_eq]
      exact map_socle_le _
    obtain ⟨t, ht, htu⟩ := h2 h1
    exact ⟨t, ht, htu⟩
  -- Step 1: `f c = (c * a) • u`.
  have hf1 : ∀ r : R, f r = r • f 1 := by
    intro r
    rw [← map_smul]
    congr 1
    simp
  obtain ⟨a, ha⟩ : ∃ a : R, f 1 = a • u := by
    have : f 1 ∈ Submodule.span R ({u} : Set E) := by rw [hu]; trivial
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 this
    exact ⟨a, ha.symm⟩
  have hfc : ∀ c : R, f c = (c * a) • u := by
    intro c
    rw [hf1 c, ha, smul_smul]
  -- Step 2: right multiplication by `a` is injective modulo the socle.
  have hreg : ∀ c : R, c * a ∈ Ring.socle R → c ∈ Ring.socle R := by
    intro c hc
    obtain ⟨t, ht, htu⟩ := hsmul _ hc
    have : f t = f c := by rw [htu, ← hfc c]
    exact hinj this ▸ ht
  -- Step 3: `R ⧸ socle R` is semisimple, hence Artinian; so `a` is left invertible modulo it.
  have hss : IsSemisimpleRing (R ⧸ Ring.socle R) := isSemisimpleRing_quotient_of_isLeftPCIRing h
    hsoc
  obtain ⟨a', hha'⟩ : ∃ a' : R, a' * a - 1 ∈ Ring.socle R := by
    have hinj' : Function.Injective
        (LinearMap.mulRight (R ⧸ Ring.socle R) (Ideal.Quotient.mk (Ring.socle R) a)) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hx' : (Ideal.Quotient.mk (Ring.socle R)) (c * a) = 0 := by
        simpa [LinearMap.mulRight_apply, map_mul] using hx
      exact (Ideal.Quotient.eq_zero_iff_mem).2
        (hreg c ((Ideal.Quotient.eq_zero_iff_mem).1 hx'))
    obtain ⟨x, hx⟩ := IsArtinian.surjective_of_injective_endomorphism _ hinj' 1
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨a', (Ideal.Quotient.eq_zero_iff_mem).1 ?_⟩
    simpa [LinearMap.mulRight_apply, map_mul, sub_eq_zero] using hx
  -- Step 4: `u` is in the range of `f`.
  have hu' : u ∈ LinearMap.range f := by
    obtain ⟨t, _, htu⟩ := hsmul _ hha'
    refine ⟨a' - t, ?_⟩
    have h1 : f a' = (a' * a) • u := hfc a'
    have h2 : (a' * a) • u = u + (a' * a - 1) • u := by
      rw [sub_smul, one_smul]; abel
    rw [map_sub, h1, h2, htu]
    abel
  intro y
  have : y ∈ Submodule.span R ({u} : Set E) := by rw [hu]; trivial
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 this
  obtain ⟨w, hw⟩ := hu'
  exact ⟨r * w, by rw [← smul_eq_mul, map_smul, hw, hr]⟩

/-- **Faith's Proposition 12, case (2), endgame** in the form it is used: a left PCI ring with
nonzero socle whose injective hull is a **cyclic** module is semisimple.

`surjective_of_span_singleton_eq_top_of_isLeftPCIRing` identifies `R` with its injective hull, so
`R` is left self-injective, and then Osofsky's theorem
(`isSemisimpleRing_of_isLeftPCIRing_of_selfInjective`) finishes. -/
theorem isSemisimpleRing_of_isLeftPCIRing_of_cyclic_injectiveHull (h : IsLeftPCIRing R)
    (hsoc : Ring.socle R ≠ ⊥) {E : Type u} [AddCommGroup E] [Module R E]
    (hEinj : Module.Injective R E) (f : R →ₗ[R] E) (hinj : Function.Injective f)
    (hess : IsEssential (LinearMap.range f)) (hcyc : ∃ u : E, Submodule.span R {u} = ⊤) :
    IsSemisimpleRing R := by
  obtain ⟨u, hu⟩ := hcyc
  have hsurj := surjective_of_span_singleton_eq_top_of_isLeftPCIRing h hsoc f hinj hess hu
  exact isSemisimpleRing_of_isLeftPCIRing_of_selfInjective h
    (injective_of_linearEquiv (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).symm hEinj)

end CyclicHull

section FaithProp12Case2

variable {R : Type u} [Ring R]

/-- **A left ideal `K` with `R ⧸ K ≃ₗ[R] R` is principal.**

Writing the isomorphism as `r + K ↦ r * x` and picking `y` with `y * x = 1`, one has
`K = l.ann(x) = R ∙ (1 - x * y)`.  (This is the converse direction of Faith's Lemma 11 and is
what makes `R ⧸ K` a *proper* cyclic whenever `K` is not finitely generated.) -/
theorem isPrincipal_of_quotient_linearEquiv_self {K : Ideal R} (ε : (R ⧸ K) ≃ₗ[R] R) :
    K.IsPrincipal := by
  set x : R := ε (Submodule.Quotient.mk 1) with hx
  have hmk : ∀ r : R, ε (Submodule.Quotient.mk r) = r * x := by
    intro r
    have hsmul : (Submodule.Quotient.mk r : R ⧸ K) = r • (Submodule.Quotient.mk 1 : R ⧸ K) := by
      have hone : r • (Submodule.Quotient.mk 1 : R ⧸ K) = Submodule.Quotient.mk (r * 1) := rfl
      rw [hone, mul_one]
    rw [hsmul, map_smul, ← hx, smul_eq_mul]
  have hmem : ∀ r : R, r ∈ K ↔ r * x = 0 := by
    intro r
    constructor
    · intro hr
      rw [← hmk, (Submodule.Quotient.mk_eq_zero K).2 hr, map_zero]
    · intro hr
      refine (Submodule.Quotient.mk_eq_zero K).1 (ε.injective ?_)
      rw [hmk, hr, map_zero]
  obtain ⟨q, hq⟩ := ε.surjective 1
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective K q
  have hyx : y * x = 1 := by rw [← hmk]; exact hq
  refine ⟨1 - x * y, ?_⟩
  refine le_antisymm (fun r hr => ?_) (Submodule.span_le.2 ?_)
  · have hrx : r * x = 0 := (hmem r).1 hr
    have : r * (1 - x * y) = r := by
      rw [mul_sub, mul_one, ← mul_assoc, hrx, zero_mul, sub_zero]
    exact this ▸ Ideal.mul_mem_left _ r (Ideal.mem_span_singleton_self _)
  · refine Set.singleton_subset_iff.2 ((hmem _).2 ?_)
    rw [sub_mul, one_mul, mul_assoc, hyx, mul_one, sub_self]

/-- **Faith's Proposition 12, case (2), assembled** — everything except the splitting of the
socle.

Suppose `R` is a left PCI ring with nonzero socle `S`, and suppose there is a left ideal `K`
which is **not finitely generated** and into whose quotient `R ⧸ K` the socle **embeds**.  Then
`R` is semisimple.

This is Faith, *When are proper cyclics injective?*, Pacific J. Math. **45** (1973), Proposition
12, case (2), mirrored to the left, from the sentence "Otherwise, `S ≅ V^(α)` …" onwards.  Faith
produces the embedding as `S ≅ S ⧸ K ⊆ R ⧸ K` for a `K ≤ S` with `K ≅ S ≅ S ⧸ K`
(`isSemisimpleRing_of_isLeftPCIRing_of_socle_split` below); only the embedding is used:

* `K` is not principal, so `R ⧸ K ≇ R` and the PCI hypothesis makes `R ⧸ K` **injective**;
* the copy `N = φ(S) ⊆ R ⧸ K` has an injective hull `D` *inside* `R ⧸ K`
  (`exists_isCompl_isEssentialIn_of_injective`), and `D` is a direct summand of the cyclic module
  `R ⧸ K`, hence itself **cyclic** (`isPrincipal_of_isCompl_of_isPrincipal_top`);
* `S` is an essential left ideal (`isEssential_of_isTwoSided_of_isLeftPCIRing`, i.e. Faith's
  "`R` is prime"), so `φ : S → D` extends along `S ↪ R` to a map `θ : R → D` which is injective
  with essential image: `D` is an injective hull of `R` as well;
* so `R` has a **cyclic injective hull**, and
  `isSemisimpleRing_of_isLeftPCIRing_of_cyclic_injectiveHull` applies.

Note that Faith's use of the Johnson–Utumi ring structure on `E(R)` has disappeared entirely;
see `surjective_of_span_singleton_eq_top_of_isLeftPCIRing`.

What is *not* proved here is the input `φ`: that a socle which is not finitely generated splits
as `S ≅ S ⊕ S`. -/
theorem isSemisimpleRing_of_isLeftPCIRing_of_socle_embeds (h : IsLeftPCIRing R)
    (hsoc : Ring.socle R ≠ ⊥) {K : Ideal R} (hKfg : ¬ K.FG) (φ : ↥(Ring.socle R) →ₗ[R] R ⧸ K)
    (hφ : Function.Injective φ) : IsSemisimpleRing R := by
  by_cases hss : IsSemisimpleRing R
  · exact hss
  have hSess : IsEssential (Ring.socle R) := isEssential_of_isTwoSided_of_isLeftPCIRing h hss hsoc
  -- `R ⧸ K` is a proper cyclic, hence injective.
  have hQinj : Module.Injective R (R ⧸ K) :=
    h K fun hc => hKfg (isPrincipal_of_quotient_linearEquiv_self hc.some).fg
  obtain ⟨D, hND, -, ⟨D', hDD'⟩, hDinj⟩ :=
    exists_isCompl_isEssentialIn_of_injective hQinj (LinearMap.range φ)
  -- `R ⧸ K` is cyclic, hence so is its direct summand `D`.
  have htop : (⊤ : Submodule R (R ⧸ K)).IsPrincipal := by
    refine ⟨Submodule.Quotient.mk 1, ?_⟩
    refine le_antisymm (fun z _ => ?_) le_top
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective K z
    have hrw : (Submodule.Quotient.mk r : R ⧸ K) = r • (Submodule.Quotient.mk 1 : R ⧸ K) := by
      have hone : r • (Submodule.Quotient.mk 1 : R ⧸ K) = Submodule.Quotient.mk (r * 1) := rfl
      rw [hone, mul_one]
    rw [hrw]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  obtain ⟨u, hu⟩ := isPrincipal_top_coe (isPrincipal_of_isCompl_of_isPrincipal_top htop hDD')
  -- `φ` corestricted to `D`.
  have hφD : ∀ s : ↥(Ring.socle R), φ s ∈ D := fun s => hND.le ⟨s, rfl⟩
  set ι : ↥(Ring.socle R) →ₗ[R] ↥D := LinearMap.codRestrict D φ hφD with hι
  have hιinj : Function.Injective ι := by
    intro a b hab
    exact hφ (congrArg (fun w : ↥D => (w : R ⧸ K)) hab)
  -- Extend it along `S ↪ R`.
  obtain ⟨θ, hθ⟩ := hDinj.out (Ring.socle R).subtype (Ring.socle R).injective_subtype ι
  have hθinj : Function.Injective θ := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hker
    refine hSess (LinearMap.ker θ) hker ((Submodule.eq_bot_iff _).2 fun z hz => ?_)
    have hz1 : z ∈ Ring.socle R := hz.1
    have hi : ι ⟨z, hz1⟩ = 0 := by rw [← hθ ⟨z, hz1⟩]; exact hz.2
    have hi0 : ι ⟨z, hz1⟩ = ι 0 := by simp [hi]
    simpa using congrArg Subtype.val (hιinj hi0)
  have hθess : IsEssential (LinearMap.range θ) := by
    refine IsEssential.mono ?_ hND.isEssential_comap_subtype
    rintro z ⟨s, hs⟩
    exact ⟨(s : R), (hθ s).trans (Subtype.ext hs)⟩
  exact isSemisimpleRing_of_isLeftPCIRing_of_cyclic_injectiveHull h hsoc hDinj θ hθinj hθess
    ⟨u, hu.symm⟩

/-- **Faith's Proposition 12, case (2)** in his own phrasing: if the socle `S` of a left PCI ring
has a submodule `K` which is not finitely generated and for which `S ⧸ K ≅ S` — Faith's choice
`S ≅ V^(α)`, `K ≅ V^(α)`, `S ⧸ K ≅ V^(α)` for infinite `α` — then `R` is semisimple.

Here `S ⧸ K` is spelled as the image of `S` in `R ⧸ K`. -/
theorem isSemisimpleRing_of_isLeftPCIRing_of_socle_split (h : IsLeftPCIRing R)
    (hsoc : Ring.socle R ≠ ⊥) {K : Ideal R} (hKfg : ¬ K.FG)
    (e : (Submodule.map (Submodule.mkQ K) (Ring.socle R)) ≃ₗ[R] (Ring.socle R)) :
    IsSemisimpleRing R :=
  isSemisimpleRing_of_isLeftPCIRing_of_socle_embeds h hsoc hKfg
    ((Submodule.map (Submodule.mkQ K) (Ring.socle R)).subtype ∘ₗ (e.symm : _ →ₗ[R] _))
    ((Submodule.injective_subtype _).comp e.symm.injective)

/-- **Faith's Proposition 12, case (2)**, reduced to two elementary facts about the socle.

If `R` is a left PCI ring whose socle `S` is nonzero, **not finitely generated**, and
**isotypic** (all its simple submodules are isomorphic — which holds because a non-semisimple
left PCI ring is prime), then `R` is semisimple.

This is the splitting step of Faith's proof.  `S` semisimple and isotypic gives
`S ≅ ι →₀ V` for a simple `V` (`IsIsotypic.linearEquiv_finsupp`); `S` not finitely generated
forces `ι` to be **infinite**, so `ι ≃ ι ⊕ ι` and therefore

```
S ≅ (ι ⊕ ι) →₀ V ≅ (ι →₀ V) × (ι →₀ V) ≅ S × S,
```

Faith's "`S ≅ V^(α)` with `α` infinite, so there is `K ≤ S` with `K ≅ S ≅ S ⧸ K`".  Taking `K`
to be the image of the first factor and embedding `S` as the second, `K` is not finitely
generated (it is isomorphic to `S`) and `S` embeds in `R ⧸ K`, which is what
`isSemisimpleRing_of_isLeftPCIRing_of_socle_embeds` consumes. -/
theorem isSemisimpleRing_of_isLeftPCIRing_of_isIsotypic_socle (h : IsLeftPCIRing R)
    (hsoc : Ring.socle R ≠ ⊥) (hfg : ¬ (Ring.socle R).FG) (hiso : IsIsotypic R ↥(Ring.socle R)) :
    IsSemisimpleRing R := by
  classical
  have hnt : Nontrivial ↥(Ring.socle R) := by
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hsoc
    exact ⟨⟨⟨x, hx⟩, 0, by simpa using hx0⟩⟩
  obtain ⟨ι, hιne, S, hS, ⟨e⟩⟩ := hiso.linearEquiv_finsupp
  have hSsimp : IsSimpleModule R ↥S := hS
  have hSfin : Module.Finite R ↥S := by
    have _ : Nontrivial ↥S := hSsimp.nontrivial
    obtain ⟨m, hm⟩ := exists_ne (0 : ↥S)
    exact ⟨⟨{m}, by simpa using (IsSimpleModule.span_singleton_eq_top R hm)⟩⟩
  -- `ι` is infinite, else `socle R` would be finitely generated.
  have hιinf : Infinite ι := by
    rw [← not_finite_iff_infinite]
    intro hfin
    refine hfg (Module.Finite.iff_fg.1 ?_)
    have e2 : (ι →₀ ↥S) ≃ₗ[R] (ι → ↥S) := Finsupp.linearEquivFunOnFinite R _ ι
    have : Module.Finite R (ι →₀ ↥S) := Module.Finite.equiv e2.symm
    exact Module.Finite.equiv e.symm
  -- `soc R ≅ soc R ⊕ soc R`.
  obtain ⟨be⟩ : Nonempty (ι ⊕ ι ≃ ι) := by
    rw [← Cardinal.eq]
    simp [Cardinal.add_eq_self (Cardinal.aleph0_le_mk ι)]
  set ρ : ↥(Ring.socle R) ≃ₗ[R] ↥(Ring.socle R) × ↥(Ring.socle R) :=
    e.trans (((Finsupp.mapDomain.linearEquiv (↥S) R be).symm.trans
      (Finsupp.sumFinsuppLEquivProdFinsupp R)).trans (e.symm.prodCongr e.symm)) with hρ
  -- The two halves of `soc R`.
  set jl : ↥(Ring.socle R) →ₗ[R] ↥(Ring.socle R) :=
    ρ.symm.toLinearMap ∘ₗ LinearMap.inl R ↥(Ring.socle R) ↥(Ring.socle R) with hjl
  set jr : ↥(Ring.socle R) →ₗ[R] ↥(Ring.socle R) :=
    ρ.symm.toLinearMap ∘ₗ LinearMap.inr R ↥(Ring.socle R) ↥(Ring.socle R) with hjr
  have hjlinj : Function.Injective jl :=
    ρ.symm.injective.comp fun _ _ hab => (Prod.ext_iff.1 hab).1
  have hjrinj : Function.Injective jr :=
    ρ.symm.injective.comp fun _ _ hab => (Prod.ext_iff.1 hab).2
  have hdisj : ∀ a b : ↥(Ring.socle R), jl a = jr b → b = 0 := by
    intro a b hab
    have h1 : ρ.symm (a, 0) = ρ.symm (0, b) := hab
    exact ((Prod.ext_iff.1 (ρ.symm.injective h1)).2).symm
  set K : Ideal R := Submodule.map (Ring.socle R).subtype (LinearMap.range jl) with hK
  have hKfg : ¬ K.FG := by
    intro hfin
    refine hfg (Module.Finite.iff_fg.1 ?_)
    have h1 : Module.Finite R ↥K := Module.Finite.iff_fg.2 hfin
    have e1 : ↥(LinearMap.range jl) ≃ₗ[R] ↥K :=
      Submodule.equivMapOfInjective _ (Ring.socle R).injective_subtype _
    have e2 : ↥(Ring.socle R) ≃ₗ[R] ↥(LinearMap.range jl) := LinearEquiv.ofInjective jl hjlinj
    exact Module.Finite.equiv (e2.trans e1).symm
  refine isSemisimpleRing_of_isLeftPCIRing_of_socle_embeds h hsoc hKfg
    ((Submodule.mkQ K) ∘ₗ (Ring.socle R).subtype ∘ₗ jr) ?_
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have h0 : ((Ring.socle R).subtype (jr x)) ∈ K := (Submodule.Quotient.mk_eq_zero K).1 hx
  obtain ⟨w, hw, hweq⟩ := h0
  have hw' : w = jr x := (Ring.socle R).injective_subtype hweq
  obtain ⟨a, ha⟩ := hw
  exact hdisj a x (by rw [ha, hw'])


/-- **Any two minimal left ideals of a non-semisimple left PCI ring are isomorphic** — i.e. the
socle is *isotypic*.  This is Faith's "`R` is prime, hence `S` is the socle and `S ≅ V^(α)`".

If `V * W = 0` then `B = l(W)` is a two-sided ideal (`b * w = 0` for all `w ∈ W` implies
`(b * r) * w = b * (r * w) = 0` because `W` is a left ideal) containing `V`, and
`A = r(B)` is a two-sided ideal containing `W`; both are nonzero and `B * A = 0`, so `R` would be
semisimple by `isSemisimpleRing_of_isLeftPCIRing_of_mul_eq_bot`.  Hence some `v₀ * w ≠ 0`, and
`x ↦ x * w` is a nonzero map `V → W` (it lands in `W` because `W` is a left ideal), which by
Schur's lemma is an isomorphism. -/
theorem nonempty_linearEquiv_of_isSimpleModule_of_isLeftPCIRing (h : IsLeftPCIRing R)
    (hns : ¬ IsSemisimpleRing R) {V W : Ideal R} (hV : IsSimpleModule R ↥V)
    (hW : IsSimpleModule R ↥W) : Nonempty (↥V ≃ₗ[R] ↥W) := by
  have _ := hV
  have _ := hW
  have hVbot : V ≠ ⊥ := (isSimpleModule_iff_isAtom.1 hV).1
  have hWbot : W ≠ ⊥ := (isSimpleModule_iff_isAtom.1 hW).1
  have hne : ∃ v ∈ V, ∃ w ∈ W, v * w ≠ 0 := by
    by_contra hc
    push Not at hc
    refine hns ?_
    set B : Ideal R := leftAnnihilator (W : Set R) with hB
    have : B.IsTwoSided := ⟨fun b hx w hw => by
      rw [mul_assoc]; exact hx _ (W.smul_mem b hw)⟩
    have : (rightAnnihilatorIdeal B).IsTwoSided :=
      ⟨fun b hx j hj => by rw [← mul_assoc, hx j hj, zero_mul]⟩
    have hVB : V ≤ B := fun v hv w hw => hc v hv w hw
    have hWA : W ≤ rightAnnihilatorIdeal B := fun w hw b hb => hb w hw
    exact isSemisimpleRing_of_isLeftPCIRing_of_mul_eq_bot h
      (fun hb => hVbot (le_bot_iff.1 (hb ▸ hVB)))
      (fun hb => hWbot (le_bot_iff.1 (hb ▸ hWA)))
      (fun b hb a ha => ha b hb)
  obtain ⟨v₀, hv₀, w, hw, hvw⟩ := hne
  have hmapW : ∀ x : ↥V, (x : R) * w ∈ W := fun x => by
    simpa [smul_eq_mul] using W.smul_mem (x : R) hw
  set ψ : ↥V →ₗ[R] ↥W := LinearMap.codRestrict W ((LinearMap.mulRight R w) ∘ₗ V.subtype) hmapW
    with hψ
  have hψne : ψ ≠ 0 := by
    intro h0
    refine hvw ?_
    have h1 : ((ψ ⟨v₀, hv₀⟩ : ↥W) : R) = 0 := by rw [h0]; rfl
    exact h1
  exact ⟨LinearEquiv.ofBijective ψ (LinearMap.bijective_of_ne_zero hψne)⟩

/-- `R` itself, and hence its socle, is an **isotypic** module over a non-semisimple left PCI
ring: all its simple submodules are isomorphic
(`nonempty_linearEquiv_of_isSimpleModule_of_isLeftPCIRing`). -/
theorem isIsotypic_of_isLeftPCIRing (h : IsLeftPCIRing R) (hns : ¬ IsSemisimpleRing R) :
    IsIsotypic R R := by
  intro V hV W hW
  exact nonempty_linearEquiv_of_isSimpleModule_of_isLeftPCIRing h hns hW hV

/-- **The socle of a non-semisimple left PCI ring is never finitely generated.**

This is Faith's "if the socle `S` is finite then `S = R` is semisimple, and the proof is
complete", in the contrapositive and without the finite-direct-sum-of-injectives step.  Pick
`0 ≠ y ∈ S`.  Since `R` is not semisimple, `R ⧸ R ∙ y ≃ₗ R`
(`isSemisimpleRing_or_quotient_span_linearEquiv_self_of_isLeftPCIRing`) and `R ∙ y` is injective,
so `R = R ∙ y ⊕ C` with `C ≅ R`; the composite `f : R ≅ C ↪ R` is then an **injective, non
surjective** endomorphism of `R` whose image misses `y`.  Endomorphisms preserve the socle
(`map_socle_le`), so `f` restricts to an injective endomorphism of `S` which is not
surjective (its image misses `y ∈ S`) — impossible if `S` were finitely generated, since a
finitely generated semisimple module is Artinian
(`IsArtinian.surjective_of_injective_endomorphism`). -/
theorem not_fg_socle_of_isLeftPCIRing (h : IsLeftPCIRing R) (hns : ¬ IsSemisimpleRing R)
    (hsoc : Ring.socle R ≠ ⊥) : ¬ (Ring.socle R).FG := by
  intro hfg
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 hsoc
  have htop : Ring.socle R ≠ ⊤ := fun hT => hns ((socle_eq_top_iff_isSemisimpleRing R).1 hT)
  have hVinj : Module.Injective R ↥(Ideal.span {y}) :=
    injective_span_singleton_of_isLeftPCIRing h htop hy
  obtain ⟨C, hC⟩ := exists_isCompl_of_injective hVinj
  obtain ⟨ε⟩ := (isSemisimpleRing_or_quotient_span_linearEquiv_self_of_isLeftPCIRing
    h htop hy).resolve_left hns
  set g : R ≃ₗ[R] ↥C := ε.symm.trans (Submodule.quotientEquivOfIsCompl _ _ hC) with hg
  set f : R →ₗ[R] R := C.subtype ∘ₗ g.toLinearMap with hf
  have hfinj : Function.Injective f := C.injective_subtype.comp g.injective
  have hfC : ∀ x : R, f x ∈ C := fun x => (g x).property
  have hfsoc : ∀ x ∈ Ring.socle R, f x ∈ Ring.socle R := by
    intro x hx
    have := map_socle_le f (Submodule.mem_map_of_mem (f := f)
      (by rwa [Ring.socle_eq] at hx))
    simpa [Ring.socle_eq] using this
  have hfin : Module.Finite R ↥(Ring.socle R) := Module.Finite.iff_fg.2 hfg
  have hrinj : Function.Injective (LinearMap.restrict f hfsoc) := by
    intro a b hab
    have h1 : f (a : R) = f (b : R) := congrArg (fun w : ↥(Ring.socle R) => (w : R)) hab
    exact Subtype.ext (hfinj h1)
  obtain ⟨z, hz⟩ := IsArtinian.surjective_of_injective_endomorphism _ hrinj ⟨y, hy⟩
  have hyC : y ∈ C := by
    have h2 : f (z : R) = y := congrArg (fun w : ↥(Ring.socle R) => (w : R)) hz
    exact h2 ▸ hfC _
  have hmem : y ∈ (Ideal.span {y} : Ideal R) ⊓ C := ⟨Ideal.mem_span_singleton_self y, hyC⟩
  rw [hC.inf_eq_bot] at hmem
  exact hy0 hmem

/-- **Faith's Proposition 12, case (2), in full: a left PCI ring with nonzero socle is
semisimple.**

All three inputs of `isSemisimpleRing_of_isLeftPCIRing_of_isIsotypic_socle` are now available for
a non-semisimple left PCI ring: the socle is nonzero by hypothesis, it is not finitely generated
(`not_fg_socle_of_isLeftPCIRing`), and it is isotypic (`isIsotypic_of_isLeftPCIRing`, i.e. Faith's
primeness). -/
theorem isSemisimpleRing_of_isLeftPCIRing_of_socle_ne_bot (h : IsLeftPCIRing R)
    (hsoc : Ring.socle R ≠ ⊥) : IsSemisimpleRing R := by
  by_cases hss : IsSemisimpleRing R
  · exact hss
  exact isSemisimpleRing_of_isLeftPCIRing_of_isIsotypic_socle h hsoc
    (not_fg_socle_of_isLeftPCIRing h hss hsoc)
    ((isIsotypic_of_isLeftPCIRing h hss).of_injective _ (Ring.socle R).injective_subtype)

/-- **A non-semisimple left PCI ring has zero socle** — the contrapositive of
`isSemisimpleRing_of_isLeftPCIRing_of_socle_ne_bot`, and the starting point of Faith's
Proposition 13 ("since every simple module is injective, `R` has zero socle"). -/
theorem socle_eq_bot_of_isLeftPCIRing (h : IsLeftPCIRing R) (hns : ¬ IsSemisimpleRing R) :
    Ring.socle R = ⊥ := by
  by_contra hb
  exact hns (isSemisimpleRing_of_isLeftPCIRing_of_socle_ne_bot h hb)

/-- **A left PCI ring is either semisimple or simple.**

This is Faith, *When are proper cyclics injective?*, Pacific J. Math. **45** (1973) 97-112,
Theorem 14 up to (but not including) the identification of the simple case as a semihereditary
domain — mirrored to the left.  Combined with Faith's Proposition 13 and Damiano's theorem it
would give `Damiano.thm1`.

Proof: if every two-sided ideal is `⊥` or `⊤` then `R` is simple.  Otherwise a two-sided ideal
`⊥ < B < ⊤` makes `R` von Neumann regular (Faith's Proposition 2, as in
`isVonNeumannRegular_or_isSimpleRing_of_isLeftPCIRing`); then `exists_isAtom_of_isLeftPCIRing`
(Faith's Lemma 10, via `DartLean/Slop/Matrix/Corner.lean`) produces a minimal left ideal, so the
    socle is
nonzero, and `isSemisimpleRing_of_isLeftPCIRing_of_socle_ne_bot` (Faith's Proposition 12, case
(2)) finishes. -/
theorem isSemisimpleRing_or_isSimpleRing_of_isLeftPCIRing [Nontrivial R] (h : IsLeftPCIRing R) :
    IsSemisimpleRing R ∨ IsSimpleRing R := by
  by_cases hdi : ∀ B : Ideal R, B.IsTwoSided → B = ⊥ ∨ B = ⊤
  · exact Or.inr (isSimpleRing_of_forall_isTwoSided_eq_bot_or_top hdi)
  refine Or.inl ?_
  push Not at hdi
  obtain ⟨B, hBts, hBbot, hBtop⟩ := hdi
  have := hBts
  have hssq : IsSemisimpleRing (R ⧸ B) := isSemisimpleRing_quotient_of_isLeftPCIRing h hBbot
  have hreg : IsVonNeumannRegular R :=
    isVonNeumannRegular_of_quotient (regularIdeal_of_isLeftPCIRing h hBtop)
      (isVonNeumannRegular_of_isSemisimpleRing (R ⧸ B))
  obtain ⟨x, hx0, hatom⟩ := exists_isAtom_of_isLeftPCIRing h hreg hBtop hBbot
  have hle : (Ideal.span {x} : Ideal R) ≤ Ring.socle R := TauCeti.le_socle
    (isSimpleModule_iff_isAtom.2 hatom)
  refine isSemisimpleRing_of_isLeftPCIRing_of_socle_ne_bot h fun hb => ?_
  exact hx0 (by simpa [hb] using hle (Ideal.mem_span_singleton_self x))

end FaithProp12Case2

section Comm

variable {R : Type u} [CommRing R]

/-- Over a **commutative** ring a cyclic module `R ⧸ I` is isomorphic to `R` only when `I = ⊥`:
`I` annihilates `R ⧸ I`, hence would annihilate `R`.

So for a commutative ring "proper cyclic" means exactly `I ≠ ⊥`. -/
theorem eq_bot_of_quotient_linearEquiv_self {I : Ideal R} (e : (R ⧸ I) ≃ₗ[R] R) : I = ⊥ := by
  refine (Submodule.eq_bot_iff I).mpr fun x hx ↦ ?_
  obtain ⟨y, hy⟩ := e.surjective 1
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
  have h0 : x • (Ideal.Quotient.mk I r) = 0 := by
    have : x • (Ideal.Quotient.mk I r) = Ideal.Quotient.mk I (x * r) := by
      rfl
    rw [this, Ideal.Quotient.eq_zero_iff_mem]
    exact I.mul_mem_right r hx
  have := congrArg e h0
  rwa [map_smul, hy, map_zero, smul_eq_mul, mul_one] at this

/-- In a commutative left PCI ring `R ⧸ I` is injective for **every** nonzero ideal `I`. -/
theorem injective_quotient_of_ne_bot_of_isLeftPCIRing (h : IsLeftPCIRing R) {I : Ideal R}
    (hI : I ≠ ⊥) : Module.Injective R (R ⧸ I) :=
  h I fun he ↦ hI (eq_bot_of_quotient_linearEquiv_self he.some)

/-- **A commutative left PCI ring that is not a domain is self-injective.**

Let `a * b = 0` with `a, b ≠ 0` and let `f : R →ₗ[R] R` be `r ↦ r * b`.  Then `ker f ∋ a` is
nonzero, so `R ⧸ ker f ≃ₗ range f = R ∙ b` is injective; and `range f ∋ b` is nonzero, so
`R ⧸ range f`, which is isomorphic to any complement of `range f`, is injective too.  An injective
submodule is a direct summand, so `R` splits as a sum of two injective submodules and is therefore
injective (`injective_of_isCompl_of_injective`). -/
theorem selfInjective_of_isLeftPCIRing_of_mul_eq_zero (h : IsLeftPCIRing R) {a b : R}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a * b = 0) : Module.Injective R R := by
  set f : R →ₗ[R] R := LinearMap.toSpanSingleton R R b with hf
  have hker : LinearMap.ker f ≠ ⊥ := by
    intro hbot
    refine ha ?_
    have : a ∈ LinearMap.ker f := by simp [hf, LinearMap.toSpanSingleton_apply, hab]
    simpa [hbot] using this
  have hrange : LinearMap.range f ≠ ⊥ := by
    intro hbot
    refine hb ?_
    have : b ∈ LinearMap.range f := ⟨1, by simp [hf]⟩
    simpa [hbot] using this
  have hB : Module.Injective R (LinearMap.range f) :=
    injective_of_linearEquiv f.quotKerEquivRange
      (injective_quotient_of_ne_bot_of_isLeftPCIRing h hker)
  obtain ⟨C, hC⟩ := exists_isCompl_of_injective hB
  have hC' : Module.Injective R C :=
    injective_of_linearEquiv (Submodule.quotientEquivOfIsCompl _ _ hC)
      (injective_quotient_of_ne_bot_of_isLeftPCIRing h hrange)
  exact injective_of_isCompl_of_injective hC hB hC'

end Comm

section FaithProp13

variable {R : Type u} [Ring R]

/-- In a simple ring every two-sided ideal, in the `Ideal` + `IsTwoSided` spelling, is `⊥` or
`⊤`.  (The converse packaging is `isSimpleRing_of_forall_isTwoSided_eq_bot_or_top`.) -/
theorem eq_bot_or_eq_top_of_isTwoSided [IsSimpleRing R] (I : Ideal R) [I.IsTwoSided] :
    I = ⊥ ∨ I = ⊤ := by
  have hI := Ideal.asIdeal_toTwoSided I
  rcases IsSimpleRing.simple.eq_bot_or_eq_top I.toTwoSided with h | h <;> rw [h] at hI
  · exact Or.inl hI.symm
  · exact Or.inr hI.symm

/-- **Faith's Proposition 13, case (1)**, mirrored to the left: a **simple** ring with a nonzero
**injective** left ideal `A` is left self-injective.

Faith's one-liner is "`R` simple ⟹ `A` is a generator of `R`-Mod ⟹ `E(R) = R`".  Spelled out:
the trace ideal `tr(A) = Σ_{f : A →ₗ R} im f` is two-sided (`traceIdeal_mul_mem`) and contains
`A ≠ ⊥`, so simplicity makes it `⊤`; writing `1 = Σ fᵢ(aᵢ)` exhibits `_R R` as a retract of the
injective module `Aⁿ` (`injective_of_retract`, `Module.Injective.pi`). -/
theorem selfInjective_of_isSimpleRing_of_injective_ideal [IsSimpleRing R] {A : Ideal R}
    (hA : A ≠ ⊥) (hAinj : Module.Injective R (↥A)) : Module.Injective R R := by
  classical
  have hAinj' : Module.Injective R (↥A) := hAinj
  have hts : (traceIdeal R (↥A)).IsTwoSided := ⟨fun {_} b ha => traceIdeal_mul_mem ha b⟩
  have htr : traceIdeal R (↥A) = ⊤ := by
    rcases eq_bot_or_eq_top_of_isTwoSided (traceIdeal R (↥A)) with h | h
    · exfalso
      obtain ⟨x, hxA, hx0⟩ := (Submodule.ne_bot_iff A).1 hA
      have hx : x ∈ traceIdeal R (↥A) := mem_traceIdeal_of_apply A.subtype ⟨x, hxA⟩
      rw [h] at hx
      exact hx0 (by simpa using hx)
    · exact h
  have hone : (1 : R) ∈ ⨆ f : (↥A) →ₗ[R] R, LinearMap.range f := by
    rw [← traceIdeal, htr]; trivial
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp hone
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ 1).mp hs
  choose m hm using fun f : {x // x ∈ s} => (μ f.val).property
  set σ : R →ₗ[R] ({x // x ∈ s} → ↥A) :=
    LinearMap.pi (fun f => LinearMap.toSpanSingleton R (↥A) (m f)) with hσ
  set θ : ({x // x ∈ s} → ↥A) →ₗ[R] R :=
    ∑ f : {x // x ∈ s}, (f.val : ↥A →ₗ[R] R) ∘ₗ LinearMap.proj f with hθ
  have hsplit : ∀ r : R, θ (σ r) = r := by
    intro r
    have hval : θ (σ r) = ∑ f : {x // x ∈ s}, (f.val : ↥A →ₗ[R] R) (r • m f) := by
      simp [hθ, hσ, LinearMap.toSpanSingleton]
    rw [hval]
    have hstep : ∀ f : {x // x ∈ s}, (f.val : ↥A →ₗ[R] R) (r • m f) = r * ((μ f.val : R)) := by
      intro f
      rw [map_smul, smul_eq_mul, hm f]
    simp_rw [hstep, ← Finset.mul_sum]
    rw [show (∑ f : {x // x ∈ s}, ((μ f.val : R))) = 1 from
      (Finset.sum_attach s (fun i => ((μ i : R)))).trans hμ, mul_one]
  exact injective_of_retract (Module.Injective.pi R _) σ θ hsplit

/-- **A non-semisimple left PCI ring is Dedekind-finite.**

There is no surjection `R ↠ R × V` with `V` a simple module.  Indeed `R × V` would then be a
*cyclic* module, so the PCI hypothesis leaves two possibilities:

* `R × V ≃ₗ R`, which is impossible because the copy of `V` inside `R × V` is a simple submodule
  while `soc R = ⊥` (`socle_eq_bot_of_isLeftPCIRing`);
* `R × V` injective, which makes its retract `_R R` injective, hence `R` semisimple by Osofsky
  (`isSemisimpleRing_of_isLeftPCIRing_of_selfInjective`).

This is the step that Faith's Proposition 13, case (3) needs and does not supply: it rules out
`R ≃ₗ R ⊕ N` for `N ≠ 0`. -/
theorem false_of_surjective_prod_of_isLeftPCIRing (h : IsLeftPCIRing R)
    (hns : ¬ IsSemisimpleRing R) {V : Type u} [AddCommGroup V] [Module R V]
    [IsSimpleModule R V] (φ : R →ₗ[R] R × V) (hφ : Function.Surjective φ) : False := by
  have e : (R ⧸ LinearMap.ker φ) ≃ₗ[R] R × V := φ.quotKerEquivOfSurjective hφ
  by_cases hiso : Nonempty ((R ⧸ LinearMap.ker φ) ≃ₗ[R] R)
  · obtain ⟨ε⟩ := hiso
    set τ : (R × V) ≃ₗ[R] R := e.symm.trans ε with hτ
    have hsoc : Ring.socle R = ⊥ := socle_eq_bot_of_isLeftPCIRing h hns
    -- the copy of `V` inside `R × V`
    have hinr : Function.Injective (LinearMap.inr R R V) := fun x y hxy => by
      simpa using congrArg Prod.snd hxy
    have hWsimple : IsSimpleModule R ↥(LinearMap.range (LinearMap.inr R R V)) :=
      IsSimpleModule.congr (LinearEquiv.ofInjective (LinearMap.inr R R V) hinr).symm
    have hmapsimple :
        IsSimpleModule R ↥((LinearMap.range (LinearMap.inr R R V)).map τ.toLinearMap) :=
      IsSimpleModule.congr
        (Submodule.equivMapOfInjective τ.toLinearMap τ.injective _).symm
    have hle := TauCeti.le_socle hmapsimple
    rw [← Ring.socle_eq, hsoc, le_bot_iff] at hle
    have hVnt : Nontrivial V := IsSimpleModule.nontrivial R V
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hmem : τ ((LinearMap.inr R R V) v)
        ∈ (LinearMap.range (LinearMap.inr R R V)).map τ.toLinearMap :=
      ⟨_, ⟨v, rfl⟩, rfl⟩
    rw [hle] at hmem
    have : (LinearMap.inr R R V) v = 0 := by
      have := (Submodule.mem_bot R).1 hmem
      simpa using congrArg τ.symm this
    exact hv (by simpa using congrArg Prod.snd this)
  · have hinj : Module.Injective R (R ⧸ LinearMap.ker φ) := h _ hiso
    have h2 : Module.Injective R (R × V) := injective_of_linearEquiv e hinj
    have h3 : Module.Injective R R :=
      injective_of_retract h2 (LinearMap.inl R R V) (LinearMap.fst R R V) (fun _ => rfl)
    exact hns (isSemisimpleRing_of_isLeftPCIRing_of_selfInjective h h3)

/-- **Faith's Proposition 13, case (3)**, mirrored to the left: a non-semisimple left PCI ring in
which **no nonzero left ideal is injective** is a domain.

For `b ≠ 0` the principal left ideal `R ∙ b ≅ R ⧸ l(b)` is a nonzero left ideal, hence not
injective, hence (PCI) `R ⧸ l(b) ≃ₗ R`.  Splitting that isomorphism writes `R = R ∙ c + l(b)`
with `c * u = 1`; if `l(b) ≠ ⊥` then `R ∙ c` is a *proper* left ideal, so it sits in a maximal
left ideal `m`, and `r ↦ (r * u, [r - (r * u) * c])` is a surjection `R ↠ R × (R ⧸ m)` —
impossible by `false_of_surjective_prod_of_isLeftPCIRing`. -/
theorem isDomain_of_isLeftPCIRing_of_forall_ideal_not_injective [Nontrivial R]
    (h : IsLeftPCIRing R) (hns : ¬ IsSemisimpleRing R)
    (hA : ∀ A : Ideal R, A ≠ ⊥ → ¬ Module.Injective R (↥A)) : IsDomain R := by
  have hnzd : ∀ a b : R, a * b = 0 → b ≠ 0 → a = 0 := by
    intro a b hab hb
    set g : R →ₗ[R] R := LinearMap.mulRight R b with hg
    have hbmem : b ∈ LinearMap.range g := ⟨1, by simp [hg]⟩
    have hrange : LinearMap.range g ≠ ⊥ := by
      intro hcon
      exact hb (by simpa [hcon] using hbmem)
    have hnotinj : ¬ Module.Injective R (↥(LinearMap.range g)) := hA _ hrange
    have hq : ¬ Module.Injective R (R ⧸ LinearMap.ker g) := fun hc =>
      hnotinj (injective_of_linearEquiv g.quotKerEquivRange hc)
    have hiso : Nonempty ((R ⧸ LinearMap.ker g) ≃ₗ[R] R) := by
      by_contra hcon
      exact hq (h _ hcon)
    obtain ⟨ε⟩ := hiso
    set q : R →ₗ[R] R := ε.toLinearMap ∘ₗ (LinearMap.ker g).mkQ with hqdef
    set u : R := q 1 with hudef
    have hqr : ∀ r : R, q r = r * u := by
      intro r
      have : q r = q (r • 1) := by rw [smul_eq_mul, mul_one]
      rw [this, map_smul, smul_eq_mul, hudef]
    have hqker : ∀ r : R, q r = 0 ↔ r * b = 0 := by
      intro r
      constructor
      · intro hr
        have : (LinearMap.ker g).mkQ r = 0 := by
          have := congrArg ε.symm hr
          simpa [hqdef] using this
        have := (Submodule.Quotient.mk_eq_zero _).1 this
        simpa [hg, LinearMap.mulRight_apply] using this
      · intro hr
        have hmem : r ∈ LinearMap.ker g := by simpa [hg, LinearMap.mulRight_apply] using hr
        simp [hqdef, (Submodule.Quotient.mk_eq_zero _).2 hmem]
    have hqsurj : Function.Surjective q := by
      intro y
      obtain ⟨z, hz⟩ := ε.surjective y
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.ker g) z
      exact ⟨r, hz⟩
    obtain ⟨c, hc⟩ := hqsurj 1
    have hcu : c * u = 1 := by rw [← hqr c]; exact hc
    -- if `a ≠ 0` then `l(b) ≠ ⊥`, and we derive a contradiction
    by_contra ha
    have hkerne : ∃ r : R, r * b = 0 ∧ r ≠ 0 := ⟨a, hab, ha⟩
    -- `R ∙ c` is proper
    have hcne : Ideal.span ({c} : Set R) ≠ ⊤ := by
      intro htop
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 (htop ▸ Submodule.mem_top (x := (1 : R)))
      have hut : u = t := by
        calc u = (t * c) * u := by rw [ht, one_mul]
        _ = t * (c * u) := by rw [mul_assoc]
        _ = t := by rw [hcu, mul_one]
      have huc : u * c = 1 := by rw [hut, ht]
      obtain ⟨r, hr, hr0⟩ := hkerne
      refine hr0 ?_
      have h1 : r * u = 0 := by rw [← hqr r]; exact (hqker r).2 hr
      calc r = r * (u * c) := by rw [huc, mul_one]
      _ = (r * u) * c := by rw [mul_assoc]
      _ = 0 := by rw [h1, zero_mul]
    obtain ⟨mm, hmm, hmmle⟩ := Ideal.exists_le_maximal _ hcne
    have hsimple : IsSimpleModule R (R ⧸ mm) := isSimpleModule_iff_isCoatom.mpr hmm.out
    -- the surjection `R ↠ R × (R ⧸ mm)`
    set Φ : R →ₗ[R] R × (R ⧸ mm) :=
      LinearMap.prod q (mm.mkQ ∘ₗ (LinearMap.id - (LinearMap.mulRight R c) ∘ₗ q)) with hΦ
    have hΦapp : ∀ r : R, Φ r = (q r, Submodule.Quotient.mk (r - (q r) * c)) := by
      intro r; rfl
    have hΦsurj : Function.Surjective Φ := by
      rintro ⟨y, z⟩
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective mm z
      -- `R = R ∙ c + ker q`, so `mm + ker q = ⊤`
      have hkmem : q (z - (q z) * c) = 0 := by
        have : q ((q z) * c) = q z := by
          rw [hqr, hqr, mul_assoc, hcu, mul_one]
        rw [map_sub, this, sub_self]
      refine ⟨y * c + (z - (q z) * c), ?_⟩
      have hq1 : q (y * c + (z - (q z) * c)) = y := by
        rw [map_add, hkmem, add_zero, hqr, mul_assoc, hcu, mul_one]
      rw [hΦapp, hq1]
      refine Prod.ext rfl ?_
      have : y * c + (z - (q z) * c) - y * c = z - (q z) * c := by abel
      rw [this]
      refine (Submodule.Quotient.eq mm).2 ?_
      have : z - (q z) * c - z = -((q z) * c) := by abel
      rw [this]
      exact Submodule.neg_mem _ (hmmle (Ideal.mem_span_singleton'.2 ⟨q z, rfl⟩))
    exact false_of_surjective_prod_of_isLeftPCIRing h hns Φ hΦsurj
  have : NoZeroDivisors R :=
    ⟨fun {a b} hab => by
      by_cases hb : b = 0
      · exact Or.inr hb
      · exact Or.inl (hnzd a b hab hb)⟩
  exact NoZeroDivisors.to_isDomain R

/-! ### Faith's Proposition 5: a left PCI domain is left semihereditary -/

/-- Over a **domain** a cyclic module `R ⧸ I` is isomorphic to `R` only when `I = ⊥`.

(The commutative version is `eq_bot_of_quotient_linearEquiv_self`.  Here the isomorphism gives
`c * u = 1` with `u ≠ 0`, and `I = {r | r * u = 0} = ⊥` because `R` has no zero divisors.) -/
theorem eq_bot_of_quotient_linearEquiv_self_of_isDomain [IsDomain R] {I : Ideal R}
    (e : (R ⧸ I) ≃ₗ[R] R) : I = ⊥ := by
  refine (Submodule.eq_bot_iff I).mpr fun x hx => ?_
  set u : R := e (Submodule.Quotient.mk 1) with hu
  have hq : ∀ r : R, e (Submodule.Quotient.mk r) = r * u := by
    intro r
    have hr : (Submodule.Quotient.mk r : R ⧸ I) = r • (Submodule.Quotient.mk 1 : R ⧸ I) := by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    rw [hr, map_smul, smul_eq_mul, hu]
  have hune : u ≠ 0 := by
    intro h0
    obtain ⟨y, hy⟩ := e.surjective 1
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective I y
    rw [hq r, h0, mul_zero] at hy
    exact one_ne_zero hy.symm
  have hxu : x * u = 0 := by
    rw [← hq x, (Submodule.Quotient.mk_eq_zero I).2 hx, map_zero]
  exact (mul_eq_zero.1 hxu).resolve_right hune

/-- In a left PCI **domain** `R ⧸ I` is injective for every nonzero left ideal `I`. -/
theorem injective_quotient_of_ne_bot_of_isDomain (h : IsLeftPCIRing R) [IsDomain R] {I : Ideal R}
    (hI : I ≠ ⊥) : Module.Injective R (R ⧸ I) :=
  h I fun he => hI (eq_bot_of_quotient_linearEquiv_self_of_isDomain he.some)

/-- The inductive step of **Faith's Proposition 5**: adjoining one generator to a projective left
ideal of a left PCI domain keeps it projective. -/
theorem projective_sup_span_singleton_of_isLeftPCIRing_of_isDomain (h : IsLeftPCIRing R)
    [IsDomain R] {P : Ideal R} (hP : Module.Projective R ↥P) (a : R) :
    Module.Projective R ↥(P ⊔ Ideal.span ({a} : Set R)) := by
  classical
  have hPinst : Module.Projective R ↥P := hP
  set C : Ideal R := P ⊔ Ideal.span ({a} : Set R) with hC
  -- `ψ : R ↠ C / P`, `ψ r = [r * a]`
  set ψ : R →ₗ[R] R ⧸ P := P.mkQ ∘ₗ LinearMap.mulRight R a with hψ
  set J : Ideal R := LinearMap.ker ψ with hJ
  by_cases hcase : Nonempty ((R ⧸ J) ≃ₗ[R] R)
  · -- `J = ⊥`: the sum is direct
    have hJbot : J = ⊥ := eq_bot_of_quotient_linearEquiv_self_of_isDomain hcase.some
    have hdisj : P ⊓ Ideal.span ({a} : Set R) = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 ?_
      rintro x ⟨hxP, hxa⟩
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hxa
      have : r ∈ J := by
        simp only [hJ, LinearMap.mem_ker, hψ, LinearMap.comp_apply, LinearMap.mulRight_apply,
          Submodule.mkQ_apply]
        exact (Submodule.Quotient.mk_eq_zero P).2 hxP
      rw [hJbot, Submodule.mem_bot] at this
      rw [this, zero_mul]
    -- `R ∙ a` is projective (`≅ R` or `⊥`)
    have hspan : Module.Projective R ↥(Ideal.span ({a} : Set R)) := by
      rcases eq_or_ne a 0 with rfl | ha
      · have : Ideal.span ({(0 : R)} : Set R) = ⊥ := by simp
        rw [this]
        exact Module.Projective.of_split (M := R) 0 0 (by ext x)
      · have hinj : Function.Injective (LinearMap.mulRight R a : R →ₗ[R] R) := by
          intro x y hxy
          have : (x - y) * a = 0 := by
            simp only [LinearMap.mulRight_apply] at hxy
            rw [sub_mul, hxy, sub_self]
          have := (mul_eq_zero.1 this).resolve_right ha
          exact sub_eq_zero.1 this
        have hrange : LinearMap.range (LinearMap.mulRight R a : R →ₗ[R] R)
            = Ideal.span ({a} : Set R) := by
          ext x
          simp [Ideal.mem_span_singleton', eq_comm]
        exact Module.Projective.of_equiv
          ((LinearEquiv.ofInjective _ hinj).trans (LinearEquiv.ofEq _ _ hrange))
    -- `C ≅ P × R ∙ a`
    have hle₁ : P ≤ C := le_sup_left
    have hle₂ : Ideal.span ({a} : Set R) ≤ C := le_sup_right
    set L : ↥P × ↥(Ideal.span ({a} : Set R)) →ₗ[R] ↥C :=
      LinearMap.coprod (Submodule.inclusion hle₁) (Submodule.inclusion hle₂) with hL
    have hLbij : Function.Bijective L := by
      constructor
      · rintro ⟨⟨p, hp⟩, ⟨y, hy⟩⟩ ⟨⟨p', hp'⟩, ⟨y', hy'⟩⟩ hEq
        have hEq' : p + y = p' + y' := congrArg Subtype.val hEq
        have hmem : p - p' ∈ P ⊓ Ideal.span ({a} : Set R) := by
          refine ⟨P.sub_mem hp hp', ?_⟩
          have hpp : p - p' = y' - y := by
            rw [sub_eq_sub_iff_add_eq_add, hEq']; exact add_comm _ _
          rw [hpp]
          exact Submodule.sub_mem _ hy' hy
        rw [hdisj, Submodule.mem_bot, sub_eq_zero] at hmem
        subst hmem
        have hyy : y = y' := add_left_cancel hEq'
        subst hyy
        rfl
      · rintro ⟨x, hx⟩
        rw [hC, Submodule.mem_sup] at hx
        obtain ⟨p, hp, y, hy, rfl⟩ := hx
        exact ⟨(⟨p, hp⟩, ⟨y, hy⟩), rfl⟩
    exact Module.Projective.of_equiv (LinearEquiv.ofBijective L hLbij)
  · -- `C / P` is injective, hence a direct summand of `R / P`
    have hJinj : Module.Injective R (R ⧸ J) := h J hcase
    have hWinj : Module.Injective R ↥(LinearMap.range ψ) :=
      injective_of_linearEquiv ψ.quotKerEquivRange hJinj
    obtain ⟨W', hW'⟩ := exists_isCompl_of_injective hWinj
    set D : Ideal R := Submodule.comap P.mkQ W' with hD
    have hrangeψ : ∀ x : R ⧸ P, x ∈ LinearMap.range ψ ↔ ∃ c ∈ C, P.mkQ c = x := by
      intro x
      constructor
      · rintro ⟨r, rfl⟩
        refine ⟨r * a, ?_, rfl⟩
        rw [hC]
        exact Submodule.mem_sup_right (Ideal.mem_span_singleton'.2 ⟨r, rfl⟩)
      · rintro ⟨c, hc, rfl⟩
        rw [hC, Submodule.mem_sup] at hc
        obtain ⟨p, hp, y, hy, rfl⟩ := hc
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hy
        refine ⟨r, ?_⟩
        simp only [hψ, LinearMap.comp_apply, LinearMap.mulRight_apply, Submodule.mkQ_apply]
        refine (Submodule.Quotient.eq P).2 ?_
        have : r * a - (p + r * a) = -p := by abel
        rw [this]
        exact Submodule.neg_mem _ hp
    have hPD : P ≤ D := by
      intro x hx
      simp only [hD, Submodule.mem_comap, Submodule.mkQ_apply]
      rw [(Submodule.Quotient.mk_eq_zero P).2 hx]
      exact Submodule.zero_mem _
    have hPC : P ≤ C := le_sup_left
    have hsup : C ⊔ D = ⊤ := by
      refine eq_top_iff.2 fun r _ => ?_
      have : P.mkQ r ∈ LinearMap.range ψ ⊔ W' := by rw [hW'.sup_eq_top]; trivial
      rw [Submodule.mem_sup] at this
      obtain ⟨w, hw, w', hw', hww⟩ := this
      obtain ⟨c, hc, rfl⟩ := (hrangeψ w).1 hw
      have hrc : r - c ∈ D := by
        simp only [hD, Submodule.mem_comap, Submodule.mkQ_apply]
        have : (Submodule.Quotient.mk (r - c) : R ⧸ P) = P.mkQ r - P.mkQ c := by
          simp [Submodule.mkQ_apply, Submodule.Quotient.mk_sub]
        rw [this, ← hww]
        simpa using hw'
      have hrr : r = c + (r - c) := by abel
      rw [hrr]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hc) (Submodule.mem_sup_right hrc)
    have hinf : C ⊓ D = P := by
      refine le_antisymm ?_ (le_inf hPC hPD)
      rintro x ⟨hxC, hxD⟩
      have hw : P.mkQ x ∈ LinearMap.range ψ := (hrangeψ _).2 ⟨x, hxC, rfl⟩
      have hw' : P.mkQ x ∈ W' := hxD
      have : P.mkQ x = 0 := by
        have := hW'.inf_eq_bot
        have hmem : P.mkQ x ∈ LinearMap.range ψ ⊓ W' := ⟨hw, hw'⟩
        rw [this, Submodule.mem_bot] at hmem
        exact hmem
      exact (Submodule.Quotient.mk_eq_zero P).1 this
    -- `θ : C × D ↠ R`, `(c, d) ↦ c - d`, with kernel `≅ P`
    set θ : ↥C × ↥D →ₗ[R] R := LinearMap.coprod C.subtype (-D.subtype) with hθ
    have hθapp : ∀ z : ↥C × ↥D, θ z = (z.1 : R) - (z.2 : R) := by
      intro z; simp [hθ, sub_eq_add_neg]
    obtain ⟨z₀, hz₀⟩ : ∃ z : ↥C × ↥D, θ z = 1 := by
      have : (1 : R) ∈ C ⊔ D := by rw [hsup]; trivial
      rw [Submodule.mem_sup] at this
      obtain ⟨c, hc, d, hd, hcd⟩ := this
      exact ⟨(⟨c, hc⟩, ⟨-d, Submodule.neg_mem _ hd⟩), by rw [hθapp]; simpa using hcd⟩
    set sec : R →ₗ[R] ↥C × ↥D := LinearMap.toSpanSingleton R _ z₀ with hsec
    have hsplit : ∀ r : R, θ (sec r) = r := by
      intro r
      simp only [hsec, LinearMap.toSpanSingleton_apply, map_smul, hz₀, smul_eq_mul, mul_one]
    have hsecinj : Function.Injective sec := by
      intro x y hxy
      have := congrArg θ hxy
      rwa [hsplit, hsplit] at this
    have hcompl : IsCompl (LinearMap.range sec) (LinearMap.ker θ) := by
      constructor
      · rw [disjoint_iff, Submodule.eq_bot_iff]
        rintro x ⟨⟨r, rfl⟩, hx2⟩
        have : r = 0 := by
          have := (LinearMap.mem_ker.1 hx2)
          rwa [hsplit] at this
        rw [this, map_zero]
      · rw [codisjoint_iff, eq_top_iff]
        intro x _
        have hx : x = sec (θ x) + (x - sec (θ x)) := by abel
        rw [hx]
        refine Submodule.add_mem _ (Submodule.mem_sup_left ⟨θ x, rfl⟩)
          (Submodule.mem_sup_right ?_)
        rw [LinearMap.mem_ker, map_sub, hsplit]
        exact sub_self _
    have hkerP : ↥(LinearMap.ker θ) ≃ₗ[R] ↥P := by
      refine LinearEquiv.ofBijective
        (LinearMap.codRestrict P ((C.subtype).comp (LinearMap.fst R ↥C ↥D) ∘ₗ
          (LinearMap.ker θ).subtype) ?_) ?_
      · rintro ⟨⟨c, d⟩, hcd⟩
        have h1 : (c : R) - (d : R) = 0 := by
          have := LinearMap.mem_ker.1 hcd
          rwa [hθapp] at this
        have hcd' : (c : R) = (d : R) := sub_eq_zero.1 h1
        have : (c : R) ∈ C ⊓ D := ⟨c.property, hcd' ▸ d.property⟩
        rw [hinf] at this
        exact this
      constructor
      · rintro ⟨⟨c, d⟩, hcd⟩ ⟨⟨c', d'⟩, hcd'⟩ hEq
        have h1 : (c : R) - (d : R) = 0 := by
          have := LinearMap.mem_ker.1 hcd; rwa [hθapp] at this
        have h2 : (c' : R) - (d' : R) = 0 := by
          have := LinearMap.mem_ker.1 hcd'; rwa [hθapp] at this
        have hcc : (c : R) = (c' : R) := by
          have hval := congrArg Subtype.val hEq
          simpa [LinearMap.codRestrict] using hval
        have : c = c' := Subtype.ext hcc
        subst this
        have hdd : d = d' := Subtype.ext (by
          rw [← sub_eq_zero.1 h1, ← sub_eq_zero.1 h2, hcc])
        subst hdd
        rfl
      · rintro ⟨p, hp⟩
        refine ⟨⟨(⟨p, hPC hp⟩, ⟨p, hPD hp⟩), ?_⟩, rfl⟩
        rw [LinearMap.mem_ker, hθapp]
        exact sub_self _
    have hprodproj : Module.Projective R (↥C × ↥D) := by
      have e₁ : (↥(LinearMap.range sec) × ↥(LinearMap.ker θ)) ≃ₗ[R] (↥C × ↥D) :=
        Submodule.prodEquivOfIsCompl _ _ hcompl
      have e₂ : (R × ↥P) ≃ₗ[R] (↥(LinearMap.range sec) × ↥(LinearMap.ker θ)) :=
        LinearEquiv.prodCongr (LinearEquiv.ofInjective sec hsecinj) hkerP.symm
      exact Module.Projective.of_equiv (e₂.trans e₁)
    exact Module.Projective.of_split (M := ↥C × ↥D) (LinearMap.inl R _ _) (LinearMap.fst R _ _)
      (by ext x; rfl)

/-- **Faith's Proposition 5**, mirrored to the left (Faith, *When are proper cyclics injective?*,
Pacific J. Math. **45** (1973), Proposition 5): a **left PCI domain is left semihereditary**, i.e.
every finitely generated left ideal is projective. -/
theorem projective_of_fg_of_isLeftPCIRing_of_isDomain (h : IsLeftPCIRing R) [IsDomain R]
    {I : Ideal R} (hI : I.FG) : Module.Projective R ↥I := by
  classical
  obtain ⟨s, rfl⟩ := hI
  induction s using Finset.induction_on with
  | empty =>
      have : Ideal.span ((↑(∅ : Finset R)) : Set R) = ⊥ := by simp
      rw [this]
      exact Module.Projective.of_split (M := R) 0 0 (by ext x)
  | insert a s _ ih =>
      have hstep : Ideal.span ((↑(insert a s) : Set R))
          = Ideal.span ((↑s : Set R)) ⊔ Ideal.span ({a} : Set R) := by
        rw [Finset.coe_insert, Set.insert_eq, Ideal.span_union]
        exact sup_comm _ _
      rw [hstep]
      exact projective_sup_span_singleton_of_isLeftPCIRing_of_isDomain h ih a


end FaithProp13

/-! ### Damiano's theorem, via Osofsky–Smith instead of Damiano's own count

R. F. Damiano, *A right PCI ring is right Noetherian*, Proc. Amer. Math. Soc. **77** (1979) 11–14,
proves that every proper finitely presented cyclic module over a right PCI ring is semisimple by
showing (his Proposition) that the endomorphism ring of such a module carries no infinite
orthogonal family of idempotents — an almost-disjoint-family count modelled on Osofsky's theorem —
and then quoting Cozzens–Faith, *Simple Noetherian Rings*, 6.17/6.20 to turn that into an
indecomposable decomposition by simples.

The route taken here replaces all three of those inputs by the **Osofsky–Smith theorem**, whose
Step 2 is already formalized in `DartLean/Slop/Injectivity/OsofskySmith.lean`.  Osofsky–Smith, *J.
    Algebra*
**139** (1991) 342–354, Theorem 1 says: *a cyclic module all of whose cyclic subfactors are CS is
a finite direct sum of uniform modules.*  Over a left PCI **domain** every proper cyclic module is
injective, hence CS, so `M = R ⧸ I` (`I ≠ ⊥`) qualifies — **provided every cyclic submodule of `M`
is again a proper cyclic**, i.e. provided no element of `M` has zero annihilator.  That proviso is
exactly the **left Ore condition** (Faith's Theorem 17).  That proviso is *removed* at the end of
this section: `hasFiniteUniformDimension_of_quotient_injective` isolates the little that the
Osofsky–Smith argument really needs from submodules, and
`hasFiniteUniformDimension_quotient_of_isLeftPCIRing` supplies it for every `R ⧸ I` with `I ≠ ⊥`
over a left PCI domain, which is what proves the Ore condition
(`Damiano.isEssential_of_ne_bot_of_isLeftPCIRing_of_isDomain`).

Everything in this section runs off `IsProperCyclicModule R M` — "`M` is cyclic and every element
of `M` has a nonzero annihilator" — which is closed under quotients and which
`R ⧸ I` satisfies as soon as `R` is a left Ore domain and `I ≠ ⊥`.  The chain is:

1. `injective_span_singleton_of_isProperCyclicModule` — cyclic submodules are injective;
2. `injective_of_fg_of_isProperCyclicModule` — hence, by the modular law, so are the finitely
   generated ones;
3. `hasFiniteUniformDimension_of_isProperCyclicModule` — Osofsky–Smith Step 2, fed by the
   paper's Step 1 (maximal submodules `Lⱼ ⊂ Nⱼ` of an infinite independent family of cyclics, and
   the simple submodules `(Nⱼ + L)/L` of `M ⧸ L`);
4. `isSimpleModule_of_isUniformSubmodule` — a uniform submodule is generated by any of its nonzero
   elements, because that generator is injective, hence a summand, hence everything;
5. `isSemisimpleModule_of_isProperCyclicModule` — an essential finite sum of uniforms is therefore
   an essential finitely generated, hence injective, hence complemented submodule: it is `⊤`.
-/

section OsofskySmithPCI

variable {R : Type u} [Ring R] {M : Type u} [AddCommGroup M] [Module R M]

/-- `M` is a **proper cyclic** `R`-module: it is cyclic, and every element of `M` has a nonzero
annihilator (so that every cyclic submodule of `M` is a *proper* cyclic module, not a copy of
`R`).  For `M = R ⧸ I` with `I ≠ ⊥` over a domain this is precisely the left Ore condition. -/
def IsProperCyclicModule (R : Type u) [Ring R] (M : Type u) [AddCommGroup M] [Module R M] :
    Prop :=
  (⊤ : Submodule R M).IsPrincipal ∧ ∀ v : M, LinearMap.ker (LinearMap.toSpanSingleton R M v) ≠ ⊥

theorem IsProperCyclicModule.isPrincipal (hM : IsProperCyclicModule R M) :
    (⊤ : Submodule R M).IsPrincipal := hM.1

theorem IsProperCyclicModule.ann (hM : IsProperCyclicModule R M) (v : M) :
    LinearMap.ker (LinearMap.toSpanSingleton R M v) ≠ ⊥ := hM.2 v

/-- The range of `r ↦ r • v` is `R ∙ v`. -/
theorem range_toSpanSingleton (v : M) :
    LinearMap.range (LinearMap.toSpanSingleton R M v) = Submodule.span R ({v} : Set M) := by
  ext x
  simp [Submodule.mem_span_singleton, eq_comm, LinearMap.toSpanSingleton_apply]

/-- **Every cyclic submodule of a proper cyclic module over a left PCI domain is injective.** -/
theorem injective_span_singleton_of_isProperCyclicModule (h : IsLeftPCIRing R) [IsDomain R]
    (hM : IsProperCyclicModule R M) (v : M) :
    Module.Injective R ↥(Submodule.span R ({v} : Set M)) :=
  injective_of_linearEquiv
    ((LinearMap.quotKerEquivRange (LinearMap.toSpanSingleton R M v)).trans
      (LinearEquiv.ofEq _ _ (range_toSpanSingleton v)))
    (injective_quotient_of_ne_bot_of_isDomain h (hM.ann v))

/-- A proper cyclic module is itself injective. -/
theorem injective_of_isProperCyclicModule (h : IsLeftPCIRing R) [IsDomain R]
    (hM : IsProperCyclicModule R M) : Module.Injective R M := by
  obtain ⟨x, hx⟩ := hM.isPrincipal
  exact injective_of_linearEquiv
    ((LinearEquiv.ofEq _ _ hx.symm).trans Submodule.topEquiv)
    (injective_span_singleton_of_isProperCyclicModule h hM x)

/-- Being a proper cyclic module passes to quotients. -/
theorem IsProperCyclicModule.quotient (hM : IsProperCyclicModule R M) (N : Submodule R M) :
    IsProperCyclicModule R (M ⧸ N) := by
  refine ⟨isPrincipal_top_quotient hM.isPrincipal N, fun v => ?_⟩
  obtain ⟨w, rfl⟩ := N.mkQ_surjective v
  intro hcon
  refine hM.ann w ?_
  refine (Submodule.eq_bot_iff _).2 fun r hr => ?_
  refine (Submodule.eq_bot_iff _).1 hcon r ?_
  simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at hr ⊢
  rw [← map_smul, hr, map_zero]

/-- **The sup of two disjoint injective submodules is injective.** -/
theorem injective_sup_of_disjoint {A B : Submodule R M} (hA : Module.Injective R ↥A)
    (hB : Module.Injective R ↥B) (hd : Disjoint A B) : Module.Injective R ↥(A ⊔ B) := by
  have hAP : A ≤ A ⊔ B := le_sup_left
  have hBP : B ≤ A ⊔ B := le_sup_right
  have hAi : Module.Injective R ↥(Submodule.comap (A ⊔ B).subtype A) :=
    injective_of_linearEquiv (Submodule.comapSubtypeEquivOfLe hAP).symm hA
  have hBi : Module.Injective R ↥(Submodule.comap (A ⊔ B).subtype B) :=
    injective_of_linearEquiv (Submodule.comapSubtypeEquivOfLe hBP).symm hB
  refine injective_of_isCompl_of_injective ?_ hAi hBi
  constructor
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro ⟨x, hx⟩ ⟨h1, h2⟩
    have hxb : x ∈ A ⊓ B := ⟨h1, h2⟩
    rw [disjoint_iff.mp hd, Submodule.mem_bot] at hxb
    exact Subtype.ext hxb
  · rw [codisjoint_iff, eq_top_iff]
    rintro ⟨x, hx⟩ -
    rw [Submodule.mem_sup] at hx
    obtain ⟨y, hy, z, hz, hyz⟩ := hx
    have hyP : y ∈ A ⊔ B := hAP hy
    have hzP : z ∈ A ⊔ B := hBP hz
    have hsplit : (⟨x, ‹x ∈ A ⊔ B›⟩ : ↥(A ⊔ B)) = ⟨y, hyP⟩ + ⟨z, hzP⟩ := by
      apply Subtype.ext; simpa using hyz.symm
    rw [hsplit]
    exact Submodule.add_mem_sup (by exact hy) (by exact hz)

/-- **Every finitely generated submodule of a proper cyclic module is injective.**

Faith's induction (*When are proper cyclics injective?*, Pacific J. Math. **45** (1973), proof of
Proposition 16A): adjoining one generator to an injective submodule `V` splits off, by the modular
law, as `V ⊕ R ∙ a₂` where `a₂` is the component of the new generator in a fixed complement of
`V`. -/
theorem injective_of_fg_of_isProperCyclicModule (h : IsLeftPCIRing R) [IsDomain R]
    (hM : IsProperCyclicModule R M) {W : Submodule R M} (hW : W.FG) :
    Module.Injective R ↥W := by
  classical
  obtain ⟨s, rfl⟩ := hW
  induction s using Finset.induction with
  | empty =>
      have h0 := injective_span_singleton_of_isProperCyclicModule h hM (0 : M)
      rw [Submodule.span_zero_singleton] at h0
      rw [Finset.coe_empty, Submodule.span_empty]
      exact h0
  | insert a t _ ih =>
      rw [Finset.coe_insert, Submodule.span_insert]
      set V : Submodule R M := Submodule.span R (↑t : Set M) with hV
      obtain ⟨V', hV'⟩ := exists_isCompl_of_injective ih
      have hmem : a ∈ V ⊔ V' := by rw [hV'.sup_eq_top]; trivial
      obtain ⟨a₁, ha₁, a₂, ha₂, ha⟩ := Submodule.mem_sup.mp hmem
      have hkey : Submodule.span R ({a} : Set M) ⊔ V
          = V ⊔ Submodule.span R ({a₂} : Set M) := by
        refine le_antisymm (sup_le ?_ le_sup_left) (sup_le le_sup_right ?_)
        · rw [Submodule.span_le, Set.singleton_subset_iff, ← ha]
          exact Submodule.add_mem _ (Submodule.mem_sup_left ha₁)
            (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        · rw [Submodule.span_le, Set.singleton_subset_iff]
          have : a₂ = a - a₁ := by rw [← ha]; abel
          rw [this]
          exact Submodule.sub_mem _
            (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
            (Submodule.mem_sup_right ha₁)
      rw [hkey]
      refine injective_sup_of_disjoint ih
        (injective_span_singleton_of_isProperCyclicModule h hM a₂) ?_
      refine hV'.disjoint.mono_right ?_
      rw [Submodule.span_le, Set.singleton_subset_iff]
      exact ha₂

/-- **A uniform submodule of a proper cyclic module is simple.**

Any nonzero `v` in a uniform `U` generates a submodule that is essential in `U` and injective,
hence a direct summand of `M`; an essential summand of `U` is `U`. -/
theorem isSimpleModule_of_isUniformSubmodule (h : IsLeftPCIRing R) [IsDomain R]
    (hM : IsProperCyclicModule R M) {U : Submodule R M} (hU : IsUniformSubmodule U) :
    IsSimpleModule R ↥U := by
  have key : ∀ v ∈ U, v ≠ 0 → Submodule.span R ({v} : Set M) = U := by
    intro v hv hv0
    have hle : Submodule.span R ({v} : Set M) ≤ U := by
      rw [Submodule.span_le, Set.singleton_subset_iff]; exact hv
    have hne : Submodule.span R ({v} : Set M) ≠ ⊥ := by
      simpa [Submodule.span_singleton_eq_bot] using hv0
    obtain ⟨C, hC⟩ :=
      exists_isCompl_of_injective (injective_span_singleton_of_isProperCyclicModule h hM v)
    have hmod : Submodule.span R ({v} : Set M) ⊔ C ⊓ U = U := by
      rw [← sup_inf_assoc_of_le C hle, hC.sup_eq_top, top_inf_eq]
    have hCU : C ⊓ U = ⊥ := by
      by_contra hcon
      refine hU.2 (Submodule.span R ({v} : Set M)) (C ⊓ U) hle inf_le_right hne hcon ?_
      refine le_bot_iff.mp ?_
      refine le_trans (inf_le_inf_left _ inf_le_left) ?_
      exact le_of_eq (disjoint_iff.mp hC.disjoint)
    rw [hCU, sup_bot_eq] at hmod
    exact hmod
  rw [isSimpleModule_iff_isAtom]
  refine ⟨hU.1, fun W hW => ?_⟩
  by_contra hW0
  obtain ⟨v, hvW, hv0⟩ := (Submodule.ne_bot_iff W).mp hW0
  exact absurd (le_antisymm hW.le (key v (hW.le hvW) hv0 ▸
    (by rw [Submodule.span_le, Set.singleton_subset_iff]; exact hvW))) hW.ne


/-- A submodule that is simple as a module is finitely generated (indeed principal). -/
theorem fg_of_isSimpleModule_coe {U : Submodule R M} (hU : IsSimpleModule R ↥U) : U.FG := by
  rw [isSimpleModule_iff_isAtom] at hU
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff U).mp hU.1
  have hle : Submodule.span R ({u} : Set M) ≤ U := by
    rw [Submodule.span_le, Set.singleton_subset_iff]; exact hu
  have hne : Submodule.span R ({u} : Set M) ≠ ⊥ := by
    simpa [Submodule.span_singleton_eq_bot] using hu0
  have heq : Submodule.span R ({u} : Set M) = U := by
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact absurd (hU.2 _ hlt) hne
    · exact heq
  exact ⟨{u}, by simpa using heq⟩

/-- A simple submodule is principal (generated by any of its nonzero elements). -/
theorem isPrincipal_of_isSimpleModule_coe {U : Submodule R M} (hU : IsSimpleModule R ↥U) :
    U.IsPrincipal := by
  rw [isSimpleModule_iff_isAtom] at hU
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff U).mp hU.1
  have hle : Submodule.span R ({u} : Set M) ≤ U := by
    rw [Submodule.span_le, Set.singleton_subset_iff]; exact hu
  have hne : Submodule.span R ({u} : Set M) ≠ ⊥ := by
    simpa [Submodule.span_singleton_eq_bot] using hu0
  refine ⟨u, ?_⟩
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact absurd (hU.2 _ hlt) hne
  · exact heq.symm

/-- The zero module is injective. -/
theorem injective_of_subsingleton (A : Type u) [AddCommGroup A] [Module R A] [Subsingleton A] :
    Module.Injective R A := by
  constructor
  intro X Y _ _ _ _ _ _ _
  exact ⟨0, fun _ => Subsingleton.elim _ _⟩

/-- **`(M ⧸ N) ⧸ P` is a quotient of `M`**, namely `M ⧸ (P.comap N.mkQ)`. -/
noncomputable def quotientQuotientEquiv (N : Submodule R M) (P : Submodule R (M ⧸ N)) :
    ((M ⧸ N) ⧸ P) ≃ₗ[R] (M ⧸ Submodule.comap N.mkQ P) := by
  have hle : N ≤ Submodule.comap N.mkQ P := by
    intro x hx
    have : N.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero N).2 hx
    simp [Submodule.mem_comap, this]
  refine (Submodule.quotEquivOfEq P (Submodule.map N.mkQ (Submodule.comap N.mkQ P)) ?_).trans
    (Submodule.quotientQuotientEquivQuotient N (Submodule.comap N.mkQ P) hle)
  exact (Submodule.map_comap_eq_of_surjective N.mkQ_surjective P).symm

/-- If every quotient of `M` is injective then so is every quotient of every quotient. -/
theorem injective_quotient_quotient
    (hquot : ∀ N : Submodule R M, Module.Injective R (M ⧸ N))
    (N : Submodule R M) (P : Submodule R (M ⧸ N)) : Module.Injective R ((M ⧸ N) ⧸ P) :=
  injective_of_linearEquiv (quotientQuotientEquiv N P).symm (hquot _)

/-- **Osofsky–Smith's Theorem 1, Steps 1 + 2**, in the generality that the PCI application needs:
a **cyclic** module all of whose **quotients are injective**, whose simple subquotients are
injective, and whose *cyclic subquotients containing a simple submodule* are injective, has
**finite uniform dimension**.

Step 1 (the first half of this proof) is unconditional module theory: an infinite independent
family of nonzero submodules is shrunk to cyclic submodules `Nⱼ = R ∙ vⱼ`, a maximal submodule
`Lⱼ ⊂ Nⱼ` is chosen inside each (pull back a maximal left ideal `𝔪ⱼ ⊇ Ann vⱼ`), and in `M ⧸ L`,
`L = ⨆ⱼ Lⱼ`, the images `S'ⱼ = (Nⱼ + L)/L ≅ R ⧸ 𝔪ⱼ` are an independent family of **simple**
submodules.  Their finite partial sums are then injective — being finite *direct* sums of the
injective simples `S'ⱼ` — hence direct summands, which is the input of `osofskySmith_stepTwo`.

Note how little injectivity is needed for submodules: only for the one cyclic submodule that Step 2
manufactures, and only in the presence of a simple submodule of it.  Over a left PCI domain that
hypothesis is free, while "every cyclic submodule is injective" is exactly the left Ore condition —
which is why this version, unlike `hasFiniteUniformDimension_of_isProperCyclicModule`, applies to
`R ⧸ I` for *every* nonzero left ideal `I`. -/
theorem hasFiniteUniformDimension_of_quotient_injective
    (hcyc : (⊤ : Submodule R M).IsPrincipal)
    (hquot : ∀ N : Submodule R M, Module.Injective R (M ⧸ N))
    (hsimp : ∀ (N : Submodule R M) (U : Submodule R (M ⧸ N)), IsSimpleModule R ↥U →
      Module.Injective R ↥U)
    (hsub : ∀ (N : Submodule R M) (A U : Submodule R (M ⧸ N)), A.IsPrincipal → U ≤ A →
      IsSimpleModule R ↥U → Module.Injective R ↥A) :
    HasFiniteUniformDimension R M := by
  classical
  rintro ⟨f, hf0, hfindep⟩
  choose v hv hv0 using fun n => (Submodule.ne_bot_iff (f n)).mp (hf0 n)
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → (R →ₗ[R] M), ∀ n, φ n = LinearMap.toSpanSingleton R M (v n) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ → Submodule R M, ∀ n, N n = Submodule.span R ({v n} : Set M) :=
    ⟨_, fun _ => rfl⟩
  have hNrange : ∀ n, LinearMap.range (φ n) = N n := by
    intro n; rw [hφ, hNdef]; exact range_toSpanSingleton (v n)
  have hNle : ∀ n, N n ≤ f n := by
    intro n; rw [hNdef, Submodule.span_le, Set.singleton_subset_iff]; exact hv n
  have hNindep : iSupIndep N := hfindep.mono hNle
  have hN0 : ∀ n, N n ≠ ⊥ := by
    intro n; rw [hNdef]; simpa [Submodule.span_singleton_eq_bot] using hv0 n
  have hkerne : ∀ n, LinearMap.ker (φ n) ≠ ⊤ := by
    intro n hcon
    refine hv0 n ?_
    have h1 : (1 : R) ∈ LinearMap.ker (φ n) := hcon ▸ Submodule.mem_top
    simpa [hφ, LinearMap.toSpanSingleton_apply] using h1
  choose 𝔪 h𝔪max h𝔪le using fun n => Ideal.exists_le_maximal (LinearMap.ker (φ n)) (hkerne n)
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ → Submodule R M, ∀ n, L n = Submodule.map (φ n) (𝔪 n) :=
    ⟨_, fun _ => rfl⟩
  have hLN : ∀ n, L n ≤ N n := by
    intro n
    have hle : Submodule.map (φ n) (𝔪 n) ≤ Submodule.map (φ n) ⊤ := Submodule.map_mono le_top
    rw [Submodule.map_top, hNrange n] at hle
    rw [hLdef]; exact hle
  have hLneN : ∀ n, L n ≠ N n := by
    intro n hcon
    have hmem : v n ∈ L n := by
      rw [hcon, hNdef]; exact Submodule.mem_span_singleton_self _
    rw [hLdef] at hmem
    obtain ⟨m, hm, hmv⟩ := hmem
    have h1 : (1 : R) - m ∈ LinearMap.ker (φ n) := by
      simp only [LinearMap.mem_ker, hφ, LinearMap.toSpanSingleton_apply, sub_smul, one_smul]
      rw [hφ, LinearMap.toSpanSingleton_apply] at hmv
      rw [hmv, sub_self]
    have hone : (1 : R) ∈ 𝔪 n := by
      have := (𝔪 n).add_mem (h𝔪le n h1) hm
      simpa using this
    exact (h𝔪max n).ne_top ((Ideal.eq_top_iff_one _).mpr hone)
  obtain ⟨Ltot, hLtot⟩ : ∃ Ltot : Submodule R M, Ltot = ⨆ n, L n := ⟨_, rfl⟩
  have hLle : ∀ n, L n ≤ Ltot := by intro n; rw [hLtot]; exact le_iSup L n
  have hX : ∀ n, Ltot ≤ L n ⊔ ⨆ k, ⨆ _ : k ≠ n, N k := by
    intro n
    rw [hLtot]
    refine iSup_le fun k => ?_
    rcases eq_or_ne k n with rfl | hkn
    · exact le_sup_left
    · exact le_sup_of_le_right ((hLN k).trans (le_iSup₂_of_le k hkn le_rfl))
  have hNinf2 : ∀ n, N n ⊓ (L n ⊔ ⨆ k, ⨆ _ : k ≠ n, N k) = L n := by
    intro n
    calc N n ⊓ (L n ⊔ ⨆ k, ⨆ _ : k ≠ n, N k)
        = (L n ⊔ ⨆ k, ⨆ _ : k ≠ n, N k) ⊓ N n := inf_comm _ _
      _ = L n ⊔ (⨆ k, ⨆ _ : k ≠ n, N k) ⊓ N n := sup_inf_assoc_of_le _ (hLN n)
      _ = L n := by
          rw [inf_comm, disjoint_iff.mp (hNindep n), sup_bot_eq]
  have hNinf : ∀ n, N n ⊓ Ltot = L n := by
    intro n
    refine le_antisymm ?_ (le_inf (hLN n) (hLle n))
    rw [← hNinf2 n]
    exact inf_le_inf_left _ (hX n)
  -- the quotient module and its simple submodules
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℕ → (R →ₗ[R] M ⧸ Ltot), ∀ n, ψ n = Ltot.mkQ ∘ₗ φ n := ⟨_, fun _ => rfl⟩
  obtain ⟨S', hS'⟩ : ∃ S' : ℕ → Submodule R (M ⧸ Ltot),
      ∀ n, S' n = Submodule.map Ltot.mkQ (N n) := ⟨_, fun _ => rfl⟩
  have hψrange : ∀ n, LinearMap.range (ψ n) = S' n := by
    intro n; rw [hψ, LinearMap.range_comp, hNrange n, hS']
  have hmkle : ∀ n, 𝔪 n ≤ LinearMap.ker (ψ n) := by
    intro n r hr
    simp only [hψ, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hLle n (by rw [hLdef]; exact ⟨r, hr, rfl⟩)
  have hker : ∀ n, LinearMap.ker (ψ n) = 𝔪 n := by
    intro n
    rcases eq_or_lt_of_le (hmkle n) with heq | hlt
    · exact heq.symm
    · exfalso
      have htop := (h𝔪max n).out.2 _ hlt
      have hzero : ψ n = 0 := LinearMap.ker_eq_top.mp htop
      have hbot : S' n = ⊥ := by rw [← hψrange n, hzero, LinearMap.range_zero]
      have hle : N n ≤ Ltot := by
        intro y hy
        have hmem : Ltot.mkQ y ∈ S' n := by rw [hS']; exact ⟨y, hy, rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        exact (Submodule.Quotient.mk_eq_zero Ltot).mp hmem
      refine hLneN n ?_
      rw [← hNinf n, inf_eq_left.mpr hle]
  have hsimple : ∀ n, IsSimpleModule R ↥(S' n) := by
    intro n
    have : IsSimpleModule R (R ⧸ 𝔪 n) := isSimpleModule_iff_isCoatom.mpr (h𝔪max n).out
    refine IsSimpleModule.congr (N := R ⧸ 𝔪 n) ?_
    exact ((LinearEquiv.ofEq _ _ (hψrange n)).symm.trans
      (LinearMap.quotKerEquivRange (ψ n)).symm).trans
      (Submodule.quotEquivOfEq _ _ (hker n))
  have hS'indep : iSupIndep S' := by
    intro n
    rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro z ⟨hz1, hz2⟩
    rw [hS'] at hz1
    obtain ⟨y, hy, rfl⟩ := hz1
    have hmapX : (⨆ k, ⨆ _ : k ≠ n, S' k)
        = Submodule.map Ltot.mkQ (⨆ k, ⨆ _ : k ≠ n, N k) := by
      rw [Submodule.map_iSup]
      exact iSup_congr fun k => by rw [Submodule.map_iSup]; exact iSup_congr fun _ => hS' k
    rw [hmapX] at hz2
    obtain ⟨x, hx, hxy⟩ := hz2
    have hdiff : y - x ∈ Ltot := by
      rw [← Submodule.Quotient.eq]
      exact hxy.symm
    have hyle : y ∈ L n ⊔ ⨆ k, ⨆ _ : k ≠ n, N k := by
      have hyx : y = x + (y - x) := by abel
      rw [hyx]
      exact Submodule.add_mem _ (Submodule.mem_sup_right hx) (hX n hdiff)
    have hyL : y ∈ L n := by
      rw [← hNinf2 n]; exact ⟨hy, hyle⟩
    simpa using (Submodule.Quotient.mk_eq_zero Ltot).mpr (hLle n hyL)
  -- finite partial sums of the simples are injective, hence direct summands
  have hWinj : ∀ n : ℕ, Module.Injective R ↥(⨆ j ∈ Finset.range n, S' j) := by
    intro n
    induction n with
    | zero =>
        have h0 : (⨆ j ∈ Finset.range 0, S' j) = (⊥ : Submodule R (M ⧸ Ltot)) := by simp
        rw [h0]
        exact injective_of_subsingleton _
    | succ n ih =>
        have hstep : (⨆ j ∈ Finset.range (n + 1), S' j)
            = (⨆ j ∈ Finset.range n, S' j) ⊔ S' n := by
          rw [Finset.range_add_one, Finset.iSup_insert, sup_comm]
        have hdisj : Disjoint (⨆ j ∈ Finset.range n, S' j) (S' n) := by
          refine (Disjoint.symm ((hS'indep n).mono_right ?_))
          exact iSup₂_le fun j hj =>
            le_iSup₂_of_le j (Nat.ne_of_lt (Finset.mem_range.mp hj)) le_rfl
        rw [hstep]
        exact injective_sup_of_disjoint ih (hsimp Ltot _ (hsimple n)) hdisj
  have hsum : ∀ n : ℕ, ∃ D : Submodule R (M ⧸ Ltot),
      IsCompl (⨆ j ∈ Finset.range n, S' j) D := fun n => exists_isCompl_of_injective (hWinj n)
  exact osofskySmith_stepTwo (hquot Ltot) (injective_quotient_quotient hquot Ltot)
    (hsub Ltot) (isPrincipal_top_quotient hcyc Ltot) S' hsimple hS'indep hsum

/-- **Osofsky–Smith's Theorem 1, run on a proper cyclic module**: a proper cyclic module over a
left PCI domain has **finite uniform dimension**.

The paper's *Step 1* is the first half of this proof: an infinite independent family of nonzero
submodules is shrunk to cyclic submodules `Nⱼ = R ∙ vⱼ`, a maximal submodule `Lⱼ ⊂ Nⱼ` is chosen
inside each (pull back a maximal left ideal `𝔪ⱼ ⊇ Ann vⱼ`), and in `M ⧸ L`, `L = ⨆ⱼ Lⱼ`, the
images `S'ⱼ = (Nⱼ + L)/L ≅ R ⧸ 𝔪ⱼ` are an independent family of **simple** submodules.  Their
finite partial sums are finitely generated, hence injective
(`injective_of_fg_of_isProperCyclicModule`), hence direct summands — which is the input of
`osofskySmith_stepTwo`.  (Damiano's own Step 1 is his Proposition, an almost-disjoint-family count
inside `End(M)`; Osofsky–Smith's is what is used here.) -/
theorem hasFiniteUniformDimension_of_isProperCyclicModule (h : IsLeftPCIRing R) [IsDomain R]
    (hM : IsProperCyclicModule R M) : HasFiniteUniformDimension R M :=
  hasFiniteUniformDimension_of_quotient_injective hM.isPrincipal
    (fun N => injective_of_isProperCyclicModule h (hM.quotient N))
    (fun N U hU => by
      obtain ⟨u, hu⟩ := isPrincipal_of_isSimpleModule_coe hU
      rw [hu]
      exact injective_span_singleton_of_isProperCyclicModule h (hM.quotient N) u)
    (fun N A _ hA _ _ => by
      obtain ⟨y, hy⟩ := hA
      rw [hy]
      exact injective_span_singleton_of_isProperCyclicModule h (hM.quotient N) y)


/-- **Damiano's theorem, module form**: over a left PCI domain, every proper cyclic module — a
cyclic module all of whose elements have nonzero annihilator — is **semisimple**.

By `hasFiniteUniformDimension_of_isProperCyclicModule` there is an essential direct sum `E` of
finitely many uniform submodules; each of them is simple
(`isSimpleModule_of_isUniformSubmodule`), so `E` is finitely generated, hence injective
(`injective_of_fg_of_isProperCyclicModule`), hence a direct summand — and an essential direct
summand is everything. -/
theorem isSemisimpleModule_of_isProperCyclicModule (h : IsLeftPCIRing R) [IsDomain R]
    (hM : IsProperCyclicModule R M) : IsSemisimpleModule R M := by
  obtain ⟨n, E, hE, hess⟩ :=
    exists_isUniformSum_isEssential (hasFiniteUniformDimension_of_isProperCyclicModule h hM)
  have key : ∀ (k : ℕ) (F : Submodule R M), IsUniformSum k F → F.FG ∧ IsSemisimpleModule R ↥F := by
    intro k
    induction k with
    | zero =>
        intro F hF
        rw [isUniformSum_zero_iff.mp hF]
        refine ⟨Submodule.fg_bot, ?_⟩
        have h0 := isSemisimpleModule_biSup_of_isSemisimpleModule_submodule
          (R := R) (M := M) (s := (∅ : Set ℕ)) (p := fun _ => (⊥ : Submodule R M))
          (fun i hi => absurd hi (Set.notMem_empty i))
        rwa [show (⨆ i ∈ (∅ : Set ℕ), (⊥ : Submodule R M)) = ⊥ from by simp] at h0
    | succ k ih =>
        rintro F ⟨U, A, hU, hA, hdisj, rfl⟩
        have hUs : IsSimpleModule R ↥U := isSimpleModule_of_isUniformSubmodule h hM hU
        obtain ⟨hAfg, hAss⟩ := ih A hA
        have : IsSimpleModule R ↥U := hUs
        exact ⟨(fg_of_isSimpleModule_coe hUs).sup hAfg,
          IsSemisimpleModule.sup (inferInstance : IsSemisimpleModule R ↥U) hAss⟩
  obtain ⟨hEfg, hEss⟩ := key n E hE
  obtain ⟨C, hC⟩ := exists_isCompl_of_injective (injective_of_fg_of_isProperCyclicModule h hM hEfg)
  have hEtop : E = ⊤ := eq_top_of_isCompl_of_isEssential hC hess
  rw [hEtop] at hEss
  exact IsSemisimpleModule.congr (Submodule.topEquiv (R := R) (M := M)).symm

/-! ### The Ore condition

Everything above applies to a cyclic module all of whose *cyclic submodules* are proper (the left
Ore condition in disguise).  What follows removes that hypothesis: over a left PCI **domain** the
generalized `hasFiniteUniformDimension_of_quotient_injective` applies to `R ⧸ I` for **every**
nonzero left ideal `I`, and finite uniform dimension is exactly what a non-Ore domain does not
have. -/

/-- **A left PCI ring is a left V ring**, in module form: *every* simple left module is injective.
(`injective_of_isLeftPCIRing_of_isSimpleModule` says this for the cyclic presentations `R ⧸ I`;
every simple module is such a presentation.) -/
theorem injective_of_isSimpleModule_of_isLeftPCIRing (h : IsLeftPCIRing R) {A : Type u}
    [AddCommGroup A] [Module R A] (hA : IsSimpleModule R A) : Module.Injective R A := by
  have := hA
  have : Nontrivial A := IsSimpleModule.nontrivial R A
  obtain ⟨x, hx⟩ := exists_ne (0 : A)
  have hrange : LinearMap.range (LinearMap.toSpanSingleton R A x) = ⊤ := by
    rcases IsSimpleOrder.eq_bot_or_eq_top (LinearMap.range (LinearMap.toSpanSingleton R A x))
      with h0 | h1
    · refine absurd ?_ hx
      have hmem : x ∈ LinearMap.range (LinearMap.toSpanSingleton R A x) :=
        ⟨1, by simp [LinearMap.toSpanSingleton_apply]⟩
      rw [h0, Submodule.mem_bot] at hmem
      exact hmem
    · exact h1
  have hsurj : Function.Surjective (LinearMap.toSpanSingleton R A x) :=
    LinearMap.range_eq_top.mp hrange
  have hs : IsSimpleModule R (R ⧸ LinearMap.ker (LinearMap.toSpanSingleton R A x)) :=
    IsSimpleModule.congr (LinearMap.quotKerEquivOfSurjective _ hsurj)
  exact injective_of_linearEquiv (LinearMap.quotKerEquivOfSurjective _ hsurj)
    (injective_of_isLeftPCIRing_of_isSimpleModule h hs)

/-- **Every proper cyclic module over a non-semisimple left PCI domain has finite uniform
dimension** — with *no* Ore hypothesis.

This is the point at which the seventh pass's `IsProperCyclicModule` hypothesis is removed.  The
three inputs of `hasFiniteUniformDimension_of_quotient_injective` are:

* every quotient of `R ⧸ I` is again `R ⧸ J` with `J ⊇ I ≠ ⊥`, hence injective (PCI + domain);
* simple modules are injective (`R` is a V ring);
* a cyclic submodule `A = R ∙ y` of a quotient **that contains a simple submodule** is injective:
  either `Ann y ≠ ⊥`, and `A ≅ R ⧸ Ann y` is a proper cyclic; or `Ann y = ⊥`, and `A ≅ R` has a
  simple submodule — impossible, since `soc R = ⊥` (`socle_eq_bot_of_isLeftPCIRing`). -/
theorem hasFiniteUniformDimension_quotient_of_isLeftPCIRing (h : IsLeftPCIRing R) [IsDomain R]
    (hns : ¬ IsSemisimpleRing R) {I₀ : Ideal R} (hI₀ : I₀ ≠ ⊥) :
    HasFiniteUniformDimension R (R ⧸ I₀) := by
  have hquot : ∀ N : Submodule R (R ⧸ I₀), Module.Injective R ((R ⧸ I₀) ⧸ N) := by
    intro N
    have hle : I₀ ≤ Submodule.comap (I₀ : Submodule R R).mkQ N := by
      intro x hx
      have h0 : (I₀ : Submodule R R).mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).2 hx
      simp [Submodule.mem_comap, h0]
    have hne : (Submodule.comap (I₀ : Submodule R R).mkQ N : Ideal R) ≠ ⊥ := by
      intro h0
      exact hI₀ (le_bot_iff.mp (h0 ▸ hle))
    exact injective_of_linearEquiv (quotientQuotientEquiv (I₀ : Submodule R R) N).symm
      (injective_quotient_of_ne_bot_of_isDomain h hne)
  refine hasFiniteUniformDimension_of_quotient_injective
    (isPrincipal_top_quotient isPrincipal_top_self I₀) hquot
    (fun _ _ hU => injective_of_isSimpleModule_of_isLeftPCIRing h hU) ?_
  intro N A U hA hUA hU
  obtain ⟨y, hy⟩ := hA
  by_cases hker : LinearMap.ker (LinearMap.toSpanSingleton R ((R ⧸ I₀) ⧸ N) y) = ⊥
  · exfalso
    -- `A ≅ R`, so the simple `U ≤ A` produces a nonzero socle for `R`.
    have hAeq : LinearMap.range (LinearMap.toSpanSingleton R ((R ⧸ I₀) ⧸ N) y) = A :=
      (range_toSpanSingleton y).trans hy.symm
    have e : R ≃ₗ[R] ↥A :=
      (LinearEquiv.ofInjective _ (LinearMap.ker_eq_bot.mp hker)).trans
        (LinearEquiv.ofEq _ _ hAeq)
    have := hU
    have hU' : IsSimpleModule R ↥(Submodule.comap A.subtype U) :=
      IsSimpleModule.congr (Submodule.comapSubtypeEquivOfLe hUA)
    have hne : Submodule.comap A.subtype U ≠ ⊥ := (isSimpleModule_iff_isAtom.mp hU').1
    have hmap := map_socle_le (R := R) (e.symm : ↥A →ₗ[R] R)
    rw [← Ring.socle_eq, socle_eq_bot_of_isLeftPCIRing h hns, le_bot_iff] at hmap
    have hsoc : TauCeti.socle R ↥A = ⊥ :=
      Submodule.map_eq_bot_iff.mp hmap
    exact hne (le_bot_iff.mp (hsoc ▸ TauCeti.le_socle hU'))
  · rw [hy]
    exact injective_of_linearEquiv
      ((LinearMap.quotKerEquivRange (LinearMap.toSpanSingleton R ((R ⧸ I₀) ⧸ N) y)).trans
        (LinearEquiv.ofEq _ _ (range_toSpanSingleton y)))
      (injective_quotient_of_ne_bot_of_isDomain h hker)

end OsofskySmithPCI

section IndepFamily

variable {R : Type u} [Ring R] {M : Type u} [AddCommGroup M] [Module R M]

/-- Shifting the index in a finite sup over `Finset.range`. -/
theorem sup_range_shift {α : Type*} [SemilatticeSup α] [OrderBot α] (g : ℕ → α) (n : ℕ) :
    (Finset.range (n + 1)).sup g = g 0 ⊔ (Finset.range n).sup (fun k => g (k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.range_add_one (n := n + 1), Finset.sup_insert, ih,
        Finset.range_add_one (n := n), Finset.sup_insert, ← sup_assoc, ← sup_assoc,
        sup_comm (g (n + 1)) (g 0)]

/-- `Submodule.map` commutes with finite sups over `Finset.range`. -/
theorem map_sup_range (σ : M →ₗ[R] M) (g : ℕ → Submodule R M) (n : ℕ) :
    Submodule.map σ ((Finset.range n).sup g)
      = (Finset.range n).sup (fun k => Submodule.map σ (g k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.range_add_one, Finset.sup_insert, Submodule.map_sup, ih, Finset.sup_insert]

/-- **The standard non-Ore independence trick.**  If `σ` is an injective endomorphism of `M` and
`A` is a submodule meeting `range σ` trivially, then `A, σ A, σ² A, …` is an independent family.

At `M = R` and `σ =` right multiplication by `b`, `range σ = R ∙ b`, so a domain in which some
`R ∙ a` meets some `R ∙ b` trivially has an infinite independent family of left ideals — i.e.
**a non-Ore domain has infinite uniform dimension**. -/
theorem iSupIndep_of_disjoint_range (σ : M →ₗ[R] M) (hσ : Function.Injective σ)
    {A : Submodule R M} (hd : Disjoint A (LinearMap.range σ))
    (F : ℕ → Submodule R M) (hF0 : F 0 = A) (hFs : ∀ n, F (n + 1) = Submodule.map σ (F n)) :
    iSupIndep F := by
  refine iSupIndep_nat_of_disjoint_sup_range F fun n => ?_
  induction n with
  | zero => simp
  | succ n ih =>
      have hshift : (Finset.range (n + 1)).sup F
          = A ⊔ Submodule.map σ ((Finset.range n).sup F) := by
        rw [sup_range_shift, hF0, map_sup_range]
        exact congrArg (fun t => A ⊔ t) (Finset.sup_congr rfl fun k _ => hFs k)
      rw [disjoint_iff, Submodule.eq_bot_iff]
      intro x hx
      have hx1 : x ∈ F (n + 1) := hx.1
      have hx2 : x ∈ (Finset.range (n + 1)).sup F := hx.2
      rw [hFs n] at hx1
      obtain ⟨w, hw, rfl⟩ := hx1
      rw [hshift, Submodule.mem_sup] at hx2
      obtain ⟨u, hu, z, ⟨z', hz', rfl⟩, hxz⟩ := hx2
      have hu' : u = σ (w - z') := by
        rw [map_sub, ← hxz]; abel
      have hu0 : u = 0 := by
        have : u ∈ A ⊓ LinearMap.range σ := ⟨hu, ⟨w - z', hu'.symm⟩⟩
        rw [disjoint_iff.mp hd, Submodule.mem_bot] at this
        exact this
      have hwz : w = z' := by
        refine hσ ?_
        have : σ w = σ z' := by rw [← hxz, hu0, zero_add]
        exact this
      have : w ∈ F n ⊓ (Finset.range n).sup F := ⟨hw, hwz ▸ hz'⟩
      rw [disjoint_iff.mp ih, Submodule.mem_bot] at this
      rw [this, map_zero]

/-- Independence transports along an injective linear map. -/
theorem iSupIndep_map_of_injective {N : Type u} [AddCommGroup N] [Module R N] (ρ : M →ₗ[R] N)
    (hρ : Function.Injective ρ) {F : ℕ → Submodule R M} (hF : iSupIndep F) :
    iSupIndep (fun n => Submodule.map ρ (F n)) := by
  intro n
  have hmap : (⨆ k, ⨆ _ : k ≠ n, Submodule.map ρ (F k))
      = Submodule.map ρ (⨆ k, ⨆ _ : k ≠ n, F k) := by
    rw [Submodule.map_iSup]
    exact iSup_congr fun k => by rw [Submodule.map_iSup]
  rw [hmap, disjoint_iff, ← Submodule.map_inf ρ hρ, disjoint_iff.mp (hF n), Submodule.map_bot]

end IndepFamily

namespace Damiano

variable {R : Type u} [Ring R]

/-- **A left PCI domain is left Ore**, in the two-element form: any two nonzero principal left
ideals meet.

Suppose `R ∙ a ⊓ R ∙ b = ⊥` with `a, b ≠ 0`.  Right multiplication by `b` is an injective
endomorphism `σ` of `_R R` with range `R ∙ b`, so `R ∙ a, σ(R ∙ a), σ²(R ∙ a), …` is an infinite
independent family of left ideals (`iSupIndep_of_disjoint_range`).  Composing `σ` with the
projection `R ↠ R ⧸ R ∙ a` is still injective — its kernel is `{r | r * b ∈ R ∙ a} = ⊥` — so that
family survives inside `R ⧸ R ∙ a`, contradicting
`hasFiniteUniformDimension_quotient_of_isLeftPCIRing`. -/
theorem inf_span_singleton_ne_bot_of_isLeftPCIRing_of_isDomain (h : IsLeftPCIRing R) [IsDomain R]
    (hns : ¬ IsSemisimpleRing R) {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Ideal.span ({a} : Set R)) ⊓ (Ideal.span ({b} : Set R)) ≠ ⊥ := by
  intro hab
  have hσinj : Function.Injective (LinearMap.mulRight R b) := by
    intro x y hxy
    have : (x - y) * b = 0 := by
      simp only [LinearMap.mulRight_apply] at hxy
      rw [sub_mul, hxy, sub_self]
    rcases mul_eq_zero.mp this with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact absurd h0 hb
  have hrange : LinearMap.range (LinearMap.mulRight R b) = Ideal.span ({b} : Set R) := by
    ext x
    simp only [LinearMap.mem_range, LinearMap.mulRight_apply, Ideal.mem_span_singleton']
  have hd : Disjoint (Ideal.span ({a} : Set R)) (LinearMap.range (LinearMap.mulRight R b)) := by
    rw [hrange, disjoint_iff]; exact hab
  obtain ⟨F, hF0, hFs⟩ : ∃ F : ℕ → Submodule R R, F 0 = Ideal.span ({a} : Set R) ∧
      ∀ n, F (n + 1) = Submodule.map (LinearMap.mulRight R b) (F n) :=
    ⟨fun n => Nat.rec (Ideal.span ({a} : Set R))
      (fun _ X => Submodule.map (LinearMap.mulRight R b) X) n, rfl, fun _ => rfl⟩
  have hFindep := iSupIndep_of_disjoint_range (LinearMap.mulRight R b) hσinj hd F hF0 hFs
  have hspana : (Ideal.span ({a} : Set R)) ≠ ⊥ := by
    simpa [Ideal.span, Submodule.span_singleton_eq_bot] using ha
  have hFne : ∀ n, F n ≠ ⊥ := by
    intro n
    induction n with
    | zero => rw [hF0]; exact hspana
    | succ n ih =>
        rw [hFs n]
        intro h0
        refine ih (le_bot_iff.mp fun x hx => ?_)
        have : (LinearMap.mulRight R b) x ∈ Submodule.map (LinearMap.mulRight R b) (F n) := ⟨x,
          hx, rfl⟩
        rw [h0, Submodule.mem_bot] at this
        rw [Submodule.mem_bot]
        exact hσinj (by rw [this, map_zero])
  -- transport the family into `R ⧸ R ∙ a`
  set ρ : R →ₗ[R] R ⧸ (Ideal.span ({a} : Set R)) :=
    (Ideal.span ({a} : Set R) : Submodule R R).mkQ ∘ₗ LinearMap.mulRight R b with hρdef
  have hρinj : Function.Injective ρ := by
    rw [← LinearMap.ker_eq_bot]
    refine (Submodule.eq_bot_iff _).2 fun r hr => ?_
    have hmem : r * b ∈ Ideal.span ({a} : Set R) := by
      have := hr
      simp only [hρdef, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.mulRight_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
      exact this
    have hmem2 : r * b ∈ (Ideal.span ({a} : Set R)) ⊓ (Ideal.span ({b} : Set R)) :=
      ⟨hmem, Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩⟩
    rw [hab, Submodule.mem_bot] at hmem2
    rcases mul_eq_zero.mp hmem2 with h0 | h0
    · exact h0
    · exact absurd h0 hb
  refine hasFiniteUniformDimension_quotient_of_isLeftPCIRing h hns hspana
    ⟨fun n => Submodule.map ρ (F n), fun n h0 => hFne n ?_, iSupIndep_map_of_injective ρ hρinj
      hFindep⟩
  have h0' : Submodule.map ρ (F n) = ⊥ := h0
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  have hmem : ρ x ∈ Submodule.map ρ (F n) := ⟨x, hx, rfl⟩
  rw [h0', Submodule.mem_bot] at hmem
  exact hρinj (by rw [hmem, map_zero])

end Damiano

namespace Damiano

variable {R : Type u} [Ring R]

/-- **Every proper cyclic module over a left PCI domain whose annihilator ideal is essential is
semisimple** — the unconditional half of Damiano's theorem.

If `I` is an **essential** left ideal then every `c ∉ I` has `R ∙ c ⊓ I ≠ ⊥`, i.e. a nonzero
`r` with `r * c ∈ I`, so `R ⧸ I` is a proper cyclic module in the sense of
`IsProperCyclicModule`, and `isSemisimpleModule_of_isProperCyclicModule` (Osofsky–Smith) applies.

The only missing input to Damiano's theorem is that **every** nonzero left ideal be essential,
    i.e. that `R` be left Ore
(`isEssential_of_ne_bot_of_isLeftPCIRing_of_isDomain`). -/
theorem isSemisimpleModule_quotient_of_isEssential (h : IsLeftPCIRing R) [IsDomain R]
    {I : Ideal R} (hess : IsEssential (I : Submodule R R)) :
    IsSemisimpleModule R (R ⧸ I) := by
  refine isSemisimpleModule_of_isProperCyclicModule h ?_
  refine ⟨isPrincipal_top_quotient isPrincipal_top_self _, fun v => ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective I v
  rcases eq_or_ne c 0 with rfl | hc
  · intro hcon
    have h1 : (1 : R) ∈ LinearMap.ker (LinearMap.toSpanSingleton R (R ⧸ I)
        (Submodule.Quotient.mk (0 : R))) := by simp
    rw [hcon, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  · have hspan : (Ideal.span ({c} : Set R) : Submodule R R) ≠ ⊥ := by
      simpa [Ideal.span, Submodule.span_singleton_eq_bot] using hc
    obtain ⟨z, ⟨hzI, hzc⟩, hz0⟩ := (Submodule.ne_bot_iff _).mp (hess _ hspan)
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hzc
    intro hcon
    have hr0 : r ≠ 0 := by rintro rfl; exact hz0 (by simp)
    refine hr0 ?_
    have hmem : r ∈ LinearMap.ker (LinearMap.toSpanSingleton R (R ⧸ I)
        (Submodule.Quotient.mk c)) := by
      simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply,
        ← Submodule.Quotient.mk_smul, smul_eq_mul]
      exact (Submodule.Quotient.mk_eq_zero _).mpr hzI
    rw [hcon, Submodule.mem_bot] at hmem
    exact hmem

/-- **A left PCI domain is left Ore** (Cozzens–Faith, *Simple Noetherian Rings*, Cambridge Tracts
69 (1975), **Theorem 6.17** = Faith, *When are proper cyclics injective?*, Pacific J. Math. **45**
(1973), **Theorem 17**, mirrored to the left), in the form "every nonzero left ideal is
essential".

Faith's own proof — the same one in both sources — goes through the Johnson–Utumi ring structure
on `Q = E(_R R)`, the flatness of `Q`, the tensor product `Q ⊗_R Q` and the fact that `R → Q` is a
ring epimorphism, and ends with Osofsky's theorem applied to `Q`.  None of that is used here.  The
proof below is a **modern, purely module-theoretic** one, and it is short because the Osofsky–Smith
machinery of the section `OsofskySmithPCI` above has been set up in the right generality:

* `hasFiniteUniformDimension_quotient_of_isLeftPCIRing` — over a non-semisimple left PCI domain,
  `R ⧸ I` has finite uniform dimension for **every** nonzero left ideal `I`.  The only place the
  Osofsky–Smith argument needs a *submodule* of a cyclic module to be injective is for one cyclic
  submodule that already contains a simple submodule; over a domain a non-injective cyclic
  submodule is a copy of `_R R`, and `soc R = ⊥` (`socle_eq_bot_of_isLeftPCIRing`), so that case
  cannot occur.  This is exactly the hypothesis that the seventh pass had to assume in the shape
  `IsProperCyclicModule`, i.e. the Ore condition itself.
* `inf_span_singleton_ne_bot_of_isLeftPCIRing_of_isDomain` — if `R ∙ a ⊓ R ∙ b = ⊥` with
  `a, b ≠ 0`, then right multiplication by `b` generates an infinite independent family
  `R ∙ a, R ∙ ab, R ∙ ab², …` of left ideals, which survives inside `R ⧸ R ∙ a` (right
  multiplication by `b` followed by the projection is injective there), contradicting the previous
  item.

So `R ∙ a ⊓ R ∙ b ≠ ⊥` for all nonzero `a, b`, and a nonzero left ideal `I` meets every nonzero
left ideal `K` — pick `0 ≠ a ∈ I` and `0 ≠ b ∈ K` and use `R ∙ a ⊓ R ∙ b ≤ I ⊓ K`. -/
theorem isEssential_of_ne_bot_of_isLeftPCIRing_of_isDomain (h : IsLeftPCIRing R)
    (_hs : IsSimpleRing R) (hd : IsDomain R) (hns : ¬ IsSemisimpleRing R) {I : Ideal R}
    (hI : I ≠ ⊥) : IsEssential (I : Submodule R R) := by
  have := hd
  intro K hK hcon
  obtain ⟨a, haI, ha0⟩ := (Submodule.ne_bot_iff I).mp hI
  obtain ⟨b, hbK, hb0⟩ := (Submodule.ne_bot_iff K).mp hK
  refine inf_span_singleton_ne_bot_of_isLeftPCIRing_of_isDomain h hns ha0 hb0 (le_bot_iff.mp ?_)
  rw [← hcon]
  exact inf_le_inf (by rwa [Ideal.span_le, Set.singleton_subset_iff])
    (by rwa [Ideal.span_le, Set.singleton_subset_iff])

/-- **Damiano's Proposition, in the exact form the rest of the file consumes** — a theorem:

> Over a non-semisimple **simple left PCI domain**, every proper cyclic module `R ⧸ R ∙ a`
> (`a ≠ 0`) is **semisimple**.

R. F. Damiano, *A right PCI ring is right Noetherian*, Proc. Amer. Math. Soc. **77** (1979)
11–14, mirrored to the left.  Damiano proves it from his own Proposition (an
almost-disjoint-family count inside `End(R ⧸ R ∙ a)`, modelled on Osofsky's theorem) plus
Cozzens–Faith, *Simple Noetherian Rings*, 6.17 and 6.20.  The proof used here is the modern one:
`isSemisimpleModule_of_isProperCyclicModule` (Osofsky–Smith's Theorem 1, whose Step 2 is
`osofskySmith_stepTwo`).  Its only hypothesis beyond "left PCI domain" is that `R ⧸ R ∙ a` be a
*proper* cyclic module in the strong sense — every element has nonzero annihilator — which is the
left Ore condition, `isEssential_of_ne_bot_of_isLeftPCIRing_of_isDomain` above. -/
theorem isSemisimpleModule_quotient_span_of_isLeftPCIRing_of_isDomain (h : IsLeftPCIRing R)
    (hs : IsSimpleRing R) (hd : IsDomain R) (hns : ¬ IsSemisimpleRing R) {a : R}
    (ha : a ≠ 0) : IsSemisimpleModule R (R ⧸ Ideal.span ({a} : Set R)) := by
  have := hd
  refine isSemisimpleModule_quotient_of_isEssential h
    (isEssential_of_ne_bot_of_isLeftPCIRing_of_isDomain h hs hd hns ?_)
  simpa [Ideal.span, Submodule.span_singleton_eq_bot] using ha

/-- **Damiano's Theorem 1, Noetherian half**: a non-semisimple simple left PCI domain is left
Noetherian.

Given `isSemisimpleModule_quotient_span_of_isLeftPCIRing_of_isDomain` this is Damiano's own
one-line deduction ("in particular, this implies that every proper left ideal of `R` is finitely
generated"): for a nonzero left ideal `I` pick `0 ≠ a ∈ I`; the cyclic module `R ⧸ R ∙ a` is
finitely generated and semisimple, hence Noetherian, so `I ⧸ R ∙ a` is finitely generated, and
`R ∙ a` is finitely generated, so `I` is (`Submodule.fg_of_fg_map_of_fg_inf_ker`). -/
theorem isNoetherianRing_of_isLeftPCIRing_of_isDomain (h : IsLeftPCIRing R)
    (hs : IsSimpleRing R) (hd : IsDomain R) (hns : ¬ IsSemisimpleRing R) :
    IsNoetherianRing R := by
  refine isNoetherianRing_iff.2 (isNoetherian_def.2 fun I => ?_)
  rcases eq_or_ne I ⊥ with rfl | hI
  · exact Submodule.fg_bot
  obtain ⟨a, haI, ha0⟩ := (Submodule.ne_bot_iff I).1 hI
  have hss : IsSemisimpleModule R (R ⧸ Ideal.span ({a} : Set R)) :=
    isSemisimpleModule_quotient_span_of_isLeftPCIRing_of_isDomain h hs hd hns ha0
  have hfin : Module.Finite R (R ⧸ Ideal.span ({a} : Set R)) :=
    Module.Finite.of_surjective (Ideal.span ({a} : Set R)).mkQ (Submodule.mkQ_surjective _)
  have hnoeth : IsNoetherian R (R ⧸ Ideal.span ({a} : Set R)) :=
    (IsSemisimpleModule.finite_tfae (R := R)
      (M := R ⧸ Ideal.span ({a} : Set R))).out 1 2 |>.mp hfin
  refine Submodule.fg_of_fg_map_of_fg_inf_ker (Ideal.span ({a} : Set R)).mkQ
    (IsNoetherian.noetherian _) ?_
  have hker : I ⊓ LinearMap.ker (Ideal.span ({a} : Set R)).mkQ = Ideal.span ({a} : Set R) := by
    rw [Submodule.ker_mkQ]
    exact inf_eq_right.2 (Ideal.span_le.2 (Set.singleton_subset_iff.2 haI))
  rw [hker]
  exact ⟨{a}, by simp⟩

/-- **Faith's Proposition 13 plus Damiano's Proposition**:

> a **simple** left PCI ring is either semisimple, or a left Noetherian, left hereditary domain.

Everything here is proved except the `IsNoetherianRing` conjunct, which is
`isNoetherianRing_of_isLeftPCIRing_of_isDomain` above (Damiano's Proposition):

* if some nonzero left ideal is **injective**, `R` is left self-injective
  (`selfInjective_of_isSimpleRing_of_injective_ideal`, Faith's case (1)) and hence semisimple;
* otherwise `R` is a **domain** (`isDomain_of_isLeftPCIRing_of_forall_ideal_not_injective`,
  Faith's case (3));
* a left PCI domain is left **semihereditary**
  (`projective_of_fg_of_isLeftPCIRing_of_isDomain`, Faith's Proposition 5), so once every left
  ideal is finitely generated — i.e. once `R` is left Noetherian — every left ideal is projective.
-/
theorem structure_of_isLeftPCIRing_of_isSimpleRing (h : IsLeftPCIRing R) (hs : IsSimpleRing R) :
    IsSemisimpleRing R ∨
      (IsDomain R ∧ IsNoetherianRing R ∧ ∀ I : Ideal R, Module.Projective R I) := by
  by_cases hss : IsSemisimpleRing R
  · exact Or.inl hss
  refine Or.inr ?_
  have hsi : IsSimpleRing R := hs
  by_cases hA : ∃ A : Ideal R, A ≠ ⊥ ∧ Module.Injective R (↥A)
  · obtain ⟨A, hA0, hAinj⟩ := hA
    exact absurd (isSemisimpleRing_of_isLeftPCIRing_of_selfInjective h
      (selfInjective_of_isSimpleRing_of_injective_ideal hA0 hAinj)) hss
  · push Not at hA
    have hdom : IsDomain R := isDomain_of_isLeftPCIRing_of_forall_ideal_not_injective h hss hA
    have hnoeth : IsNoetherianRing R :=
      isNoetherianRing_of_isLeftPCIRing_of_isDomain h hs hdom hss
    have hn : IsNoetherian R R := hnoeth
    exact ⟨hdom, hnoeth, fun I => projective_of_fg_of_isLeftPCIRing_of_isDomain h
      (IsNoetherian.noetherian I)⟩

/-- **Damiano's theorem** (R. F. Damiano, *A right PCI ring is right Noetherian*,
Proc. Amer. Math. Soc. **77** (1979), 11–14, Theorem 1), mirrored to the left per this repo's
convention:

> Let `R` be a right PCI ring; then either
> (a) `R` is semisimple, or
> (b) `R` is a simple right Noetherian, **right** hereditary, right Ore V-domain.

This settled Faith's PCI conjecture; Faith and Cozzens (*Simple Noetherian Rings*, Thms 6.13,
6.17) had already reduced it to "simple right semihereditary right Ore V-domain", and Damiano's
contribution is that the endomorphism ring of every proper finitely presented cyclic module is
semisimple, whence every proper right ideal is finitely generated.

**Note the sidedness carefully**: hereditariness in case (b) is asserted on *the same side as the
PCI hypothesis only*.  DART's `LOG_000382` records the same sidedness (`PROP_000070` at side
`3`).

The right-Ore and V-domain conclusions are omitted from the statement because nothing downstream
uses them and neither has a Mathlib spelling; the ones kept are exactly those `LOG_000382` and
`LOG_000594` consume.

**Proved in full.**  Everything is a theorem here: the dichotomy
"semisimple or simple" (`isSemisimpleRing_or_isSimpleRing_of_isLeftPCIRing`, Faith's Theorem 14
minus the description of the simple case, resting on the whole of Faith's Proposition 2, Lemma 10,
Lemma 11 and Proposition 12 — the last of these without the Johnson–Utumi ring structure on
`E(R)` that Faith uses), and then Faith's Proposition 13
(`structure_of_isLeftPCIRing_of_isSimpleRing`) and Proposition 5
(`projective_of_fg_of_isLeftPCIRing_of_isDomain`), and finally
`isNoetherianRing_of_isLeftPCIRing_of_isDomain` — Damiano's upgrade of semihereditary to
Noetherian, obtained here from the Osofsky–Smith theorem plus the Ore condition
(`isEssential_of_ne_bot_of_isLeftPCIRing_of_isDomain`) rather than from Damiano's own
almost-disjoint-family count.

Note that `isSemisimpleRing_iff_selfInjective_of_isLeftPCIRing` reduces the first disjunct: for a
left PCI ring, "semisimple" *is* "left self-injective". -/
theorem thm1 (h : IsLeftPCIRing R) :
    IsSemisimpleRing R ∨
      (IsDomain R ∧ IsSimpleRing R ∧ IsNoetherianRing R ∧ ∀ I : Ideal R, Module.Projective R I) :=
        by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Or.inl inferInstance
  rcases isSemisimpleRing_or_isSimpleRing_of_isLeftPCIRing h with hss | hsr
  · exact Or.inl hss
  rcases structure_of_isLeftPCIRing_of_isSimpleRing h hsr with hss | ⟨hd, hn, hp⟩
  · exact Or.inl hss
  · exact Or.inr ⟨hd, hsr, hn, hp⟩

/-- **A left PCI ring is left Noetherian** — the headline of Damiano's paper. -/
theorem isNoetherianRing_of_isLeftPCIRing (h : IsLeftPCIRing R) : IsNoetherianRing R := by
  rcases thm1 h with hss | ⟨_, _, hn, _⟩
  · exact inferInstance
  · exact hn

/-- **A left PCI ring is left hereditary** (Damiano Theorem 1: this is the side the literature
actually asserts). -/
theorem projective_ideal_of_isLeftPCIRing (h : IsLeftPCIRing R) (I : Ideal R) :
    Module.Projective R I := by
  rcases thm1 h with hss | ⟨_, _, _, hh⟩
  · exact Module.projective_of_isSemisimpleRing R _
  · exact hh I

end Damiano

end DartLean
