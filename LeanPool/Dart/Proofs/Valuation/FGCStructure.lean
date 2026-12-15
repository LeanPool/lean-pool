/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Valuation.Torch
public import LeanPool.Dart.Proofs.Valuation.FGCWaist
public import LeanPool.Dart.Proofs.Completion.CountableMaximal
public import LeanPool.Dart.Proofs.RingProperties.P167.Def
public import Mathlib.RingTheory.Filtration

/-! # The FGC structure theorem, and the two rules that consume it

`T517` (FGC ⟹ FPF) and `T538` (countable + FGC ⟹ principal ideal ring) are the two DART rules
that take **FGC as a hypothesis**.  Both of them, and nothing else in this repository, bottom out
in the classification of FGC rings:

> **Brandal, *Commutative Rings whose Finitely Generated Modules Decompose*, LNM 723 (1979),
> Main Theorem 9.1.**  `R` is an FGC ring if and only if `R` is a finite product of rings of the
> following three types: (I) maximal valuation rings, (II) almost maximal Bézout domains,
> (III) torch rings.

(The `←` half is already in the repository: `T505` =
    `Kaplansky.isFGCRing_of_isAlmostMaximalValuation`,
`T503` = `Vamos.isFGCRing_of_isHLocal`, `T504` = `Torch.isFGCRing`, and FGC is closed under finite
products.  It is the `⟹` half that is used as a hypothesis.)

This file
* names the three types (`IsFGCFactor`),
* states the `⟹` half as an **induction principle** (`IsFGCRing.factor_induction`), and
* **derives both rules from it**: `IsFGCRing.hasFaithfulSummand` (`T517`) and
  `IsFGCRing.isNoetherianRing_of_countable` (`T538`).

`factor_induction` is in turn derived from exactly **two** published kernels, via the
idempotent splitting in `DartLean/Slop/Valuation/FGCDecomposition.lean`:

1. `IsFGCRing.finite_minimalPrimes` — **Brandal & Wiegand 1978, Lemma 3**: an FGC ring has only
   finitely many minimal primes (proof: patch topology on `spec R`, `βℕ ∖ ℕ`, Hindman's theorem);
2. `IsFGCFactor.of_isFGCRing_of_unique_minimalPrime` — **Vámos 1977, Theorem B**: an FGC ring with
   a unique minimal prime is one of the three types.  This is now **assembled here**, from Gill's
   theorem (`isAlmostMaximalValuation_of_isFGCRing`, `DartLean/Slop/Valuation/GillLocalFGC.lean`),
     kernel 1
   again, and the machinery of `DartLean/Slop/Valuation/FGCWaist.lean` — including **Vámos's
     Lemmas 9 and 12**
   (`IsFGCRing.le_total_of_le_minimalPrime`, `IsFGCRing.existsUnique_maximal_of_isDomain`), which
   are now proved there.
Everything else — comaximality of the minimal primes, the Chinese remainder theorem, lifting the
idempotents through the nilradical, and the passage from a finite product to iterated binary
products — is machine-checked in `DartLean/Slop/Valuation/FGCDecomposition.lean`.

## Deliberate weakenings of 9.1

`IsFGCFactor` is *weaker* than Brandal's list, so kernel 2 above is a weaker statement than 9.1
(and is implied by it):

* type (I) is stated as an **almost** maximal valuation ring (`P165`), not a maximal one — a
  maximal valuation ring is almost maximal, and almost maximality is all either rule needs;
* type (II) is Brandal's literal "almost maximal Bézout domain" (a Bézout domain all of whose
  proper quotients are linearly compact) rather than the equivalent "`h`-local + locally almost
  maximal" repackaging, because that is the form `CountableMaximal.lean` consumes directly;
* type (III) is DART's `PROP_000167` verbatim (`Torch.IsTorch`).

## A by-product: there is no countable torch ring

`Torch.not_isTorch_of_countable` below is new, and it is what makes the type (III)
row of `T538` work.  Previous accounting for `T538` assumed the torch case would be handled by
Brandal's Theorem 2.9 ("`h`-local + locally almost maximal ⟹ proper quotients linearly compact"),
but `DartLean/Slop/CommutativeAlgebra/HLocal.lean`'s version of 2.9 carries `[IsDomain R]`, and a
    torch ring is never a domain
(its minimal prime is nonzero and nil).  It turns out the case is **vacuous**: a countable torch
ring does not exist, because each `R_m` is then a countable almost maximal valuation ring, hence
Noetherian, and Krull's intersection theorem forces the nonzero nil minimal prime `P` to die in
every `R_m`, i.e. `P = 0`.
-/

@[expose] public section

universe u

namespace DartLean



/-! ## `PROP_000167`'s local predicates versus `P164`/`P165` -/

namespace Torch

/-- `PROP_000167`'s congruence clause implies `P164`'s: pairwise solvability in the
`∃ x, x - r i ∈ b i ∧ x - r j ∈ b j` form gives `r i - r j ∈ b i ⊔ b j`. -/
theorem IsMaximalCongruence.congruenceSolvable {A : Type u} [CommRing A]
    (h : IsMaximalCongruence A) : CongruenceSolvable A := by
  intro ι b r hpair
  refine h ι r b fun i j => ?_
  obtain ⟨x, hi, hj⟩ := hpair i j
  have hrw : r i - r j = -(x - r i) + (x - r j) := by ring
  rw [hrw]
  exact Submodule.add_mem _ (Ideal.mem_sup_left (Submodule.neg_mem _ hi))
    (Ideal.mem_sup_right hj)

/-- A torch ring is nontrivial: its minimal prime is nonzero. -/
theorem IsTorch.nontrivial {A : Type u} [CommRing A] (h : IsTorch A) : Nontrivial A := by
  obtain ⟨-, ⟨P, -, -, hP0, -, -⟩, -, -⟩ := h
  rcases subsingleton_or_nontrivial A with hs | hs
  · refine absurd (Ideal.ext fun z => ?_) hP0
    rw [Subsingleton.elim z (0 : A)]
    simp
  · exact hs

/-- `PROP_000167`'s "almost maximal valuation ring" clause is `P165`'s
`IsAlmostMaximalValuation`. -/
theorem IsAlmostMaximalValuationRing.isAlmostMaximalValuation {A : Type u} [CommRing A]
    (h : IsAlmostMaximalValuationRing A) : IsAlmostMaximalValuation A :=
  ⟨h.1, fun I hI => (h.2 I hI).2.congruenceSolvable⟩

end Torch

/-! ## The three indecomposable types -/

/-- The three types occurring in Brandal's Main Theorem 9.1, in the (weakened) form that the two
FGC-as-hypothesis rules actually consume:

1. an **almost maximal valuation ring** (`P165`; Brandal says *maximal*, which is stronger);
2. an **almost maximal Bézout domain** — a Bézout domain all of whose proper quotients are
   linearly compact;
3. a **torch ring** (`P167`). -/
def IsFGCFactor (A : Type u) [CommRing A] : Prop :=
  IsAlmostMaximalValuation A ∨
    (IsDomain A ∧ IsBezout A ∧ ∀ I : Ideal A, I ≠ ⊥ → IsLinearlyCompact (A ⧸ I) (A ⧸ I)) ∨
    Torch.IsTorch A

/-- The trivial ring is an `IsFGCFactor`: it is (vacuously) an almost maximal valuation ring. -/
theorem IsFGCFactor.of_subsingleton {A : Type u} [CommRing A] (h : Subsingleton A) :
    IsFGCFactor A := by
  have hle : ∀ I J : Ideal A, I ≤ J := by
    intro I J x _
    rw [Subsingleton.elim x (0 : A)]
    exact J.zero_mem
  exact Or.inl ⟨fun I J ↦ Or.inl (hle I J), fun I hI ↦ absurd (le_antisymm (hle I ⊥) bot_le) hI⟩

/-- **The indecomposable case of the FGC classification** — Vámos, *The decomposition of finitely
generated modules and fractionally self-injective rings*, J. LMS (2) 16 (1977), **Theorem B**
(p. 218), equivalently Brandal LNM 723 Main Theorem 9.1 restricted to a ring with a *unique*
minimal prime: an FGC ring whose spectrum has a smallest point is a maximal valuation ring, an
almost maximal Bézout domain, or a torch ring.

This is the **second of the two remaining kernels** of the FGC classification (the first is
`IsFGCRing.finite_minimalPrimes`, Brandal–Wiegand 1978 Lemma 3).  Everything between them and the
two consuming rules is machine-checked below.

The trichotomy is now fully assembled, and its three ingredients are separated out:

* **`A` local** — Gill's theorem (`isAlmostMaximalValuation_of_isFGCRing`,
    `DartLean/Slop/Valuation/GillLocalFGC.lean`)
  makes `A` an almost maximal valuation ring outright;
* **`A` not local, `P = 0`** — `A` is an FGC *domain*, so
  `IsFGCRing.isLinearlyCompact_quotient_of_isDomain` (`DartLean/Slop/Valuation/FGCWaist.lean`)
    makes it an almost
  maximal Bézout domain.  That routes through `h`-locality, whose finiteness clause is kernel 1
  applied to `A ⧸ J` and whose uniqueness clause is **Vámos's Lemma 12**
  (`IsFGCRing.existsUnique_maximal_of_isDomain`, proved in `DartLean/Slop/Valuation/FGCWaist.lean`);
* **`A` not local, `P ≠ 0`** — `A` is a torch ring; every clause of `PROP_000167` is discharged
  here except that `P` is uniserial, which is **Vámos's Lemma 9**
  (`IsFGCRing.le_total_of_le_minimalPrime`, proved in `DartLean/Slop/Valuation/FGCWaist.lean`).

`P` is *stated* rather than quantified because that is the form
`IsFGCRing.exists_idempotent_decomposition` produces. -/
theorem IsFGCFactor.of_isFGCRing_of_unique_minimalPrime {A : Type u} [CommRing A]
    (hA : IsFGCRing A) (P : Ideal A) (hP : P.IsPrime)
    (hmin : ∀ Q : Ideal A, Q.IsPrime → P ≤ Q) : IsFGCFactor A := by
  classical
  rcases subsingleton_or_nontrivial A with hs | _
  · exact IsFGCFactor.of_subsingleton hs
  by_cases hloc : IsLocalRing A
  · exact Or.inl (isAlmostMaximalValuation_of_isFGCRing hA)
  by_cases hP0 : P = ⊥
  · -- type (II): `A` is an FGC domain, hence an almost maximal Bézout domain
    subst hP0
    have : (⊥ : Ideal A).IsPrime := hP
    have : IsDomain A := IsDomain.of_bot_isPrime A
    exact Or.inr (Or.inl ⟨inferInstance, isBezout_of_isFGCRing hA,
      fun _ hI => hA.isLinearlyCompact_quotient_of_isDomain hI⟩)
  · -- type (III): `A` is a torch ring
    refine Or.inr (Or.inr ⟨hloc, ⟨P, hP, hmin, hP0,
      hA.le_total_of_le_minimalPrime hP hmin, ?_, ?_⟩, isBezout_of_isFGCRing hA, ?_⟩)
    · exact (Ideal.Quotient.isDomain_iff_prime P).mpr hP
    · have : IsDomain (A ⧸ P) := (Ideal.Quotient.isDomain_iff_prime P).mpr hP
      exact (hA.quotient P).isHLocal_of_isDomain
    · intro m hm
      have : m.IsPrime := hm.isPrime
      exact Torch.isAlmostMaximalValuationRing_of_isAlmostMaximalValuation
        (hA.isAlmostMaximalValuation_localization m)

/-- **Brandal, LNM 723, Main Theorem 9.1** (the direction used as a hypothesis), phrased as an
induction principle: an FGC ring is built from `IsFGCFactor`s by finitely many binary products, up
to ring isomorphism, so any property of commutative rings that holds for the factors and is stable
under binary products and ring isomorphism holds for every FGC ring.

`T517` and `T538` are both derived from it below.  It is itself derived
from the two kernels `IsFGCRing.finite_minimalPrimes` (Brandal–Wiegand 1978 Lemma 3) and
`IsFGCFactor.of_isFGCRing_of_unique_minimalPrime` (Vámos Theorem B) via the idempotent splitting
`IsFGCRing.exists_idempotent_decomposition`.

The `motive` needs no `IsFGCRing` hypothesis on the pieces: FGC is inherited by factors of a
product anyway, and neither consumer needs it. -/
theorem IsFGCRing.factor_induction {motive : ∀ (A : Type u) [CommRing A], Prop}
    (hfactor : ∀ (A : Type u) [CommRing A], IsFGCFactor A → motive A)
    (hprod : ∀ (A B : Type u) [CommRing A] [CommRing B], motive A → motive B → motive (A × B))
    (hequiv : ∀ (A B : Type u) [CommRing A] [CommRing B], (A ≃+* B) → motive A → motive B)
    {R : Type u} [CommRing R] (hR : IsFGCRing R) : motive R := by
  obtain ⟨ι, hft, e, hbij, huniq⟩ := hR.exists_idempotent_decomposition
  have := hft
  have key : ∀ i, motive (R ⧸ Ideal.span {1 - e i}) := by
    intro i
    obtain ⟨P, hP, hPmin⟩ := huniq i
    exact hfactor _ (IsFGCFactor.of_isFGCRing_of_unique_minimalPrime (hR.quotient _) P hP hPmin)
  have hpi := motive_pi (motive := motive)
    (fun A _ hs ↦ hfactor A (IsFGCFactor.of_subsingleton hs)) hprod hequiv ι
    (fun i ↦ R ⧸ Ideal.span {1 - e i}) key
  exact hequiv _ _ (RingEquiv.ofBijective _ hbij).symm hpi

/-! ## `T517`: every FGC ring has Vámos's faithful-summand property -/

/-- Each of the three types has the faithful-summand property.  All three are already proved in
the repository: `T505`'s engine for (I), the `I = 0` case of Vámos's Lemma 11 for (II), and
`T504`'s engine for (III). -/
theorem IsFGCFactor.hasFaithfulSummand {A : Type u} [CommRing A] (h : IsFGCFactor A) :
    Vamos.HasFaithfulSummand A := by
  rcases h with hamv | ⟨hdom, hbez, _⟩ | htorch
  · exact Vamos.hasFaithfulSummand_of_isAlmostMaximalValuation hamv
  · have := hdom
    have : Nontrivial A := IsDomain.toNontrivial
    have := hbez
    exact Vamos.hasFaithfulSummand_of_isBezout_domain
  · have := htorch.nontrivial
    obtain ⟨_, ⟨P, hPp, hPmin, hP0, hPuni, _⟩, hbez, hloc⟩ := htorch
    have := hbez
    exact Torch.hasFaithfulSummand hPp hPmin hPuni hP0
      fun n hn => (hloc n hn).isAlmostMaximalValuation

/-- **Vámos's Lemma 11 for an arbitrary FGC ring**: every finitely generated faithful module over
an FGC ring surjects onto the ring.  This is `T517`. -/
theorem IsFGCRing.hasFaithfulSummand {R : Type u} [CommRing R] (hR : IsFGCRing R) :
    Vamos.HasFaithfulSummand R :=
  IsFGCRing.factor_induction (motive := fun A _ => Vamos.HasFaithfulSummand A)
    (fun _ _ h => h.hasFaithfulSummand)
    (fun _ _ _ _ hA hB => hA.prod hB)
    (fun _ _ _ _ e hA => hA.of_ringEquiv e) hR

/-! ## `T538`: there is no countable torch ring -/

namespace Torch

/-- **There is no countable torch ring.**

Let `R` be a torch ring with (nonzero, nil) minimal prime `P`, and let `m` be a maximal ideal.
`R_m` is an almost maximal valuation ring, and countability makes it Noetherian
(`IsAlmostMaximalValuation.isPrincipalIdealRing_of_countable`, Shores–Wiegand's cardinality step).
Because `R` is not local, `P ≠ m`, so there is `x ∈ m \ P`; because `P ≠ 0` there is `t ≠ 0` in
`P`, and `m` may be chosen to contain `Ann t`, so `t` survives in `R_m`.  The ideals of `R_m` are
totally ordered, so either `t` lies in every power of `(x)` — impossible by Krull's intersection
theorem — or some `xⁿ` is a multiple of `t`, which is nilpotent; then `xᴺ` dies in `R_m`, so
`s xᴺ = 0` for some `s ∉ m`, so `s x` is nilpotent, so `s x ∈ P`, so `x ∈ P` (as `s ∉ P`).
Contradiction.

Consequently the type (III) row of `T538` is **vacuous**, which is what makes that rule provable
from `IsFGCRing.factor_induction` with the material currently in the repository. -/
theorem not_isTorch_of_countable {R : Type u} [CommRing R] [Countable R]
    (hT : IsTorch R) : False := by
  have hnt : Nontrivial R := hT.nontrivial
  obtain ⟨hnl, ⟨P, hPp, hPmin, hP0, _hPuni, _hPhl⟩, hbez, hlocAM⟩ := hT
  -- a nonzero element of `P`, and a maximal ideal containing its annihilator
  obtain ⟨t, htP, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  have hann : Ideal.torsionOf R R t ≠ ⊤ := by
    intro h
    have h1 : (1 : R) ∈ Ideal.torsionOf R R t := h ▸ Submodule.mem_top
    rw [Ideal.mem_torsionOf_iff, one_smul] at h1
    exact ht0 h1
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hann
  have hPm : P ≤ m := hPmin m hm.isPrime
  -- `R` is not local, so `P ≠ m`, so there is `x ∈ m \ P`
  have hnotle : ¬ (m ≤ P) := by
    intro hmP
    refine hnl (IsLocalRing.of_unique_max_ideal ⟨m, hm, fun m' hm' => ?_⟩)
    have h1 : m ≤ m' := le_trans hmP (hPmin m' hm'.isPrime)
    exact (hm.eq_of_le hm'.ne_top h1).symm
  obtain ⟨x, hxm, hxP⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
  -- the localization at `m`
  have : m.IsPrime := hm.isPrime
  have hcA : Countable (Localization.AtPrime m) := by
    have hsurj : Function.Surjective
        (fun p : R × m.primeCompl => Localization.mk p.1 p.2) := by
      intro z
      induction z using Localization.induction_on with
      | H p => exact ⟨(p.1, p.2), rfl⟩
    exact hsurj.countable
  have hA : IsAlmostMaximalValuation (Localization.AtPrime m) :=
    (hlocAM m hm).isAlmostMaximalValuation
  have : IsPrincipalIdealRing (Localization.AtPrime m) := hA.isPrincipalIdealRing_of_countable
  have : IsNoetherianRing (Localization.AtPrime m) := inferInstance
  set A := Localization.AtPrime m with hAdef
  set T : A := algebraMap R A t with hTdef
  set y : A := algebraMap R A x with hydef
  -- `t` survives in `A`
  have hT0 : T ≠ 0 := by
    intro h
    obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl (S := A) t).mp h
    exact s.property (hle (by rw [Ideal.mem_torsionOf_iff, smul_eq_mul]; exact hs))
  -- `x` lands in the maximal ideal of `A`
  have hyMax : y ∈ IsLocalRing.maximalIdeal A :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff A m x).mpr hxm
  have hspan : Ideal.span ({y} : Set A) ≠ ⊤ := fun h =>
    (IsLocalRing.maximalIdeal.isMaximal A).ne_top
      (Ideal.eq_top_of_isUnit_mem _ hyMax (Ideal.span_singleton_eq_top.mp h))
  -- Krull: some power of `y` is a multiple of `T`
  obtain ⟨j, hj⟩ : ∃ j : ℕ, y ^ j ∈ Ideal.span ({T} : Set A) := by
    by_contra hc
    push Not at hc
    have hmem : T ∈ ⨅ j : ℕ, (Ideal.span ({y} : Set A)) ^ j := by
      refine Submodule.mem_iInf _ |>.mpr fun j => ?_
      rcases hA.1 (Ideal.span {T}) (Ideal.span {y ^ j}) with hle' | hle'
      · rw [Ideal.span_singleton_pow]
        exact hle' (Ideal.mem_span_singleton_self T)
      · exact absurd (hle' (Ideal.mem_span_singleton_self _)) (hc j)
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ hspan, Ideal.mem_bot] at hmem
    exact hT0 hmem
  -- `t` is nilpotent, so a power of `x` dies in `A`
  have htnil : IsNilpotent t := by
    have hPnil : P ≤ nilradical R := by
      rw [nilradical_eq_sInf]
      exact le_sInf fun J hJ => hPmin J hJ
    exact mem_nilradical.mp (hPnil htP)
  obtain ⟨k, hk⟩ := htnil
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hj
  have hTk : T ^ k = 0 := by rw [hTdef, ← map_pow, hk, map_zero]
  have hyjk : (y ^ j) ^ k = 0 := by rw [← hc, mul_pow, hTk, mul_zero]
  have hy0 : y ^ (j * k + 1) = 0 := by rw [pow_succ, pow_mul, hyjk, zero_mul]
  have hxmap : algebraMap R A (x ^ (j * k + 1)) = 0 := by rw [map_pow]; exact hy0
  obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl (S := A) _).mp hxmap
  -- hence `s * x` is nilpotent, hence in `P`, hence `x ∈ P`
  have hsx : ((s : R) * x) ^ (j * k + 1) = 0 := by
    rw [mul_pow, pow_succ, mul_assoc, hs, mul_zero]
  have hmemP : (s : R) * x ∈ P := hPp.mem_of_pow_mem (j * k + 1) (by rw [hsx]; exact P.zero_mem)
  rcases hPp.mem_or_mem hmemP with hsP | hxP'
  · exact s.property (hPm hsP)
  · exact hxP hxP'

end Torch

/-! ## `T538`: a countable FGC ring is Noetherian -/

/-- Each of the three types is Noetherian when countable: (I) by Shores–Wiegand's cardinality
argument, (II) by the same argument applied to the proper quotients, (III) vacuously
(`Torch.not_isTorch_of_countable`). -/
theorem IsFGCFactor.isNoetherianRing_of_countable {A : Type u} [CommRing A] [Countable A]
    (h : IsFGCFactor A) : IsNoetherianRing A := by
  rcases h with hamv | ⟨_, _, hlc⟩ | htorch
  · have : IsPrincipalIdealRing A := hamv.isPrincipalIdealRing_of_countable
    infer_instance
  · exact isNoetherianRing_of_isLinearlyCompact_quotient hlc
  · exact (Torch.not_isTorch_of_countable htorch).elim

/-- **A countable FGC ring is Noetherian** — the residue of `T538`. -/
theorem IsFGCRing.isNoetherianRing_of_countable {R : Type u} [CommRing R] [Countable R]
    (hR : IsFGCRing R) : IsNoetherianRing R := by
  refine IsFGCRing.factor_induction
    (motive := fun A _ => Countable A → IsNoetherianRing A) ?_ ?_ ?_ hR ‹Countable R›
  · intro A _ h hc
    exact h.isNoetherianRing_of_countable
  · intro A B _ _ hA hB hc
    have : Countable A := Function.Injective.countable
      (f := fun a : A => ((a, 0) : A × B)) fun a b hab => (Prod.mk.injEq _ _ _ _ ▸ hab).1
    have : Countable B := Function.Injective.countable
      (f := fun b : B => ((0, b) : A × B)) fun a b hab => (Prod.mk.injEq _ _ _ _ ▸ hab).2
    have := hA ‹Countable A›
    have := hB ‹Countable B›
    infer_instance
  · intro A B _ _ e hA hc
    have : Countable A := Function.Injective.countable (f := e) e.injective
    have := hA ‹Countable A›
    exact isNoetherianRing_of_ringEquiv A e

end DartLean
