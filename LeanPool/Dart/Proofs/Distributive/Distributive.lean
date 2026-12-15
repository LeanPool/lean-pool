/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import TauCeti.RingTheory.Semisimple.RegularIsotypicComponent
public import LeanPool.Dart.Proofs.ChainConditions.JonahACCP
import LeanPool.Dart.Proofs.Injectivity.AB5Star

/-! # Distributive submodule lattices and the nilpotency of the radical

Finiteness and nilpotency consequences of distributivity of the lattice of (left) ideals.

* `eq_bot_of_linearEquiv_of_disjoint`: in a module with distributive submodule lattice, two
  disjoint isomorphic submodules are zero (the graph of the isomorphism is a third submodule).
* `module_finite_of_distrib`: a semisimple module with distributive submodule lattice is
  finitely generated (the simple summands are pairwise non-isomorphic, hence finitely many).
* `distrib_of_injective`, `distrib_of_surjective`, `distrib_of_restrictScalars`: distributivity
  passes to submodules, quotients, and along a quotient ring `R ⧸ J`.
* `fg_top_quotient_of_distrib`: `J ⧸ J²` is finitely generated when `R ⧸ J` is semisimple.
* `fg_of_distrib_of_isLeftTNilpotent`: the radical is finitely generated (Nakayama).
* `isNilpotent_of_fg_of_isLeftTNilpotent`: a finitely generated left T-nilpotent two-sided ideal
  is nilpotent, by König's lemma (`HasLongWords`, `exists_hasLongWords_mul`, `span_pow_eq`).
* `isNilpotent_jacobson_of_distrib_of_isLeftTNilpotent`: for a left distributive ring with
  `R ⧸ J(R)` semisimple and `J(R)` left T-nilpotent, `J(R)` is nilpotent.

This is the same-side route to DART `LOG_000226` (left distributive left perfect rings are
semiprimary), proved for same-side distributivity and left T-nilpotence; it serves the perfect
(`P82`) and semiprimary properties. The version allowing T-nilpotence on either side is in
`DartLean.Slop.Distributive.DistributiveCorner`.
-/

@[expose] public section

universe u v

namespace DartLean

section Diamond

variable {S : Type u} [Ring S] {M : Type v} [AddCommGroup M] [Module S M]

/-- **The diamond obstruction to distributivity.** In a module whose submodule lattice is
distributive, no two disjoint submodules are isomorphic unless they are zero: the graph of an
isomorphism `e : A ≃ₗ B` is a third submodule `G` with `A ⊓ G = ⊥` and `A ≤ B ⊔ G`, so
`A = A ⊓ (B ⊔ G) = (A ⊓ B) ⊔ (A ⊓ G) = ⊥`. -/
theorem eq_bot_of_linearEquiv_of_disjoint
    (hd : ∀ A B C : Submodule S M, A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C))
    {A B : Submodule S M} (hAB : Disjoint A B) (e : A ≃ₗ[S] B) : A = ⊥ := by
  set f : A →ₗ[S] M := A.subtype + B.subtype ∘ₗ (e : A →ₗ[S] B) with hf
  have hfa : ∀ a : A, f a = (a : M) + ((e a : B) : M) := fun a => rfl
  set G := LinearMap.range f with hG
  have hABbot : A ⊓ B = ⊥ := disjoint_iff.mp hAB
  have hAle : A ≤ B ⊔ G := by
    intro x hx
    have h1 : f ⟨x, hx⟩ ∈ G := LinearMap.mem_range_self _ _
    have h2 : ((e ⟨x, hx⟩ : B) : M) ∈ B := (e ⟨x, hx⟩).property
    have hxeq : x = f ⟨x, hx⟩ - ((e ⟨x, hx⟩ : B) : M) := by rw [hfa]; simp
    rw [hxeq]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right h1) (Submodule.mem_sup_left h2)
  have hAG : A ⊓ G = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxA, y, rfl⟩
    have hy : ((e y : B) : M) ∈ A ⊓ B := by
      refine ⟨?_, (e y).property⟩
      have : ((e y : B) : M) = f y - (y : M) := by rw [hfa]; abel
      rw [this]
      exact Submodule.sub_mem _ hxA y.property
    rw [hABbot] at hy
    have hy0 : e y = 0 := Subtype.ext (by simpa using hy)
    have : y = 0 := by simpa using congrArg e.symm hy0
    simp [this, map_zero]
  have hkey := hd A B G
  rw [inf_eq_left.mpr hAle, hABbot, hAG, bot_sup_eq] at hkey
  exact hkey

end Diamond

section Finite

variable {S : Type u} [Ring S] [IsSemisimpleRing S] {M : Type v} [AddCommGroup M] [Module S M]

/-- **A semisimple module with distributive submodule lattice is finitely generated.**

Decompose `M` as an independent supremum of simple submodules. Distributivity makes the pieces
pairwise non-isomorphic (`eq_bot_of_linearEquiv_of_disjoint`), and over a semisimple ring there
are only finitely many isomorphism classes of simple modules
(`TauCeti.finite_of_pairwise_not_linearEquiv`), so the family is finite; a finite supremum of
cyclic submodules is finitely generated. -/
theorem module_finite_of_distrib
    (hd : ∀ A B C : Submodule S M, A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C)) :
    Module.Finite S M := by
  classical
  obtain ⟨s, hind, hsup, hsimple⟩ := IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top S M
  have hsimple' : ∀ N : s, IsSimpleModule S ((N : Submodule S M) : Type v) :=
    fun N => hsimple N N.property
  have hfin : Finite s := by
    refine TauCeti.finite_of_pairwise_not_linearEquiv (R := S)
      (fun N : s => ((N : Submodule S M) : Type v)) ?_
    rintro i j ⟨e⟩
    by_contra hij
    have hdisj : Disjoint (i : Submodule S M) (j : Submodule S M) :=
      hind.pairwiseDisjoint i.property j.property (fun h => hij (Subtype.ext h))
    exact (isSimpleModule_iff_isAtom.mp (hsimple i i.property)).ne_bot
      (eq_bot_of_linearEquiv_of_disjoint hd hdisj e)
  refine ⟨?_⟩
  rw [← hsup]
  have : sSup s = ⨆ N : s, (N : Submodule S M) := by
    rw [sSup_eq_iSup']
  rw [this]
  have := hfin
  refine Submodule.fg_iSup _ ?_
  intro N
  have hatom : IsAtom (N : Submodule S M) := isSimpleModule_iff_isAtom.mp (hsimple N N.property)
  obtain ⟨x, hxN, hx0⟩ := Submodule.ne_bot_iff _ |>.mp hatom.ne_bot
  have hspan : Submodule.span S {x} = (N : Submodule S M) := by
    rcases (hatom.le_iff).mp
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxN)) with h | h
    · refine absurd ?_ hx0
      have hx : x ∈ Submodule.span S ({x} : Set M) := Submodule.mem_span_singleton_self x
      rw [h] at hx
      simpa using hx
    · exact h
  exact hspan ▸ Submodule.fg_span_singleton x

end Finite

section Transfer

variable {R : Type u} [Ring R]

/-- Distributivity of the submodule lattice is inherited by submodules: transport along an
injective linear map. -/
theorem distrib_of_injective {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (f : M →ₗ[R] N) (hf : Function.Injective f)
    (hd : ∀ A B C : Submodule R N, A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C))
    (A B C : Submodule R M) : A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C) := by
  refine Submodule.map_injective_of_injective hf ?_
  rw [Submodule.map_inf _ hf, Submodule.map_sup, Submodule.map_sup, Submodule.map_inf _ hf,
    Submodule.map_inf _ hf]
  exact hd _ _ _

/-- Distributivity of the submodule lattice is inherited by quotients: transport along a
surjective linear map. -/
theorem distrib_of_surjective {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (f : M →ₗ[R] N) (hf : Function.Surjective f)
    (hd : ∀ A B C : Submodule R M, A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C))
    (A B C : Submodule R N) : A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C) := by
  refine Submodule.comap_injective_of_surjective hf ?_
  rw [Submodule.comap_inf, comap_sup_of_surjective hf, comap_sup_of_surjective hf,
    Submodule.comap_inf, Submodule.comap_inf]
  exact hd _ _ _

/-- Distributivity of the `R`-submodule lattice of a module on which a quotient ring `S` of `R`
acts descends to the `S`-submodule lattice (the two lattices are the same). -/
theorem distrib_of_restrictScalars {S : Type u} [Ring S] [SMul R S] {M : Type v} [AddCommGroup M]
    [Module R M] [Module S M] [IsScalarTower R S M]
    (hd : ∀ A B C : Submodule R M, A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C))
    (A B C : Submodule S M) : A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C) := by
  refine Submodule.restrictScalars_injective R S M ?_
  simp only [Submodule.restrictScalars_inf, Submodule.restrictScalars_sup]
  exact hd _ _ _

end Transfer

section FG

variable {R : Type u} [Ring R]

/-- The `R`-span and the `(R ⧸ J)`-span of a set agree, for any module on which both act
compatibly. (Mathlib's `Submodule.restrictScalars_span` needs a commutative base ring.) -/
theorem span_restrictScalars_quotient {J : Ideal R} [J.IsTwoSided]
    {X : Type v} [AddCommGroup X] [Module R X] [Module (R ⧸ J) X] [IsScalarTower R (R ⧸ J) X]
    (s : Set X) :
    (Submodule.span (R ⧸ J) s).restrictScalars R = Submodule.span R s := by
  refine le_antisymm ?_ (Submodule.span_le.mpr Submodule.subset_span)
  intro x hx
  refine Submodule.span_induction (p := fun y _ => y ∈ Submodule.span R s)
    (fun y hy => Submodule.subset_span hy) (Submodule.zero_mem _)
    (fun _ _ _ _ h1 h2 => Submodule.add_mem _ h1 h2) ?_ hx
  rintro a m - hm
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  have h1 : r • (1 : R ⧸ J) = Ideal.Quotient.mk J r := by
    have h : r • (Submodule.Quotient.mk (1 : R) : R ⧸ J) = Submodule.Quotient.mk (r • (1 : R)) :=
      rfl
    simpa using h
  have hsm : (Ideal.Quotient.mk J r) • m = r • m := by rw [← h1, smul_assoc, one_smul]
  rw [hsm]
  exact Submodule.smul_mem _ r hm

variable (J : Ideal R) [J.IsTwoSided]

/-- **`J ⧸ J²` is finitely generated** when the lattice of left ideals of `R` is distributive and
`R ⧸ J` is semisimple. -/
theorem fg_top_quotient_of_distrib [IsSemisimpleRing (R ⧸ J)]
    (hd : ∀ A B C : Ideal R, A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C)) :
    (⊤ : Submodule R (↥J ⧸ (J • (⊤ : Submodule R ↥J)))).FG := by
  have hd1 : ∀ A B C : Submodule R ↥J, A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C) :=
    distrib_of_injective J.subtype Subtype.val_injective hd
  have hd2 : ∀ A B C : Submodule R (↥J ⧸ (J • (⊤ : Submodule R ↥J))),
      A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C) :=
    distrib_of_surjective _ (Submodule.mkQ_surjective _) hd1
  have hd3 : ∀ A B C : Submodule (R ⧸ J) (↥J ⧸ (J • (⊤ : Submodule R ↥J))),
      A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C) := distrib_of_restrictScalars hd2
  have hfin : Module.Finite (R ⧸ J) (↥J ⧸ (J • (⊤ : Submodule R ↥J))) :=
    module_finite_of_distrib hd3
  obtain ⟨s, hs⟩ := hfin.fg_top
  refine ⟨s, ?_⟩
  have hspan := span_restrictScalars_quotient (J := J)
    (X := ↥J ⧸ (J • (⊤ : Submodule R ↥J))) (s : Set _)
  rw [hs] at hspan
  simpa using hspan.symm

/-- **The Jacobson radical of a distributive left perfect ring is finitely generated.**

`J ⧸ J²` is finitely generated by `fg_top_quotient_of_distrib`, and Nakayama's lemma for a left
T-nilpotent ideal (`eq_of_le_sup_smul`, valid for arbitrary modules) lifts a finite generating set
of `J ⧸ J²` to one of `J`. -/
theorem fg_of_distrib_of_isLeftTNilpotent [IsSemisimpleRing (R ⧸ J)]
    (hT : IsLeftTNilpotent J) (hd : ∀ A B C : Ideal R, A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C)) :
    J.FG := by
  classical
  set K : Submodule R ↥J := J • (⊤ : Submodule R ↥J) with hK
  obtain ⟨s, hs⟩ := fg_top_quotient_of_distrib J hd
  choose g hg using K.mkQ_surjective
  set N : Submodule R ↥J := Submodule.span R (g '' (s : Set (↥J ⧸ K))) with hN
  have hmapN : N.map K.mkQ = ⊤ := by
    rw [hN, Submodule.map_span]
    have himg : K.mkQ '' (g '' (s : Set (↥J ⧸ K))) = (s : Set (↥J ⧸ K)) := by
      rw [← Set.image_comp]
      ext x
      simp [hg]
    rw [himg, hs]
  have hsup : (⊤ : Submodule R ↥J) ≤ N ⊔ J • (⊤ : Submodule R ↥J) := by
    intro x _
    have hx : x ∈ Submodule.comap K.mkQ (N.map K.mkQ) := by rw [hmapN]; trivial
    rw [Submodule.comap_map_eq, Submodule.ker_mkQ] at hx
    exact hx
  have htop : (⊤ : Submodule R ↥J) = N := eq_of_le_sup_smul hT le_top hsup
  have hfg : (⊤ : Submodule R ↥J).FG := by
    rw [htop, hN]
    exact Submodule.fg_span (Set.Finite.image _ s.finite_toSet)
  exact (Submodule.fg_top J).mp hfg

end FG

section Konig

open scoped Pointwise

variable {R : Type u} [Ring R]

/-- The powers of a finitely generated two-sided ideal are spanned by the **words** in a fixed
finite generating set: `J = span G` gives `J ^ n = span (G ^ n)` with `G ^ n` the pointwise power
of the set `G` (all products of `n` generators). Two-sidedness of `J` is what lets the scalars be
pushed past a generator. -/
theorem span_pow_eq (G : Set R) [(Ideal.span G).IsTwoSided] (n : ℕ) :
    (Ideal.span G) ^ n = Ideal.span (G ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hts : (Ideal.span (G ^ n)).IsTwoSided := ih ▸ inferInstance
    calc (Ideal.span G) ^ (n + 1) = (Ideal.span G) ^ n * Ideal.span G := Submodule.pow_succ _
      _ = Ideal.span (G ^ n) * Ideal.span G := by rw [ih]
      _ = Ideal.span (G ^ n * G) := Ideal.span_mul_span _ _
      _ = Ideal.span (G ^ (n + 1)) := by rw [← pow_succ]


/-- `x` has arbitrarily long nonzero right extensions by words in `G`. -/
def HasLongWords (G : Set R) (x : R) : Prop := ∀ n : ℕ, ∃ y ∈ G ^ n, x * y ≠ 0

theorem ne_zero_of_hasLongWords {G : Set R} {x : R} (h : HasLongWords G x) : x ≠ 0 := by
  obtain ⟨y, hy, hxy⟩ := h 0
  rw [pow_zero, Set.mem_one] at hy
  subst hy
  simpa using fun hx => hxy (by rw [hx, zero_mul])

theorem hasLongWords_one {G : Set R} [(Ideal.span G).IsTwoSided]
    (h : ∀ n : ℕ, (Ideal.span G) ^ n ≠ ⊥) : HasLongWords G 1 := by
  intro n
  have hne : Ideal.span (G ^ n) ≠ ⊥ := by rw [← span_pow_eq]; exact h n
  by_contra hcon
  push Not at hcon
  exact hne (Submodule.span_eq_bot.mpr fun y hy => by simpa using hcon y hy)

/-- **The pigeonhole step of König's lemma.** If `x` has arbitrarily long nonzero extensions and
`G` is finite, then some single generator `g` already has that property for `x * g`. -/
theorem exists_hasLongWords_mul {G : Finset R} {x : R} (h : HasLongWords (G : Set R) x) :
    ∃ g ∈ G, HasLongWords (G : Set R) (x * g) := by
  classical
  by_contra hcon
  push Not at hcon
  simp only [HasLongWords] at hcon
  push Not at hcon
  choose m hm using hcon
  set N := G.attach.sup (fun g => m g.val g.property) with hN
  obtain ⟨y, hy, hxy⟩ := h (N + 1)
  rw [pow_succ'] at hy
  obtain ⟨g, hg, z, hz, rfl⟩ := Set.mem_mul.mp hy
  have hgN : m g hg ≤ N := by
    refine Finset.le_sup (f := fun g : {a // a ∈ G} => m g.val g.property) (b := ⟨g, hg⟩) ?_
    exact Finset.mem_attach _ _
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hgN
  rw [hk, pow_add] at hz
  obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_mul.mp hz
  refine hxy ?_
  have h0 : x * g * u = 0 := by
    have := hm g hg u hu
    simpa using this
  calc x * (g * (u * v)) = (x * g * u) * v := by noncomm_ring
    _ = 0 := by rw [h0, zero_mul]

/-- **A finitely generated left T-nilpotent two-sided ideal is nilpotent.**

`J = span G` with `G` finite makes `J ^ n` the span of the words of length `n` in `G`
(`span_pow_eq`), so `J ^ n ≠ ⊥` for all `n` means the tree of nonzero words is infinite. It is
finitely branching, so König's lemma — implemented as the greedy recursion
`exists_hasLongWords_mul` — produces a single sequence in `G` all of whose initial products are
nonzero, contradicting left T-nilpotence. -/
theorem isNilpotent_of_fg_of_isLeftTNilpotent {J : Ideal R} [J.IsTwoSided] (hfg : J.FG)
    (hT : IsLeftTNilpotent J) : IsNilpotent J := by
  classical
  obtain ⟨G, hG⟩ := hfg
  by_contra hcon
  simp only [IsNilpotent, not_exists] at hcon
  have hGJ : ∀ g ∈ G, g ∈ J := fun g hg => hG ▸ Ideal.subset_span hg
  have : (Ideal.span (G : Set R)).IsTwoSided := hG ▸ inferInstance
  have hpow : ∀ n : ℕ, (Ideal.span (G : Set R)) ^ n ≠ ⊥ := by
    intro n hn
    exact hcon n (by rw [← hG]; simpa using hn)
  choose g hgG hgExt using fun p : {x : R // HasLongWords (G : Set R) x} =>
    exists_hasLongWords_mul p.property
  set next : {x : R // HasLongWords (G : Set R) x} → {x : R // HasLongWords (G : Set R) x} :=
    fun p => ⟨(p : R) * g p, hgExt p⟩ with hnext
  set p₀ : {x : R // HasLongWords (G : Set R) x} := ⟨1, hasLongWords_one hpow⟩ with hp₀
  set seq : ℕ → {x : R // HasLongWords (G : Set R) x} := fun n => next^[n] p₀ with hseq
  set f : ℕ → R := fun n => g (seq n) with hf
  have hfJ : ∀ i, f i ∈ J := fun i => hGJ _ (hgG (seq i))
  have hstep : ∀ n, ((seq (n + 1) : R)) = (seq n : R) * f n := by
    intro n
    rw [hseq]
    simp only [Function.iterate_succ_apply', hnext, hf, hseq]
  have hzero : (seq 0 : R) = 1 := by rw [hseq]; simp [hp₀]
  have hprod : ∀ n : ℕ, (seq (n + 1) : R) = (List.ofFn (fun i : Fin (n + 1) => f i)).prod := by
    intro n
    induction n with
    | zero => rw [hstep 0, hzero, one_mul]; simp
    | succ n ih =>
      have hlast : (List.ofFn (fun i : Fin (n + 1 + 1) => f i)).prod
          = (List.ofFn (fun i : Fin (n + 1) => f i)).prod * f (n + 1) := by
        rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton]
        simp
      rw [hstep (n + 1), ih, hlast]
  obtain ⟨n, hn⟩ := hT f hfJ
  exact ne_zero_of_hasLongWords (seq (n + 1)).property (by rw [hprod n, hn])

/-- **A left distributive left perfect ring is semiprimary** (the nilpotency half).

If the lattice of left ideals of `R` is distributive, `R ⧸ J(R)` is semisimple and `J(R)` is left
T-nilpotent, then `J(R)` is nilpotent: distributivity makes `J ⧸ J²` a squarefree semisimple
module, hence of finite length, so `J` is finitely generated (`fg_of_distrib_of_isLeftTNilpotent`),
and a finitely generated left T-nilpotent ideal is nilpotent by König's lemma
(`isNilpotent_of_fg_of_isLeftTNilpotent`). -/
theorem isNilpotent_jacobson_of_distrib_of_isLeftTNilpotent
    (hd : ∀ A B C : Ideal R, A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C))
    (hss : IsSemisimpleRing (R ⧸ Ring.jacobson R))
    (hT : IsLeftTNilpotent (Ring.jacobson R)) : IsNilpotent (Ring.jacobson R) :=
  have := hss
  isNilpotent_of_fg_of_isLeftTNilpotent
    (fg_of_distrib_of_isLeftTNilpotent (Ring.jacobson R) hT hd) hT

end Konig

end DartLean
