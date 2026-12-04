/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Hindman's `c`-point theorem for `βℕ ∖ ℕ`

This file proves **N. Hindman, *On the existence of `c`-points in `βℕ ∖ ℕ`*, Proc. Amer. Math.
Soc. **21** (1969), 277–280**, in the form used by the FGC classification:

> `βℕ ∖ ℕ` has a `c`-point: a point lying in the closure of each member of a family of
> `𝔠` pairwise disjoint open sets.

In particular `βℕ ∖ ℕ` has a **3-point**, which is the input Brandal & Wiegand's Lemma 3
(*every FGC ring has only finitely many minimal primes*) plays off against Shores–Wiegand's
theorem that no thin patch of `spec R` has a 3-point.  See
    `DartLean/Slop/Valuation/FGCDecomposition.lean` for the
assembly.

The proof followed here is the one reproduced in W. Brandal, *Commutative rings whose finitely
generated modules decompose*, Lecture Notes in Math. **723** (1979), §7 (Lemma 7.7 = a special
case of Tarski 1928, and Theorem 7.8 = Hindman), which is taken verbatim from Hindman's paper.

`βℕ` is modelled as `Ultrafilter ℕ` (Mathlib's `Topology/Compactification/StoneCech.lean`:
compact, Hausdorff, totally disconnected, with `{u | s ∈ u}` a clopen basis), and `βℕ ∖ ℕ` as
the closed subspace `DartLean.Hindman.NStar` of *free* ultrafilters.

## Main results

* `exists_almostDisjoint`: **Tarski 1928.**  Every infinite set of naturals carries an almost
  disjoint family of `𝔠` infinite subsets.
* `exists_injective_mem`: a system of distinct representatives for a `κ`-indexed family of sets
  each of size `≥ κ` (the transfinite induction inside Hindman's proof).
* `exists_cPoint`: **Hindman 1969.**  `βℕ ∖ ℕ` has a `c`-point — no continuum hypothesis.
* `exists_isMultiPoint_fin_three`: `βℕ ∖ ℕ` has a **3-point**.
* `exists_isClosedEmbedding_of_infinite_closed`,
  `exists_isClosedEmbedding_nStar_of_infinite_closed`: **Gillman–Jerison 9.11** (Brandal LNM 723,
  Thm 7.6): every infinite closed subset of `βℕ` contains a copy of `βℕ`, and every infinite
  closed subset of `βℕ ∖ ℕ` contains a copy of `βℕ ∖ ℕ`.
* `continuum_le_mk_of_infinite_closed`, `not_countable_of_infinite_closed`: **`βℕ ∖ ℕ` has no
  countably infinite closed subsets** — the contradiction that ends Brandal–Wiegand's Lemma 3.
* `continuum_le_mk_basic`, `infinite_basic_nStar`: `βℕ ∖ ℕ` has no isolated points.

Pierce's Lemma 21.5 (= Brandal LNM 723, Thm 8.3), which consumes everything here, is in
`DartLean/Slop/Valuation/PierceLemma.lean`; Shores–Wiegand Thm 5.1/6.4 (= Brandal 8.1/8.2) is in
`DartLean/Slop/CommutativeAlgebra/PatchModule.lean` /
    `DartLean/Slop/CommutativeAlgebra/PatchTopology.lean`.  Together with the Brandal
8.5 assembly in `DartLean/Slop/Valuation/FGCDecomposition.lean` these close
`IsFGCRing.finite_minimalPrimes`.
-/

@[expose] public section



universe u

namespace DartLean.Hindman

open Cardinal Set Filter

/-! ## Almost disjoint families -/

/-- A family of sets is *almost disjoint* when distinct members meet in a finite set. -/
def AlmostDisjoint {ι α : Type*} (A : ι → Set α) : Prop :=
  ∀ i j, i ≠ j → (A i ∩ A j).Finite

theorem AlmostDisjoint.mono {ι α : Type*} {A B : ι → Set α} (hA : AlmostDisjoint A)
    (h : ∀ i, B i ⊆ A i) : AlmostDisjoint B := fun i j hij =>
  (hA i j hij).subset (Set.inter_subset_inter (h i) (h j))

/-- The `n`-th prefix of a binary sequence, as a list. -/
private def pref (f : ℕ → Bool) (n : ℕ) : List Bool := List.ofFn fun i : Fin n => f i

private theorem pref_length (f : ℕ → Bool) (n : ℕ) : (pref f n).length = n := by
  simp [pref]

private theorem pref_eq_imp {f g : ℕ → Bool} {n m : ℕ} (h : pref f n = pref g m) :
    n = m ∧ ∀ i < n, f i = g i := by
  have hnm : n = m := by
    have := congrArg List.length h
    rwa [pref_length, pref_length] at this
  subst hnm
  refine ⟨rfl, fun i hi => ?_⟩
  have : (fun i : Fin n => f i) = (fun i : Fin n => g i) := List.ofFn_injective h
  exact congrFun this ⟨i, hi⟩

/-- **Tarski's lemma** (Brandal LNM 723, Lemma 7.7).  Every infinite set of natural numbers
contains an almost disjoint family of `𝔠` infinite subsets, indexed by `ℕ → Bool`. -/
theorem exists_almostDisjoint {S : Set ℕ} (hS : S.Infinite) :
    ∃ A : (ℕ → Bool) → Set ℕ,
      (∀ f, A f ⊆ S) ∧ (∀ f, (A f).Infinite) ∧ AlmostDisjoint A := by
  classical
  -- an injection of the binary tree into `S`
  obtain ⟨e, heinj, hemem⟩ :
      ∃ e : List Bool → ℕ, Function.Injective e ∧ ∀ l, e l ∈ S := by
    refine ⟨fun l => ((Set.Infinite.natEmbedding S hS) (Encodable.encode l) : ℕ), ?_, ?_⟩
    · intro l l' h
      exact Encodable.encode_injective
        ((Set.Infinite.natEmbedding S hS).injective (Subtype.ext h))
    · intro l
      exact ((Set.Infinite.natEmbedding S hS) (Encodable.encode l)).property
  refine ⟨fun f => Set.range fun n => e (pref f n), fun f => ?_, fun f => ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩; exact hemem _
  · apply Set.infinite_range_of_injective
    intro n m h
    exact ((pref_eq_imp (heinj h)).1)
  · intro f g hfg
    obtain ⟨k, hk⟩ : ∃ k, f k ≠ g k := by
      by_contra h
      exact hfg (funext fun k => not_not.1 fun hk => h ⟨k, hk⟩)
    refine Set.Finite.subset ((Set.finite_Iic k).image fun n => e (pref f n)) ?_
    rintro x ⟨⟨n, rfl⟩, ⟨m, hm⟩⟩
    have hpr : pref g m = pref f n := heinj hm
    obtain ⟨hmn, hfg'⟩ := pref_eq_imp hpr
    refine ⟨n, ?_, rfl⟩
    simp only [Set.mem_Iic]
    by_contra hlt
    exact hk ((hfg' k (by omega)).symm)

/-! ## Systems of distinct representatives -/

/-- **A transversal for a `κ`-indexed family of `κ`-sized sets.**  If `S i` has cardinality at
least `κ` for every `i` in a well-ordered index type of order type `κ.ord`, then one can pick
*distinct* representatives `f i ∈ S i`.

This is the transfinite induction hidden inside Hindman's proof. -/
theorem exists_injective_mem {α : Type u} {κ : Cardinal.{u}} (S : κ.ord.ToType → Set α)
    (hS : ∀ i, κ ≤ #(S i)) :
    ∃ f : κ.ord.ToType → α, Function.Injective f ∧ ∀ i, f i ∈ S i := by
  classical
  have hord : Ordinal.type (α := κ.ord.ToType) (· < ·) = κ.ord := Ordinal.type_toType _
  have hmk : #(κ.ord.ToType) = κ := Cardinal.mk_ord_toType κ
  have hIio : ∀ i : κ.ord.ToType, #(Set.Iio i) < κ := by
    intro i
    have h := Cardinal.mk_Iio_lt (α := κ.ord.ToType) i (by rw [hmk, hord])
    rwa [hmk] at h
  -- at each stage there is an unused representative
  have key : ∀ (i : κ.ord.ToType) (g : ∀ j, j < i → α),
      (S i \ Set.range fun p : Set.Iio i => g p.val p.property).Nonempty := by
    intro i g
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hcon
    have h1 : #(S i) ≤ #(Set.Iio i) :=
      le_trans (Cardinal.mk_le_mk_of_subset hcon) Cardinal.mk_range_le
    exact absurd (lt_of_le_of_lt (le_trans (hS i) h1) (hIio i)) (lt_irrefl _)
  obtain ⟨f, hspec⟩ : ∃ f : κ.ord.ToType → α,
      ∀ i, f i ∈ S i \ Set.range fun p : Set.Iio i => f p.val := by
    refine ⟨wellFounded_lt.fix (fun i g => (key i g).choose), fun i => ?_⟩
    rw [wellFounded_lt.fix_eq (C := fun _ => α) (fun i g => (key i g).choose) i]
    exact (key i fun j _ => wellFounded_lt.fix (fun i g => (key i g).choose) j).choose_spec
  refine ⟨f, ?_, fun i => (hspec i).1⟩
  intro i j hij
  by_contra hne
  rcases lt_trichotomy i j with h | h | h
  · exact (hspec j).2 ⟨⟨i, h⟩, hij⟩
  · exact hne h
  · exact (hspec i).2 ⟨⟨j, h⟩, hij.symm⟩

/-! ## The space `βℕ ∖ ℕ` -/

/-- An ultrafilter on `ℕ` is *free* when every one of its members is infinite; equivalently, when
it is not principal.  The free ultrafilters are exactly the points of `βℕ ∖ ℕ`. -/
def IsFree (u : Ultrafilter ℕ) : Prop := ∀ s ∈ u, s.Infinite

/-- `βℕ ∖ ℕ`, as a (closed) subset of `βℕ = Ultrafilter ℕ`. -/
def NStar : Set (Ultrafilter ℕ) := {u | IsFree u}

theorem mem_nStar {u : Ultrafilter ℕ} : u ∈ NStar ↔ IsFree u := Iff.rfl

theorem IsFree.infinite_inter {u : Ultrafilter ℕ} (hu : IsFree u) {s t : Set ℕ}
    (hs : s ∈ u) (ht : t ∈ u) : (s ∩ t).Infinite :=
  hu _ (Filter.inter_mem hs ht)

theorem isFree_iff_forall_compl_singleton {u : Ultrafilter ℕ} :
    IsFree u ↔ ∀ n : ℕ, ({n} : Set ℕ)ᶜ ∈ u := by
  constructor
  · intro h n
    rw [Ultrafilter.compl_mem_iff_notMem]
    intro hn
    exact (h _ hn).not_finite (Set.finite_singleton n)
  · intro h s hs
    by_contra hfin
    rw [Set.not_infinite] at hfin
    have hs' : (⋃ n ∈ s, ({n} : Set ℕ)) ∈ u := by
      rwa [Set.biUnion_of_singleton]
    obtain ⟨n, hns, hnu⟩ := (Ultrafilter.finite_biUnion_mem_iff hfin).1 hs'
    exact (Ultrafilter.compl_mem_iff_notMem.1 (h n)) hnu

theorem isClosed_nStar : IsClosed NStar := by
  have h : NStar = ⋂ n : ℕ, {u : Ultrafilter ℕ | ({n} : Set ℕ)ᶜ ∈ u} := by
    ext u
    simp only [NStar, Set.mem_ofPred_eq, Set.mem_iInter]
    exact isFree_iff_forall_compl_singleton
  rw [h]
  exact isClosed_iInter fun n => ultrafilter_isClosed_basic _

theorem isCompact_nStar : IsCompact NStar := isClosed_nStar.isCompact

/-- Every infinite set of naturals belongs to some free ultrafilter. -/
theorem exists_isFree_mem {X : Set ℕ} (hX : X.Infinite) : ∃ u : Ultrafilter ℕ, IsFree u ∧ X ∈ u :=
    by
  have : (Filter.cofinite ⊓ Filter.principal X).NeBot := hX.cofinite_inf_principal_neBot
  refine ⟨Ultrafilter.of (Filter.cofinite ⊓ Filter.principal X), ?_, ?_⟩
  · intro s hs
    by_contra hfin
    rw [Set.not_infinite] at hfin
    have h1 : sᶜ ∈ Filter.cofinite ⊓ Filter.principal X :=
      Filter.mem_inf_of_left hfin.compl_mem_cofinite
    exact (Ultrafilter.compl_mem_iff_notMem.1 (Ultrafilter.of_le _ h1)) hs
  · exact Ultrafilter.of_le _ (Filter.mem_inf_of_right (Filter.mem_principal_self X))

/-! ## `n`-points -/

/-- `x` is an *`ι`-point* of a topological space when it lies in the closure of every member of
some family of pairwise disjoint open sets indexed by `ι` (R. S. Pierce; Shores–Wiegand §5). -/
def IsMultiPoint {X : Type*} [TopologicalSpace X] (ι : Type*) (x : X) : Prop :=
  ∃ U : ι → Set X, (∀ i, IsOpen (U i)) ∧ (Pairwise fun i j => Disjoint (U i) (U j)) ∧
    ∀ i, x ∈ closure (U i)

theorem IsMultiPoint.comp {X : Type*} [TopologicalSpace X] {ι ι' : Type*} {x : X}
    (h : IsMultiPoint ι x) {e : ι' → ι} (he : Function.Injective e) : IsMultiPoint ι' x := by
  obtain ⟨U, hopen, hdisj, hcl⟩ := h
  exact ⟨U ∘ e, fun i => hopen _, fun i j hij => hdisj (he.ne hij), fun i => hcl _⟩

/-! ## Hindman's theorem -/

private theorem mk_biUnion_lt {α ι : Type*} {t : Finset ι} {f : ι → Set α} {κ : Cardinal.{_}}
    (hκ : ℵ₀ ≤ κ) (h : ∀ i ∈ t, #(f i) < κ) : #(⋃ i ∈ t, f i) < κ := by
  classical
  induction t using Finset.induction with
  | empty => simpa using lt_of_lt_of_le Cardinal.aleph0_pos hκ
  | insert a t ha ih =>
      have h1 : #(f a) < κ := h a (Finset.mem_insert_self a t)
      have h2 : #(⋃ i ∈ t, f i) < κ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
      have hsub : (⋃ i ∈ insert a t, f i) = f a ∪ ⋃ i ∈ t, f i := by
        simp
      rw [hsub]
      exact lt_of_le_of_lt (Cardinal.mk_union_le _ _) (Cardinal.add_lt_of_lt hκ h1 h2)

/-- The compactness half of Hindman's argument: a `𝔠`-indexed family of free ultrafilters has a
free *accumulation point of multiplicity `𝔠`* — a free ultrafilter `y` each of whose basic
neighbourhoods captures `𝔠` many members of the family. -/
theorem exists_isFree_accumulation {γ : Type} (x : γ → Ultrafilter ℕ)
    (hx : ∀ g, IsFree (x g)) (hcard : Cardinal.continuum ≤ #γ) :
    ∃ y : Ultrafilter ℕ, IsFree y ∧ ∀ s ∈ y, Cardinal.continuum ≤ #{g | s ∈ x g} := by
  classical
  by_contra hcon
  push Not at hcon
  choose! s hsmem hslt using hcon
  -- the basic neighbourhoods `{u | s y ∈ u}`, `y` free, cover `βℕ ∖ ℕ`
  obtain ⟨t, ht⟩ := isCompact_nStar.elim_finite_subcover
    (fun y : NStar => {u : Ultrafilter ℕ | s ↑y ∈ u})
    (fun y => ultrafilter_isOpen_basic _)
    (fun u hu => Set.mem_iUnion.2 ⟨⟨u, hu⟩, hsmem u hu⟩)
  have hcover : (Set.univ : Set γ) ⊆ ⋃ y ∈ t, {g | s ↑y ∈ x g} := by
    intro g _
    obtain ⟨y, hy⟩ := Set.mem_iUnion.1 (ht (hx g))
    obtain ⟨hyt, hyg⟩ := Set.mem_iUnion.1 hy
    exact Set.mem_biUnion hyt hyg
  have hlt : #(⋃ y ∈ t, {g | s ↑y ∈ x g}) < Cardinal.continuum :=
    mk_biUnion_lt (le_of_lt Cardinal.aleph0_lt_continuum) fun y _ => hslt ↑y y.property
  exact absurd (le_trans hcard
    (le_trans (le_of_eq Cardinal.mk_univ.symm) (Cardinal.mk_le_mk_of_subset hcover))) (not_le.2 hlt)

theorem mk_nat_arrow_bool : #(ℕ → Bool) = Cardinal.continuum := by
  rw [Cardinal.mk_arrow]
  simp

/-- **Hindman's theorem** (N. Hindman, Proc. AMS 21 (1969) 277–280; Brandal LNM 723, Thm 7.8).
`βℕ ∖ ℕ` has a **`c`-point**: a free ultrafilter lying in the closure of each member of a family
of `𝔠` pairwise disjoint open subsets of `βℕ ∖ ℕ`. -/
theorem exists_cPoint : ∃ y : NStar, IsMultiPoint (ℕ → Bool) y := by
  classical
  -- (1) an almost disjoint family of `𝔠` infinite subsets of `ℕ`
  obtain ⟨A, -, hAinf, hAdisj⟩ := exists_almostDisjoint (S := Set.univ) Set.infinite_univ
  -- (2) a free ultrafilter through each member
  choose x hxfree hxmem using fun f => exists_isFree_mem (hAinf f)
  -- (3) an accumulation point of multiplicity `𝔠`
  obtain ⟨y, hyfree, hy⟩ := exists_isFree_accumulation x hxfree (le_of_eq mk_nat_arrow_bool.symm)
  -- (4) enumerate the members of `y` by `𝔠`
  obtain ⟨Y, hYmem, hYsurj⟩ : ∃ Y : Cardinal.continuum.ord.ToType → Set ℕ,
      (∀ a, Y a ∈ y) ∧ ∀ s ∈ y, ∃ a, Y a = s := by
    have hle : #({s : Set ℕ | s ∈ y} : Set (Set ℕ)) ≤ #(Cardinal.continuum.ord.ToType) := by
      rw [Cardinal.mk_ord_toType]
      refine le_trans (Cardinal.mk_le_mk_of_subset (Set.subset_univ _)) ?_
      rw [Cardinal.mk_univ, Cardinal.mk_set_nat]
    obtain ⟨emb⟩ := (Cardinal.le_def _ _).1 hle
    have : Nonempty ({s : Set ℕ | s ∈ y} : Set (Set ℕ)) := ⟨⟨Set.univ, Filter.univ_mem⟩⟩
    refine ⟨fun a => (Function.invFun emb a : ({s : Set ℕ | s ∈ y} : Set (Set ℕ))).val,
      fun a => (Function.invFun emb a).property, fun s hs => ?_⟩
    obtain ⟨a, ha⟩ := Function.invFun_surjective emb.injective ⟨s, hs⟩
    exact ⟨a, congrArg Subtype.val ha⟩
  -- (5) distinct representatives: an injection `a ↦ F a` with `Y a ∈ x (F a)`
  obtain ⟨F, hFinj, hFmem⟩ :=
    exists_injective_mem (κ := Cardinal.continuum) (fun a => {f : ℕ → Bool | Y a ∈ x f})
      (fun a => hy _ (hYmem a))
  -- (6) the almost disjoint refinement `X a ⊆ Y a`
  set X : Cardinal.continuum.ord.ToType → Set ℕ := fun a => Y a ∩ A (F a) with hX
  have hXinf : ∀ a, (X a).Infinite := fun a =>
    (hxfree (F a)).infinite_inter (hFmem a) (hxmem (F a))
  have hXsub : ∀ a, X a ⊆ Y a := fun a => Set.inter_subset_left
  have hXdisj : AlmostDisjoint X := by
    intro a b hab
    refine Set.Finite.subset (hAdisj (F a) (F b) (fun h => hab (hFinj h))) ?_
    exact Set.inter_subset_inter Set.inter_subset_right Set.inter_subset_right
  -- (7) split each `X a` into `𝔠` almost disjoint infinite pieces
  choose B hBsub hBinf hBdisj using fun a => exists_almostDisjoint (hXinf a)
  have hBad : ∀ a b : Cardinal.continuum.ord.ToType, ∀ f g : ℕ → Bool,
      (a, f) ≠ (b, g) → (B a f ∩ B b g).Finite := by
    rintro a b f g hne
    rcases eq_or_ne a b with rfl | hab
    · have hfg : f ≠ g := fun h => hne (by rw [h])
      exact hBdisj a f g hfg
    · refine Set.Finite.subset (hXdisj a b hab) ?_
      exact Set.inter_subset_inter (hBsub a f) (hBsub b g)
  -- (8) the open sets
  refine ⟨⟨y, mem_nStar.2 hyfree⟩, fun g => Subtype.val ⁻¹' (⋃ a, {u : Ultrafilter ℕ | B a g ∈ u}),
    fun g => ?_, ?_, ?_⟩
  · exact (isOpen_iUnion fun a => ultrafilter_isOpen_basic _).preimage continuous_subtype_val
  · intro g g' hgg'
    rw [Set.disjoint_left]
    rintro ⟨u, hu⟩ h1 h2
    obtain ⟨a, ha⟩ := Set.mem_iUnion.1 h1
    obtain ⟨b, hb⟩ := Set.mem_iUnion.1 h2
    refine (hu _ (Filter.inter_mem ha hb)).not_finite (hBad a b g g' ?_)
    intro h
    exact hgg' (congrArg Prod.snd h)
  · intro g
    rw [closure_subtype, Subtype.image_preimage_coe,
      (ultrafilterBasis_is_basis (α := ℕ)).mem_closure_iff]
    rintro o ⟨s, rfl⟩ hyo
    obtain ⟨a, rfl⟩ := hYsurj s hyo
    obtain ⟨u, hufree, humem⟩ := exists_isFree_mem (hBinf a g)
    refine ⟨u, ?_, hufree, Set.mem_iUnion.2 ⟨a, humem⟩⟩
    exact Filter.mem_of_superset humem ((hBsub a g).trans (hXsub a))

/-- `βℕ ∖ ℕ` has a **3-point** (Brandal LNM 723, the corollary of 7.8 used in §8). -/
theorem exists_isMultiPoint_fin_three : ∃ y : NStar, IsMultiPoint (Fin 3) y := by
  obtain ⟨y, hy⟩ := exists_cPoint
  refine ⟨y, hy.comp (e := fun i : Fin 3 => fun n : ℕ => decide (n = (i : ℕ))) ?_⟩
  intro i j hij
  have h := congrFun hij (i : ℕ)
  exact Fin.ext (by simpa using h)

/-! ## Infinite closed subsets of `βℕ ∖ ℕ` (Gillman–Jerison 9.11) -/

/-- Every basic clopen set of `βℕ ∖ ℕ` cut out by an infinite `A ⊆ ℕ` has at least `𝔠` points:
Tarski's almost disjoint family inside `A` produces `𝔠` distinct free ultrafilters through `A`.
In particular `βℕ ∖ ℕ` has no isolated points. -/
theorem continuum_le_mk_basic {A₀ : Set ℕ} (hA₀ : A₀.Infinite) :
    Cardinal.continuum ≤ #{u : Ultrafilter ℕ | IsFree u ∧ A₀ ∈ u} := by
  classical
  obtain ⟨A, hAsub, hAinf, hAdisj⟩ := exists_almostDisjoint hA₀
  choose x hxfree hxmem using fun f => exists_isFree_mem (hAinf f)
  have hinj : Function.Injective fun f : ℕ → Bool =>
      (⟨x f, ⟨hxfree f, Filter.mem_of_superset (hxmem f) (hAsub f)⟩⟩ :
        {u : Ultrafilter ℕ | IsFree u ∧ A₀ ∈ u}) := by
    intro f g hfg
    by_contra hne
    have hxeq : x f = x g := congrArg Subtype.val hfg
    exact ((hxfree f).infinite_inter (hxmem f) (hxeq ▸ hxmem g)).not_finite (hAdisj f g hne)
  exact le_of_eq mk_nat_arrow_bool.symm |>.trans (Cardinal.mk_le_of_injective hinj)

/-- `𝔠 ≤ |βℕ ∖ ℕ|`: the almost disjoint family of Tarski's lemma produces `𝔠` distinct free
ultrafilters. -/
theorem continuum_le_mk_nStar : Cardinal.continuum ≤ #NStar := by
  classical
  obtain ⟨A, -, hAinf, hAdisj⟩ := exists_almostDisjoint (S := Set.univ) Set.infinite_univ
  choose x hxfree hxmem using fun f => exists_isFree_mem (hAinf f)
  have hinj : Function.Injective fun f : ℕ → Bool => (⟨x f, mem_nStar.2 (hxfree f)⟩ : NStar) := by
    intro f g hfg
    by_contra hne
    have hxeq : x f = x g := congrArg Subtype.val hfg
    refine ((hxfree f).infinite_inter (hxmem f) (hxeq ▸ hxmem g)).not_finite ?_
    exact hAdisj f g hne
  exact le_of_eq mk_nat_arrow_bool.symm |>.trans (Cardinal.mk_le_of_injective hinj)

theorem exists_mem_notMem {u v : Ultrafilter ℕ} (h : u ≠ v) : ∃ S, S ∈ u ∧ S ∉ v := by
  by_contra hcon
  push Not at hcon
  exact h (Ultrafilter.coe_injective (u.unique (Filter.le_def.2 hcon)).symm)

/-- An infinite set of free ultrafilters carries a sequence of points with **pairwise disjoint**
witnessing sets (the zero-dimensional form of "an infinite Hausdorff space has a countably
infinite discrete subspace", Brandal LNM 723, Lemma 8.4). -/
theorem exists_pairwiseDisjoint_witnesses {C : Set (Ultrafilter ℕ)}
    (hinf : C.Infinite) :
    ∃ (y : ℕ → Ultrafilter ℕ) (A : ℕ → Set ℕ),
      (∀ n, y n ∈ C) ∧ (∀ n, A n ∈ y n) ∧ Pairwise fun m n => Disjoint (A m) (A n) := by
  classical
  -- one step: split an infinite piece into a nonempty part and an infinite part
  have step : ∀ B : Set ℕ, (C ∩ {u : Ultrafilter ℕ | B ∈ u}).Infinite →
      ∃ p : Set ℕ × Set ℕ, p.1 ⊆ B ∧ p.2 ⊆ B ∧ Disjoint p.1 p.2 ∧
        (C ∩ {u : Ultrafilter ℕ | p.1 ∈ u}).Nonempty ∧
        (C ∩ {u : Ultrafilter ℕ | p.2 ∈ u}).Infinite := by
    intro B hB
    obtain ⟨u, hu, v, hv, huv⟩ := hB.nontrivial
    obtain ⟨S, hSu, hSv⟩ := exists_mem_notMem huv
    have hSv' : Sᶜ ∈ v := Ultrafilter.compl_mem_iff_notMem.2 hSv
    have hsplit : C ∩ {u : Ultrafilter ℕ | B ∈ u} ⊆
        (C ∩ {u : Ultrafilter ℕ | S ∩ B ∈ u}) ∪ (C ∩ {u : Ultrafilter ℕ | Sᶜ ∩ B ∈ u}) := by
      rintro w ⟨hwC, hwB⟩
      rcases Ultrafilter.mem_or_compl_mem w S with h | h
      · exact Or.inl ⟨hwC, Filter.inter_mem h hwB⟩
      · exact Or.inr ⟨hwC, Filter.inter_mem h hwB⟩
    have hdisj : Disjoint (S ∩ B) (Sᶜ ∩ B) := by
      rw [Set.disjoint_left]; rintro a ⟨ha, -⟩ ⟨ha', -⟩; exact ha' ha
    by_cases hcase : (C ∩ {u : Ultrafilter ℕ | Sᶜ ∩ B ∈ u}).Infinite
    · exact ⟨(S ∩ B, Sᶜ ∩ B), Set.inter_subset_right, Set.inter_subset_right, hdisj,
        ⟨u, hu.1, Filter.inter_mem hSu hu.2⟩, hcase⟩
    · refine ⟨(Sᶜ ∩ B, S ∩ B), Set.inter_subset_right, Set.inter_subset_right, hdisj.symm,
        ⟨v, hv.1, Filter.inter_mem hSv' hv.2⟩, ?_⟩
      by_contra hcon
      exact hB (((Set.not_infinite.1 hcon).union (Set.not_infinite.1 hcase)).subset hsplit)
  choose! g hgsub1 hgsub2 hgdisj hgne hginf using step
  set B : ℕ → Set ℕ := fun n => Nat.rec (Set.univ : Set ℕ) (fun _ b => (g b).2) n with hBdef
  have hBsucc_eq : ∀ n, B (n + 1) = (g (B n)).2 := fun _ => rfl
  have hBinf : ∀ n, (C ∩ {u : Ultrafilter ℕ | B n ∈ u}).Infinite := by
    intro n
    induction n with
    | zero => exact hinf.mono fun u hu => ⟨hu, Filter.univ_mem⟩
    | succ n ih => rw [hBsucc_eq]; exact hginf _ ih
  have hBsucc : ∀ n, B (n + 1) ⊆ B n := fun n => by
    rw [hBsucc_eq]; exact hgsub2 _ (hBinf n)
  have hBmono : ∀ n m, m ≤ n → B n ⊆ B m := by
    intro n
    induction n with
    | zero => intro m hm; rw [Nat.le_zero.1 hm]
    | succ n ih =>
        intro m hm
        rcases Nat.of_le_succ hm with h | h
        · exact (hBsucc n).trans (ih m h)
        · rw [h]
  refine ⟨fun n => (hgne _ (hBinf n)).choose, fun n => (g (B n)).1, fun n => ?_, fun n => ?_, ?_⟩
  · exact (hgne _ (hBinf n)).choose_spec.1
  · exact (hgne _ (hBinf n)).choose_spec.2
  · have key : ∀ i j : ℕ, i < j → Disjoint (g (B i)).1 (g (B j)).1 := by
      intro i j hij
      refine Set.disjoint_of_subset_right ?_ (hgdisj _ (hBinf i))
      refine (hgsub1 _ (hBinf j)).trans ?_
      rw [← hBsucc_eq]
      exact hBmono j (i + 1) hij
    intro m n hmn
    rcases Nat.lt_or_ge m n with h | h
    · exact key m n h
    · exact (key n m (lt_of_le_of_ne h (Ne.symm hmn))).symm

theorem mem_closure_pure_image {S : Set ℕ} {p : Ultrafilter ℕ} (hS : S ∈ p) :
    p ∈ closure ((pure : ℕ → Ultrafilter ℕ) '' S) := by
  rw [(ultrafilterBasis_is_basis (α := ℕ)).mem_closure_iff]
  rintro o ⟨T, rfl⟩ hpo
  obtain ⟨n, hn⟩ := Filter.nonempty_of_mem (Filter.inter_mem hS (hpo : T ∈ p))
  exact ⟨(pure n : Ultrafilter ℕ), Ultrafilter.mem_pure.2 hn.2, ⟨n, hn.1, rfl⟩⟩

/-- **Gillman–Jerison 9.11 / Brandal LNM 723, Theorem 7.6.**  Every infinite closed subset of
`βℕ` (in particular of the closed subspace `βℕ ∖ ℕ`) contains a homeomorphic copy of `βℕ`. -/
theorem exists_isClosedEmbedding_of_infinite_closed {C : Set (Ultrafilter ℕ)}
    (hClosed : IsClosed C) (hinf : C.Infinite) :
    ∃ f : Ultrafilter ℕ → Ultrafilter ℕ, Topology.IsClosedEmbedding f ∧ Set.range f ⊆ C := by
  classical
  obtain ⟨y, A, hyC, hyA, hAdisj⟩ := exists_pairwiseDisjoint_witnesses hinf
  have hcont : Continuous (Ultrafilter.extend y) := continuous_ultrafilter_extend y
  -- the image of a basic clopen `V(S)` lands in the clopen set indexed by `⋃ n ∈ S, A n`
  have hsub : ∀ (S : Set ℕ) (p : Ultrafilter ℕ), S ∈ p →
      (⋃ n ∈ S, A n) ∈ Ultrafilter.extend y p := by
    intro S p hS
    have h2 : Ultrafilter.extend y p ∈
        closure (Ultrafilter.extend y '' ((pure : ℕ → Ultrafilter ℕ) '' S)) :=
      image_closure_subset_closure_image hcont ⟨p, mem_closure_pure_image hS, rfl⟩
    refine closure_minimal ?_ (ultrafilter_isClosed_basic (⋃ n ∈ S, A n)) h2
    rintro _ ⟨_, ⟨n, hn, rfl⟩, rfl⟩
    rw [Set.mem_ofPred_eq, ultrafilter_extend_pure]
    exact Filter.mem_of_superset (hyA n) fun a ha => Set.mem_biUnion hn ha
  have hinj : Function.Injective (Ultrafilter.extend y) := by
    intro p q hpq
    by_contra hne
    obtain ⟨S, hSp, hSq⟩ := exists_mem_notMem hne
    have h1 : (⋃ n ∈ S, A n) ∈ Ultrafilter.extend y q := hpq ▸ hsub S p hSp
    have h2 : (⋃ n ∈ (Sᶜ : Set ℕ), A n) ∈ Ultrafilter.extend y q :=
      hsub Sᶜ q (Ultrafilter.compl_mem_iff_notMem.2 hSq)
    refine (Ultrafilter.empty_notMem (f := Ultrafilter.extend y q)) ?_
    refine Filter.mem_of_superset (Filter.inter_mem h1 h2) ?_
    rintro a ⟨ha1, ha2⟩
    obtain ⟨m, hm, ham⟩ := Set.mem_iUnion₂.1 ha1
    obtain ⟨n, hn, han⟩ := Set.mem_iUnion₂.1 ha2
    have hmn : m ≠ n := fun h => hn (h ▸ hm)
    exact absurd han (Set.disjoint_left.1 (hAdisj hmn) ham)
  refine ⟨Ultrafilter.extend y, hcont.isClosedEmbedding hinj, ?_⟩
  rintro _ ⟨p, rfl⟩
  refine hClosed.closure_subset (closure_mono ?_
    (image_closure_subset_closure_image hcont
      ⟨p, mem_closure_pure_image (Filter.univ_mem (f := (p : Filter ℕ))), rfl⟩))
  rintro _ ⟨_, ⟨n, -, rfl⟩, rfl⟩
  rw [ultrafilter_extend_pure]
  exact hyC n

/-- **`βℕ ∖ ℕ` has no countably infinite closed subsets**: every infinite closed subset has
cardinality at least `𝔠`.  This is the form in which Brandal & Wiegand's Lemma 3 uses
Gillman–Jerison 9.11. -/
theorem continuum_le_mk_of_infinite_closed {C : Set (Ultrafilter ℕ)} (hClosed : IsClosed C)
    (hinf : C.Infinite) : Cardinal.continuum ≤ #C := by
  obtain ⟨f, hemb, hrange⟩ := exists_isClosedEmbedding_of_infinite_closed hClosed hinf
  refine le_trans ?_ (Cardinal.mk_le_of_injective
    (f := fun p : Ultrafilter ℕ => (⟨f p, hrange ⟨p, rfl⟩⟩ : C))
    fun p q h => hemb.injective (congrArg Subtype.val h))
  exact continuum_le_mk_nStar.trans (Cardinal.mk_set_le _)

theorem not_countable_of_infinite_closed {C : Set (Ultrafilter ℕ)} (hClosed : IsClosed C)
    (hinf : C.Infinite) : ¬ C.Countable := by
  intro hcount
  have h1 : #C ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.2 (Set.countable_coe_iff.2 hcount)
  exact absurd (le_trans (continuum_le_mk_of_infinite_closed hClosed hinf) h1)
    (not_le.2 Cardinal.aleph0_lt_continuum)

/-- The form of Gillman–Jerison 9.11 used by Pierce's lemma: **an infinite closed subset of
`βℕ ∖ ℕ` contains a homeomorphic copy of `βℕ ∖ ℕ`.** -/
theorem exists_isClosedEmbedding_nStar_of_infinite_closed {C : Set (Ultrafilter ℕ)}
    (hCsub : C ⊆ NStar) (hClosed : IsClosed C) (hinf : C.Infinite) :
    ∃ g : NStar → NStar, Topology.IsClosedEmbedding g ∧ ∀ p, (g p : Ultrafilter ℕ) ∈ C := by
  obtain ⟨f, hemb, hrange⟩ := exists_isClosedEmbedding_of_infinite_closed hClosed hinf
  have : CompactSpace NStar := isCompact_iff_compactSpace.mp isCompact_nStar
  refine ⟨fun p => ⟨f ↑p, hCsub (hrange ⟨↑p, rfl⟩)⟩, ?_, fun p => hrange ⟨↑p, rfl⟩⟩
  refine Continuous.isClosedEmbedding ?_ ?_
  · exact Continuous.subtype_mk (hemb.continuous.comp continuous_subtype_val) _
  · intro p q h
    exact Subtype.ext (hemb.injective (congrArg Subtype.val h))

/-- `βℕ ∖ ℕ` has no isolated points: every basic clopen neighbourhood in it is infinite. -/
theorem infinite_basic_nStar {A₀ : Set ℕ} (hA₀ : A₀.Infinite) :
    {u : Ultrafilter ℕ | IsFree u ∧ A₀ ∈ u}.Infinite := by
  rw [← Set.not_finite]
  intro hfin
  have := continuum_le_mk_basic hA₀
  rw [← Cardinal.lt_aleph0_iff_set_finite] at hfin
  exact absurd (lt_of_le_of_lt this hfin) (not_lt.2 (le_of_lt Cardinal.aleph0_lt_continuum))

end DartLean.Hindman
