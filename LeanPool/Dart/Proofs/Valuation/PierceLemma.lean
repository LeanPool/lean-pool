/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Framework.HindmanCPoint
public import Mathlib.Tactic.FinCases

/-!
# Pierce's Lemma (Brandal, LNM 723, Theorem 8.3) and Brandal's Lemma 8.4

This is **block A** of `IsFGCRing.finite_minimalPrimes` (Brandal–Wiegand 1978, Lemma 3 =
Brandal, LNM 723, Theorem 8.5).

> **Theorem (R. S. Pierce; Brandal LNM 723, Thm 8.3).**  If `X` is a Boolean space with a countably
> infinite dense subset consisting of isolated points, then either `X` contains a 3-point or `X`
> has a subspace homeomorphic to `βℕ ∖ ℕ`.

The proof formalized here is Brandal's, with two simplifications that were verified line by line
against W. Brandal, *Commutative Rings whose Finitely Generated Modules Decompose*, LNM 723 (1979)
    (dump lines 3219–3320):

* **Density and total disconnectedness of `X` are never used.**  Every step of the argument only
  ever looks at fibres of `φ = βφ₀ : βℕ → X` over points *in the image* of `φ`; the hypotheses
  actually consumed are `T2Space X`, `CompactSpace X`, `φ₀` injective, and each `{φ₀ n}` open.
* The final "`φ` restricted to an infinite closed subset of `βℕ ∖ ℕ` is a homeomorphism onto `W`"
  step is replaced by *just* the closed set
  `Z = V(A) ∩ βℕ∖ℕ ∩ φ⁻¹(φ (V(B) ∩ βℕ∖ℕ))` on which `φ` is injective; the disjointness
  `V(A) ∩ V(B) = ∅` needed for that is obtained by taking `A = ⋃ Aₙ` and `B = ⋃ Bₙ` with `Aₙ, Bₙ`
  *disjoint subsets of `ℕ`*, so that the two clopen sets `V(A)`, `V(B)` really are disjoint (this
  is the role of Brandal's "each of the form `V(A)` for some `A ⊆ ℕ`").

## Main results

* `DartLean.Pierce.exists_isMultiPoint_or_isClosedEmbedding_nStar` — Pierce's lemma.
* `DartLean.exists_pairwiseDisjoint_clopen` — **Brandal LNM 723, Lemma 8.4** in the sharper form
  a space with a clopen separation basis affords: an infinite subset of such a space carries a
  sequence of points separated by *pairwise disjoint clopen* sets (hence a countably infinite
  discrete subspace).
* `DartLean.Hindman.IsMultiPoint.homeomorph` — transport of `n`-points along a homeomorphism.
-/

@[expose] public section

universe u



namespace DartLean

open Set Filter Topology TopologicalSpace

instance instCompactSpaceNStar : CompactSpace ↥Hindman.NStar :=
  isCompact_iff_compactSpace.mp Hindman.isCompact_nStar

/-! ## Elementary helpers -/

/-- Every infinite set of naturals splits into two infinite pieces. -/
theorem exists_split_infinite {S : Set ℕ} (hS : S.Infinite) :
    ∃ T, T ⊆ S ∧ T.Infinite ∧ (S \ T).Infinite := by
  classical
  set e := Set.Infinite.natEmbedding S hS with he
  refine ⟨Set.range fun n : ℕ => ((e (2 * n) : S) : ℕ), ?_, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩; exact (e (2 * n)).property
  · apply Set.infinite_range_of_injective
    intro a b h
    have h' : e (2 * a) = e (2 * b) := Subtype.ext h
    have := e.injective h'
    omega
  · refine Set.Infinite.mono (s := Set.range fun n : ℕ => ((e (2 * n + 1) : S) : ℕ)) ?_
      (Set.infinite_range_of_injective ?_)
    · rintro _ ⟨n, rfl⟩
      refine ⟨(e (2 * n + 1)).property, ?_⟩
      rintro ⟨m, hm⟩
      have h' : e (2 * m) = e (2 * n + 1) := Subtype.ext hm
      have := e.injective h'
      omega
    · intro a b h
      have h' : e (2 * a + 1) = e (2 * b + 1) := Subtype.ext h
      have := e.injective h'
      omega

namespace Hindman

theorem eq_pure_of_singleton_mem {v : Ultrafilter ℕ} {n : ℕ} (h : ({n} : Set ℕ) ∈ v) :
    v = pure n := by
  refine Ultrafilter.coe_injective ((pure n : Ultrafilter ℕ).unique ?_)
  rw [Ultrafilter.coe_pure, ← Filter.principal_singleton]
  exact Filter.le_principal_iff.2 h

theorem exists_eq_pure_of_not_isFree {v : Ultrafilter ℕ} (hv : ¬ IsFree v) : ∃ n, v = pure n := by
  rw [isFree_iff_forall_compl_singleton] at hv
  push Not at hv
  obtain ⟨n, hn⟩ := hv
  refine ⟨n, eq_pure_of_singleton_mem ?_⟩
  rcases Ultrafilter.mem_or_compl_mem v ({n} : Set ℕ) with h | h
  · exact h
  · exact absurd h hn

/-- Inside a free ultrafilter, any member splits off a member whose complement in it is still
infinite. -/
theorem exists_mem_split {u : Ultrafilter ℕ} (hu : IsFree u) {C : Set ℕ} (hC : C ∈ u) :
    ∃ D, D ∈ u ∧ D ⊆ C ∧ (C \ D).Infinite := by
  classical
  obtain ⟨T, hTC, hTinf, hCTinf⟩ := exists_split_infinite (hu C hC)
  by_cases h : T ∈ u
  · exact ⟨T, h, hTC, hCTinf⟩
  · refine ⟨C \ T, ?_, Set.sdiff_subset, ?_⟩
    · rw [Set.sdiff_eq]
      exact Filter.inter_mem hC (Ultrafilter.compl_mem_iff_notMem.2 h)
    · have hrw : C \ (C \ T) = T := by
        ext x
        simp only [Set.mem_sdiff, not_and, not_not]
        exact ⟨fun h' => h'.2 h'.1, fun h' => ⟨hTC h', fun _ => h'⟩⟩
      rw [hrw]; exact hTinf

/-- `n`-points transport along a homeomorphism. -/
theorem IsMultiPoint.homeomorph {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']
    (h : X ≃ₜ X') {ι : Type*} {x : X} (hx : IsMultiPoint ι x) : IsMultiPoint ι (h x) := by
  obtain ⟨U, hopen, hdisj, hcl⟩ := hx
  refine ⟨fun i => h.symm ⁻¹' U i, fun i => (hopen i).preimage h.symm.continuous, ?_, ?_⟩
  · intro i j hij
    exact Disjoint.preimage _ (hdisj hij)
  · intro i
    rw [← Homeomorph.preimage_closure]
    simpa using hcl i

end Hindman

/-- Three pairwise disjoint open sets whose closures share a point make that point a 3-point. -/
theorem Hindman.isMultiPoint_fin_three {X : Type*} [TopologicalSpace X] {x : X}
    (O₁ O₂ O₃ : Set X) (h₁ : IsOpen O₁) (h₂ : IsOpen O₂) (h₃ : IsOpen O₃)
    (d₁₂ : Disjoint O₁ O₂) (d₁₃ : Disjoint O₁ O₃) (d₂₃ : Disjoint O₂ O₃)
    (c₁ : x ∈ closure O₁) (c₂ : x ∈ closure O₂) (c₃ : x ∈ closure O₃) :
    Hindman.IsMultiPoint (Fin 3) x := by
  refine ⟨![O₁, O₂, O₃], ?_, ?_, ?_⟩
  · intro i; fin_cases i
    exacts [h₁, h₂, h₃]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij ⊢
    exacts [d₁₂, d₁₃, d₁₂.symm, d₂₃, d₁₃.symm, d₂₃.symm]
  · intro i; fin_cases i
    exacts [c₁, c₂, c₃]

/-! ## Brandal LNM 723, Lemma 8.4 -/

/-- **Brandal LNM 723, Lemma 8.4**, in the form the patch topology affords.  If points of `X` are
separated by clopen sets, then any infinite `S ⊆ X` carries a sequence of points of `S` sitting in
**pairwise disjoint** clopen sets.  In particular `X` has a countably infinite discrete subspace. -/
theorem exists_pairwiseDisjoint_clopen {X : Type*} [TopologicalSpace X]
    (hsep : ∀ x y : X, x ≠ y → ∃ C : Set X, IsClopen C ∧ x ∈ C ∧ y ∉ C)
    {S : Set X} (hS : S.Infinite) :
    ∃ (y : ℕ → X) (O : ℕ → Set X), (∀ n, y n ∈ S) ∧ (∀ n, IsOpen (O n)) ∧
      (∀ n, y n ∈ O n) ∧ Pairwise fun m n => Disjoint (O m) (O n) := by
  classical
  have step : ∀ B : Set X, IsClopen B → (S ∩ B).Infinite →
      ∃ p : Set X × Set X, IsClopen p.1 ∧ IsClopen p.2 ∧ p.1 ⊆ B ∧ p.2 ⊆ B ∧
        Disjoint p.1 p.2 ∧ (S ∩ p.1).Nonempty ∧ (S ∩ p.2).Infinite := by
    intro B hB hBinf
    obtain ⟨u, hu, v, hv, huv⟩ := hBinf.nontrivial
    obtain ⟨C, hC, huC, hvC⟩ := hsep u v huv
    have hsplit : S ∩ B ⊆ S ∩ (B ∩ C) ∪ S ∩ (B ∩ Cᶜ) := by
      rintro w ⟨hwS, hwB⟩
      by_cases hw : w ∈ C
      · exact Or.inl ⟨hwS, hwB, hw⟩
      · exact Or.inr ⟨hwS, hwB, hw⟩
    have hdisj : Disjoint (B ∩ C) (B ∩ Cᶜ) := by
      rw [Set.disjoint_left]; rintro a ⟨-, ha⟩ ⟨-, ha'⟩; exact ha' ha
    by_cases hcase : (S ∩ (B ∩ Cᶜ)).Infinite
    · exact ⟨(B ∩ C, B ∩ Cᶜ), hB.inter hC, hB.inter hC.compl, Set.inter_subset_left,
        Set.inter_subset_left, hdisj, ⟨u, hu.1, hu.2, huC⟩, hcase⟩
    · refine ⟨(B ∩ Cᶜ, B ∩ C), hB.inter hC.compl, hB.inter hC, Set.inter_subset_left,
        Set.inter_subset_left, hdisj.symm, ⟨v, hv.1, hv.2, hvC⟩, ?_⟩
      by_contra hcon
      exact hBinf (((Set.not_infinite.1 hcon).union (Set.not_infinite.1 hcase)).subset hsplit)
  choose! g hg1 hg2 hg3 hg4 hg5 hg6 hg7 using step
  set Bs : ℕ → Set X := fun n => Nat.rec (Set.univ : Set X) (fun _ b => (g b).2) n with hBsdef
  have hBsucc_eq : ∀ n, Bs (n + 1) = (g (Bs n)).2 := fun _ => rfl
  have hBprop : ∀ n, IsClopen (Bs n) ∧ (S ∩ Bs n).Infinite := by
    intro n
    induction n with
    | zero =>
        refine ⟨isClopen_univ, ?_⟩
        change (S ∩ Set.univ).Infinite
        rwa [Set.inter_univ]
    | succ n ih => rw [hBsucc_eq]; exact ⟨hg2 _ ih.1 ih.2, hg7 _ ih.1 ih.2⟩
  have hBmono : ∀ n, Bs (n + 1) ⊆ Bs n := by
    intro n; rw [hBsucc_eq]; exact hg4 _ (hBprop n).1 (hBprop n).2
  have hBmono' : Antitone Bs := antitone_nat_of_succ_le hBmono
  refine ⟨fun n => (hg6 _ (hBprop n).1 (hBprop n).2).choose, fun n => (g (Bs n)).1,
    fun n => (hg6 _ (hBprop n).1 (hBprop n).2).choose_spec.1,
    fun n => (hg1 _ (hBprop n).1 (hBprop n).2).2,
    fun n => (hg6 _ (hBprop n).1 (hBprop n).2).choose_spec.2, ?_⟩
  have key : ∀ i j : ℕ, i < j → Disjoint (g (Bs i)).1 (g (Bs j)).1 := by
    intro i j hij
    refine Set.disjoint_of_subset_right ?_ (hg5 _ (hBprop i).1 (hBprop i).2)
    refine (hg3 _ (hBprop j).1 (hBprop j).2).trans ?_
    exact hBmono' hij
  intro m n hmn
  rcases Nat.lt_or_ge m n with h | h
  · exact key m n h
  · exact (key n m (lt_of_le_of_ne h (Ne.symm hmn))).symm

/-! ## Pierce's lemma -/

namespace Pierce

variable {X : Type u}

/-- Extend two disjoint sets while selecting two free ultrafilters in one fibre. -/
private theorem extendDisjointSets
    (φ : Ultrafilter ℕ → X)
    (hfib : ∀ p q r : Ultrafilter ℕ, φ q = φ p → φ r = φ p → p = q ∨ p = r ∨ q = r)
    (hfree_of_fib : ∀ u v : Ultrafilter ℕ, Hindman.IsFree u → φ v = φ u → Hindman.IsFree v)
    (hB2 : ∀ D : Set (Ultrafilter ℕ), D ⊆ Hindman.NStar → IsClosed D → D.Infinite →
      ∃ u ∈ D, ¬ ∀ v, φ v = φ u → v = u) :
    ∀ AB : Set ℕ × Set ℕ, Disjoint AB.1 AB.2 → ((AB.1 ∪ AB.2)ᶜ : Set ℕ).Infinite →
    ∃ w : (Set ℕ × Set ℕ) × (Ultrafilter ℕ × Ultrafilter ℕ),
      AB.1 ⊆ w.1.1 ∧ AB.2 ⊆ w.1.2 ∧ Disjoint w.1.1 w.1.2 ∧
        ((w.1.1 ∪ w.1.2)ᶜ : Set ℕ).Infinite ∧
        Hindman.IsFree w.2.1 ∧ Hindman.IsFree w.2.2 ∧ φ w.2.2 = φ w.2.1 ∧
        (∀ v, φ v = φ w.2.1 → v = w.2.1 ∨ v = w.2.2) ∧
        ((AB.1 ∪ AB.2)ᶜ ∈ w.2.1) ∧
        ((w.1.1 ∈ w.2.1 ∧ w.1.2 ∈ w.2.2) ∨ (w.1.2 ∈ w.2.1 ∧ w.1.1 ∈ w.2.2)) := by
  classical
  rintro ⟨A, B⟩ hdisj hinf
  simp only at hdisj hinf ⊢
  set C : Set ℕ := (A ∪ B)ᶜ with hC
  have hDcl : IsClosed {u : Ultrafilter ℕ | Hindman.IsFree u ∧ C ∈ u} := by
    have hrw : {u : Ultrafilter ℕ | Hindman.IsFree u ∧ C ∈ u} =
        Hindman.NStar ∩ {u : Ultrafilter ℕ | C ∈ u} := Set.ext fun _ => Iff.rfl
    rw [hrw]
    exact Hindman.isClosed_nStar.inter (ultrafilter_isClosed_basic C)
  obtain ⟨y, hyD, hyK⟩ :=
    hB2 _ (by intro u hu; exact hu.1) hDcl (Hindman.infinite_basic_nStar hinf)
  obtain ⟨hyfree, hyC⟩ := hyD
  have hyK' : ¬ ∀ v, φ v = φ y → v = y := hyK
  push Not at hyK'
  obtain ⟨y', hy'eq, hy'ne⟩ := hyK'
  have hy'free : Hindman.IsFree y' := hfree_of_fib y y' hyfree hy'eq
  have hfib2 : ∀ v, φ v = φ y → v = y ∨ v = y' := by
    intro v hv
    rcases hfib y v y' hv hy'eq with h | h | h
    · exact Or.inl h.symm
    · exact absurd h.symm hy'ne
    · exact Or.inr h
  have hCA : ∀ x ∈ C, x ∉ A := fun x hx hxA => hx (Or.inl hxA)
  have hCB : ∀ x ∈ C, x ∉ B := fun x hx hxB => hx (Or.inr hxB)
  rcases Ultrafilter.mem_or_compl_mem y' A with hA' | hA'
  · -- the partner is already committed to the `A` side
    obtain ⟨D, hDy, hDC, hCD⟩ := Hindman.exists_mem_split hyfree hyC
    refine ⟨((A, B ∪ D), (y, y')), Set.Subset.rfl, Set.subset_union_left, ?_, ?_,
      hyfree, hy'free, hy'eq, hfib2, hyC, Or.inr ⟨?_, hA'⟩⟩
    · rw [Set.disjoint_left]
      rintro a haA (haB | haD)
      · exact (Set.disjoint_left.1 hdisj) haA haB
      · exact hCA a (hDC haD) haA
    · refine Set.Infinite.mono (s := C \ D) ?_ hCD
      rintro a ⟨haC, haD⟩
      rintro (haA | haB | haD')
      · exact hCA a haC haA
      · exact hCB a haC haB
      · exact haD haD'
    · exact Filter.mem_of_superset hDy Set.subset_union_right
  rcases Ultrafilter.mem_or_compl_mem y' B with hB' | hB'
  · -- the partner is already committed to the `B` side
    obtain ⟨D, hDy, hDC, hCD⟩ := Hindman.exists_mem_split hyfree hyC
    refine ⟨((A ∪ D, B), (y, y')), Set.subset_union_left, Set.Subset.rfl, ?_, ?_,
      hyfree, hy'free, hy'eq, hfib2, hyC, Or.inl ⟨?_, hB'⟩⟩
    · rw [Set.disjoint_left]
      rintro a (haA | haD) haB
      · exact (Set.disjoint_left.1 hdisj) haA haB
      · exact hCB a (hDC haD) haB
    · refine Set.Infinite.mono (s := C \ D) ?_ hCD
      rintro a ⟨haC, haD⟩
      rintro ((haA | haD') | haB)
      · exact hCA a haC haA
      · exact haD haD'
      · exact hCB a haC haB
    · exact Filter.mem_of_superset hDy Set.subset_union_right
  · -- the partner is free too
    have hCy' : C ∈ y' := by
      rw [hC, Set.compl_union]
      exact Filter.inter_mem hA' hB'
    obtain ⟨G, hGy, hGy'⟩ := Hindman.exists_mem_notMem (Ne.symm hy'ne)
    have hPy : C ∩ G ∈ y := Filter.inter_mem hyC hGy
    have hQy' : C ∩ Gᶜ ∈ y' := Filter.inter_mem hCy' (Ultrafilter.compl_mem_iff_notMem.2 hGy')
    obtain ⟨D, hDy, hDP, hPD⟩ := Hindman.exists_mem_split hyfree hPy
    refine ⟨((A ∪ D, B ∪ (C ∩ Gᶜ)), (y, y')), Set.subset_union_left, Set.subset_union_left,
      ?_, ?_, hyfree, hy'free, hy'eq, hfib2, hyC, Or.inl ⟨?_, ?_⟩⟩
    · rw [Set.disjoint_left]
      rintro a (haA | haD) (haB | haQ)
      · exact (Set.disjoint_left.1 hdisj) haA haB
      · exact hCA a haQ.1 haA
      · exact hCB a (hDP haD).1 haB
      · exact haQ.2 (hDP haD).2
    · refine Set.Infinite.mono (s := (C ∩ G) \ D) ?_ hPD
      rintro a ⟨⟨haC, haG⟩, haD⟩
      rintro ((haA | haD') | (haB | haQ))
      · exact hCA a haC haA
      · exact haD haD'
      · exact hCB a haC haB
      · exact haQ.2 haG
    · exact Filter.mem_of_superset hDy Set.subset_union_right
    · exact Filter.mem_of_superset hQy' Set.subset_union_right

variable [TopologicalSpace X] [T2Space X]

/-- Iterating the extension yields a closed set carrying a copy of the ultrafilter remainder. -/
private theorem closedEmbeddingOfPairedFibres
    (φ : Ultrafilter ℕ → X)
    (hfib : ∀ p q r : Ultrafilter ℕ, φ q = φ p → φ r = φ p → p = q ∨ p = r ∨ q = r)
    (hcont : Continuous φ)
    (step : ∀ AB : Set ℕ × Set ℕ, Disjoint AB.1 AB.2 → ((AB.1 ∪ AB.2)ᶜ : Set ℕ).Infinite →
    ∃ w : (Set ℕ × Set ℕ) × (Ultrafilter ℕ × Ultrafilter ℕ),
      AB.1 ⊆ w.1.1 ∧ AB.2 ⊆ w.1.2 ∧ Disjoint w.1.1 w.1.2 ∧
        ((w.1.1 ∪ w.1.2)ᶜ : Set ℕ).Infinite ∧
        Hindman.IsFree w.2.1 ∧ Hindman.IsFree w.2.2 ∧ φ w.2.2 = φ w.2.1 ∧
        (∀ v, φ v = φ w.2.1 → v = w.2.1 ∨ v = w.2.2) ∧
        ((AB.1 ∪ AB.2)ᶜ ∈ w.2.1) ∧
        ((w.1.1 ∈ w.2.1 ∧ w.1.2 ∈ w.2.2) ∨ (w.1.2 ∈ w.2.1 ∧ w.1.1 ∈ w.2.2))) :
    ∃ e : ↥Hindman.NStar → X, Topology.IsClosedEmbedding e := by
  classical
  choose! F hF1 hF2 hF3 hF4 hF5 hF6 hF7 hF8 hF9 hF10 using step
  set st : ℕ → Set ℕ × Set ℕ :=
    fun n => Nat.rec ((∅, ∅) : Set ℕ × Set ℕ) (fun _ s => (F s).1) n with hstdef
  have hstsucc : ∀ n, st (n + 1) = (F (st n)).1 := fun _ => rfl
  have hinv : ∀ n, Disjoint (st n).1 (st n).2 ∧ (((st n).1 ∪ (st n).2)ᶜ : Set ℕ).Infinite := by
    intro n
    induction n with
    | zero =>
        refine ⟨?_, ?_⟩
        · change Disjoint (∅ : Set ℕ) ∅
          exact disjoint_bot_left
        · change (((∅ : Set ℕ) ∪ ∅)ᶜ).Infinite
          rw [Set.union_self, Set.compl_empty]
          exact Set.infinite_univ
    | succ n ih => rw [hstsucc]; exact ⟨hF3 _ ih.1 ih.2, hF4 _ ih.1 ih.2⟩
  set y : ℕ → Ultrafilter ℕ := fun n => (F (st n)).2.1 with hydef
  set y' : ℕ → Ultrafilter ℕ := fun n => (F (st n)).2.2 with hy'def
  have hmono1 : ∀ n, (st n).1 ⊆ (st (n + 1)).1 := by
    intro n; rw [hstsucc]; exact hF1 _ (hinv n).1 (hinv n).2
  have hmono2 : ∀ n, (st n).2 ⊆ (st (n + 1)).2 := by
    intro n; rw [hstsucc]; exact hF2 _ (hinv n).1 (hinv n).2
  have hmono1' : Monotone (fun n => (st n).1) := monotone_nat_of_le_succ hmono1
  have hmono2' : Monotone (fun n => (st n).2) := monotone_nat_of_le_succ hmono2
  set A : Set ℕ := ⋃ n, (st n).1 with hAdef
  set B : Set ℕ := ⋃ n, (st n).2 with hBdef
  have hABdisj : ∀ a, a ∈ A → a ∈ B → False := by
    rintro a ha hb
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 ha
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hb
    rcases le_total n m with h | h
    · exact (Set.disjoint_left.1 (hinv m).1) (hmono1' h hn) hm
    · exact (Set.disjoint_left.1 (hinv n).1) hn (hmono2' h hm)
  -- the two sides of each pair
  have hpair : ∀ n, (A ∈ y n ∧ B ∈ y' n) ∨ (B ∈ y n ∧ A ∈ y' n) := by
    intro n
    have hsub1 : (st (n + 1)).1 ⊆ A := fun a ha => Set.mem_iUnion.2 ⟨n + 1, ha⟩
    have hsub2 : (st (n + 1)).2 ⊆ B := fun a ha => Set.mem_iUnion.2 ⟨n + 1, ha⟩
    have h := hF10 (st n) (hinv n).1 (hinv n).2
    rw [← hstsucc] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨Filter.mem_of_superset h1 hsub1, Filter.mem_of_superset h2 hsub2⟩
    · exact Or.inr ⟨Filter.mem_of_superset h1 hsub2, Filter.mem_of_superset h2 hsub1⟩
  have hyfree : ∀ n, Hindman.IsFree (y n) := fun n => hF5 _ (hinv n).1 (hinv n).2
  have hy'free : ∀ n, Hindman.IsFree (y' n) := fun n => hF6 _ (hinv n).1 (hinv n).2
  have hy'val : ∀ n, φ (y' n) = φ (y n) := fun n => hF7 _ (hinv n).1 (hinv n).2
  have hfibn : ∀ (n : ℕ) (v : Ultrafilter ℕ), φ v = φ (y n) → v = y n ∨ v = y' n :=
    fun n => hF8 _ (hinv n).1 (hinv n).2
  have hCn : ∀ n, ((st n).1 ∪ (st n).2)ᶜ ∈ y n := fun n => hF9 _ (hinv n).1 (hinv n).2
  -- `n ↦ φ (y n)` is injective
  have hyinj : Function.Injective fun n => φ (y n) := by
    have key : ∀ i n : ℕ, i < n → φ (y i) ≠ φ (y n) := by
      intro i n hin heq
      have hmemi : ((st (i + 1)).1 ∈ y i ∧ (st (i + 1)).2 ∈ y' i) ∨
          ((st (i + 1)).2 ∈ y i ∧ (st (i + 1)).1 ∈ y' i) := by
        have h := hF10 (st i) (hinv i).1 (hinv i).2
        rw [← hstsucc] at h
        exact h
      have hin' : i + 1 ≤ n := hin
      have hnotA : (st n).1 ∉ y n := by
        intro h
        have := Filter.inter_mem (hCn n) h
        refine (Ultrafilter.empty_notMem (f := y n)) (Filter.mem_of_superset this ?_)
        rintro a ⟨ha1, ha2⟩
        exact ha1 (Or.inl ha2)
      have hnotB : (st n).2 ∉ y n := by
        intro h
        have := Filter.inter_mem (hCn n) h
        refine (Ultrafilter.empty_notMem (f := y n)) (Filter.mem_of_superset this ?_)
        rintro a ⟨ha1, ha2⟩
        exact ha1 (Or.inr ha2)
      rcases hfibn i (y n) heq.symm with h | h
      · rcases hmemi with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hnotA (h ▸ Filter.mem_of_superset h1 (hmono1' hin'))
        · exact hnotB (h ▸ Filter.mem_of_superset h1 (hmono2' hin'))
      · rcases hmemi with ⟨-, h2⟩ | ⟨-, h2⟩
        · exact hnotB (h ▸ Filter.mem_of_superset h2 (hmono2' hin'))
        · exact hnotA (h ▸ Filter.mem_of_superset h2 (hmono1' hin'))
    intro i n h
    rcases lt_trichotomy i n with hlt | heq | hgt
    · exact absurd h (key i n hlt)
    · exact heq
    · exact absurd h.symm (key n i hgt)
  -- the closed set `Z` on which `φ` is injective
  set VA : Set (Ultrafilter ℕ) := {u | Hindman.IsFree u ∧ A ∈ u} with hVA
  set VB : Set (Ultrafilter ℕ) := {u | Hindman.IsFree u ∧ B ∈ u} with hVB
  have hVAcl : IsClosed VA := by
    have hrw : VA = Hindman.NStar ∩ {u : Ultrafilter ℕ | A ∈ u} := Set.ext fun _ => Iff.rfl
    rw [hrw]; exact Hindman.isClosed_nStar.inter (ultrafilter_isClosed_basic A)
  have hVBcl : IsClosed VB := by
    have hrw : VB = Hindman.NStar ∩ {u : Ultrafilter ℕ | B ∈ u} := Set.ext fun _ => Iff.rfl
    rw [hrw]; exact Hindman.isClosed_nStar.inter (ultrafilter_isClosed_basic B)
  have hVBim : IsClosed (φ '' VB) := (hVBcl.isCompact.image hcont).isClosed
  set Z : Set (Ultrafilter ℕ) := VA ∩ φ ⁻¹' (φ '' VB) with hZ
  have hZcl : IsClosed Z := hVAcl.inter (hVBim.preimage hcont)
  have hZsub : Z ⊆ Hindman.NStar := fun u hu => hu.1.1
  have hZinj : ∀ p q : Ultrafilter ℕ, p ∈ Z → q ∈ Z → φ p = φ q → p = q := by
    rintro p q ⟨hpA, s, hsB, hsp⟩ ⟨hqA, -⟩ hpq
    have hsne : ∀ w : Ultrafilter ℕ, w ∈ VA → s ≠ w := by
      rintro w hw rfl
      refine (Ultrafilter.empty_notMem (f := s)) (Filter.mem_of_superset
        (Filter.inter_mem hw.2 hsB.2) ?_)
      rintro a ⟨ha1, ha2⟩
      exact hABdisj a ha1 ha2
    rcases hfib p q s hpq.symm hsp with h | h | h
    · exact h
    · exact absurd h.symm (hsne p hpA)
    · exact absurd h.symm (hsne q hqA)
  have hZinf : Z.Infinite := by
    have hz : ∀ n, ∃ u ∈ Z, φ u = φ (y n) := by
      intro n
      rcases hpair n with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨y n, ⟨⟨hyfree n, h1⟩, ⟨y' n, ⟨hy'free n, h2⟩, hy'val n⟩⟩, rfl⟩
      · exact ⟨y' n, ⟨⟨hy'free n, h2⟩, ⟨y n, ⟨hyfree n, h1⟩, (hy'val n).symm⟩⟩, hy'val n⟩
    choose z hzZ hzval using hz
    have : Function.Injective z := by
      intro i j h
      apply hyinj
      change φ (y i) = φ (y j)
      rw [← hzval i, ← hzval j, h]
    exact Set.Infinite.mono (Set.range_subset_iff.2 hzZ) (Set.infinite_range_of_injective this)
  obtain ⟨g, hgemb, hgZ⟩ :=
    Hindman.exists_isClosedEmbedding_nStar_of_infinite_closed hZsub hZcl hZinf
  refine ⟨fun p => φ (g p : Ultrafilter ℕ), Continuous.isClosedEmbedding ?_ ?_⟩
  · exact hcont.comp (continuous_subtype_val.comp hgemb.continuous)
  · intro a b hab
    exact hgemb.injective (Subtype.ext (hZinj _ _ (hgZ a) (hgZ b) hab))

variable [CompactSpace X]

/-- **Pierce's Lemma** (R. S. Pierce; Brandal, LNM 723, Theorem 8.3).

If a compact Hausdorff space `X` carries a countably infinite family of *isolated* points
`φ₀ : ℕ → X` (injective, each `{φ₀ n}` open), then either `X` has a **3-point** or `X` contains a
closed copy of `βℕ ∖ ℕ`.

Brandal states this for a Boolean space with a countably infinite *dense* set of isolated points;
the proof never uses the density or the total disconnectedness of `X`. -/
theorem exists_isMultiPoint_or_isClosedEmbedding_nStar
    (φ₀ : ℕ → X) (hinj : Function.Injective φ₀) (hiso : ∀ n, IsOpen ({φ₀ n} : Set X)) :
    (∃ x : X, Hindman.IsMultiPoint (Fin 3) x) ∨
      (∃ e : ↥Hindman.NStar → X, Topology.IsClosedEmbedding e) := by
  classical
  set φ : Ultrafilter ℕ → X := Ultrafilter.extend φ₀ with hφdef
  have hcont : Continuous φ := continuous_ultrafilter_extend φ₀
  have hpure : ∀ n : ℕ, φ (pure n) = φ₀ n := fun n => ultrafilter_extend_pure φ₀ n
  -- images of sets of isolated points are open
  have hopen_image : ∀ s : Set ℕ, IsOpen (φ₀ '' s) := by
    intro s
    have hrw : φ₀ '' s = ⋃ n ∈ s, ({φ₀ n} : Set X) := by
      ext x; simp [Set.mem_image, eq_comm]
    rw [hrw]
    exact isOpen_biUnion fun n _ => hiso n
  -- the fibre over an isolated point is a single principal ultrafilter
  have hfibN : ∀ (n : ℕ) (u : Ultrafilter ℕ), φ u = φ₀ n → u = pure n := by
    intro n u hu
    have hopen : IsOpen (φ ⁻¹' ({φ₀ n} : Set X)) := (hiso n).preimage hcont
    obtain ⟨v, hvb, huv, hvsub⟩ :=
      (ultrafilterBasis_is_basis (α := ℕ)).exists_subset_of_mem_open (a := u) hu hopen
    obtain ⟨A, rfl⟩ := hvb
    have hA : A ∈ u := huv
    have hAsub : A ⊆ ({n} : Set ℕ) := by
      intro m hm
      have h1 : (pure m : Ultrafilter ℕ) ∈ {w : Ultrafilter ℕ | A ∈ w} := Ultrafilter.mem_pure.2 hm
      have h2 : φ (pure m) = φ₀ n := hvsub h1
      rw [hpure] at h2
      exact Set.mem_singleton_iff.2 (hinj h2)
    obtain ⟨a, ha⟩ := Filter.nonempty_of_mem hA
    have han : a = n := hAsub ha
    subst han
    exact Hindman.eq_pure_of_singleton_mem
      (Filter.mem_of_superset hA (by simpa using hAsub))
  -- a point in the fibre of a free point's image is itself free
  have hfree_of_fib : ∀ u v : Ultrafilter ℕ, Hindman.IsFree u → φ v = φ u → Hindman.IsFree v := by
    intro u v hu hv
    by_contra hvf
    obtain ⟨n, rfl⟩ := Hindman.exists_eq_pure_of_not_isFree hvf
    rw [hpure] at hv
    have : u = pure n := hfibN n u hv.symm
    subst this
    exact (hu {n} (Ultrafilter.mem_pure.2 rfl)).not_finite (Set.finite_singleton n)
  by_cases h3 : ∃ p q r : Ultrafilter ℕ, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ φ q = φ p ∧ φ r = φ p
  · -- **Case A**: a fibre with three points gives a 3-point of `X`.
    left
    obtain ⟨p, q, r, hpq, hpr, hqr, hq, hr⟩ := h3
    obtain ⟨S₁₂, hS₁₂p, hS₁₂q⟩ := Hindman.exists_mem_notMem hpq
    obtain ⟨S₁₃, hS₁₃p, hS₁₃r⟩ := Hindman.exists_mem_notMem hpr
    obtain ⟨S₂₃, hS₂₃q, hS₂₃r⟩ := Hindman.exists_mem_notMem hqr
    have hmem₁ : S₁₂ ∩ S₁₃ ∈ p := Filter.inter_mem hS₁₂p hS₁₃p
    have hmem₂ : S₁₂ᶜ ∩ S₂₃ ∈ q :=
      Filter.inter_mem (Ultrafilter.compl_mem_iff_notMem.2 hS₁₂q) hS₂₃q
    have hmem₃ : S₁₃ᶜ ∩ S₂₃ᶜ ∈ r :=
      Filter.inter_mem (Ultrafilter.compl_mem_iff_notMem.2 hS₁₃r)
        (Ultrafilter.compl_mem_iff_notMem.2 hS₂₃r)
    have hd₁₂ : Disjoint (S₁₂ ∩ S₁₃) (S₁₂ᶜ ∩ S₂₃) := by
      rw [Set.disjoint_left]; rintro a ⟨ha, -⟩ ⟨ha', -⟩; exact ha' ha
    have hd₁₃ : Disjoint (S₁₂ ∩ S₁₃) (S₁₃ᶜ ∩ S₂₃ᶜ) := by
      rw [Set.disjoint_left]; rintro a ⟨-, ha⟩ ⟨ha', -⟩; exact ha' ha
    have hd₂₃ : Disjoint (S₁₂ᶜ ∩ S₂₃) (S₁₃ᶜ ∩ S₂₃ᶜ) := by
      rw [Set.disjoint_left]; rintro a ⟨-, ha⟩ ⟨-, ha'⟩; exact ha' ha
    have himdisj : ∀ s t : Set ℕ, Disjoint s t → Disjoint (φ₀ '' s) (φ₀ '' t) := by
      intro s t hst
      rw [Set.disjoint_left]
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      exact (Set.disjoint_left.1 hst) ha (hinj hab ▸ hb)
    have hclos : ∀ (s : Set ℕ) (u : Ultrafilter ℕ), s ∈ u → φ u ∈ closure (φ₀ '' s) := by
      intro s u hs
      have h1 : u ∈ closure ((pure : ℕ → Ultrafilter ℕ) '' s) := Hindman.mem_closure_pure_image hs
      have h2 : φ u ∈ closure (φ '' ((pure : ℕ → Ultrafilter ℕ) '' s)) :=
        image_closure_subset_closure_image hcont ⟨u, h1, rfl⟩
      have h3 : φ '' ((pure : ℕ → Ultrafilter ℕ) '' s) = φ₀ '' s := by
        rw [Set.image_image]
        exact Set.image_congr fun n _ => hpure n
      rwa [h3] at h2
    exact ⟨φ p, Hindman.isMultiPoint_fin_three _ _ _ (hopen_image _) (hopen_image _)
      (hopen_image _) (himdisj _ _ hd₁₂) (himdisj _ _ hd₁₃) (himdisj _ _ hd₂₃)
      (hclos _ p hmem₁) (hq ▸ hclos _ q hmem₂) (hr ▸ hclos _ r hmem₃)⟩
  · -- **Case B**: every fibre has at most two points.
    right
    push Not at h3
    have hfib : ∀ p q r : Ultrafilter ℕ, φ q = φ p → φ r = φ p → p = q ∨ p = r ∨ q = r := by
      intro p q r hq hr
      by_contra hc
      push Not at hc
      exact h3 p q r hc.1 hc.2.1 hc.2.2 hq hr
    set K : Set (Ultrafilter ℕ) := {u | ∀ v, φ v = φ u → v = u} with hK
    have hKinj : ∀ p q : Ultrafilter ℕ, p ∈ K → φ q = φ p → q = p := fun p q hp h => hp q h
    by_cases hB1 : ∃ D : Set (Ultrafilter ℕ),
        D ⊆ Hindman.NStar ∧ D ⊆ K ∧ IsClosed D ∧ D.Infinite
    · -- **Case B1**: an infinite closed subset of `βℕ∖ℕ` on which `φ` is injective.
      obtain ⟨D, hDsub, hDK, hDcl, hDinf⟩ := hB1
      obtain ⟨g, hgemb, hgD⟩ :=
        Hindman.exists_isClosedEmbedding_nStar_of_infinite_closed hDsub hDcl hDinf
      refine ⟨fun p => φ (g p : Ultrafilter ℕ), Continuous.isClosedEmbedding ?_ ?_⟩
      · exact hcont.comp (continuous_subtype_val.comp hgemb.continuous)
      · intro a b hab
        exact hgemb.injective (Subtype.ext (hKinj _ _ (hDK (hgD b)) hab))
    · -- **Case B2**: the doubled points are dense in `βℕ∖ℕ`.
      have hB2 : ∀ D : Set (Ultrafilter ℕ), D ⊆ Hindman.NStar → IsClosed D → D.Infinite →
          ∃ u ∈ D, u ∉ K := by
        intro D hDsub hDcl hDinf
        by_contra hc
        push Not at hc
        exact hB1 ⟨D, hDsub, fun u hu => hc u hu, hDcl, hDinf⟩
      exact closedEmbeddingOfPairedFibres φ hfib hcont
        (extendDisjointSets φ hfib hfree_of_fib hB2)

end Pierce

end DartLean
