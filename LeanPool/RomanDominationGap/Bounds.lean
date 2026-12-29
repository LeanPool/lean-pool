/-
Copyright (c) 2026 @Fierthraix. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fierthraix
-/
/-
The upstream portions of this file retain the following license.

MIT License

Copyright (c) 2026 @Fierthraix

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The first gap in Chen's Roman domination bound

Principal results in namespace Roman:
* chen_gap, chen_one_below, degree_matching, rankPivot
* partition_equality, twoLoss, pivotBlockBound, chen_matching
* chen_equality, chen_bound
-/

@[expose] public noncomputable section
/- Basic -/

/-! Roman domination on induced vertex sets. The two sets D ⊆ P
encode labels by 1_D + 1_P. P is the support, D the vertices with label two. -/
open Finset

namespace Roman

variable {V : Type*} {G H : SimpleGraph V} {S T D P : Finset V} {x y : V}

open scoped Classical in
/-- The set D of vertices labeled two and the support P form a Roman labeling on S. -/
def Valid (G : SimpleGraph V) (S D P : Finset V) : Prop :=
  D ⊆ P ∧ P ⊆ S ∧ ∀ z ∈ S, z ∉ P → ∃ a ∈ D, G.Adj a z

open scoped Classical in
theorem ones (G : SimpleGraph V) (S : Finset V) : Valid G S ∅ S :=
  ⟨empty_subset _, Subset.rfl, fun _ hz hn => False.elim (hn hz)⟩

open scoped Classical in
theorem feasible (G : SimpleGraph V) (S : Finset V) :
    ∃ w : ℕ, ∃ D P, Valid G S D P ∧ D.card + P.card = w :=
  ⟨_, ∅, S, ones G S, rfl⟩

open scoped Classical in
/-- The minimum weight of a Roman labeling on the induced graph on S. -/
def gamma (G : SimpleGraph V) (S : Finset V) := Nat.find (feasible G S)

open scoped Classical in
theorem optimum (G : SimpleGraph V) (S : Finset V) :
    ∃ D P, Valid G S D P ∧ D.card + P.card = gamma G S :=
  Nat.find_spec (feasible G S)

open scoped Classical in
theorem Valid.bound (h : Valid G S D P) : gamma G S ≤ D.card + P.card :=
  Nat.find_min' (feasible G S) ⟨D, P, h, rfl⟩

open scoped Classical in
theorem allOne (G : SimpleGraph V) (S : Finset V) : gamma G S ≤ S.card := by
  simpa using (ones G S).bound

open scoped Classical in
/-- The neighbors of x that belong to the vertex set S. -/
def nbr (G : SimpleGraph V) (S : Finset V) (x : V) := S.filter (G.Adj x)

open scoped Classical in
@[simp] theorem mem_nbr : y ∈ nbr G S x ↔ y ∈ S ∧ G.Adj x y := mem_filter

open scoped Classical in
/-- The two graphs are complementary on distinct vertices of S. -/
def Opp (G H : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → x ≠ y → (G.Adj x y ↔ ¬ H.Adj x y)

open scoped Classical in
theorem Opp.symm (h : Opp G H S) : Opp H G S := by
  intro a b ha hb hn
  rw [h ha hb hn, not_not]

open scoped Classical in
/-- The local budget for the sum of Roman domination numbers of a block and its complement. -/
def cap (S : Finset V) := S.card + min 3 S.card

open scoped Classical in
/-- The local equality cases, expressed by block size and internal degrees. -/
def Shape (G H : SimpleGraph V) (S : Finset V) : Prop :=
  S.card ≤ 2 ∨ (∀ x ∈ S, (nbr G S x).card = 1) ∨
    (∀ x ∈ S, (nbr H S x).card = 1) ∨
    (S.card = 5 ∧ ∀ x ∈ S, (nbr G S x).card = 2)

open scoped Classical in
theorem Opp.pivot (h : Opp G H S) (hx : x ∈ S) :
    Valid G S {x} (insert x (nbr H S x)) := by
  refine ⟨singleton_subset_iff.mpr (mem_insert_self ..), insert_subset hx (filter_subset _ _), ?_⟩
  intro z hz hn
  simp only [mem_insert, mem_nbr, hz, true_and, not_or] at hn
  exact ⟨x, mem_singleton_self _, (h hx hz (Ne.symm hn.1)).mpr hn.2⟩

open scoped Classical in
theorem Opp.pivotBound (h : Opp G H S) (hx : x ∈ S) :
    gamma G S ≤ 2 + (nbr H S x).card := by
  have hp := (h.pivot hx).bound
  rw [card_singleton, card_insert_of_notMem (by simp)] at hp
  omega

open scoped Classical in
theorem Opp.split (h : Opp G H S) (hx : x ∈ S) :
    (nbr G S x).card + (nbr H S x).card + 1 = S.card := by
  have hd : Disjoint (nbr G S x) (nbr H S x) := by
    apply disjoint_left.mpr
    intro y hy hz
    obtain ⟨hy, he⟩ := mem_nbr.mp hy
    exact (h hx hy he.ne).mp he (mem_nbr.mp hz).2
  have hu : insert x (nbr G S x ∪ nbr H S x) = S := by
    ext y
    by_cases he : x = y
    · subst y
      simp [hx]
    by_cases hy : y ∈ S
    · simpa [mem_nbr, hy, h hx hy he, Ne.symm he, or_comm] using Classical.em (G.Adj x y)
    · simp [mem_nbr, hy, Ne.symm he]
  conv => rhs; rw [← hu]
  rw [card_insert_of_notMem (by simp), card_union_of_disjoint hd]

open scoped Classical in
theorem Opp.upper (h : Opp G H S) : gamma G S + gamma H S ≤ cap S := by
  unfold cap
  have g := allOne G S
  have k := allOne H S
  by_cases ht : S.card ≤ 2
  · omega
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < S.card by omega)
  have := h.split hv
  have := h.pivotBound hv
  have := h.symm.pivotBound hv
  omega

open scoped Classical in
theorem Opp.pivotEq (h : Opp G H S) (he : gamma G S + gamma H S = cap S)
    (hs : 3 ≤ S.card) (hx : x ∈ S) :
    gamma G S = 2 + (nbr H S x).card := by
  unfold cap at he
  have := h.split hx
  have := h.symm.pivotBound hx
  have := h.pivotBound hx
  omega
end Roman
/- Edges -/

/-! Joining two induced subgraphs, with or without an edge between them. -/
open Finset

namespace Roman
variable {V : Type*} {G H : SimpleGraph V} {S T D P E Q : Finset V} {x y : V}

open scoped Classical in
theorem Valid.join (a : Valid G S D P) (b : Valid G T E Q) :
    Valid G (S ∪ T) (D ∪ E) (P ∪ Q) := by
  refine ⟨union_subset_union a.1 b.1, union_subset_union a.2.1 b.2.1, ?_⟩
  intro z hz hn
  rcases mem_union.mp hz with hz | hz
  · obtain ⟨v, hv, he⟩ := a.2.2 z hz (fun h => hn (mem_union_left _ h))
    exact ⟨v, mem_union_left _ hv, he⟩
  · obtain ⟨v, hv, he⟩ := b.2.2 z hz (fun h => hn (mem_union_right _ h))
    exact ⟨v, mem_union_right _ hv, he⟩

open scoped Classical in
theorem subadd (G : SimpleGraph V) (S T : Finset V) :
    gamma G (S ∪ T) ≤ gamma G S + gamma G T := by
  obtain ⟨D, P, a, ha⟩ := optimum G S
  obtain ⟨E, Q, b, hb⟩ := optimum G T
  have := (a.join b).bound
  have := card_union_le D E
  have := card_union_le P Q
  omega

open scoped Classical in
theorem Valid.restrict (a : Valid G S D P) (hs : T ⊆ S)
    (closed : ∀ z ∈ T, ∀ v ∈ S, G.Adj v z → v ∈ T) :
    Valid G T (D ∩ T) (P ∩ T) := by
  refine ⟨inter_subset_inter a.1 Subset.rfl, inter_subset_right, ?_⟩
  intro z hz hn
  obtain ⟨v, hv, he⟩ := a.2.2 z (hs hz) (fun h => hn (mem_inter.mpr ⟨h,hz⟩))
  exact ⟨v, mem_inter.mpr ⟨hv, closed z hz v (a.2.1 (a.1 hv)) he⟩, he⟩

open scoped Classical in
theorem additive (hd : Disjoint S T) (none : ∀ a ∈ S, ∀ b ∈ T, ¬G.Adj a b) :
    gamma G (S ∪ T) = gamma G S + gamma G T := by
  obtain ⟨D, P, a, ha⟩ := optimum G (S ∪ T)
  have l := (a.restrict subset_union_left (by
    intro z hz v hv he
    exact (mem_union.mp hv).resolve_right (fun ht => none z hz v ht he.symm))).bound
  have r := (a.restrict subset_union_right (by
    intro z hz v hv he
    exact (mem_union.mp hv).resolve_left (fun hs => none v hs z hz he))).bound
  have part (A : Finset V) (hA : A ⊆ S ∪ T) :
      (A ∩ S).card + (A ∩ T).card = A.card := by
    rw [← card_union_of_disjoint (hd.mono inter_subset_right inter_subset_right),
        ← inter_union_distrib_left, inter_eq_left.mpr hA]
  have := part D (a.1.trans a.2.1)
  have := part P a.2.1
  have := subadd G S T
  omega

open scoped Classical in
/-- A two at x allows a one at y to be dropped, even if other edges are present. -/
theorem save (a : Valid G S D P) (b : Valid G T E Q)
    (ha : D.card + P.card = gamma G S) (hb : E.card + Q.card = gamma G T)
    (hx : x ∈ D) (hy : y ∈ Q) (hn : y ∉ E) (edge : G.Adj x y) :
    gamma G (S ∪ T) < gamma G S + gamma G T := by
  have good : Valid G (S ∪ T) (D ∪ E) (P ∪ Q.erase y) := by
    refine ⟨union_subset_union a.1 ?_,
      union_subset_union a.2.1 ((erase_subset _ _).trans b.2.1), ?_⟩
    · intro v hv
      exact mem_erase.mpr ⟨fun he => hn (he ▸ hv), b.1 hv⟩
    intro z hz hz'
    by_cases he : z = y
    · exact ⟨x, mem_union_left _ hx, he.symm ▸ edge⟩
    apply (a.join b).2.2 z hz
    intro hp
    exact hz' ((mem_union.mp hp).elim (mem_union_left _)
      (fun hq => mem_union_right _ (mem_erase.mpr ⟨he,hq⟩)))
  have := good.bound
  have := card_union_le D E
  have := card_union_le P (Q.erase y)
  have := card_erase_add_one hy
  omega

open scoped Classical in
/-- Possible labels in some optimal assignment. -/
def CanTwo (G : SimpleGraph V) (S : Finset V) (x : V) : Prop :=
  ∃ D P, Valid G S D P ∧ D.card + P.card = gamma G S ∧ x ∈ D

open scoped Classical in
/-- Some minimum-weight Roman labeling on S assigns label one to x. -/
def CanOne (G : SimpleGraph V) (S : Finset V) (x : V) : Prop :=
  ∃ D P, Valid G S D P ∧ D.card + P.card = gamma G S ∧ x ∈ P ∧ x ∉ D

open scoped Classical in
theorem Opp.one (h : Opp G H S) (eq : gamma G S + gamma H S = cap S)
    (hx : x ∈ S) : CanOne G S x := by
  by_cases hs : S.card ≤ 2
  · unfold cap at eq
    have := allOne G S
    have := allOne H S
    exact ⟨∅, S, ones G S, by rw [card_empty]; omega, hx, notMem_empty _⟩
  have ht : 3 ≤ S.card := by omega
  have hp := h.pivotEq eq ht hx
  have hq := h.split hx
  have hg := allOne H S
  have hb : 0 < (nbr H S x).card := by unfold cap at eq; omega
  obtain ⟨v,hv⟩ := card_pos.mp hb
  obtain ⟨hv,he⟩ := mem_nbr.mp hv
  refine ⟨{v}, _, h.pivot hv, ?_, mem_insert_of_mem (mem_nbr.mpr ⟨hx,he.symm⟩), ?_⟩
  · rw [card_singleton, card_insert_of_notMem (by simp), h.pivotEq eq ht hv]
    omega
  · simpa using he.ne

open scoped Classical in
theorem Opp.two (h : Opp G H S) (eq : gamma G S + gamma H S = cap S)
    (hx : x ∈ S) (hs : 2 ≤ S.card) : CanTwo G S x ∨ CanTwo H S x := by
  by_cases ht : 3 ≤ S.card
  · left
    refine ⟨{x}, _, h.pivot hx, ?_, mem_singleton_self _⟩
    rw [card_singleton, card_insert_of_notMem (by simp), h.pivotEq eq ht hx]
    omega
  have hg := allOne G S
  have hh := allOne H S
  have hm := h.split hx
  unfold cap at eq
  by_cases hc : (nbr H S x).card = 0
  · left
    refine ⟨{x}, _, h.pivot hx, ?_, mem_singleton_self _⟩
    rw [card_singleton, card_insert_of_notMem (by simp)]
    omega
  · right
    refine ⟨{x}, _, h.symm.pivot hx, ?_, mem_singleton_self _⟩
    rw [card_singleton, card_insert_of_notMem (by simp)]
    omega

open scoped Classical in
theorem strictJoin (h : Opp G H S) (k : Opp G H T)
    (hx : x ∈ S) (hy : y ∈ T) (hs : 2 ≤ S.card)
    (eg : G.Adj x y) (eh : H.Adj x y) :
    gamma G (S ∪ T) + gamma H (S ∪ T) < cap S + cap T := by
  have := subadd G S T
  have := subadd H S T
  have := h.upper
  have := k.upper
  by_cases es : gamma G S + gamma H S = cap S
  · by_cases et : gamma G T + gamma H T = cap T
    · rcases h.two es hx hs with a | a
      · obtain ⟨_,_,ha,ca,tx⟩ := a
        obtain ⟨_,_,hb,cb,py,ny⟩ := k.one et hy
        have := save ha hb ca cb tx py ny eg
        omega
      · obtain ⟨_,_,ha,ca,tx⟩ := a
        obtain ⟨_,_,hb,cb,py,ny⟩ := k.symm.one (by omega) hy
        have := save ha hb ca cb tx py ny eh
        omega
    · omega
  · omega
end Roman
/- Blocks -/

/-! Transfer and a quantitative bound. No condition on the edges outside a block
is needed for subadditivity. A pair of blocks that shares a suitable edge
uses up at least one unit of the total deficit. -/
open Finset

namespace Roman
variable {V : Type*} {G H : SimpleGraph V} {B : ℕ → Finset V} {I J : Finset ℕ}

open scoped Classical in
/-- The sum of the two optimal Roman domination weights on the same vertex set. -/
def score (G H : SimpleGraph V) (S : Finset V) := gamma G S + gamma H S

open scoped Classical in
/-- The sum of the local budgets over the indexed blocks. -/
def budget (B : ℕ → Finset V) (I : Finset ℕ) := ∑ i ∈ I, cap (B i)

open scoped Classical in
theorem scoreSub (G H : SimpleGraph V) (S T : Finset V) :
    score G H (S ∪ T) ≤ score G H S + score G H T := by
  unfold score
  have := subadd G S T
  have := subadd H S T
  omega

open scoped Classical in
theorem scoreEmpty (G H : SimpleGraph V) : score G H ∅ = 0 := by
  have h (K : SimpleGraph V) : gamma K ∅ = 0 := Nat.eq_zero_of_le_zero (allOne K ∅)
  simp [score, h]

open scoped Classical in
theorem blockUpper (h : ∀ i, Opp G H (B i)) (I : Finset ℕ) :
    score G H (I.biUnion B) ≤ budget B I := by
  induction I using Finset.induction_on with
  | empty => simp [budget, scoreEmpty]
  | @insert i I hi ih =>
    rw [biUnion_insert, budget, sum_insert hi]
    exact (scoreSub ..).trans (Nat.add_le_add (h i).upper ih)

open scoped Classical in
theorem blockSplit (sub : J ⊆ I) (B : ℕ → Finset V) (G H : SimpleGraph V) :
    score G H (I.biUnion B) ≤ score G H ((I \ J).biUnion B) + score G H (J.biUnion B) := by
  have hu : I.biUnion B = (I \ J).biUnion B ∪ J.biUnion B := by
    ext x
    simp only [mem_union, mem_biUnion, mem_sdiff]
    constructor
    · rintro ⟨i, hi, hx⟩
      by_cases hj : i ∈ J
      · exact Or.inr ⟨i,hj,hx⟩
      · exact Or.inl ⟨i,⟨hi,hj⟩,hx⟩
    · rintro (⟨i, hi, hx⟩ | ⟨i, hi, hx⟩)
      · exact ⟨i,hi.1,hx⟩
      · exact ⟨i,sub hi,hx⟩
  rw [hu]
  exact scoreSub ..

open scoped Classical in
theorem budgetSplit (sub : J ⊆ I) (B : ℕ → Finset V) :
    budget B (I \ J) + budget B J = budget B I := by
  unfold budget
  rw [← sum_union sdiff_disjoint, sdiff_union_of_subset sub]

open scoped Classical in
theorem tightSub (h : ∀ i, Opp G H (B i))
    (eq : score G H (I.biUnion B) = budget B I) (sub : J ⊆ I) :
    score G H (J.biUnion B) = budget B J := by
  have := blockSplit sub B G H
  have := budgetSplit sub B
  have := blockUpper h (I \ J)
  have := blockUpper h J
  omega

open scoped Classical in
/-- A pair of blocks with a common crossing edge and a specified nonsingleton first block. -/
def Linked (G H : SimpleGraph V) (B : ℕ → Finset V) (J : Finset ℕ) : Prop :=
  ∃ i j, i ≠ j ∧ J = {i,j} ∧ 2 ≤ (B i).card ∧
    ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y ∧ H.Adj x y

open scoped Classical in
theorem linkedStrict (h : ∀ i, Opp G H (B i)) (p : Linked G H B J) :
    score G H (J.biUnion B) < budget B J := by
  obtain ⟨i,j,hne,rfl,hs,x,hx,y,hy,eg,eh⟩ := p
  simpa [score, budget, hne] using strictJoin (h i) (h j) hx hy hs eg eh

open scoped Classical in
/-- A matching of t linked pairs forces a deficit of at least t. -/
theorem matchingBound (h : ∀ i, Opp G H (B i)) (M : Finset (Finset ℕ))
    (links : ∀ p ∈ M, Linked G H B p)
    (inside : ∀ p ∈ M, p ⊆ I)
    (free : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → Disjoint p q) :
    score G H (I.biUnion B) + M.card ≤ budget B I := by
  induction M using Finset.induction_on generalizing I with
  | empty => simpa using blockUpper h I
  | @insert p M hp ih =>
    have sp := inside p (mem_insert_self ..)
    have sub : ∀ q ∈ M, q ⊆ I \ p := by
      intro q hq i hi
      have hd := free q (mem_insert_of_mem hq) p (mem_insert_self ..)
        (by intro e; exact hp (e ▸ hq))
      exact mem_sdiff.mpr ⟨inside q (mem_insert_of_mem hq) hi, disjoint_left.mp hd hi⟩
    have r := ih (fun q hq => links q (mem_insert_of_mem hq)) sub
      (fun q hq r hr => free q (mem_insert_of_mem hq) r (mem_insert_of_mem hr))
    have := linkedStrict h (links p (mem_insert_self ..))
    have := budgetSplit sp B
    have := blockSplit sp B G H
    rw [card_insert_of_notMem hp]
    omega

open scoped Classical in
theorem blocksAdd (G : SimpleGraph V) (B : ℕ → Finset V)
    (sep : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (none : ∀ i j, i ≠ j → ∀ a ∈ B i, ∀ b ∈ B j, ¬G.Adj a b)
    (I : Finset ℕ) : gamma G (I.biUnion B) = ∑ i ∈ I, gamma G (B i) := by
  induction I using Finset.induction_on with
  | empty =>
    have := allOne G ∅
    simp at this
    simp [this]
  | @insert i I hi ih =>
    have hd : Disjoint (B i) (I.biUnion B) := by
      apply disjoint_left.mpr
      intro a ha hb
      obtain ⟨j,hj,hb⟩ := mem_biUnion.mp hb
      exact disjoint_left.mp (sep i j (by intro e; exact hi (e.symm ▸ hj))) ha hb
    rw [biUnion_insert, sum_insert hi, additive hd, ih]
    intro a ha b hb
    obtain ⟨j,hj,hb⟩ := mem_biUnion.mp hb
    exact none i j (by intro e; exact hi (e.symm ▸ hj)) a ha b hb
end Roman
/- Local -/

/-! Equality in the ordinary-complement bound on a single block.
The characterization uses regularity alone, without graph isomorphisms. -/

open Finset

namespace Roman

variable {V : Type*} {G H : SimpleGraph V} {S : Finset V} {v a b : V}

open scoped Classical in
/-- With a tight sum, the pivot at b is optimal. If v has label 1 there,
upgrading v to 2 can erase at most one other label 1. -/
private theorem Opp.oneMiss (h : Opp G H S)
    (he : gamma G S + gamma H S = cap S) (hs : 3 ≤ S.card)
    (hv : v ∈ S) (hb : b ∈ nbr H S v) :
    ((nbr G S v).filter (H.Adj b)).card ≤ 1 := by
  obtain ⟨hb, hvb⟩ := mem_nbr.mp hb
  let R := (nbr G S v).filter (H.Adj b)
  have hR : R ⊆ nbr H S b := by
    intro z hz
    obtain ⟨hz, hbz⟩ := mem_filter.mp hz
    exact mem_nbr.mpr ⟨(mem_nbr.mp hz).1, hbz⟩
  have hv' : v ∈ nbr H S b \ R := by
    refine mem_sdiff.mpr ⟨mem_nbr.mpr ⟨hv, hvb.symm⟩, ?_⟩
    intro hr
    exact G.irrefl (mem_nbr.mp (mem_filter.mp hr).1).2
  have valid : Valid G S {b, v} (insert b (nbr H S b \ R)) := by
    refine ⟨insert_subset (mem_insert_self ..)
      (singleton_subset_iff.mpr (mem_insert_of_mem hv')), insert_subset hb ?_, ?_⟩
    · intro z hz
      exact (mem_nbr.mp (mem_sdiff.mp hz).1).1
    intro z hz hn
    by_cases hvz : G.Adj v z
    · exact ⟨v, by simp, hvz⟩
    have hne : b ≠ z := by
      intro e
      exact hn (mem_insert.mpr (Or.inl e.symm))
    refine ⟨b, by simp, (h hb hz hne).mpr ?_⟩
    intro hbz
    exact hn (mem_insert_of_mem (mem_sdiff.mpr
      ⟨mem_nbr.mpr ⟨hz, hbz⟩, fun hr => hvz (mem_nbr.mp (mem_filter.mp hr).1).2⟩))
  have lower := h.pivotEq he hs hb
  have bound := valid.bound
  have hd := card_insert_le b ({v} : Finset V)
  rw [card_singleton] at hd
  have hp := card_insert_le b (nbr H S b \ R)
  have hcount := card_sdiff_add_card_eq_card hR
  change R.card ≤ 1
  omega

open scoped Classical in
private theorem Opp.apart (h : Opp G H S) (hv : v ∈ S)
    (ha : a ∈ nbr G S v) (hb : b ∈ nbr H S v) : a ≠ b := by
  intro e
  subst b
  obtain ⟨ha, hva⟩ := mem_nbr.mp ha
  exact (h hv ha hva.ne).mp hva (mem_nbr.mp hb).2

open scoped Classical in
/-- Two H-neighbors of v together miss all of its G-neighbors in G,
and each misses at most one. -/
private theorem Opp.atMostTwo (h : Opp G H S)
    (he : gamma G S + gamma H S = cap S) (hs : 3 ≤ S.card)
    (hv : v ∈ S) (hr : 2 ≤ (nbr H S v).card) :
    (nbr G S v).card ≤ 2 := by
  have he' : gamma H S + gamma G S = cap S := (Nat.add_comm _ _).trans he
  obtain ⟨b, hb, c, hc, hbc⟩ := one_lt_card.mp hr
  let B := (nbr G S v).filter (H.Adj b)
  let C := (nbr G S v).filter (H.Adj c)
  have hu : nbr G S v ⊆ B ∪ C := by
    intro a ha
    by_cases hba : H.Adj b a
    · exact mem_union_left _ (mem_filter.mpr ⟨ha, hba⟩)
    by_cases hca : H.Adj c a
    · exact mem_union_right _ (mem_filter.mpr ⟨ha, hca⟩)
    have hab := ((h (mem_nbr.mp hb).1 (mem_nbr.mp ha).1
      (h.symm.apart hv hb ha)).mpr hba).symm
    have hac := ((h (mem_nbr.mp hc).1 (mem_nbr.mp ha).1
      (h.symm.apart hv hc ha)).mpr hca).symm
    exact False.elim (hbc (card_le_one.mp (h.symm.oneMiss he' hs hv ha)
      b (mem_filter.mpr ⟨hb, hab⟩) c (mem_filter.mpr ⟨hc, hac⟩)))
  exact (card_le_card hu).trans ((card_union_le B C).trans
    (Nat.add_le_add (h.oneMiss he hs hv hb) (h.oneMiss he hs hv hc)))

open scoped Classical in
private theorem Opp.necessary (h : Opp G H S)
    (he : gamma G S + gamma H S = cap S) : Shape G H S := by
  by_cases ht : S.card ≤ 2
  · exact Or.inl ht
  have hs : 3 ≤ S.card := by omega
  have he' : gamma H S + gamma G S = cap S := (Nat.add_comm _ _).trans he
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < S.card by omega)
  have hsum := h.split hv
  have eg := h.pivotEq he hs hv
  have eh := h.symm.pivotEq he' hs hv
  by_cases hd : (nbr G S v).card ≤ 1
  · refine Or.inr (Or.inl ?_)
    intro x hx
    have := h.symm.pivotEq he' hs hx
    have := allOne G S
    omega
  by_cases hr : (nbr H S v).card ≤ 1
  · refine Or.inr (Or.inr (Or.inl ?_))
    intro x hx
    have := h.pivotEq he hs hx
    have := allOne H S
    omega
  have d := h.atMostTwo he hs hv (by omega)
  have r := h.symm.atMostTwo he' hs hv (by omega)
  refine Or.inr (Or.inr (Or.inr ⟨by omega, ?_⟩))
  intro x hx
  have := h.symm.pivotEq he' hs hx
  omega

open scoped Classical in
/-- If an optimum uses k twos, every vertex outside its support lies in
the union of k open neighborhoods. -/
private theorem coverCost {d : ℕ} (hd : ∀ x ∈ S, (nbr G S x).card ≤ d) :
    ∃ k : ℕ, 2 * k ≤ gamma G S ∧ S.card + k ≤ gamma G S + k * d := by
  obtain ⟨D, P, h, he⟩ := optimum G S
  have hsub : S ⊆ P ∪ D.biUnion (nbr G S) := by
    intro z hz
    by_cases hp : z ∈ P
    · exact mem_union_left _ hp
    obtain ⟨a, ha, haz⟩ := h.2.2 z hz hp
    exact mem_union_right _ (mem_biUnion.mpr ⟨a, ha, mem_nbr.mpr ⟨hz, haz⟩⟩)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have hu := card_biUnion_le_card_mul D (nbr G S) d
    (fun a ha => hd a (h.2.1 (h.1 ha)))
  have hp := card_le_card h.1
  exact ⟨D.card, by omega, by omega⟩

open scoped Classical in
theorem costOne (hd : ∀ x ∈ S, (nbr G S x).card ≤ 1) :
    S.card ≤ gamma G S := by
  obtain ⟨k, _, h⟩ := coverCost hd
  omega

open scoped Classical in
private theorem costTwo (hs : S.card = 5) (hd : ∀ x ∈ S, (nbr G S x).card ≤ 2) :
    4 ≤ gamma G S := by
  obtain ⟨k, hk, h⟩ := coverCost hd
  omega

open scoped Classical in
private theorem Opp.matching (h : Opp G H S) (hs : 3 ≤ S.card)
    (hd : ∀ x ∈ S, (nbr G S x).card = 1) :
    cap S ≤ gamma G S + gamma H S := by
  have low := costOne (G := G) (S := S) (fun x hx => (hd x hx).le)
  have hr : ∀ x ∈ S, (nbr H S x).card ≤ S.card - 2 := by
    intro x hx
    have := h.split hx
    have := hd x hx
    omega
  obtain ⟨k, hk, hm⟩ := coverCost hr
  unfold cap
  by_cases h0 : k = 0
  · rw [h0, Nat.zero_mul] at hm
    omega
  by_cases h1 : k = 1
  · rw [h1, Nat.one_mul] at hm
    omega
  omega

open scoped Classical in
/-- The exact list of tight blocks, including the small orders. -/
theorem Opp.classify (h : Opp G H S) :
    gamma G S + gamma H S = cap S ↔ Shape G H S := by
  refine ⟨h.necessary, fun sh => le_antisymm h.upper ?_⟩
  by_cases ht : S.card ≤ 2
  · have g := costOne (G := G) (S := S) (by
      intro x hx
      have := h.split hx
      omega)
    have k := costOne (G := H) (S := S) (by
      intro x hx
      have := h.split hx
      omega)
    unfold cap
    omega
  have hs : 3 ≤ S.card := by omega
  rcases sh with small | d | r | ⟨hn, d⟩
  · exact False.elim (ht small)
  · exact h.matching hs d
  · rw [add_comm (gamma G S)]
    exact h.symm.matching hs r
  · have g := costTwo (G := G) hn (fun x hx => (d x hx).le)
    have k := costTwo (G := H) hn (by
      intro x hx
      have := h.split hx
      have := d x hx
      omega)
    unfold cap
    omega

end Roman
/- Labels -/

/-! The two-set optimization agrees with the usual definition by vertex labels.
We compare the feasible weights in both directions, including the empty graph. -/
open Finset

namespace Roman

variable {V : Type*}

open scoped Classical in
/-- A vertex labeled zero must have a neighbor labeled two. -/
def IsRoman (G : SimpleGraph V) (f : V → Fin 3) : Prop :=
  ∀ z, f z = 0 → ∃ a, G.Adj z a ∧ f a = 2

variable [Fintype V]

open scoped Classical in
theorem labelsFeasible (G : SimpleGraph V) :
    ∃ w : ℕ, ∃ f : V → Fin 3, IsRoman G f ∧ (∑ z, (f z).val) = w :=
  ⟨_, fun _ => 1, fun _ h => False.elim ((by decide : (1 : Fin 3) ≠ 0) h), rfl⟩

open scoped Classical in
/-- Minimum total weight of a Roman dominating function. -/
def romanNumber (G : SimpleGraph V) : ℕ := Nat.find (labelsFeasible G)

open scoped Classical in
private theorem indicatorSum (D : Finset V) :
    (∑ z : V, if z ∈ D then 1 else 0 : ℕ) = D.card := by
  rw [← sum_filter]
  simp

open scoped Classical in
private theorem weightEq {f : V → Fin 3} {D P : Finset V}
    (h : ∀ z, (f z).val = (if z ∈ D then 1 else 0) + (if z ∈ P then 1 else 0)) :
    (∑ z, (f z).val) = D.card + P.card := by
  simp only [h, sum_add_distrib, indicatorSum]

open scoped Classical in
/-- A pair of sets and a labeling achieve exactly the same possible costs. -/
theorem roman_cost_iff (G : SimpleGraph V) (w : ℕ) :
    (∃ D P, Valid G univ D P ∧ D.card + P.card = w) ↔
    (∃ f : V → Fin 3, IsRoman G f ∧ (∑ z, (f z).val) = w) := by
  constructor
  · rintro ⟨D, P, h, rfl⟩
    let f : V → Fin 3 := fun z => if z ∈ D then 2 else if z ∈ P then 1 else 0
    refine ⟨f, ?_, weightEq ?_⟩
    · intro z hz
      have hn : z ∉ P := by
        intro hp
        by_cases hd : z ∈ D <;> simp [f, hd, hp] at hz
      obtain ⟨a, ha, he⟩ := h.2.2 z (mem_univ z) hn
      exact ⟨a, he.symm, by simp [f, ha]⟩
    · intro z
      by_cases hd : z ∈ D
      · simp [f, hd, h.1 hd]
      · by_cases hp : z ∈ P <;> simp [f, hd, hp]
  · rintro ⟨f, h, rfl⟩
    let D := univ.filter fun z => f z = 2
    let P := univ.filter fun z => f z ≠ 0
    refine ⟨D, P, ⟨?_, subset_univ _, ?_⟩, (weightEq ?_).symm⟩
    · intro z hz
      have ht : f z = 2 := (mem_filter.mp hz).2
      simp [P, ht]
    · intro z _ hz
      have hzero : f z = 0 := by simpa [P] using hz
      obtain ⟨a, he, ha⟩ := h z hzero
      exact ⟨a, by simp [D, ha], he.symm⟩
    · intro z
      have count : ∀ k : Fin 3, k.val = (if k = 2 then 1 else 0) +
          (if k ≠ 0 then 1 else 0) := by decide
      simpa [D, P] using count (f z)

open scoped Classical in
/-- On the whole graph, the pair optimum is the standard Roman domination number. -/
theorem gamma_eq_romanNumber (G : SimpleGraph V) : gamma G univ = romanNumber G := by
  apply Nat.le_antisymm
  · obtain ⟨D, P, valid, cost⟩ := (roman_cost_iff G (romanNumber G)).mpr
      (Nat.find_spec (labelsFeasible G))
    exact cost ▸ valid.bound
  · unfold romanNumber
    apply Nat.find_min'
    exact (roman_cost_iff G _).mp (optimum G univ)

end Roman
/- Degree -/

/-! All degrees used to partition the vertices are computed in G. -/
open Finset

namespace Roman
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

open scoped Classical in
/-- The degree of a vertex in the original graph. -/
def deg (x : V) : ℕ := G.degree x

open scoped Classical in
/-- The set of degrees realized by vertices of the original graph. -/
def degrees := univ.image (deg G)

open scoped Classical in
/-- The vertices of a given original degree. -/
def block (d : ℕ) := univ.filter fun x => deg G x = d

open scoped Classical in
/-- The number of degree classes of a specified cardinality. -/
def countSize (m : ℕ) := ((degrees G).filter fun d => (block G d).card = m).card

open scoped Classical in
/-- Flip adjacency between distinct vertices of equal original degree. -/
def delta : SimpleGraph V where
  Adj x y := x ≠ y ∧ ((deg G x = deg G y ∧ ¬ G.Adj x y) ∨
                     (deg G x ≠ deg G y ∧ G.Adj x y))
  symm := ⟨by
    rintro x y ⟨hne, ⟨hd, ha⟩ | ⟨hd, ha⟩⟩
    · exact ⟨hne.symm, Or.inl ⟨hd.symm, fun h => ha h.symm⟩⟩
    · exact ⟨hne.symm, Or.inr ⟨hd.symm, ha.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

open scoped Classical in
/-- Every edge stays inside one original degree class. -/
def separated := ∀ ⦃x y⦄, G.Adj x y → deg G x = deg G y

open scoped Classical in
/-- Chen’s upper bound for the sum of Roman domination numbers. -/
def limit := Fintype.card V + 3 * (degrees G).card - 2 * countSize G 1 - countSize G 2

variable {G} {x y : V} {d i j : ℕ}

open scoped Classical in
@[simp] theorem mem_block : x ∈ block G d ↔ deg G x = d := by simp [block]

open scoped Classical in
theorem inDegrees (G : SimpleGraph V) (x : V) : deg G x ∈ degrees G :=
  mem_image_of_mem _ (mem_univ x)

open scoped Classical in
theorem blockOpp (G : SimpleGraph V) (d : ℕ) : Opp G (delta G) (block G d) := by
  intro a b ha hb hn
  have eq := (mem_block.mp ha).trans (mem_block.mp hb).symm
  simp [delta, hn, eq]

open scoped Classical in
theorem deltaCross (hn : deg G x ≠ deg G y) : (delta G).Adj x y ↔ G.Adj x y := by
  have ne : x ≠ y := fun h => hn (congrArg (deg G) h)
  simp [delta, hn, ne]

open scoped Classical in
theorem blockDisjoint (G : SimpleGraph V) (i j : ℕ) (hn : i ≠ j) :
    Disjoint (block G i) (block G j) := by
  apply disjoint_left.mpr
  intro x hi hj
  exact hn ((mem_block.mp hi).symm.trans (mem_block.mp hj))

open scoped Classical in
@[simp] theorem cover (G : SimpleGraph V) : (degrees G).biUnion (block G) = univ := by
  ext x
  exact iff_of_true (mem_biUnion.mpr ⟨deg G x, inDegrees G x, mem_block.mpr rfl⟩) (mem_univ x)

open scoped Classical in
theorem budgetEq (G : SimpleGraph V) : budget (block G) (degrees G) = limit G := by
  have hn : ∑ i ∈ degrees G, (block G i).card = Fintype.card V := by
    rw [← card_univ]
    exact (card_eq_sum_card_image (deg G) univ).symm
  have corr (m : ℕ) : (∑ i ∈ degrees G, if (block G i).card = m then 1 else 0) =
      countSize G m := by rw [← sum_filter]; simp [countSize]
  have hc : (∑ i ∈ degrees G, (cap (block G i) +
      2 * (if (block G i).card = 1 then 1 else 0) +
      (if (block G i).card = 2 then 1 else 0))) =
      ∑ i ∈ degrees G, ((block G i).card + 3) := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨v,_,rfl⟩ := mem_image.mp hi
    have hp := card_pos.mpr (show (block G (deg G v)).Nonempty from ⟨v, mem_block.mpr rfl⟩)
    unfold cap
    split_ifs <;> omega
  simp only [Nat.two_mul, sum_add_distrib] at hc
  rw [corr, corr, hn,
      sum_const, smul_eq_mul, Nat.mul_comm _ 3] at hc
  unfold budget limit
  omega

open scoped Classical in
theorem noLargeCross (eq : score G (delta G) univ = budget (block G) (degrees G))
    (edge : G.Adj x y) (ne : deg G x ≠ deg G y) :
    (block G (deg G x)).card ≤ 1 := by
  by_contra! h
  have p : Linked G (delta G) (block G) {deg G x, deg G y} :=
    ⟨_,_,ne,rfl,h,x,mem_block.mpr rfl,y,mem_block.mpr rfl,edge,(deltaCross ne).mpr edge⟩
  have eq' : score G (delta G) ((degrees G).biUnion (block G)) = budget (block G) (degrees G) :=
    by rw [cover]; exact eq
  have sub : ({deg G x, deg G y} : Finset ℕ) ⊆ degrees G :=
    insert_subset (inDegrees G x) (singleton_subset_iff.mpr (inDegrees G y))
  exact (linkedStrict (blockOpp G) p).ne (tightSub (blockOpp G) eq' sub)

open scoped Classical in
/-- A nonempty set of vertices of distinct positive degrees cannot be closed
under taking neighbors. Its degrees would inject into 1,...,|S|-1. -/
theorem singletonObstruction (S : Finset V) (hne : S.Nonempty)
    (positive : ∀ v ∈ S, 0 < deg G v) (inj : Set.InjOn (deg G) S)
    (closed : ∀ v ∈ S, ∀ w, G.Adj v w → w ∈ S) : False := by
  have sub : S.image (deg G) ⊆ range S.card := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    apply mem_range.mpr
    change (G.neighborFinset v).card < S.card
    apply card_lt_card
    exact ⟨fun w hw => closed v hv w ((G.mem_neighborFinset v w).mp hw),
      fun hs => G.notMem_neighborFinset_self v (hs hv)⟩
  have ss : S.image (deg G) ⊂ range S.card := by
    refine ⟨sub,fun h => ?_⟩
    obtain ⟨v,hv,e⟩ := mem_image.mp (h (mem_range.mpr (card_pos.mpr hne)))
    exact (positive v hv).ne' e
  have hc := card_lt_card ss
  rw [card_range, card_image_of_injOn inj] at hc
  exact Nat.lt_irrefl _ hc

open scoped Classical in
theorem mustSeparate (eq : score G (delta G) univ = budget (block G) (degrees G)) :
    separated G := by
  intro x y edge
  by_contra ne
  let S := univ.filter fun v => 0 < deg G v ∧ (block G (deg G v)).card ≤ 1
  have pos {a b : V} (e : G.Adj a b) : 0 < deg G a := (G.degree_pos_iff_exists_adj a).mpr ⟨b,e⟩
  have unique {a b : V} (ha : a ∈ S) (he : deg G a = deg G b) : a = b :=
    card_le_one.mp (mem_filter.mp ha).2.2 a (mem_block.mpr rfl) b (mem_block.mpr he.symm)
  have hx : x ∈ S := mem_filter.mpr ⟨mem_univ _,pos edge,noLargeCross eq edge ne⟩
  refine singletonObstruction (G := G) S ⟨x,hx⟩ (fun _ h => (mem_filter.mp h).2.1)
    (fun _ ha _ _ he => unique ha he) ?_
  intro a ha b e
  have hab : deg G b ≠ deg G a := fun h => e.ne (unique ha h.symm)
  exact mem_filter.mpr ⟨mem_univ _,pos e.symm,noLargeCross eq e.symm hab⟩

open scoped Classical in
theorem separatedAdd {K : SimpleGraph V} (h : ∀ ⦃a b⦄, K.Adj a b → deg G a = deg G b) :
    gamma K univ = ∑ i ∈ degrees G, gamma K (block G i) := by
  have r := blocksAdd K (block G) (blockDisjoint G) (by
    intro i j hn a ha b hb edge
    exact hn ((mem_block.mp ha).symm.trans ((h edge).trans (mem_block.mp hb)))) (degrees G)
  rwa [cover] at r
end Roman
/- Tiny -/

/-! Cross edges among degree classes of size one or two. -/
open Finset

namespace Roman
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

open scoped Classical in
/-- Suppose an edge crosses degree classes, and its first endpoint has degree
at most one after flipping. Its original neighbors are precisely the other
members of its class together with the second endpoint. -/
private theorem crossDegree {x y : V} (e : G.Adj x y) (h : deg G x ≠ deg G y)
    (small : deg (delta G) x ≤ 1) : deg G x = (block G (deg G x)).card := by
  have unique {z : V} (a : (delta G).Adj x z) : z = y :=
    (card_le_one (s := (delta G).neighborFinset x)).mp small z
      (((delta G).mem_neighborFinset x z).mpr a) y
      (((delta G).mem_neighborFinset x y).mpr ((deltaCross h).mpr e))
  have neigh : G.neighborFinset x = insert y ((block G (deg G x)).erase x) := by
    ext z
    rw [G.mem_neighborFinset, mem_insert, mem_erase, mem_block]
    constructor
    · intro a
      by_cases eq : deg G z = deg G x
      · exact Or.inr ⟨a.ne.symm, eq⟩
      · exact Or.inl (unique ((deltaCross (Ne.symm eq)).mpr a))
    · rintro (rfl | ⟨ne, eq⟩)
      · exact e
      · by_contra no
        have zy := unique (z := z) ⟨ne.symm, Or.inl ⟨eq.symm, no⟩⟩
        exact h (eq.symm.trans (congrArg (deg G) zy))
  change (G.neighborFinset x).card = _
  rw [neigh, card_insert_of_notMem (by simp [h.symm])]
  exact card_erase_add_one (mem_block.mpr rfl)

open scoped Classical in
/-- Both graphs have a vertex of degree at least two in a small original
degree class, provided some edge crosses classes and every such edge has
both ends in small classes. -/
theorem tinyDegrees
    (hc : ∀ ⦃x y⦄, G.Adj x y → deg G x ≠ deg G y → (block G (deg G x)).card ≤ 2)
    (hn : ¬ separated G) :
    (∃ v, 2 ≤ deg G v ∧ (block G (deg G v)).card ≤ 2) ∧
    (∃ v, 2 ≤ deg (delta G) v ∧ (block G (deg G v)).card ≤ 2) := by
  have existsEdge : ∃ x y, G.Adj x y ∧ deg G y < deg G x := by
    by_contra none
    apply hn
    intro x y e
    rcases lt_trichotomy (deg G x) (deg G y) with h | h | h
    · exact False.elim (none ⟨y, x, e.symm, h⟩)
    · exact h
    · exact False.elim (none ⟨x, y, e, h⟩)
  obtain ⟨x, y, e, lt⟩ := existsEdge
  have pos {a b : V} (ab : G.Adj a b) : 0 < deg G a :=
    (G.degree_pos_iff_exists_adj a).mpr ⟨b, ab⟩
  have two : 2 ≤ deg G x := by have := pos e.symm; omega
  refine ⟨⟨x, two, hc e lt.ne'⟩, ?_⟩
  by_contra none
  have small {a b : V} (ab : G.Adj a b) (ne : deg G a ≠ deg G b) :
      deg (delta G) a ≤ 1 := by
    by_contra! h
    exact none ⟨a, h, hc ab ne⟩
  have size {a b : V} (ab : G.Adj a b) (ne : deg G a ≠ deg G b) :
      deg G a = (block G (deg G a)).card := crossDegree ab ne (small ab ne)
  have cx := size e lt.ne'
  have cy := size e.symm lt.ne
  have dy : deg G y = 1 := by have := pos e.symm; have := hc e lt.ne'; omega
  -- The degree-two endpoint has a second member of its own class.
  obtain ⟨z, hz, zx⟩ := exists_mem_ne (show 1 < (block G (deg G x)).card by omega) x
  have dz := mem_block.mp hz
  -- That member also needs an external neighbor.
  have external : ∃ w, G.Adj z w ∧ deg G z ≠ deg G w := by
    by_contra closed
    have ss : G.neighborFinset z ⊂ block G (deg G x) := by
      refine ⟨?_, fun h => G.notMem_neighborFinset_self z (h hz)⟩
      intro w hw
      have eq : deg G z = deg G w := by
        by_contra ne
        exact closed ⟨w, (G.mem_neighborFinset z w).mp hw, ne⟩
      exact mem_block.mpr (eq.symm.trans dz)
    have : deg G z < (block G (deg G x)).card := card_lt_card ss
    omega
  obtain ⟨w, zw, ne⟩ := external
  have dw : deg G w = deg G y := by
    have := size zw.symm ne.symm
    have := hc zw.symm ne.symm
    have := hc e lt.ne'
    have := pos zw.symm
    omega
  -- The single degree-one vertex cannot serve both in the flipped graph.
  have wy : w = y := (card_le_one (s := block G (deg G y))).mp (by omega)
    w (mem_block.mpr dw) y (mem_block.mpr rfl)
  subst w
  apply zx
  exact (card_le_one (s := (delta G).neighborFinset y)).mp (small e.symm lt.ne)
    z (((delta G).mem_neighborFinset y z).mpr ((deltaCross ne.symm).mpr zw.symm))
    x (((delta G).mem_neighborFinset y x).mpr ((deltaCross lt.ne).mpr e.symm))

end Roman
/- Pivot -/

/-! Using a single pivot in both graphs. Vertices adjacent to the pivot in
both graphs can be removed from every other block before computing its cap.
No disjointness of the sets is required. -/
open Finset

namespace Roman

variable {V : Type*} {G H : SimpleGraph V} {S T R : Finset V} {x : V}
  {B : ℕ → Finset V}

open scoped Classical in
/-- Place a two at x, combine with an optimum on R, and let x cover T outside R. -/
theorem Opp.pivotExtend (hs : Opp G H S) (hx : x ∈ S) (sub : R ⊆ T)
    (cover : ∀ y ∈ T, y ∉ R → G.Adj x y) :
    gamma G (S ∪ T) ≤ 2 + (nbr H S x).card + gamma G R := by
  obtain ⟨D, P, h, hw⟩ := optimum G R
  have a := (hs.pivot hx).join h
  have good : Valid G (S ∪ T) ({x} ∪ D) (insert x (nbr H S x) ∪ P) := by
    refine ⟨a.1, a.2.1.trans (union_subset_union Subset.rfl sub), ?_⟩
    intro y hy hn
    by_cases hy' : y ∈ S ∪ R
    · exact a.2.2 y hy' hn
    have ht := (mem_union.mp hy).resolve_left (fun hys => hy' (mem_union_left _ hys))
    have hr : y ∉ R := fun hyr => hy' (mem_union_right _ hyr)
    exact ⟨x, mem_union_left _ (mem_singleton_self _), cover y ht hr⟩
  have hb := good.bound
  have hd := card_union_le ({x} : Finset V) D
  have hp := card_union_le (insert x (nbr H S x)) P
  rw [card_singleton] at hd
  rw [card_insert_of_notMem (by simp)] at hp
  omega

open scoped Classical in
/-- A common pivot discounts the caps of all remaining blocks simultaneously. -/
theorem pivotBlockBound (h : ∀ i, Opp G H (B i)) (hs : Opp G H S) (hx : x ∈ S)
    (I : Finset ℕ) :
    score G H (S ∪ I.biUnion B) ≤ S.card + 3 +
      budget (fun i => (B i).filter (fun y => ¬(G.Adj x y ∧ H.Adj x y))) I := by
  let B' := fun i => (B i).filter (fun y => ¬(G.Adj x y ∧ H.Adj x y))
  change score G H (S ∪ I.biUnion B) ≤ S.card + 3 + budget B' I
  have keep (i : ℕ) : B' i ⊆ B i := filter_subset _ _
  have opp : ∀ i, Opp G H (B' i) := by
    intro i y z hy hz hne
    exact h i (keep i hy) (keep i hz) hne
  have sub : I.biUnion B' ⊆ I.biUnion B := by
    intro y hy
    obtain ⟨i, hi, hy⟩ := mem_biUnion.mp hy
    exact mem_biUnion.mpr ⟨i, hi, keep i hy⟩
  have cover : ∀ y ∈ I.biUnion B, y ∉ I.biUnion B' → G.Adj x y ∧ H.Adj x y := by
    intro y hy hn
    obtain ⟨i, hi, hy⟩ := mem_biUnion.mp hy
    by_contra hne
    exact hn (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hy, hne⟩⟩)
  have hg := hs.pivotExtend hx sub (fun y hy hn => (cover y hy hn).1)
  have hh := hs.symm.pivotExtend hx sub (fun y hy hn => (cover y hy hn).2)
  have split := hs.split hx
  have hb := blockUpper opp I
  unfold score at hb ⊢
  omega

variable {y : V}

open scoped Classical in
/-- Removing a vertex that can have label one never deletes a defender. -/
theorem CanOne.erase (h : CanOne G T y) :
    gamma G (T.erase y) + 1 ≤ gamma G T := by
  obtain ⟨D, P, a, hw, hp, hd⟩ := h
  have good : Valid G (T.erase y) D (P.erase y) := by
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      exact mem_erase.mpr ⟨fun e => hd (e ▸ hv), a.1 hv⟩
    · intro v hv
      obtain ⟨hne, hv⟩ := mem_erase.mp hv
      exact mem_erase.mpr ⟨hne, a.2.1 hv⟩
    · intro z hz hn
      obtain ⟨hne, hz⟩ := mem_erase.mp hz
      exact a.2.2 z hz (fun h => hn (mem_erase.mpr ⟨hne, h⟩))
  have := good.bound
  have := card_erase_add_one hp
  omega

open scoped Classical in
/-- The pivot need not be optimal. Its actual cost is charged on the right. -/
theorem Opp.pivotSave (h : Opp G H S) (hx : x ∈ S) (one : CanOne G T y)
    (edge : G.Adj x y) :
    gamma G (S ∪ T) + 1 ≤ 2 + (nbr H S x).card + gamma G T := by
  have bound := h.pivotExtend hx (erase_subset y T) (by
    intro z hz hn
    have e : z = y := by
      by_contra hne
      exact hn (mem_erase.mpr ⟨hne, hz⟩)
    exact e.symm ▸ edge)
  have := one.erase
  omega

open scoped Classical in
private theorem twoLossTight (h : Opp G H S) (k : Opp G H T)
    (hx : x ∈ S) (hy : y ∈ T) (hs : 3 ≤ S.card)
    (eg : G.Adj x y) (eh : H.Adj x y) (et : gamma G T + gamma H T = cap T) :
    score G H (S ∪ T) + 2 ≤ cap S + cap T := by
  have hg := h.pivotSave hx (k.one et hy) eg
  have hh := h.symm.pivotSave hx (k.symm.one (by omega) hy) eh
  have := h.split hx
  unfold score
  rw [show cap S = S.card + 3 from by unfold cap; omega]
  omega

open scoped Classical in
/-- A common edge incident to a block of order at least three costs at least
two units, even when neither block is assumed tight. -/
theorem twoLoss (h : Opp G H S) (k : Opp G H T) (hx : x ∈ S) (hy : y ∈ T)
    (hs : 3 ≤ S.card) (eg : G.Adj x y) (eh : H.Adj x y) :
    score G H (S ∪ T) + 2 ≤ cap S + cap T := by
  by_cases et : gamma G T + gamma H T = cap T
  · exact twoLossTight h k hx hy hs eg eh et
  by_cases es : gamma G S + gamma H S = cap S
  · have ht : 3 ≤ T.card := by
      by_contra hsmall
      exact et (k.classify.mpr (Or.inl (by omega)))
    rw [union_comm S T, Nat.add_comm (cap S)]
    exact twoLossTight k h hy hx ht eg.symm eh.symm es
  have b := scoreSub G H S T
  have := h.upper
  have := k.upper
  unfold score at b ⊢
  omega

end Roman
/- Gap -/

/-! Sharp improvement by two whenever some edge joins unequal degrees. -/
open Finset

namespace Roman
variable {V : Type*} {G H : SimpleGraph V} {S : Finset V} {v : V}

open scoped Classical in
theorem pivotSingle (hv : v ∈ S) :
    gamma G S + (nbr G S v).card ≤ S.card + 1 := by
  have h : Valid G S {v} (S \ nbr G S v) := by
    refine ⟨singleton_subset_iff.mpr (by simp [hv]), sdiff_subset, ?_⟩
    intro z hz hn
    refine ⟨v, mem_singleton_self _, ?_⟩
    by_contra no
    exact hn (mem_sdiff.mpr ⟨hz, fun h => no (mem_nbr.mp h).2⟩)
  have := h.bound
  have := card_sdiff_add_card_eq_card (show nbr G S v ⊆ S from filter_subset _ _)
  rw [card_singleton] at *
  omega

open scoped Classical in
theorem deficitSub {B : ℕ → Finset V} {I J : Finset ℕ} {n : ℕ}
    (h : ∀ i, Opp G H (B i)) (sub : J ⊆ I)
    (loss : score G H (J.biUnion B) + n ≤ budget B J) :
    score G H (I.biUnion B) + n ≤ budget B I := by
  have := blockSplit sub B G H
  have := budgetSplit sub B
  have := blockUpper h (I \ J)
  omega

variable [Fintype V]

open scoped Classical in
/-- The degree classes containing at most two vertices. -/
def small (G : SimpleGraph V) := (degrees G).filter fun i => (block G i).card ≤ 2

open scoped Classical in
theorem mem_smallUnion :
    v ∈ (small G).biUnion (block G) ↔ (block G (deg G v)).card ≤ 2 := by
  constructor
  · intro h
    obtain ⟨i,hi,hv⟩ := mem_biUnion.mp h
    rw [mem_block.mp hv]
    exact (mem_filter.mp hi).2
  · intro h
    exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨inDegrees G v,h⟩,mem_block.mpr rfl⟩

omit [Fintype V] in
open scoped Classical in
theorem smallBudget {B : ℕ → Finset V} {I : Finset ℕ}
    (disj : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (sz : ∀ i ∈ I, (B i).card ≤ 2) :
    budget B I = (I.biUnion B).card + (I.biUnion B).card := by
  have hd : (I : Set (ℕ)).PairwiseDisjoint B := by intro i _ j _ ne; exact disj i j ne
  rw [card_biUnion hd, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have := sz i hi
  unfold cap
  omega

open scoped Classical in
theorem smallSave (hc : ∀ ⦃x y⦄, G.Adj x y → deg G x ≠ deg G y →
    (block G (deg G x)).card ≤ 2)
    (transfer : ∀ ⦃x y⦄, H.Adj x y → deg G x ≠ deg G y → G.Adj x y)
    (big : ∃ v, 2 ≤ deg H v ∧ (block G (deg G v)).card ≤ 2) :
    gamma H ((small G).biUnion (block G)) + 1 ≤ ((small G).biUnion (block G)).card := by
  obtain ⟨x,hx,hb⟩ := big
  have eq : nbr H ((small G).biUnion (block G)) x = H.neighborFinset x := by
    ext y
    rw [mem_nbr, H.mem_neighborFinset]
    refine ⟨And.right,fun e => ⟨mem_smallUnion.mpr ?_,e⟩⟩
    by_cases hn : deg G y = deg G x
    · rwa [hn]
    · exact hc (transfer e.symm hn) hn
  have save := pivotSingle (G := H) (mem_smallUnion.mpr hb)
  rw [eq] at save
  change 2 ≤ (H.neighborFinset x).card at hx
  omega

open scoped Classical in
/-- For the degree partition the penalty for even one crossing is at least two. -/
theorem chen_gap (G : SimpleGraph V) (hn : ¬ separated G) :
    romanNumber G + romanNumber (delta G) + 2 ≤ limit G := by
  rw [← gamma_eq_romanNumber, ← gamma_eq_romanNumber, ← budgetEq]
  suffices score G (delta G) ((degrees G).biUnion (block G)) + 2 ≤
      budget (block G) (degrees G) by rwa [cover, score] at this
  by_cases hc : ∀ ⦃x y⦄, G.Adj x y → deg G x ≠ deg G y → (block G (deg G x)).card ≤ 2
  · obtain ⟨a,b⟩ := tinyDegrees hc hn
    have g := smallSave (H := G) hc (fun _ _ e _ => e) a
    have h := smallSave (H := delta G) hc (fun _ _ e ne => (deltaCross ne).mp e) b
    apply deficitSub (blockOpp G) (show small G ⊆ degrees G from filter_subset _ _)
    rw [smallBudget (I := small G) (blockDisjoint G) (fun _ hi => (mem_filter.mp hi).2),score]
    omega
  push Not at hc
  obtain ⟨x,y,edge,ne,hs⟩ := hc
  have sub : ({deg G x,deg G y} : Finset ℕ) ⊆ degrees G :=
    insert_subset (inDegrees G x) (singleton_subset_iff.mpr (inDegrees G y))
  apply deficitSub (blockOpp G) sub
  simpa [budget, ne] using twoLoss (blockOpp G (deg G x)) (blockOpp G (deg G y))
    (mem_block.mpr rfl) (mem_block.mpr rfl) hs edge ((deltaCross ne).mpr edge)
end Roman
/- Partition -/

/-! Exact equality for complementing inside an arbitrary vertex partition.
Small here means at most one vertex. Empty index fibers are harmless. -/
open Finset

namespace Roman
variable {V : Type*} {G H : SimpleGraph V} {B : ℕ → Finset V} {I : Finset ℕ}

open scoped Classical in
/-- The graph induced on S is a matching with possible isolated vertices. -/
def Thin (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, (nbr G S x).card ≤ 1

open scoped Classical in
/-- The vertices lying in singleton blocks. -/
def singles (B : ℕ → Finset V) (I : Finset ℕ) :=
  (I.filter fun i => (B i).card ≤ 1).biUnion B

open scoped Classical in
/-- Every nonsingleton block has no edges to other indexed blocks. -/
def Quiet (G : SimpleGraph V) (B : ℕ → Finset V) (I : Finset ℕ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 2 ≤ (B i).card → ∀ x ∈ B i, ∀ y ∈ B j, ¬G.Adj x y

open scoped Classical in
theorem thinMono {S T : Finset V} (ht : Thin G T) (sub : S ⊆ T) : Thin G S := by
  intro x hx
  refine le_trans (card_le_card ?_) (ht x (sub hx))
  intro y hy
  exact mem_nbr.mpr ⟨sub (mem_nbr.mp hy).1,(mem_nbr.mp hy).2⟩

open scoped Classical in
theorem quietJoin (q : Quiet G B I) (disj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    {i : ℕ} (hi : i ∈ I) (large : 2 ≤ (B i).card) :
    gamma G (I.biUnion B) = gamma G (B i) + gamma G ((I.erase i).biUnion B) := by
  have hu : I.biUnion B = B i ∪ (I.erase i).biUnion B := by
    rw [← biUnion_insert, insert_erase hi]
  rw [hu]
  apply additive
  · apply disjoint_left.mpr
    intro x hx hm
    obtain ⟨j,hj,hx'⟩ := mem_biUnion.mp hm
    exact disjoint_left.mp (disj i j (mem_erase.mp hj).1.symm) hx hx'
  · intro x hx y hy
    obtain ⟨j,hj,hy⟩ := mem_biUnion.mp hy
    exact q i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm large x hx y hy

open scoped Classical in
theorem partitionSufficient (h : ∀ i, Opp G H (B i))
    (disj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (sh : ∀ i ∈ I, Shape G H (B i)) (g : Quiet G B I) (k : Quiet H B I)
    (tg : Thin G (singles B I)) (tk : Thin H (singles B I)) :
    score G H (I.biUnion B) = budget B I := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases big : ∃ i ∈ I, 2 ≤ (B i).card
    · obtain ⟨i,hi,hs⟩ := big
      have sub : singles B (I.erase i) ⊆ singles B I := by
        apply biUnion_subset_biUnion_of_subset_left
        intro j hj
        obtain ⟨he,hz⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨(mem_erase.mp he).2,hz⟩
      have rest := ih (I.erase i) (erase_ssubset hi)
        (fun j hj => sh j (mem_erase.mp hj).2)
        (fun a ha b hb => g a (mem_erase.mp ha).2 b (mem_erase.mp hb).2)
        (fun a ha b hb => k a (mem_erase.mp ha).2 b (mem_erase.mp hb).2)
        (thinMono tg sub) (thinMono tk sub)
      have here := (h i).classify.mpr (sh i hi)
      have hb : budget B I = cap (B i) + budget B (I.erase i) :=
        (add_sum_erase I (fun j => cap (B j)) hi).symm
      rw [score, quietJoin g disj hi hs, quietJoin k disj hi hs, hb, ← rest, score]
      omega
    · have small : ∀ i ∈ I, (B i).card ≤ 1 := by
        intro i hi
        exact Nat.le_of_not_gt fun hb => big ⟨i,hi,hb⟩
      have us : singles B I = I.biUnion B := by
        unfold singles
        rw [filter_true_of_mem small]
      rw [us] at tg tk
      have hg := costOne (G := G) tg
      have hh := costOne (G := H) tk
      rw [score, smallBudget disj (fun i hi => (small i hi).trans (by decide))]
      have := allOne G (I.biUnion B)
      have := allOne H (I.biUnion B)
      omega

open scoped Classical in
/-- All vertices in the selected blocks of a finite family. -/
def partitionVertices (B : ℕ → Finset V) (I : Finset ℕ) : Finset V :=
  I.biUnion B

open scoped Classical in
/-- Within each block adjacency is reversed, across blocks it is preserved.
Equality allows a matching among singleton vertices, including isolated vertices. -/
theorem partition_equality (I : Finset ℕ)
    (h : ∀ i, Opp G H (B i))
    (disj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (cross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, (G.Adj x y ↔ H.Adj x y)) :
    score G H (partitionVertices B I) = budget B I ↔
      (∀ i ∈ I, Shape G H (B i)) ∧ Quiet G B I ∧ Thin G (singles B I) := by
  change score G H (I.biUnion B) = budget B I ↔ _
  have same : ∀ x ∈ singles B I, ∀ y ∈ singles B I, (G.Adj x y ↔ H.Adj x y) := by
    intro x hx y hy
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    obtain ⟨j,hj,hy⟩ := mem_biUnion.mp hy
    by_cases e : i = j
    · subst j
      have he := card_le_one.mp (mem_filter.mp hi).2 x hx y hy
      subst y
      simp
    exact cross i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 e x hx y hy
  constructor
  · intro eq
    refine ⟨?_,?_,?_⟩
    · intro i hi
      have e := tightSub h eq (singleton_subset_iff.mpr hi)
      apply (h i).classify.mp
      simpa [score,budget] using e
    · intro i hi j hj ne sz x hx y hy eg
      have p : Linked G H B {i,j} :=
        ⟨i,j,ne,rfl,sz,x,hx,y,hy,eg,(cross i hi j hj ne x hx y hy).mp eg⟩
      have sub : ({i,j} : Finset ℕ) ⊆ I := insert_subset hi (singleton_subset_iff.mpr hj)
      exact (linkedStrict h p).ne (tightSub h eq sub)
    · let J := I.filter fun i => (B i).card ≤ 1
      have e := tightSub h eq (show J ⊆ I from filter_subset _ _)
      rw [smallBudget (I := J) disj (fun _ hi => (mem_filter.mp hi).2.trans (by decide)),score] at e
      intro x hx
      have := allOne H (J.biUnion B)
      have := pivotSingle (G := G) (S := J.biUnion B) hx
      change (nbr G (J.biUnion B) x).card ≤ 1
      omega
  · rintro ⟨sh,q,t⟩
    apply partitionSufficient h disj sh q
    · intro i hi j hj ne sz x hx y hy eh
      exact q i hi j hj ne sz x hx y hy ((cross i hi j hj ne x hx y hy).mpr eh)
    · exact t
    · intro x hx
      refine le_trans (card_le_card ?_) (t x hx)
      intro y hy
      obtain ⟨hy,he⟩ := mem_nbr.mp hy
      exact mem_nbr.mpr ⟨hy,(same x hx y hy).mpr he⟩
end Roman
/- Low -/

/-! Exact Roman costs in the complement of a graph of low regular degree. -/

open Finset

namespace Roman

variable {V : Type*} {G H : SimpleGraph V} {S : Finset V}

open scoped Classical in
/-- In H, a labeling with a single two at x must also pay for every
G-neighbor of x. Using two or more twos already costs at least four. -/
private theorem lowComplement (h : Opp G H S) {d : ℕ} (small : d ≤ 2)
    (hs : 2 + d ≤ S.card) (hd : ∀ x ∈ S, (nbr G S x).card = d) :
    gamma H S = 2 + d := by
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < S.card by omega)
  apply le_antisymm
  · exact (h.symm.pivotBound hv).trans_eq (by rw [hd v hv])
  obtain ⟨D, P, valid, cost⟩ := optimum H S
  have dp := card_le_card valid.1
  by_cases large : 2 ≤ D.card
  · omega
  by_cases pos : 0 < D.card
  · obtain ⟨x, hx⟩ := card_pos.mp pos
    have xs := valid.2.1 (valid.1 hx)
    have sub : insert x (nbr G S x) ⊆ P := by
      refine insert_subset (valid.1 hx) ?_
      intro y hy
      obtain ⟨ys, xy⟩ := mem_nbr.mp hy
      by_contra yp
      obtain ⟨a, ha, ay⟩ := valid.2.2 y ys yp
      have ax : a = x := card_le_one.mp (show D.card ≤ 1 by omega) a ha x hx
      subst a
      exact (h xs ys xy.ne).mp xy ay
    have p := card_le_card sub
    rw [card_insert_of_notMem (by simp), hd x xs] at p
    omega
  · have sub : S ⊆ P := by
      intro y ys
      by_contra yp
      obtain ⟨a, ha, _⟩ := valid.2.2 y ys yp
      exact pos (card_pos.mpr ⟨a, ha⟩)
    have := card_le_card sub
    omega

open scoped Classical in
theorem twoSide (h : Opp G H S) (hs : 5 ≤ S.card)
    (hd : ∀ x ∈ S, (nbr G S x).card = 2) : gamma H S = 4 :=
  lowComplement h (d := 2) (by decide) (by omega) hd

open scoped Classical in
theorem zeroSide (h : Opp G H S) (hs : 3 ≤ S.card)
    (hd : ∀ x ∈ S, (nbr G S x).card = 0) :
    gamma G S + gamma H S + 1 = cap S := by
  have := lowComplement h (d := 0) (by decide) (by omega) hd
  have := costOne (G := G) (S := S) (fun x hx => by rw [hd x hx]; decide)
  have := allOne G S
  unfold cap
  omega

end Roman
/- Regular -/

/-! Rigidity at deficit one on a regular block. When the two pivot costs
exceed the optimum sum by one, one graph has exact pivots and the other
has slack one. Counting edges across the two neighborhoods rules out
degrees at least three on both sides, except for an odd degree sum. -/
open Finset

namespace Roman

variable {V : Type*} {G H : SimpleGraph V} {S : Finset V} {v b : V} {d r : ℕ}

open scoped Classical in
/-- Upgrade v from one to two in the labeling pivoted at b. All former
ones that v can now defend disappear from the support. -/
private theorem Opp.upgrade (h : Opp G H S) (hv : v ∈ S) (hb : b ∈ nbr H S v) :
    gamma G S + ((nbr G S v).filter (H.Adj b)).card ≤ (nbr H S b).card + 3 := by
  obtain ⟨hb, hvb⟩ := mem_nbr.mp hb
  let R := (nbr G S v).filter (H.Adj b)
  have hR : R ⊆ nbr H S b := by
    intro z hz
    obtain ⟨hz, hbz⟩ := mem_filter.mp hz
    exact mem_nbr.mpr ⟨(mem_nbr.mp hz).1, hbz⟩
  have hv' : v ∈ nbr H S b \ R := by
    refine mem_sdiff.mpr ⟨mem_nbr.mpr ⟨hv, hvb.symm⟩, ?_⟩
    intro hr
    exact G.irrefl (mem_nbr.mp (mem_filter.mp hr).1).2
  have valid : Valid G S {b, v} (insert b (nbr H S b \ R)) := by
    refine ⟨insert_subset (mem_insert_self ..)
      (singleton_subset_iff.mpr (mem_insert_of_mem hv')), insert_subset hb ?_, ?_⟩
    · intro z hz
      exact (mem_nbr.mp (mem_sdiff.mp hz).1).1
    intro z hz hn
    by_cases hvz : G.Adj v z
    · exact ⟨v, by simp, hvz⟩
    have hne : b ≠ z := by
      intro e
      exact hn (mem_insert.mpr (Or.inl e.symm))
    refine ⟨b, by simp, (h hb hz hne).mpr ?_⟩
    intro hbz
    exact hn (mem_insert_of_mem (mem_sdiff.mpr
      ⟨mem_nbr.mpr ⟨hz, hbz⟩, fun hr => hvz (mem_nbr.mp (mem_filter.mp hr).1).2⟩))
  have bound := valid.bound
  have hd := card_insert_le b ({v} : Finset V)
  rw [card_singleton] at hd
  have hp := card_insert_le b (nbr H S b \ R)
  have hcount := card_sdiff_add_card_eq_card hR
  change gamma G S + R.card ≤ (nbr H S b).card + 3
  omega

open scoped Classical in
private theorem swapCount (G : SimpleGraph V) (A B : Finset V) :
    (∑ b ∈ B, (A.filter (G.Adj b)).card) = ∑ a ∈ A, (B.filter (G.Adj a)).card := by
  simp_rw [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases he : G.Adj b a
  · rw [ite_eq_left he, ite_eq_left he.symm]
  · rw [ite_eq_right he, ite_eq_right (show ¬ G.Adj a b from fun e => he e.symm)]

open scoped Classical in
/-- Handshaking for a vertex set without assuming the ambient type finite. -/
private theorem degreePairs (G : SimpleGraph V) (S : Finset V) :
    ∃ k : ℕ, (∑ x ∈ S, (nbr G S x).card) = 2 * k := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert v S hv ih =>
    obtain ⟨k, hk⟩ := ih
    have step (x : V) : (nbr G (insert v S) x).card =
        (nbr G S x).card + (if G.Adj v x then 1 else 0) := by
      by_cases he : G.Adj v x
      · have hn : v ∉ nbr G S x := fun hz => hv (mem_nbr.mp hz).1
        rw [ite_eq_left he, ← card_insert_of_notMem hn]
        unfold nbr
        rw [filter_insert, ite_eq_left he.symm]
      · unfold nbr
        rw [filter_insert, ite_eq_right (show ¬ G.Adj x v from fun e => he e.symm),
          ite_eq_right he, Nat.add_zero]
    have count : (∑ x ∈ S, if G.Adj v x then (1 : ℕ) else 0) = (nbr G S v).card := by
      unfold nbr
      rw [card_eq_sum_ones, sum_filter]
    refine ⟨k + (nbr G S v).card, ?_⟩
    rw [sum_insert hv]
    simp_rw [step]
    rw [sum_add_distrib, hk, count, ite_eq_right (G.irrefl)]
    omega

open scoped Classical in
/-- Every H-neighbor has at least d−1 G-edges into the G-neighborhood.
Every G-neighbor has at most two G-edges in the other direction. -/
private theorem Opp.crossCount (h : Opp G H S) (hv : v ∈ S)
    (hg : ∀ x ∈ S, (nbr G S x).card = d) (hh : ∀ x ∈ S, (nbr H S x).card = r)
    (eg : gamma G S = 2 + r) (eh : 2 + d ≤ gamma H S + 1) :
    r * (d - 1) ≤ d * 2 := by
  let A := nbr G S v
  let B := nbr H S v
  have ca : A.card = d := hg v hv
  have cb : B.card = r := hh v hv
  have low : ∀ b ∈ B, d - 1 ≤ (A.filter (G.Adj b)).card := by
    intro b hb
    have hbs := (mem_nbr.mp hb).1
    have miss : (A.filter (H.Adj b)).card ≤ 1 := by
      have u := h.upgrade hv hb
      rw [eg, hh b hbs] at u
      change ((nbr G S v).filter (H.Adj b)).card ≤ 1
      omega
    have cov : A ⊆ A.filter (G.Adj b) ∪ A.filter (H.Adj b) := by
      intro a ha
      by_cases he : H.Adj b a
      · exact mem_union_right _ (mem_filter.mpr ⟨ha, he⟩)
      have hne : b ≠ a := by
        intro e
        subst a
        have hvb := (mem_nbr.mp ha).2
        exact (h hv hbs hvb.ne).mp hvb (mem_nbr.mp hb).2
      exact mem_union_left _ (mem_filter.mpr ⟨ha, (h hbs (mem_nbr.mp ha).1 hne).mpr he⟩)
    have hc := (card_le_card cov).trans (card_union_le _ _)
    omega
  have high : ∀ a ∈ A, (B.filter (G.Adj a)).card ≤ 2 := by
    intro a ha
    have u := h.symm.upgrade hv ha
    rw [hg a (mem_nbr.mp ha).1] at u
    change ((nbr H S v).filter (G.Adj a)).card ≤ 2
    omega
  have lo := B.card_nsmul_le_sum (fun b => (A.filter (G.Adj b)).card) (d - 1) low
  have hi := A.sum_le_card_nsmul (fun a => (B.filter (G.Adj a)).card) 2 high
  rw [swapCount G A B, cb, Nat.nsmul_eq_mul] at lo
  rw [ca, Nat.nsmul_eq_mul] at hi
  exact lo.trans hi

open scoped Classical in
private theorem Opp.excludeLarge (h : Opp G H S) (hv : v ∈ S)
    (hg : ∀ x ∈ S, (nbr G S x).card = d) (hh : ∀ x ∈ S, (nbr H S x).card = r)
    (eg : gamma G S = 2 + r) (eh : 2 + d ≤ gamma H S + 1)
    (hd : 3 ≤ d) (hr : 3 ≤ r) : False := by
  have count := h.crossCount hv hg hh eg eh
  have lower := (Nat.mul_le_mul_right (d - 1) hr).trans count
  have deq : d = 3 := by omega
  rw [deq] at count
  change r * 2 ≤ 3 * 2 at count
  have split := h.split hv
  rw [hg v hv, hh v hv] at split
  have size : S.card = 7 := by omega
  have total : (∑ x ∈ S, (nbr G S x).card) = S.card * d := sum_const_nat hg
  obtain ⟨k, hk⟩ := degreePairs G S
  rw [total, size, deq] at hk
  omega

open scoped Classical in
/-- On any regular complementary pair at deficit one, one of the two
induced graphs has degree at most two. -/
theorem smallSide (h : Opp G H S)
    (hg : ∀ x ∈ S, (nbr G S x).card = d) (hh : ∀ x ∈ S, (nbr H S x).card = r)
    (hs : 3 ≤ S.card) (eq : gamma G S + gamma H S + 1 = cap S) :
    d ≤ 2 ∨ r ≤ 2 := by
  by_cases hd : d ≤ 2
  · exact Or.inl hd
  by_cases hr : r ≤ 2
  · exact Or.inr hr
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < S.card by omega)
  have split := h.split hv
  have g := h.pivotBound hv
  have k := h.symm.pivotBound hv
  rw [hg v hv, hh v hv] at split
  rw [hh v hv] at g
  rw [hg v hv] at k
  unfold cap at eq
  exfalso
  by_cases eg : gamma G S = 2 + r
  · exact h.excludeLarge hv hg hh eg (by omega) (by omega) (by omega)
  · exact h.symm.excludeLarge hv hh hg (by omega) (by omega) (by omega) (by omega)

end Roman
/- Packing -/

/-! In a 2-regular induced graph, the saving over the all-ones labeling
is exactly the maximum number of disjoint closed neighborhoods. -/

open Finset

namespace Roman

variable {V : Type*} {G : SimpleGraph V} {S D P : Finset V}

open scoped Classical in
/-- There are m vertices of S whose closed neighborhoods within S are pairwise disjoint. -/
def Packs (G : SimpleGraph V) (S : Finset V) (m : ℕ) : Prop :=
  ∃ D : Finset V, D ⊆ S ∧ D.card = m ∧
    ∀ x ∈ D, ∀ y ∈ D, x ≠ y →
      Disjoint (insert x (nbr G S x)) (insert y (nbr G S y))

open scoped Classical in
/-- Among cheapest labelings, choose one with as few twos as possible. -/
private theorem fewestTwos (G : SimpleGraph V) (S : Finset V) :
    ∃ D P, Valid G S D P ∧ D.card + P.card = gamma G S ∧
      ∀ E Q, Valid G S E Q → E.card + Q.card ≤ D.card + P.card → D.card ≤ E.card := by
  have candidates : ∃ k : ℕ, ∃ D P, Valid G S D P ∧
      D.card + P.card = gamma G S ∧ D.card = k := by
    obtain ⟨D, P, hv, hc⟩ := optimum G S
    exact ⟨D.card, D, P, hv, hc, rfl⟩
  obtain ⟨D, P, hv, hc, hk⟩ := Nat.find_spec candidates
  refine ⟨D, P, hv, hc, ?_⟩
  intro E Q he hw
  rw [hk]
  exact Nat.find_min' candidates ⟨E, Q, he, le_antisymm (hw.trans hc.le) he.bound, rfl⟩

open scoped Classical in
/-- Every neighbor of a two must be a zero defended by that two alone.
Otherwise we could downgrade the two and support its other neighbor. -/
private theorem privateZeros (hd : ∀ x ∈ S, (nbr G S x).card = 2)
    (hv : Valid G S D P)
    (hmin : ∀ E Q, Valid G S E Q → E.card + Q.card ≤ D.card + P.card → D.card ≤ E.card)
    (x : V) (hx : x ∈ D) (z : V) (hz : z ∈ nbr G S x) :
    z ∉ P ∧ ∀ y ∈ D, x ≠ y → ¬ G.Adj y z := by
  suffices bad : ¬ (z ∈ P ∨ ∃ y ∈ D, x ≠ y ∧ G.Adj y z) from
    ⟨fun hp => bad (Or.inl hp), fun y hy ne adj => bad (Or.inr ⟨y, hy, ne, adj⟩)⟩
  intro bad
  let R := (nbr G S x).erase z
  have good : Valid G S (D.erase x) (P ∪ R) := by
    refine ⟨?_, union_subset hv.2.1 ?_, ?_⟩
    · intro u hu
      exact mem_union_left _ (hv.1 (mem_erase.mp hu).2)
    · intro u hu
      exact (mem_nbr.mp (mem_erase.mp hu).2).1
    intro u hu hn
    have hp : u ∉ P := fun h => hn (mem_union_left _ h)
    obtain ⟨d, hd', hdu⟩ := hv.2.2 u hu hp
    by_cases e : d = x
    · subst d
      by_cases eu : u = z
      · subst u
        obtain ⟨y, hy, hne, hyz⟩ := bad.resolve_left hp
        exact ⟨y, mem_erase.mpr ⟨hne.symm, hy⟩, hyz⟩
      exact False.elim (hn (mem_union_right _
        (mem_erase.mpr ⟨eu, mem_nbr.mpr ⟨hu, hdu⟩⟩)))
    exact ⟨d, mem_erase.mpr ⟨e, hd'⟩, hdu⟩
  have hR : R.card + 1 = 2 := (card_erase_add_one hz).trans (hd x (hv.2.1 (hv.1 hx)))
  have hu := card_union_le P R
  have hx' := card_erase_add_one hx
  exact (card_erase_lt_of_mem hx).not_ge (hmin _ _ good (by omega))

open scoped Classical in
private theorem savingPacks (hd : ∀ x ∈ S, (nbr G S x).card = 2)
    {m : ℕ} (hs : gamma G S + m ≤ S.card) : Packs G S m := by
  obtain ⟨D, P, hv, hc, hmin⟩ := fewestTwos G S
  have inside : D ⊆ S := hv.1.trans hv.2.1
  have coverS : S ⊆ P ∪ D.biUnion (nbr G S) := by
    intro z hz
    by_cases hp : z ∈ P
    · exact mem_union_left _ hp
    obtain ⟨x, hx, he⟩ := hv.2.2 z hz hp
    exact mem_union_right _ (mem_biUnion.mpr ⟨x, hx, mem_nbr.mpr ⟨hz, he⟩⟩)
  have c := (card_le_card coverS).trans (card_union_le _ _)
  have u := card_biUnion_le_card_mul D (nbr G S) 2
    (fun x hx => (hd x (inside hx)).le)
  obtain ⟨T, ht, hm⟩ := exists_subset_card_eq (show m ≤ D.card by omega)
  refine ⟨T, ht.trans inside, hm, ?_⟩
  intro x hx y hy hne
  have px := privateZeros hd hv hmin x (ht hx)
  have py := privateZeros hd hv hmin y (ht hy)
  apply disjoint_left.mpr
  intro z hzx hzy
  rcases mem_insert.mp hzx with ex | nx
  · subst z
    rcases mem_insert.mp hzy with ey | ny
    · exact hne ey
    exact (py x ny).1 (hv.1 (ht hx))
  rcases mem_insert.mp hzy with ey | ny
  · subst z
    exact (px y nx).1 (hv.1 (ht hy))
  exact (px z nx).2 y (ht hy) hne (mem_nbr.mp ny).2

open scoped Classical in
/-- Put twos at the centers, zeros on their open neighborhoods and ones
elsewhere. Every center saves one unit because the neighborhoods are disjoint. -/
private theorem packsSaving (hd : ∀ x ∈ S, (nbr G S x).card = 2)
    {m : ℕ} (hp : Packs G S m) : gamma G S + m ≤ S.card := by
  obtain ⟨D, hs, hm, hdis⟩ := hp
  let U := D.biUnion (nbr G S)
  have hu : U ⊆ S := by
    intro z hz
    obtain ⟨x, _, hxz⟩ := mem_biUnion.mp hz
    exact (mem_nbr.mp hxz).1
  have hv : Valid G S D (S \ U) := by
    refine ⟨?_, sdiff_subset, ?_⟩
    · intro x hx
      refine mem_sdiff.mpr ⟨hs hx, ?_⟩
      intro h
      obtain ⟨y, hy, hyx⟩ := mem_biUnion.mp h
      have hne := (mem_nbr.mp hyx).2.ne
      exact disjoint_left.mp (hdis y hy x hx hne)
        (mem_insert_of_mem hyx) (mem_insert_self ..)
    intro z hz hn
    have hzu : z ∈ U := by
      by_contra hh
      exact hn (mem_sdiff.mpr ⟨hz, hh⟩)
    obtain ⟨x, hx, he⟩ := mem_biUnion.mp hzu
    exact ⟨x, hx, (mem_nbr.mp he).2⟩
  have pair : (D : Set V).PairwiseDisjoint (nbr G S) := by
    intro x hx y hy hne
    exact (hdis x hx y hy hne).mono (subset_insert ..) (subset_insert ..)
  have hc : U.card = D.card * 2 :=
    (card_biUnion pair).trans (sum_const_nat (fun x hx => hd x (hs hx)))
  have := card_sdiff_add_card_eq_card hu
  have := hv.bound
  omega

open scoped Classical in
theorem packing_iff (hd : ∀ x ∈ S, (nbr G S x).card = 2) (m : ℕ) :
    gamma G S + m ≤ S.card ↔ Packs G S m :=
  ⟨savingPacks hd, packsSaving hd⟩

end Roman
/- Near -/

/-! The second level of Chen's bound. Use a packing test for the cycle cases. -/
open Finset

namespace Roman
variable {V : Type*} {G H : SimpleGraph V} {S : Finset V} {d r : ℕ}

open scoped Classical in
/-- Empty, or a 2-regular graph whose maximum closed-neighborhood packing is two. -/
def Special (G : SimpleGraph V) (S : Finset V) : Prop :=
  (∀ x ∈ S, (nbr G S x).card = 0) ∨
  (5 ≤ S.card ∧ (∀ x ∈ S, (nbr G S x).card = 2) ∧ Packs G S 2 ∧ ¬Packs G S 3)

open scoped Classical in
/-- A block of size at least three satisfies the local deficit-one criterion on one side. -/
def Exceptional (G H : SimpleGraph V) (S : Finset V) : Prop :=
  3 ≤ S.card ∧ (Special G S ∨ Special H S)

open scoped Classical in
theorem specialCost (h : Opp G H S) (hs : 3 ≤ S.card) (p : Special G S) :
    gamma G S + gamma H S + 1 = cap S := by
  rcases p with e | ⟨hm,hd,yes,no⟩
  · exact zeroSide h hs e
  have := twoSide h hm hd
  rw [← packing_iff hd] at yes no
  unfold cap
  omega

open scoped Classical in
theorem lowCase (h : Opp G H S)
    (hg : ∀ x ∈ S, (nbr G S x).card = d)
    (hh : ∀ x ∈ S, (nbr H S x).card = r)
    (hs : 3 ≤ S.card) (eq : gamma G S + gamma H S + 1 = cap S) (lo : d ≤ 2) :
    Special G S ∨ Special H S := by
  by_cases hz : d = 0
  · exact Or.inl (Or.inl fun x hx => (hg x hx).trans hz)
  by_cases hr : r = 0
  · exact Or.inr (Or.inl fun x hx => (hh x hx).trans hr)
  have bad : ¬Shape G H S := by
    intro sh
    have := h.classify.mpr sh
    omega
  have dn : d ≠ 1 := fun he => bad (Or.inr (Or.inl fun x hx => (hg x hx).trans he))
  have rn : r ≠ 1 := fun he => bad (Or.inr (Or.inr (Or.inl fun x hx => (hh x hx).trans he)))
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < S.card by omega)
  have split := h.split hv
  rw [hg v hv, hh v hv] at split
  have hm : 5 ≤ S.card := by omega
  have hd : ∀ x ∈ S, (nbr G S x).card = 2 := fun x hx => (hg x hx).trans (by omega)
  have := twoSide h hm hd
  refine Or.inl (Or.inr ⟨hm,hd,?_,?_⟩)
  · rw [← packing_iff hd]
    unfold cap at eq
    omega
  · rw [← packing_iff hd]
    unfold cap at eq
    omega

open scoped Classical in
theorem localNear (h : Opp G H S)
    (hg : ∀ x ∈ S, (nbr G S x).card = d)
    (hh : ∀ x ∈ S, (nbr H S x).card = r) :
    gamma G S + gamma H S + 1 = cap S ↔ Exceptional G H S := by
  constructor
  · intro eq
    have hs : 3 ≤ S.card := by
      by_contra! sm
      have := h.classify.mpr (Or.inl (by omega))
      omega
    refine ⟨hs,?_⟩
    rcases smallSide h hg hh hs eq with lo | lo
    · exact lowCase h hg hh hs eq lo
    · exact (lowCase h.symm hh hg hs (by omega) lo).symm
  · rintro ⟨hs,sg|sh⟩
    · exact specialCost h hs sg
    · have := specialCost h.symm hs sh
      omega

open scoped Classical in
/-- A sum of bounded integers misses the sum of the bounds by one
exactly when there is a single term missing its own bound by one. -/
theorem sumNear {f g : ℕ → ℕ} (le : ∀ i, f i ≤ g i) (I : Finset ℕ) :
    (∑ i ∈ I, f i) + 1 = ∑ i ∈ I, g i ↔
      ∃ i ∈ I, f i + 1 = g i ∧ ∀ j ∈ I, j ≠ i → f j = g j := by
  have split (i : ℕ) (hi : i ∈ I) (a : ℕ → ℕ) :
      a i + (∑ j ∈ I.erase i, a j) = ∑ j ∈ I, a j := add_sum_erase I a hi
  constructor
  · intro eq
    have ex : ∃ i ∈ I, f i ≠ g i := by
      by_contra! hall
      have same : (∑ i ∈ I, f i) = ∑ i ∈ I, g i := sum_congr rfl hall
      rw [same] at eq
      omega
    obtain ⟨i,hi,hne⟩ := ex
    have := split i hi f
    have := split i hi g
    have := le i
    have := sum_le_sum (s := I.erase i) (fun j _ => le j)
    refine ⟨i,hi,by omega,?_⟩
    intro j hj ne
    have mem := mem_erase.mpr ⟨ne,hj⟩
    have := add_sum_erase (I.erase i) f mem
    have := add_sum_erase (I.erase i) g mem
    have := le j
    have := sum_le_sum (s := (I.erase i).erase j) (fun k _ => le k)
    omega
  · rintro ⟨i,hi,he,rest⟩
    have := split i hi f
    have := split i hi g
    have same : (∑ j ∈ I.erase i, f j) = ∑ j ∈ I.erase i, g j := by
      apply sum_congr rfl
      intro j hj
      exact rest j (mem_erase.mp hj).2 (mem_erase.mp hj).1
    omega

variable [Fintype V]

open scoped Classical in
theorem blockNear (sep : separated G) (i : ℕ) :
    score G (delta G) (block G i) + 1 = cap (block G i) ↔
      Exceptional G (delta G) (block G i) := by
  have hg : ∀ x ∈ block G i, (nbr G (block G i) x).card = i := by
    intro x hx
    have eq : nbr G (block G i) x = G.neighborFinset x := by
      ext y
      rw [mem_nbr, G.mem_neighborFinset]
      exact ⟨And.right,fun e => ⟨mem_block.mpr ((sep e).symm.trans (mem_block.mp hx)),e⟩⟩
    rw [eq]
    exact mem_block.mp hx
  have hh : ∀ x ∈ block G i, (nbr (delta G) (block G i) x).card = (block G i).card - i - 1 := by
    intro x hx
    have := (blockOpp G i).split hx
    have := hg x hx
    omega
  exact localNear (blockOpp G i) hg hh

open scoped Classical in
/-- The degree classes are separated, with one exceptional block and local equality elsewhere. -/
def secondLevel (G : SimpleGraph V) : Prop :=
  separated G ∧ ∃ i ∈ degrees G, Exceptional G (delta G) (block G i) ∧
    ∀ j ∈ degrees G, j ≠ i → Shape G (delta G) (block G j)

open scoped Classical in
theorem chen_one_below (G : SimpleGraph V) :
    romanNumber G + romanNumber (delta G) + 1 = limit G ↔ secondLevel G := by
  by_cases sep : separated G
  · have hδ : ∀ ⦃a b⦄, (delta G).Adj a b → deg G a = deg G b := by
      intro a b e
      by_contra hn
      exact hn (sep ((deltaCross hn).mp e))
    rw [← gamma_eq_romanNumber, ← gamma_eq_romanNumber, ← budgetEq,
        separatedAdd (G := G) (K := G) sep, separatedAdd hδ, ← sum_add_distrib]
    let f := fun i => score G (delta G) (block G i)
    let g := fun i => cap (block G i)
    change (∑ i ∈ degrees G, f i) + 1 = (∑ i ∈ degrees G, g i) ↔ _
    rw [sumNear (f := f) (g := g) (fun i => (blockOpp G i).upper)]
    unfold secondLevel
    rw [and_iff_right sep]
    constructor
    · rintro ⟨i,hi,he,rest⟩
      exact ⟨i, hi, (blockNear sep i).mp he,
        fun j hj hn => (blockOpp G j).classify.mp (rest j hj hn)⟩
    · rintro ⟨i,hi,he,rest⟩
      exact ⟨i, hi, (blockNear sep i).mpr he,
        fun j hj hn => (blockOpp G j).classify.mpr (rest j hj hn)⟩
  · have := chen_gap G sep
    exact iff_of_false (by omega) (fun e => sep e.1)
end Roman
/- Roman -/

/-! Characterization of equality in Chen, Mathematics 14 (2026), 1797,
Theorem 3. The question is the second item of section 8. -/
open Finset

namespace Roman
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

open scoped Classical in
/-- The no-cross-edge condition plus an internal degree test. -/
def structural : Prop :=
  separated G ∧ ∀ i ∈ degrees G, Shape G (delta G) (block G i)

open scoped Classical in
theorem chen_bound : romanNumber G + romanNumber (delta G) ≤ limit G := by
  rw [← gamma_eq_romanNumber, ← gamma_eq_romanNumber, ← budgetEq]
  have h := blockUpper (blockOpp G) (degrees G)
  rwa [cover, score] at h

open scoped Classical in
/-- One unit of additional deficit per disjoint linked pair of degree classes. -/
theorem chen_matching (M : Finset (Finset ℕ))
    (links : ∀ p ∈ M, Linked G (delta G) (block G) p)
    (inside : ∀ p ∈ M, p ⊆ degrees G)
    (free : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → Disjoint p q) :
    romanNumber G + romanNumber (delta G) + M.card ≤ limit G := by
  rw [← gamma_eq_romanNumber, ← gamma_eq_romanNumber, ← budgetEq]
  have h := matchingBound (blockOpp G) M links inside free
  rwa [cover, score] at h

open scoped Classical in
/-- All finite simple graphs, with no assumptions about connectedness,
isolated vertices, or the number and sizes of their degree classes. -/
theorem chen_equality :
    romanNumber G + romanNumber (delta G) =
      Fintype.card V + 3 * (degrees G).card - 2 * countSize G 1 - countSize G 2
    ↔ structural G := by
  change romanNumber G + romanNumber (delta G) = limit G ↔ _
  rw [← gamma_eq_romanNumber, ← gamma_eq_romanNumber, ← budgetEq]
  constructor
  · intro he
    refine ⟨mustSeparate he, ?_⟩
    intro i hi
    apply (blockOpp G i).classify.mp
    have total : score G (delta G) ((degrees G).biUnion (block G)) =
        budget (block G) (degrees G) := by rw [cover]; exact he
    have he' := tightSub (blockOpp G) total (singleton_subset_iff.mpr hi)
    simpa [score, budget] using he'
  · rintro ⟨sep,sh⟩
    have hδ : ∀ ⦃a b⦄, (delta G).Adj a b → deg G a = deg G b := by
      intro a b e
      by_contra hn
      exact hn (sep ((deltaCross hn).mp e))
    rw [separatedAdd (G := G) (K := G) sep, separatedAdd hδ, ← sum_add_distrib]
    exact sum_congr rfl fun i hi => (blockOpp G i).classify.mpr (sh i hi)
end Roman
/- Rank -/

/-! A degree-sensitive saving when a crossing joins two small classes. -/
open Finset

namespace Roman

variable {V : Type*}

open scoped Classical in
/-- Separate the vertex count from the correction contributed by each class. -/
private theorem budgetUnion (B : ℕ → Finset V) (I : Finset ℕ)
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    budget B I = (I.biUnion B).card + ∑ i ∈ I, min 3 (B i).card := by
  have disj : (I : Set (ℕ)).PairwiseDisjoint B := by
    intro i _ j _ ne
    exact hd i j ne
  unfold budget cap
  rw [sum_add_distrib, card_biUnion disj]

open scoped Classical in
/-- A common pivot at x removes every neighbor outside its class.
The class of y loses at least one further unit of its correction. -/
theorem rankPivot [Fintype V] {G : SimpleGraph V} {x y : V}
    (e : G.Adj x y) (ne : deg G x ≠ deg G y)
    (hx : (block G (deg G x)).card ≤ 2) (hy : (block G (deg G y)).card ≤ 2) :
    romanNumber G + romanNumber (delta G) + deg G x ≤ limit G + 1 := by
  let I := (degrees G).erase (deg G x)
  let R := fun i => (block G i).filter (fun z => ¬(G.Adj x z ∧ (delta G).Adj x z))
  have sub (i : ℕ) : R i ⊆ block G i := filter_subset _ _
  have disj (i j : ℕ) (hne : i ≠ j) : Disjoint (R i) (R j) :=
    (blockDisjoint G i j hne).mono (sub i) (sub j)
  have full : block G (deg G x) ∪ I.biUnion (block G) = univ := by
    unfold I
    rw [← biUnion_insert, insert_erase (inDegrees G x), cover]
  have pivot := pivotBlockBound (blockOpp G) (blockOpp G (deg G x))
    (x := x) (mem_block.mpr rfl) I
  rw [full, score, gamma_eq_romanNumber, gamma_eq_romanNumber] at pivot
  change romanNumber G + romanNumber (delta G) ≤
    (block G (deg G x)).card + 3 + budget R I at pivot
  rw [budgetUnion R I disj] at pivot
  -- The residual vertices avoid the entire closed neighborhood in G.
  have avoid : Disjoint (I.biUnion R) (insert x (G.neighborFinset x)) := by
    apply disjoint_left.mpr
    intro z hz hm
    obtain ⟨i, hi, hz⟩ := mem_biUnion.mp hz
    have diff : deg G x ≠ deg G z := by
      rw [mem_block.mp (sub i hz)]
      exact (mem_erase.mp hi).1.symm
    rcases mem_insert.mp hm with heq | hadj
    · exact diff (congrArg (deg G) heq.symm)
    · have he := (G.mem_neighborFinset x z).mp hadj
      exact (mem_filter.mp hz).2 ⟨he, (deltaCross diff).mpr he⟩
  have count := card_le_univ (I.biUnion R ∪ insert x (G.neighborFinset x))
  rw [card_union_of_disjoint avoid, card_insert_of_notMem (G.notMem_neighborFinset_self x)]
    at count
  change (I.biUnion R).card + (deg G x + 1) ≤ Fintype.card V at count
  -- Corrections are monotone and strictly smaller in the class of y.
  have shrink : R (deg G y) ⊂ block G (deg G y) := by
    refine ⟨sub _, fun back => ?_⟩
    have bad := back (show y ∈ block G (deg G y) from mem_block.mpr rfl)
    exact (mem_filter.mp bad).2 ⟨e, (deltaCross ne).mpr e⟩
  have loss : (∑ i ∈ I, min 3 (R i).card) < ∑ i ∈ I, min 3 (block G i).card := by
    refine sum_lt_sum (fun i _ => min_le_min_left _ (card_le_card (sub i))) ?_
    refine ⟨deg G y, mem_erase.mpr ⟨ne.symm, inDegrees G y⟩, ?_⟩
    have := card_lt_card shrink
    omega
  have source : (block G (deg G x)).card + (∑ i ∈ I, min 3 (block G i).card) =
      ∑ i ∈ degrees G, min 3 (block G i).card := by
    have eq := add_sum_erase (degrees G) (fun i => min 3 (block G i).card) (inDegrees G x)
    rw [min_eq_right (show (block G (deg G x)).card ≤ 3 by omega)] at eq
    exact eq
  have total := budgetUnion (block G) (degrees G) (blockDisjoint G)
  rw [budgetEq, cover, card_univ] at total
  omega

end Roman
/- Quotient -/

/-! Matchings in the graph whose vertices are the original degrees.
Even a pair of singleton classes is allowed. -/
open Finset

namespace Roman

variable {V : Type*} {G H : SimpleGraph V} {B : ℕ → Finset V} {I : Finset ℕ}

open scoped Classical in
theorem accumulate (h : ∀ i, Opp G H (B i)) (M : Finset (Finset ℕ))
    (weight : Finset ℕ → ℕ)
    (loss : ∀ p ∈ M, score G H (p.biUnion B) + weight p ≤ budget B p)
    (inside : ∀ p ∈ M, p ⊆ I)
    (free : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → Disjoint p q) :
    score G H (I.biUnion B) + (∑ p ∈ M, weight p) ≤ budget B I := by
  induction M using Finset.induction_on generalizing I with
  | empty => simpa using blockUpper h I
  | @insert p M hp ih =>
    have sp := inside p (mem_insert_self ..)
    have sub : ∀ q ∈ M, q ⊆ I \ p := by
      intro q hq i hi
      have hd := free q (mem_insert_of_mem hq) p (mem_insert_self ..)
        (by intro e; exact hp (e ▸ hq))
      exact mem_sdiff.mpr ⟨inside q (mem_insert_of_mem hq) hi, disjoint_left.mp hd hi⟩
    have r := ih (fun q hq => loss q (mem_insert_of_mem hq)) sub
      (fun q hq r hr => free q (mem_insert_of_mem hq) r (mem_insert_of_mem hr))
    have := loss p (mem_insert_self ..)
    have := budgetSplit sp B
    have := blockSplit sp B G H
    rw [sum_insert hp]
    omega

variable [Fintype V]

open scoped Classical in
/-- A pair of distinct original degrees joined by an edge. -/
def CrossPair (G : SimpleGraph V) (p : Finset ℕ) : Prop :=
  ∃ x y, G.Adj x y ∧ deg G x ≠ deg G y ∧ p = {deg G x, deg G y}

open scoped Classical in
/-- At least one degree in the pair has a class of size at least three. -/
def LargePair (G : SimpleGraph V) (p : Finset ℕ) : Prop :=
  ∃ i ∈ p, 3 ≤ (block G i).card

open scoped Classical in
theorem largePairBound {p : Finset ℕ} (edge : CrossPair G p) (big : LargePair G p) :
    score G (delta G) (p.biUnion (block G)) + 2 ≤ budget (block G) p := by
  obtain ⟨x,y,e,ne,rfl⟩ := edge
  obtain ⟨i,hi,hs⟩ := big
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl | rfl
  · simpa [budget, ne] using twoLoss (blockOpp G (deg G x)) (blockOpp G (deg G y))
      (mem_block.mpr rfl) (mem_block.mpr rfl) hs e ((deltaCross ne).mpr e)
  · rw [pair_comm]
    simpa [budget, ne.symm] using twoLoss (blockOpp G (deg G y)) (blockOpp G (deg G x))
      (mem_block.mpr rfl) (mem_block.mpr rfl) hs e.symm ((deltaCross ne.symm).mpr e.symm)

open scoped Classical in
theorem smallPairBound {p : Finset ℕ} (edge : CrossPair G p) (sm : ¬ LargePair G p)
    {i : ℕ} (hi : i ∈ p) :
    0 < i ∧ romanNumber G + romanNumber (delta G) + i ≤ limit G + 1 := by
  obtain ⟨x,y,e,ne,rfl⟩ := edge
  have sx : (block G (deg G x)).card ≤ 2 :=
    Nat.le_of_not_gt fun h => sm ⟨_,mem_insert_self ..,h⟩
  have sy : (block G (deg G y)).card ≤ 2 :=
    Nat.le_of_not_gt fun h => sm ⟨deg G y,by simp,h⟩
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact ⟨(G.degree_pos_iff_exists_adj x).mpr ⟨y,e⟩, rankPivot e ne sx sy⟩
  · exact ⟨(G.degree_pos_iff_exists_adj y).mpr ⟨x,e.symm⟩, rankPivot e.symm ne.symm sy sx⟩

open scoped Classical in
/-- Pairs of degree classes that meet a class with at least three vertices. -/
def largeDegreePairs (G : SimpleGraph V) (pairs : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  pairs.filter (LargePair G)

open scoped Classical in
/-- There is one unit of loss per pair, even if both classes are singletons.
The stronger conclusion displays the two separate estimates behind this. -/
theorem degree_matching (G : SimpleGraph V) (M : Finset (Finset ℕ))
    (edges : ∀ p ∈ M, CrossPair G p)
    (free : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → Disjoint p q) :
    romanNumber G + romanNumber (delta G) + M.card ≤ limit G ∧
    romanNumber G + romanNumber (delta G) + 2 * (largeDegreePairs G M).card ≤ limit G ∧
    romanNumber G + romanNumber (delta G) + 2 * (M \ largeDegreePairs G M).card ≤
      limit G + 1 := by
  let L := largeDegreePairs G M
  let R := M \ L
  have sl : L ⊆ M := filter_subset _ _
  have sr : R ⊆ M := sdiff_subset
  have left : romanNumber G + romanNumber (delta G) + 2 * L.card ≤ limit G := by
    have inside : ∀ p ∈ L, p ⊆ degrees G := by
      intro p hp
      obtain ⟨x,y,_,_,rfl⟩ := edges p (sl hp)
      exact insert_subset (inDegrees G x) (singleton_subset_iff.mpr (inDegrees G y))
    have h := accumulate (blockOpp G) L (fun _ => 2)
      (fun p hp => largePairBound (edges p (sl hp)) (mem_filter.mp hp).2)
      inside (fun p hp q hq => free p (sl hp) q (sl hq))
    rw [cover, score, gamma_eq_romanNumber, gamma_eq_romanNumber, budgetEq,
      sum_const, smul_eq_mul, Nat.mul_comm L.card] at h
    exact h
  have right : romanNumber G + romanNumber (delta G) + 2 * R.card ≤ limit G + 1 := by
    let n := limit G + 2 - (romanNumber G + romanNumber (delta G))
    have sub : R.biUnion id ⊆ (range n).erase 0 := by
      intro i hi
      obtain ⟨p,hp,hi⟩ := mem_biUnion.mp hi
      have sm : ¬ LargePair G p := fun h => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨sr hp,h⟩)
      obtain ⟨pos,bound⟩ := smallPairBound (edges p (sr hp)) sm hi
      exact mem_erase.mpr ⟨pos.ne',mem_range.mpr (by unfold n; omega)⟩
    have hd : (R : Set (Finset ℕ)).PairwiseDisjoint id := by
      intro p hp q hq hne
      exact free p (sr hp) q (sr hq) hne
    have size : (∑ p ∈ R, (id p).card) = ∑ _p ∈ R, (2 : ℕ) := by
      apply sum_congr rfl
      intro p hp
      obtain ⟨x,y,_,ne,rfl⟩ := edges p (sr hp)
      simp [ne]
    have h := card_le_card sub
    have h0 : 0 ∈ range n := mem_range.mpr (by unfold n; omega)
    have he := card_erase_add_one h0
    rw [card_range] at he
    rw [card_biUnion hd, size, sum_const, smul_eq_mul] at h
    unfold n at he h
    omega
  have := card_sdiff_add_card_eq_card sl
  refine ⟨?_,left,right⟩
  unfold R at right
  omega

end Roman
