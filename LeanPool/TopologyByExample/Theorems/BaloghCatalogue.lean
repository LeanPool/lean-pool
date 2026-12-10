/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Order.Zorn
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Finset.Lattice.Basic

/-!
# Countable patterns in Balogh's construction

A finite root records a collection of predicates and their values at an index.
Maximal families with disjoint petals yield a countable collection of representatives.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

namespace TopologyByExample.Balogh
open Set Function
variable {ι : Type*}

private abbrev Key (ι : Type*) := Finset (Set ι) × Finset (Set ι) × ℕ

private def fitsRoot (f : ι → ℕ) (g : ι → Finset (Set ι)) (k : Key ι) (a : ι) : Prop :=
  f a = k.2.2 ∧ k.1 ⊆ g a ∧ ∀ c ∈ k.1, (a ∈ c ↔ c ∈ k.2.1)

private def petal (g : ι → Finset (Set ι)) (k : Key ι) (a : ι) : Set (Set ι) :=
  (g a : Set (Set ι)) \ k.1

private theorem maximalFamily (f : ι → ℕ) (g : ι → Finset (Set ι)) (k : Key ι) :
    ∃ K : Set ι, Maximal (fun S ↦ (∀ a ∈ S, fitsRoot f g k a) ∧
      S.PairwiseDisjoint (petal g k)) K := by
  apply zorn_subset {S : Set ι | (∀ a ∈ S, fitsRoot f g k a) ∧ S.PairwiseDisjoint (petal g k)}
  intro chain hc hchain
  refine ⟨⋃₀ chain, ⟨?_, ?_⟩, fun s hs ↦ subset_sUnion_of_mem hs⟩
  · rintro a ⟨S, hS, ha⟩
    exact (hc hS).1 a ha
  · rintro a ⟨S, hS, ha⟩ b ⟨T, hT, hb⟩ hne
    rcases hchain.total hS hT with h | h
    · exact (hc hT).2 (h ha) hb hne
    · exact (hc hS).2 ha (h hb) hne

private def keys (M : Set (Set ι)) : Set (Key ι) :=
  {k | (k.1 : Set (Set ι)) ⊆ M ∧ (k.2.1 : Set (Set ι)) ⊆ M}

private theorem keys_countable {M : Set (Set ι)} (hM : M.Countable) :
    (keys M).Countable := by
  let E : Set (Finset (Set ι)) := {t | (t : Set (Set ι)) ⊆ M}
  have hE : E.Countable := by
    apply Set.MapsTo.countable_of_injOn (f := fun t : Finset (Set ι) ↦ (t : Set (Set ι)))
      (t := {s | s.Finite ∧ s ⊆ M}) _ Finset.coe_injective.injOn
    · exact countable_ofPred_finite_subset hM
    · exact fun t ht ↦ ⟨t.finite_toSet, ht⟩
  apply (hE.prod (hE.prod (countable_univ (α := ℕ)))).mono
  rintro k ⟨h₁, h₂⟩
  exact ⟨h₁, h₂, trivial⟩

private def small (K : Key ι → Set ι) (M : Set (Set ι)) : Set ι :=
  ⋃ k ∈ {k ∈ keys M | (K k).Countable}, K k

private theorem small_countable (K : Key ι → Set ι) {M : Set (Set ι)} (hM : M.Countable) :
    (small K M).Countable :=
  ((keys_countable hM).mono (sep_subset _ _)).biUnion fun _ hk ↦ hk.2

private def step (g : ι → Finset (Set ι)) (K : Key ι → Set ι) (M : Set (Set ι)) :
    Set (Set ι) := M ∪ ⋃ a ∈ small K M, (g a : Set (Set ι))

private theorem step_countable (g : ι → Finset (Set ι)) (K : Key ι → Set ι)
    {M : Set (Set ι)} (hM : M.Countable) : (step g K M).Countable :=
  hM.union ((small_countable K hM).biUnion fun a _ ↦ (g a).countable_toSet)

private theorem finite_at_stage {α : Type*} (S : ℕ → Set α) (hS : Monotone S)
    (t : Finset α) (ht : (t : Set α) ⊆ ⋃ n, S n) : ∃ n, (t : Set α) ⊆ S n := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a t ha ih =>
    obtain ⟨i, hi⟩ := mem_iUnion.mp (ht (Finset.mem_insert_self a t))
    obtain ⟨j, hj⟩ := ih (fun _ hx ↦ ht (Finset.mem_insert_of_mem hx))
    refine ⟨max i j, fun b hb ↦ ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hS (le_max_left _ _) hi
    · exact hS (le_max_right _ _) (hj hb)

private theorem closedCountable (g : ι → Finset (Set ι)) (K : Key ι → Set ι) :
    ∃ M : Set (Set ι), M.Countable ∧ ∀ k ∈ keys M, (K k).Countable →
      ∀ a ∈ K k, (g a : Set (Set ι)) ⊆ M := by
  let S (n : ℕ) : Set (Set ι) := (step g K)^[n] ∅
  have hs (n : ℕ) : S (n + 1) = step g K (S n) := Function.iterate_succ_apply' ..
  have hm : Monotone S := monotone_nat_of_le_succ fun n ↦ by
    rw [hs]; exact subset_union_left
  have hcount (n : ℕ) : (S n).Countable := by
    induction n with
    | zero => exact countable_empty
    | succ n ih => rw [hs]; exact step_countable g K ih
  refine ⟨⋃ n, S n, countable_iUnion hcount, ?_⟩
  intro k hk hK a ha c hc
  obtain ⟨i, hi⟩ := finite_at_stage S hm k.1 hk.1
  obtain ⟨j, hj⟩ := finite_at_stage S hm k.2.1 hk.2
  let n := max i j
  have hk' : k ∈ keys (S n) := ⟨hi.trans (hm (le_max_left _ _)), hj.trans (hm (le_max_right _ _))⟩
  apply mem_iUnion.mpr ⟨n + 1, ?_⟩
  rw [hs]
  exact Or.inr (mem_iUnion₂.mpr ⟨a, mem_iUnion₂.mpr ⟨k, ⟨hk', hK⟩, ha⟩, hc⟩)

private theorem freshPetal {g : ι → Finset (Set ι)} {k : Key ι} {K : Set ι}
    (hu : ¬ K.Countable) (hp : K.PairwiseDisjoint (petal g k))
    {M : Set (Set ι)} (hm : M.Countable) :
    ∃ a ∈ K, Disjoint (petal g k a) M := by
  classical
  by_contra! h
  have witness (a : K) : ∃ c : M, c.val ∈ petal g k a.val := by
    obtain ⟨c, hc, hcM⟩ := not_disjoint_iff_nonempty_inter.mp (h a a.property)
    exact ⟨⟨c, hcM⟩, hc⟩
  choose w hw using witness
  have inj : Injective w := by
    intro a b hab
    by_contra hne
    exact disjoint_left.mp (hp a.property b.property (Subtype.coe_injective.ne hne))
      (hw a) (hab.symm ▸ hw b)
  let : Countable M := hm.to_subtype
  exact hu (countable_coe_iff.mp (inj.countable : Countable K))

private theorem chooseDisjoint {κ : Type*} [Countable κ]
    {P : κ → ι → Prop} {D : ι → Set (Set ι)}
    (hfresh : ∀ i (t : Set ι), t.Countable → ∃ a, P i a ∧ ∀ b ∈ t, Disjoint (D a) (D b)) :
    ∃ s : κ → ι, (∀ i, P i (s i)) ∧ ∀ i j, i ≠ j → Disjoint (D (s i)) (D (s j)) := by
  classical
  let _ := Encodable.ofCountable κ
  let r (j i : κ) := Encodable.encode j < Encodable.encode i
  have wf : WellFounded r := (measure (Encodable.encode (α := κ))).wf
  let prev (i : κ) (v : ∀ j, r j i → ι) : Set ι := range (fun j : {j // r j i} ↦ v j j.property)
  let chooseOne (i : κ) (v : ∀ j, r j i → ι) : ι :=
    (hfresh i (prev i v) (countable_range _)).choose
  let s : κ → ι := wf.fix chooseOne
  have eqn (i : κ) : s i = chooseOne i (fun j _ ↦ s j) := WellFounded.fix_eq ..
  have hs (i : κ) : P i (s i) ∧ ∀ j, r j i → Disjoint (D (s i)) (D (s j)) := by
    have h := (hfresh i (prev i (fun j _ ↦ s j)) (countable_range _)).choose_spec
    refine ⟨?_, ?_⟩
    · rw [eqn i]; exact h.1
    intro j hji
    rw [eqn i]
    exact h.2 (s j) (mem_range.mpr ⟨⟨j, hji⟩, rfl⟩)
  refine ⟨s, fun i ↦ (hs i).1, fun i j hij ↦ ?_⟩
  rcases lt_or_gt_of_ne (Encodable.encode_injective.ne hij) with h | h
  · exact ((hs j).2 i h).symm
  · exact (hs i).2 j h

/-- Countably many representatives suffice for the colour, the finite predicate root, and
disjoint petals outside a countable collection of predicates. -/
theorem exists_rawCatalogue (f : ι → ℕ) (g : ι → Finset (Set ι)) (h : ι → Finset ι) :
    ∃ (X : Set ι) (M : Set (Set ι)) (A : Set ι),
      X.Countable ∧ M.Countable ∧ A.Countable ∧ A ⊆ X ∧
      (∀ a ∈ A, (h a : Set ι) ⊆ X) ∧
      (∀ ⦃a⦄, a ∈ A → ∀ ⦃a'⦄, a' ∈ A → a ≠ a' →
        Disjoint ((g a : Set (Set ι)) \ M) ((g a' : Set (Set ι)) \ M)) ∧
      ∀ b ∉ X, ∃ a ∈ A, f a = f b ∧ ∀ c ∈ g a, c ∈ M → (b ∈ c ↔ a ∈ c) := by
  classical
  choose K hK using maximalFamily f g
  obtain ⟨M, hm, hM⟩ := closedCountable g K
  let G := {k ∈ keys M | ¬ (K k).Countable}
  have hG : G.Countable := (keys_countable hm).mono (sep_subset _ _)
  let : Countable G := hG.to_subtype
  let D (a : ι) := (g a : Set (Set ι)) \ M
  let P (i : G) (a : ι) := a ∈ K i.val ∧ Disjoint (petal g i.val a) M
  have hfresh (i : G) (t : Set ι) (ht : t.Countable) :
      ∃ a, P i a ∧ ∀ b ∈ t, Disjoint (D a) (D b) := by
    let N := M ∪ ⋃ b ∈ t, (g b : Set (Set ι))
    have hn : N.Countable := hm.union (ht.biUnion fun b _ ↦ (g b).countable_toSet)
    obtain ⟨a, ha, had⟩ := freshPetal i.property.2 (hK i.val).prop.2 hn
    refine ⟨a, ⟨ha, had.mono_right subset_union_left⟩, fun b hb ↦ ?_⟩
    apply had.mono
    · exact fun c hc ↦ ⟨hc.1, fun hh ↦ hc.2 (i.property.1.1 hh)⟩
    · exact fun c hc ↦ Or.inr (mem_iUnion₂.mpr ⟨b, hb, hc.1⟩)
  obtain ⟨s, hs, hpair⟩ := chooseDisjoint hfresh
  let A := range s
  let X := small K M ∪ A ∪ ⋃ a ∈ A, (h a : Set ι)
  have ha : A.Countable := countable_range _
  refine ⟨X, M, A, ((small_countable K hm).union ha).union
    (ha.biUnion fun a _ ↦ (h a).countable_toSet), hm, ha,
    fun _ hx ↦ Or.inl (Or.inr hx), fun a hab b hb ↦ Or.inr (mem_iUnion₂.mpr ⟨a, hab, hb⟩),
    ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact hpair i j (fun he ↦ hij (congrArg s he))
  · intro b hb
    let E := (g b).filter (· ∈ M)
    let k : Key ι := (E, E.filter (b ∈ ·), f b)
    have he {c : Set ι} : c ∈ E ↔ c ∈ g b ∧ c ∈ M := Finset.mem_filter
    have hkey : k ∈ keys M := ⟨fun _ hc ↦ (he.mp hc).2,
      fun _ hc ↦ (he.mp (Finset.mem_filter.mp hc).1).2⟩
    have hfits : fitsRoot f g k b := ⟨rfl, fun _ hc ↦ (he.mp hc).1,
      fun _ hc ↦ ⟨fun hy ↦ Finset.mem_filter.mpr ⟨hc, hy⟩, fun hy ↦ (Finset.mem_filter.mp hy).2⟩⟩
    have hbig : ¬(K k).Countable := by
      intro hcnt
      have hdis (a : ι) (ha : a ∈ K k) : Disjoint (petal g k b) (petal g k a) := by
        apply disjoint_left.mpr
        intro c hcb hca
        exact hcb.2 (he.mpr ⟨hcb.1, hM k hkey hcnt a ha hca.1⟩)
      have hgood : (∀ a ∈ insert b (K k), fitsRoot f g k a) ∧
          (insert b (K k)).PairwiseDisjoint (petal g k) := by
        refine ⟨?_, (hK k).prop.2.insert (fun a ha _ ↦ hdis a ha)⟩
        rintro a (rfl | ha)
        · exact hfits
        · exact (hK k).prop.1 a ha
      have hbK := (hK k).le_of_ge hgood (subset_insert b _) (mem_insert b _)
      exact hb (Or.inl (Or.inl (mem_iUnion₂.mpr ⟨k, ⟨hkey, hcnt⟩, hbK⟩)))
    let i : G := ⟨k, hkey, hbig⟩
    obtain ⟨hkA, havoid⟩ := hs i
    have hfit := (hK k).prop.1 (s i) hkA
    refine ⟨s i, mem_range_self _, hfit.1, fun c hca hcM ↦ ?_⟩
    have hcE : c ∈ E := by
      by_contra hn
      exact disjoint_left.mp havoid ⟨hca, hn⟩ hcM
    exact (hfits.2.2 c hcE).trans (hfit.2.2 c hcE).symm

end TopologyByExample.Balogh
