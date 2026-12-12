/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.ClopenPatterns
public import Mathlib.Topology.Separation.Basic

/-!
# The countable clopen extension step

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Topology TopologicalSpace
namespace TopologyByExample.ClopenPatterns

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Separation of disjoint countable unions of clopen sets by one clopen set. -/
def CountableSeparation (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ A B : ℕ → Clopens X,
    Disjoint (⋃ n, (A n : Set X)) (⋃ n, (B n : Set X)) →
    ∃ C : Clopens X, (⋃ n, (A n : Set X)) ⊆ C ∧ (⋃ n, (B n : Set X)) ⊆ (C : Set X)ᶜ

/-- Every nonempty G-delta has infinite interior. -/
def InfiniteGdeltaInterior (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ s : Set X, IsGδ s → s.Nonempty → (interior s).Infinite

/-- Countable separation applies to any inhabited countable index type. -/
theorem CountableSeparation.indexed (h : CountableSeparation X)
    [Countable ι] [Nonempty ι] (A B : ι → Clopens X)
    (hd : Disjoint (⋃ i, (A i : Set X)) (⋃ i, (B i : Set X))) :
    ∃ C : Clopens X, (⋃ i, (A i : Set X)) ⊆ C ∧ (⋃ i, (B i : Set X)) ⊆ (C : Set X)ᶜ := by
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  have ha : (⋃ n, (A (e n) : Set X)) = ⋃ i, (A i : Set X) := he.iUnion_comp (fun i ↦ (A i : Set X))
  have hb : (⋃ n, (B (e n) : Set X)) = ⋃ i, (B i : Set X) := he.iUnion_comp (fun i ↦ (B i : Set X))
  obtain ⟨C, hc, hd⟩ := h (A ∘ e) (B ∘ e) (by simpa only [Function.comp_apply, ha, hb] using hd)
  exact ⟨C, by simpa only [Function.comp_apply, ha] using hc,
    by simpa only [Function.comp_apply, hb] using hd⟩

/-- Infinite interior contains two disjoint nonempty clopen sets. -/
theorem exists_two_clopens [ZeroDimensionalSpace X] [T1Space X]
    {s : Set X} (hs : (interior s).Infinite) :
    ∃ D E : Clopens X, (D : Set X).Nonempty ∧ (E : Set X).Nonempty ∧
      Disjoint (D : Set X) E ∧ (D : Set X) ⊆ s ∧ (E : Set X) ⊆ s := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hs.nontrivial
  obtain ⟨D, hD, hxD, hDs⟩ := exists_isClopen_mem_of_isOpen
    (isOpen_interior.inter (isClosed_singleton (x := y)).isOpen_compl) ⟨hx, hxy⟩
  have hyD : y ∉ D := fun h ↦ (hDs h).2 rfl
  obtain ⟨E, hE, hyE, hEs⟩ := exists_isClopen_mem_of_isOpen
    (isOpen_interior.inter hD.compl.isOpen) ⟨hy, hyD⟩
  refine ⟨⟨D, hD⟩, ⟨E, hE⟩, ⟨x, hxD⟩, ⟨y, hyE⟩,
    disjoint_left.mpr (fun z hz hze ↦ (hEs hze).2 hz), ?_, ?_⟩
  · exact fun _ hz ↦ interior_subset (hDs hz).1
  · exact fun _ hz ↦ interior_subset (hEs hz).1

/-- Simultaneously split the interiors of all nonempty countable signature fibres.
Different fibres are disjoint, so all left choices avoid all right choices. -/
theorem exists_fibre_splitting [ZeroDimensionalSpace X] [T1Space X] [Countable ι]
    (hG : InfiniteGdeltaInterior X) (A : ι → Clopens X) :
    ∃ D E : (ι → Bool) → Clopens X,
      (∀ t, (D t : Set X) ⊆ fibre A t ∧ (E t : Set X) ⊆ fibre A t) ∧
      (∀ t, (fibre A t).Nonempty → (D t : Set X).Nonempty ∧ (E t : Set X).Nonempty) ∧
      ∀ t u, Disjoint (D t : Set X) (E u) := by
  classical
  have hex (t : ι → Bool) : ∃ D E : Clopens X,
      (D : Set X) ⊆ fibre A t ∧ (E : Set X) ⊆ fibre A t ∧
      ((fibre A t).Nonempty → (D : Set X).Nonempty ∧ (E : Set X).Nonempty) ∧
      Disjoint (D : Set X) E := by
    by_cases ht : (fibre A t).Nonempty
    · obtain ⟨D, E, hD, hE, hd, hDt, hEt⟩ :=
        exists_two_clopens (hG _ (isGδ_fibre A t) ht)
      exact ⟨D, E, hDt, hEt, fun _ ↦ ⟨hD, hE⟩, hd⟩
    · exact ⟨⊥, ⊥, empty_subset _, empty_subset _, fun h ↦ (ht h).elim, disjoint_bot_left⟩
  choose D E hD hE hn hd using hex
  refine ⟨D, E, fun t ↦ ⟨hD t, hE t⟩, hn, ?_⟩
  intro t u
  by_cases htu : t = u
  · subst u; exact hd t
  · apply disjoint_left.mpr
    intro x hx hy
    exact htu ((hD t hx).symm.trans (hE u hy))

/-- A clopen set can be added to one side of a countable pattern equivalence,
preserving exactly which old finite patterns meet it and its complement. -/
theorem exists_matching_clopen [CompactSpace Y] [ZeroDimensionalSpace Y] [T1Space Y]
    [Countable ι] (hS : CountableSeparation Y) (hG : InfiniteGdeltaInterior Y)
    {A : ι → Clopens X} {B : ι → Clopens Y} (h : SamePatterns A B) (U : Clopens X) :
    ∃ V : Clopens Y, ∀ s : Finset (ι × Bool),
      ((cell A s ∩ (U : Set X)).Nonempty ↔ (cell B s ∩ (V : Set Y)).Nonempty) ∧
      ((cell A s ∩ (U : Set X)ᶜ).Nonempty ↔ (cell B s ∩ (V : Set Y)ᶜ).Nonempty) := by
  classical
  obtain ⟨D, E, hDE, hne, hdis⟩ := exists_fibre_splitting hG B
  let pos (s : Finset (ι × Bool)) : Prop := (cell A s ∩ (U : Set X)).Nonempty
  let neg (s : Finset (ι × Bool)) : Prop := (cell A s ∩ (U : Set X)ᶜ).Nonempty
  let lw (s : Finset (ι × Bool)) : Clopens Y :=
    if hs : pos s then D (signature A hs.choose) else ⊥
  let rw (s : Finset (ι × Bool)) : Clopens Y :=
    if hs : neg s then E (signature A hs.choose) else ⊥
  let lf (s : Finset (ι × Bool)) : Clopens Y :=
    if neg s then ⊥ else ⟨cell B s, isClopen_cell B s⟩
  let rf (s : Finset (ι × Bool)) : Clopens Y :=
    if pos s then ⊥ else ⟨cell B s, isClopen_cell B s⟩
  have hlw (s) : (lw s : Set Y) ⊆ cell B s := by
    dsimp [lw]
    split_ifs with hs
    · intro y hy
      exact (mem_cell_of_signature_eq (hDE _ |>.1 hy) s).mpr hs.choose_spec.1
    · exact empty_subset _
  have hrw (s) : (rw s : Set Y) ⊆ cell B s := by
    dsimp [rw]
    split_ifs with hs
    · intro y hy
      exact (mem_cell_of_signature_eq (hDE _ |>.2 hy) s).mpr hs.choose_spec.1
    · exact empty_subset _
  have hlwn (s) (hs : pos s) : (lw s : Set Y).Nonempty := by
    dsimp [lw]; rw [dite_eq_left hs]
    exact (hne _ (h.exists_signature hs.choose)).1
  have hrwn (s) (hs : neg s) : (rw s : Set Y).Nonempty := by
    dsimp [rw]; rw [dite_eq_left hs]
    exact (hne _ (h.exists_signature hs.choose)).2
  have hff (s t) : Disjoint (lf s : Set Y) (rf t) := by
    by_cases hn : neg s
    · simp [lf, hn]
    by_cases hp : pos t
    · simp [rf, hp]
    simp only [lf, ite_eq_right hn, rf, ite_eq_right hp, Clopens.coe_mk]
    apply disjoint_left.mpr
    intro y hy ht
    have hy' : y ∈ cell B (s ∪ t) := (cell_union B s t).symm ▸ ⟨hy, ht⟩
    obtain ⟨x, hx⟩ := (h (s ∪ t)).mpr ⟨y, hy'⟩
    have hxs : x ∈ cell A s := ((cell_union A s t) ▸ hx).1
    have hxt : x ∈ cell A t := ((cell_union A s t) ▸ hx).2
    by_cases hxu : x ∈ U
    · exact hp ⟨x, hxt, hxu⟩
    · exact hn ⟨x, hxs, hxu⟩
  have hfw (s t) : Disjoint (lf s : Set Y) (rw t) := by
    by_cases hn : neg s
    · simp [lf, hn]
    by_cases ht : neg t
    · simp only [lf, ite_eq_right hn, rw, dite_eq_left ht, Clopens.coe_mk]
      apply disjoint_left.mpr
      intro y hy hyt
      have hx := (mem_cell_of_signature_eq (hDE _ |>.2 hyt) s).mp hy
      exact hn ⟨ht.choose, hx, ht.choose_spec.2⟩
    · simp [rw, ht]
  have hwf (s t) : Disjoint (lw s : Set Y) (rf t) := by
    by_cases hs : pos s
    · by_cases hp : pos t
      · simp [rf, hp]
      · simp only [lw, dite_eq_left hs, rf, ite_eq_right hp, Clopens.coe_mk]
        apply disjoint_left.mpr
        intro y hy hyt
        have hx := (mem_cell_of_signature_eq (hDE _ |>.1 hy) t).mp hyt
        exact hp ⟨hs.choose, hx, hs.choose_spec.2⟩
    · simp [lw, hs]
  have hww (s t) : Disjoint (lw s : Set Y) (rw t) := by
    dsimp [lw, rw]
    split_ifs
    · exact hdis _ _
    · exact disjoint_bot_right
    · exact disjoint_bot_left
    · exact disjoint_bot_left
  let L (s) : Clopens Y := lf s ⊔ lw s
  let R (s) : Clopens Y := rf s ⊔ rw s
  have hd : Disjoint (⋃ s, (L s : Set Y)) (⋃ t, (R t : Set Y)) := by
    apply disjoint_iUnion_left.mpr
    intro s
    apply disjoint_iUnion_right.mpr
    intro t
    exact (disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hff s t, hfw s t⟩,
      disjoint_union_right.mpr ⟨hwf s t, hww s t⟩⟩)
  obtain ⟨V, hLV, hRV⟩ := hS.indexed L R hd
  have hLV' s : (L s : Set Y) ⊆ V := (subset_iUnion _ s).trans hLV
  have hRV' s : (R s : Set Y) ⊆ (V : Set Y)ᶜ := (subset_iUnion _ s).trans hRV
  refine ⟨V, fun s ↦ ⟨?_, ?_⟩⟩
  · constructor
    · intro hs
      obtain ⟨y, hy⟩ := hlwn s hs
      exact ⟨y, hlw s hy, hLV' s (Or.inr hy)⟩
    · rintro ⟨y, hy, hyv⟩
      by_contra hs
      have hyr : y ∈ (rf s : Set Y) := by
        simpa only [rf, pos, ite_eq_right hs, Clopens.coe_mk] using hy
      exact hRV' s (Or.inl hyr) hyv
  · constructor
    · intro hs
      obtain ⟨y, hy⟩ := hrwn s hs
      exact ⟨y, hrw s hy, hRV' s (Or.inr hy)⟩
    · rintro ⟨y, hy, hyv⟩
      by_contra hs
      have hyl : y ∈ (lf s : Set Y) := by
        simpa only [lf, neg, ite_eq_right hs, Clopens.coe_mk] using hy
      exact hyv (hLV' s (Or.inl hyl))

end TopologyByExample.ClopenPatterns
