/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.MillerComposants

/-!
# A Cantor family of distinct composants

In a second countable indecomposable continuum the composant equivalence relation
is a countable union of closed relations. A binary tree of open sets gives, at
level $n$, distinct nodes whose closures avoid the first $n$ relations.
Compactness then supplies a representative on each branch.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology TopologicalSpace Cardinal Function

namespace TopologyByExample.Swingle

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [PreconnectedSpace X] [Nontrivial X]

omit [PreconnectedSpace X] [Nontrivial X] in
private theorem closed_piece_relation (U : countableBasis X) :
    IsClosed {p : X × X | p.2 ∈ composantPiece p.1 U} := by
  let F : Set X := U.valᶜ
  have hF : IsClosed F := (isOpen_of_mem_countableBasis U.property).isClosed_compl
  let : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
  let D : Set (F × F) := {p | ConnectedComponents.mk p.1 = ConnectedComponents.mk p.2}
  have hD : IsClosed D := isClosed_eq (ConnectedComponents.continuous_coe.comp continuous_fst)
    (ConnectedComponents.continuous_coe.comp continuous_snd)
  let f : F × F → X × X := Prod.map Subtype.val Subtype.val
  have he : f '' D = {p : X × X | p.2 ∈ composantPiece p.1 U} := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨a, b⟩, hab, heq⟩
      change ((a : X), (b : X)) = (x, y) at heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      change (b : X) ∈ connectedComponentIn F a.val
      rw [connectedComponentIn_eq_image a.property]
      exact ⟨b, (ConnectedComponents.coe_eq_coe.mp hab) ▸ mem_connectedComponent, rfl⟩
    · intro hy
      change y ∈ connectedComponentIn F x at hy
      have hx : x ∈ F := by
        by_contra hn
        simp [connectedComponentIn_eq_empty hn] at hy
      rw [connectedComponentIn_eq_image hx] at hy
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨(⟨x, hx⟩, b), ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq hb), rfl⟩
  rw [← he]
  exact (hD.isCompact.image (continuous_subtype_val.prodMap continuous_subtype_val)).isClosed

private structure Region (X : Type) [TopologicalSpace X] where
  val : Set X
  opened : IsOpen val
  inhabited : val.Nonempty

private def Region.shrink (u : Region X) : Region X :=
  let h := isCompact_singleton.exists_isOpen_closure_subset
    (u.opened.mem_nhdsSet.mpr (singleton_subset_iff.mpr u.inhabited.choose_spec))
  ⟨h.choose, h.choose_spec.1, ⟨_, h.choose_spec.2.1 (mem_singleton u.inhabited.choose)⟩⟩

omit [SecondCountableTopology X] [PreconnectedSpace X] [Nontrivial X] in
private theorem Region.closure_shrink (u : Region X) : closure u.shrink.val ⊆ u.val := by
  exact (isCompact_singleton.exists_isOpen_closure_subset
    (u.opened.mem_nhdsSet.mpr (singleton_subset_iff.mpr u.inhabited.choose_spec))).choose_spec.2.2

omit [Nontrivial X] in
private theorem refine_pairs (hX : IndecomposableSpace X) {ι : Type} [Finite ι]
    (R : Set (X × X)) (hRc : IsClosed R) (hR : ∀ p ∈ R, p.2 ∈ composant p.1)
    (u : ι → Region X) :
    ∃ v : ι → Region X, (∀ i, closure (v i).val ⊆ (u i).val) ∧
      ∀ i j, i ≠ j → ∀ x ∈ closure (v i).val, ∀ y ∈ closure (v j).val, (x, y) ∉ R := by
  classical
  let := Fintype.ofFinite ι
  let pairs := {p : ι × ι // p.1 ≠ p.2}
  have step (s : Finset pairs) : ∃ w : ι → Region X, (∀ i, (w i).val ⊆ (u i).val) ∧
      ∀ p ∈ s, ∀ x ∈ (w p.val.1).val, ∀ y ∈ (w p.val.2).val, (x, y) ∉ R := by
    induction s using Finset.induction_on with
    | empty => exact ⟨u, fun _ ↦ Subset.rfl, by simp⟩
    | @insert p s _ ih =>
      obtain ⟨w, hwu, hs⟩ := ih
      let i := p.val.1
      let j := p.val.2
      have hij : i ≠ j := p.property
      obtain ⟨x, hx⟩ := (w i).inhabited
      obtain ⟨y, hy, hyx⟩ := hX.exists_new_composant (countable_singleton x)
        (w j).opened (w j).inhabited
      have hp : (x, y) ∈ Rᶜ := fun hr ↦ hyx x (mem_singleton _) (hR _ hr)
      obtain ⟨A, B, hA, hB, hxA, hyB, hAB⟩ := isOpen_prod_iff.mp hRc.isOpen_compl x y hp
      let w' (k : ι) : Region X := if k = i then
        ⟨(w i).val ∩ A, (w i).opened.inter hA, x, hx, hxA⟩ else if k = j then
        ⟨(w j).val ∩ B, (w j).opened.inter hB, y, hy, hyB⟩ else w k
      have hw' (k) : (w' k).val ⊆ (w k).val := by
        by_cases h : k = i
        · subst k; simp [w']
        by_cases h' : k = j
        · subst k; simp [w', h]
        simp [w', h, h']
      refine ⟨w', fun k ↦ (hw' k).trans (hwu k), ?_⟩
      intro q hq a ha b hb
      rcases Finset.mem_insert.mp hq with rfl | hq
      · apply hAB
        exact ⟨(show a ∈ (w i).val ∩ A from by simpa [w', i] using ha).2,
          (show b ∈ (w j).val ∩ B from by simpa [w', j, Ne.symm hij] using hb).2⟩
      · exact hs q hq a (hw' _ ha) b (hw' _ hb)
  obtain ⟨w, hw, hs⟩ := step Finset.univ
  exact ⟨fun i ↦ (w i).shrink, fun i ↦ (w i).closure_shrink.trans (hw i),
    fun i j hij x hx y hy ↦ hs ⟨(i, j), hij⟩ (Finset.mem_univ _) x
      ((w i).closure_shrink hx) y ((w j).closure_shrink hy)⟩

private abbrev Node (n : ℕ) := Fin n → Bool

private def relations (e : ℕ → countableBasis X) (n : ℕ) : Set (X × X) :=
  ⋃ k ∈ Finset.range (n + 1), {p | p.2 ∈ composantPiece p.1 (e k)}

omit [Nontrivial X] in
private theorem level_step (hX : IndecomposableSpace X) (e : ℕ → countableBasis X) (n : ℕ)
    (u : Node n → Region X) :
    ∃ v : Node (n + 1) → Region X,
      (∀ i, closure (v i).val ⊆ (u (i ∘ Fin.castSucc)).val) ∧
      ∀ i j, i ≠ j → ∀ x ∈ closure (v i).val, ∀ y ∈ closure (v j).val,
        (x, y) ∉ relations e n := by
  apply refine_pairs hX (relations e n)
  · exact isClosed_biUnion_finset fun i _ ↦ closed_piece_relation (e i)
  · intro p hp
    obtain ⟨k, hk⟩ := mem_iUnion.mp hp
    obtain ⟨_, hk⟩ := mem_iUnion.mp hk
    rw [composant_eq_iUnion]
    exact mem_iUnion.mpr ⟨e k, hk⟩

private def level (hX : IndecomposableSpace X) (e : ℕ → countableBasis X) :
    (n : ℕ) → Node n → Region X
  | 0 => fun _ ↦ ⟨univ, isOpen_univ, univ_nonempty⟩
  | n + 1 => (level_step hX e n (level hX e n)).choose

private def res (b : ℕ → Bool) (n : ℕ) : Node n := fun i ↦ b i

private def branch (hX : IndecomposableSpace X) (e : ℕ → countableBasis X) (b : ℕ → Bool) :
    Set X := ⋂ n, closure (level hX e n (res b n)).val

private theorem branch_nonempty (hX : IndecomposableSpace X) (e : ℕ → countableBasis X)
    (b : ℕ → Bool) : (branch hX e b).Nonempty := by
  apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
  · intro n
    exact ((level_step hX e n (level hX e n)).choose_spec.1 (res b (n + 1))).trans subset_closure
  · exact fun n ↦ (level hX e n (res b n)).inhabited.mono subset_closure
  · exact isClosed_closure.isCompact
  · exact fun _ ↦ isClosed_closure

/-- A second countable nondegenerate indecomposable continuum has at least continuum many
distinct composants. -/
theorem continuum_le_composants (hX : IndecomposableSpace X) : 𝔠 ≤ #hX.Composants := by
  classical
  have basis_ne : Nonempty (countableBasis X) := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    obtain ⟨U, hU, _, _⟩ := (isBasis_countableBasis X).mem_nhds_iff.mp
      (Filter.univ_mem : Set.univ ∈ 𝓝 x)
    exact ⟨⟨U, hU⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (countableBasis X)
  let bpoint (b : ℕ → Bool) : X := (branch_nonempty hX e b).choose
  let f (b : ℕ → Bool) : hX.Composants := Quotient.mk _ (bpoint b)
  have hinj : Injective f := by
    intro b c hbc
    by_contra hne
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
    have hm : bpoint c ∈ composant (bpoint b) := Quotient.exact hbc
    rw [composant_eq_iUnion] at hm
    obtain ⟨U, hU⟩ := mem_iUnion.mp hm
    obtain ⟨i, rfl⟩ := he U
    let n := max k i
    have hn : res b (n + 1) ≠ res c (n + 1) := by
      intro heq
      exact hk (congrFun heq ⟨k, Nat.lt_succ_of_le (le_max_left _ _)⟩)
    have hb (a : ℕ → Bool) : bpoint a ∈ closure (level hX e (n + 1) (res a (n + 1))).val :=
      mem_iInter.mp (branch_nonempty hX e a).choose_spec (n + 1)
    apply (level_step hX e n (level hX e n)).choose_spec.2 _ _ hn _ (hb b) _ (hb c)
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (le_max_right _ _)), hU⟩⟩
  simpa using Cardinal.mk_le_of_injective hinj

end TopologyByExample.Swingle
