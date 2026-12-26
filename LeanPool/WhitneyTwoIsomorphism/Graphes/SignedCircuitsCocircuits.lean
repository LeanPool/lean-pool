/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Fondations.IntegralConformalDecomposition
public import LeanPool.WhitneyTwoIsomorphism.Reseaux.Cuts
public import LeanPool.WhitneyTwoIsomorphism.Graphes.GraphicDeletion
public import LeanPool.WhitneyTwoIsomorphism.Graphes.GraphicForests
public import LeanPool.WhitneyTwoIsomorphism.Graphes.FundamentalIntegralBases

/-! # Signed Circuits Cocircuits -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

namespace Theorie.Reseaux

open Theorie
open scoped BigOperators Matrix

section Circuits

variable {V E : Type*} [DecidableEq E]

/-- Minimal nonforest of indexed edges. -/
def IsCircuit (G : Network V E) (C : Finset E) : Prop :=
  ¬ G.IsEdgeForest C ∧ ∀ S : Finset E, S ⊂ C → G.IsEdgeForest S

theorem D2_circuit_iff_minimal_dependent [Finite V] (G : Network V E) (C : Finset E) :
    IsCircuit G C ↔ ¬ G.IsEdgeIndependent C ∧
      ∀ S : Finset E, S ⊂ C → G.IsEdgeIndependent S := by
  let := Fintype.ofFinite V
  simp only [IsCircuit, G.isEdgeIndependent_iff_forest]

theorem D1_circuit_nonempty (G : Network V E) {C : Finset E}
    (hC : IsCircuit G C) : C.Nonempty := by
  by_contra h
  have he : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
  subst C
  exact hC.1 (fun e he => (Finset.notMem_empty e he).elim)

theorem D1_loop_circuit (G : Network V E) (e : E)
    (hl : G.tail e = G.head e) : IsCircuit G {e} := by
  refine ⟨?_, ?_⟩
  · intro h
    apply h e (Finset.mem_singleton_self e)
    rw [hl]
    exact Relation.ReflTransGen.refl
  · intro S hS
    have hc := Finset.card_lt_card hS
    rw [Finset.card_singleton] at hc
    have he : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst S
    intro f hf
    exact (Finset.notMem_empty f hf).elim

theorem D1_parallel_circuit [Finite V] (G : Network V E) (e f : E)
    (hne : f ≠ e) (hl : G.tail e ≠ G.head e)
    (hp : (G.tail f = G.tail e ∧ G.head f = G.head e) ∨
      (G.tail f = G.head e ∧ G.head f = G.tail e)) :
    IsCircuit G {e, f} := by
  let := Fintype.ofFinite V
  have hlf : G.tail f ≠ G.head f := by
    rcases hp with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · simpa only [ht, hh] using hl
    · simpa only [ht, hh] using Ne.symm hl
  refine ⟨?_, ?_⟩
  · intro h
    exact G.not_isEdgeIndependent_of_parallel
      (Finset.mem_insert_self e {f}) (Finset.mem_insert_of_mem (Finset.mem_singleton_self f))
      hne hp ((G.isEdgeIndependent_iff_forest _).mpr h)
  · intro S hS g hg hr
    have hc := Finset.card_lt_card hS
    have hcard : ({e, f} : Finset E).card = 2 := by simp [Ne.symm hne]
    rw [hcard] at hc
    have hz : (S.erase g).card = 0 := by
      rw [Finset.card_erase_of_mem hg]
      omega
    have he := Finset.card_eq_zero.mp hz
    rw [he, G.reaches_empty_iff] at hr
    have hm := Finset.mem_insert.mp (hS.le hg)
    rcases hm with rfl | hm
    · exact hl hr
    · have hgf := Finset.mem_singleton.mp hm
      subst g
      exact hlf hr

end Circuits

section Bonds

variable {V E : Type*} [Fintype E]

/-- A bond is an inclusion-minimal nonempty indexed edge cut. -/
def IsBond (G : Network V E) (B : Finset E) : Prop :=
  B.Nonempty ∧ (∃ S : Set V, G.cutEdges S = B) ∧
    ∀ S : Set V, (G.cutEdges S).Nonempty → G.cutEdges S ⊆ B → G.cutEdges S = B

/-- Integral gradient of the indicator of a vertex set. -/
noncomputable def signedCut (G : Network V E) (S : Set V) (e : E) : ℤ := by
  classical
  exact (if G.tail e ∈ S then 1 else 0) - (if G.head e ∈ S then 1 else 0)

omit [Fintype E] in theorem signedCut_values (G : Network V E) (S : Set V) (e : E) :
    signedCut G S e = -1 ∨ signedCut G S e = 0 ∨ signedCut G S e = 1 := by
  classical
  by_cases ht : G.tail e ∈ S <;> by_cases hh : G.head e ∈ S <;>
    norm_num [signedCut, ht, hh]

theorem signedCut_ne_zero_iff (G : Network V E) (S : Set V) (e : E) :
    signedCut G S e ≠ 0 ↔ e ∈ G.cutEdges S := by
  classical
  rw [G.mem_cutEdges]
  by_cases ht : G.tail e ∈ S <;> by_cases hh : G.head e ∈ S <;>
    norm_num [signedCut, ht, hh]

theorem D4_bond_signed_vector (G : Network V E) {B : Finset E}
    (hB : IsBond G B) :
    ∃ S : Set V, (∀ e, signedCut G S e ≠ 0 ↔ e ∈ B) ∧
      (∀ e, signedCut G S e = -1 ∨ signedCut G S e = 0 ∨ signedCut G S e = 1) := by
  obtain ⟨S, hS⟩ := hB.2.1
  exact ⟨S, fun e => by rw [← hS]; exact signedCut_ne_zero_iff G S e,
    signedCut_values G S⟩

end Bonds

section IntegralCuts

variable {V E : Type*} [Fintype V] [Fintype E]

omit [Fintype E] in theorem signedCut_mem_intCutLattice (G : Network V E) (S : Set V) :
    signedCut G S ∈ G.intCutLattice := by
  classical
  refine ⟨(fun v : V => if v ∈ S then (1 : ℤ) else 0), ?_⟩
  change (G.incidence ℤ)ᵀ *ᵥ (fun v : V => if v ∈ S then (1 : ℤ) else 0) = signedCut G S
  funext e
  rw [G.transpose_incidence_mulVec]
  rfl

theorem D4_bond_integral_vector (G : Network V E) {B : Finset E}
    (hB : IsBond G B) :
    ∃ x : E → ℤ, x ∈ G.intCutLattice ∧ x ≠ 0 ∧
      (∀ e, x e ≠ 0 ↔ e ∈ B) ∧
      (∀ e, x e = -1 ∨ x e = 0 ∨ x e = 1) := by
  obtain ⟨S, hs, hv⟩ := D4_bond_signed_vector G hB
  refine ⟨signedCut G S, signedCut_mem_intCutLattice G S, ?_, hs, hv⟩
  obtain ⟨e, he⟩ := hB.1
  intro hz
  exact (hs e).mpr he (congrFun hz e)

end IntegralCuts

section CutExtraction

variable {V E : Type*} [Fintype V]

theorem intCut_exists_potential (G : Network V E) (x : E → ℤ)
    (hx : x ∈ G.intCutLattice) :
    ∃ p : V → ℤ, ∀ e, x e = p (G.tail e) - p (G.head e) := by
  obtain ⟨p, hp⟩ := hx
  refine ⟨p, fun e => ?_⟩
  have he := congrFun hp e
  change ((G.incidence ℤ)ᵀ *ᵥ p) e = x e at he
  rw [G.transpose_incidence_mulVec] at he
  exact he.symm

omit [Fintype V] in theorem signedCut_threshold_conformal (G : Network V E) (p : V → ℤ)
    (k : ℤ) (e : E) :
    (signedCut G {v | k ≤ p v} e = 1 → 0 < p (G.tail e) - p (G.head e)) ∧
    (signedCut G {v | k ≤ p v} e = -1 → p (G.tail e) - p (G.head e) < 0) := by
  classical
  by_cases ht : k ≤ p (G.tail e) <;> by_cases hh : k ≤ p (G.head e) <;>
    simp [signedCut, ht, hh] <;> omega

theorem intCut_exists_conformal_cut (G : Network V E) (x : E → ℤ)
    (hx : x ∈ G.intCutLattice) (hn : x ≠ 0) :
    ∃ S : Set V, signedCut G S ≠ 0 ∧
      ∀ e, (signedCut G S e = 1 → 0 < x e) ∧
        (signedCut G S e = -1 → x e < 0) := by
  classical
  obtain ⟨p, hp⟩ := intCut_exists_potential G x hx
  have hex : ∃ e, x e ≠ 0 := by
    by_contra h
    push Not at h
    exact hn (funext h)
  obtain ⟨e, he⟩ := hex
  have hne : p (G.tail e) ≠ p (G.head e) := by
    intro h
    exact he (by rw [hp, h, sub_self])
  let k := max (p (G.tail e)) (p (G.head e))
  refine ⟨{v | k ≤ p v}, ?_, ?_⟩
  · intro hz
    have h := congrFun hz e
    change signedCut G {v | k ≤ p v} e = 0 at h
    rcases lt_or_gt_of_ne hne with hl | hl
    · simp [k, max_eq_right (le_of_lt hl), signedCut, not_le.mpr hl] at h
    · simp [k, max_eq_left (le_of_lt hl), signedCut, not_le.mpr hl] at h
  · intro f
    rw [hp f]
    exact signedCut_threshold_conformal G p k f

end CutExtraction

section CutSymmetricDifference

variable {V E : Type*} [Fintype E]

theorem cutEdges_symmDiff (G : Network V E) (S T : Set V) (e : E) :
    e ∈ G.cutEdges ((S \ T) ∪ (T \ S)) ↔
      ¬ (e ∈ G.cutEdges S ↔ e ∈ G.cutEdges T) := by
  classical
  simp only [G.mem_cutEdges, Set.mem_union, Set.mem_sdiff]
  by_cases hs : G.tail e ∈ S <;> by_cases ht : G.head e ∈ S <;>
    by_cases hu : G.tail e ∈ T <;> by_cases hv : G.head e ∈ T <;>
    simp [hs, ht, hu, hv]

theorem cutEdges_symmDiff_of_subset [DecidableEq E] (G : Network V E) (S T : Set V)
    (h : G.cutEdges T ⊆ G.cutEdges S) :
    G.cutEdges ((S \ T) ∪ (T \ S)) = G.cutEdges S \ G.cutEdges T := by
  classical
  ext e
  rw [cutEdges_symmDiff, Finset.mem_sdiff]
  constructor
  · intro hn
    by_cases ht : e ∈ G.cutEdges T
    · exact False.elim (hn ⟨fun _ => ht, fun _ => h ht⟩)
    · refine ⟨?_, ht⟩
      by_contra hs
      exact hn ⟨fun he => False.elim (hs he), fun he => False.elim (ht he)⟩
  · rintro ⟨hs, ht⟩ he
    exact ht (he.mp hs)

end CutSymmetricDifference

section BondMinimality

variable {V E : Type*} [Fintype V] [Fintype E]

theorem intCut_exists_cut_support_subset (G : Network V E)
    (x : E → ℤ) (hx : x ∈ G.intCutLattice) (hn : x ≠ 0) :
    ∃ S : Set V, (G.cutEdges S).Nonempty ∧
      ∀ e ∈ G.cutEdges S, x e ≠ 0 := by
  obtain ⟨S, hs, hc⟩ := intCut_exists_conformal_cut G x hx hn
  refine ⟨S, ?_, ?_⟩
  · by_contra h
    apply hs
    funext e
    exact not_not.mp (fun he => h ⟨e, (signedCut_ne_zero_iff G S e).mp he⟩)
  · intro e he
    have hnz := (signedCut_ne_zero_iff G S e).mpr he
    rcases signedCut_values G S e with hm | hz | hp
    · exact ne_of_lt ((hc e).2 hm)
    · exact False.elim (hnz hz)
    · exact ne_of_gt ((hc e).1 hp)

theorem D4_bond_support_minimal (G : Network V E) {B : Finset E}
    (hB : IsBond G B) (x : E → ℤ) (hx : x ∈ G.intCutLattice)
    (hn : x ≠ 0) (hs : ∀ e, x e ≠ 0 → e ∈ B) :
    ∀ e, x e ≠ 0 ↔ e ∈ B := by
  obtain ⟨S, hne, hsub⟩ := intCut_exists_cut_support_subset G x hx hn
  have heq := hB.2.2 S hne (fun e he => hs e (hsub e he))
  intro e
  exact ⟨hs e, fun he => hsub e (by rw [heq]; exact he)⟩

theorem D4_bond_iff_minimal_integral_support (G : Network V E)
    (B : Finset E) :
    IsBond G B ↔
      (∃ x : E → ℤ, x ∈ G.intCutLattice ∧ x ≠ 0 ∧
        (∀ e, x e ≠ 0 ↔ e ∈ B)) ∧
      (∀ y : E → ℤ, y ∈ G.intCutLattice → y ≠ 0 →
        (∀ e, y e ≠ 0 → e ∈ B) → (∀ e, y e ≠ 0 ↔ e ∈ B)) := by
  constructor
  · intro hB
    obtain ⟨x, hx, hn, hs, _⟩ := D4_bond_integral_vector G hB
    exact ⟨⟨x, hx, hn, hs⟩, fun y hy hny hsy => D4_bond_support_minimal G hB y hy hny hsy⟩
  · rintro ⟨⟨x, hx, hn, hs⟩, hm⟩
    obtain ⟨S, hne, hsub⟩ := intCut_exists_cut_support_subset G x hx hn
    have haux : ∀ T : Set V, (G.cutEdges T).Nonempty → G.cutEdges T ⊆ B → G.cutEdges T = B := by
      intro T ht htb
      have hz : signedCut G T ≠ 0 := by
        obtain ⟨e, he⟩ := ht
        intro h
        exact (signedCut_ne_zero_iff G T e).mpr he (congrFun h e)
      have heq := hm (signedCut G T) (signedCut_mem_intCutLattice G T) hz
        (fun e he => htb ((signedCut_ne_zero_iff G T e).mp he))
      ext e
      exact (signedCut_ne_zero_iff G T e).symm.trans (heq e)
    have hS := haux S hne (fun e he => (hs e).mp (hsub e he))
    exact ⟨hS ▸ hne, ⟨S, hS⟩, haux⟩

end BondMinimality

section ConformalCutPartition

variable {V E : Type*} [Fintype E]

omit [Fintype E] in
theorem signedCut_partition (G : Network V E) (S T : Set V)
    (e : E) :
    signedCut G S e = signedCut G (S ∩ T) e + signedCut G (S \ T) e := by
  classical
  by_cases hs : G.tail e ∈ S <;> by_cases ht : G.head e ∈ S <;>
    by_cases hu : G.tail e ∈ T <;> by_cases hv : G.head e ∈ T <;>
    simp [signedCut, hs, ht, hu, hv]

theorem signedCut_partition_conformal (G : Network V E) (S T : Set V)
    (h : G.cutEdges T ⊆ G.cutEdges S) (e : E) :
    (signedCut G (S ∩ T) e = 0 ∨ signedCut G (S ∩ T) e = signedCut G S e) ∧
    (signedCut G (S \ T) e = 0 ∨ signedCut G (S \ T) e = signedCut G S e) := by
  classical
  have he := @h e
  simp only [G.mem_cutEdges] at he
  by_cases hs : G.tail e ∈ S <;> by_cases ht : G.head e ∈ S <;>
    by_cases hu : G.tail e ∈ T <;> by_cases hv : G.head e ∈ T <;>
    simp_all [signedCut]

end ConformalCutPartition

section CutPartitionSupport

variable {V E : Type*} [Fintype E] [DecidableEq E]

theorem cutEdges_partition_union (G : Network V E) (S T : Set V)
    (h : G.cutEdges T ⊆ G.cutEdges S) :
    G.cutEdges (S ∩ T) ∪ G.cutEdges (S \ T) = G.cutEdges S := by
  ext e
  rw [Finset.mem_union, ← signedCut_ne_zero_iff, ← signedCut_ne_zero_iff,
    ← signedCut_ne_zero_iff]
  have hp := signedCut_partition G S T e
  obtain ⟨ha, hb⟩ := signedCut_partition_conformal G S T h e
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> omega

omit [DecidableEq E] in theorem cutEdges_partition_disjoint (G : Network V E) (S T : Set V)
    (h : G.cutEdges T ⊆ G.cutEdges S) :
    Disjoint (G.cutEdges (S ∩ T)) (G.cutEdges (S \ T)) := by
  rw [Finset.disjoint_left]
  intro e ha hb
  have hna := (signedCut_ne_zero_iff G (S ∩ T) e).mpr ha
  have hnb := (signedCut_ne_zero_iff G (S \ T) e).mpr hb
  have hp := signedCut_partition G S T e
  obtain ⟨hpa, hpb⟩ := signedCut_partition_conformal G S T h e
  rcases hpa with hpa | hpa <;> rcases hpb with hpb | hpb <;> omega

omit [DecidableEq E] in
private theorem cutEdges_partition_card_lt (G : Network V E) (S T : Set V)
    (h : G.cutEdges T ⊆ G.cutEdges S)
    (ha : (G.cutEdges (S ∩ T)).Nonempty)
    (hb : (G.cutEdges (S \ T)).Nonempty) :
    (G.cutEdges (S ∩ T)).card < (G.cutEdges S).card ∧
    (G.cutEdges (S \ T)).card < (G.cutEdges S).card := by
  classical
  have hc := Finset.card_union_of_disjoint (cutEdges_partition_disjoint G S T h)
  rw [cutEdges_partition_union G S T h] at hc
  have hpa := Finset.card_pos.mpr ha
  have hpb := Finset.card_pos.mpr hb
  omega

end CutPartitionSupport

section StrictCutPartition

variable {V E : Type*} [Fintype E]

omit [Fintype E] in theorem signedCut_compl (G : Network V E) (S : Set V) (e : E) :
    signedCut G Sᶜ e = -signedCut G S e := by
  classical
  by_cases ht : G.tail e ∈ S <;> by_cases hh : G.head e ∈ S <;>
    norm_num [signedCut, ht, hh]

theorem cutEdges_compl (G : Network V E) (S : Set V) :
    G.cutEdges Sᶜ = G.cutEdges S := by
  ext e
  simp only [← signedCut_ne_zero_iff, signedCut_compl, neg_ne_zero]

private theorem crossing_crossing (a b c d : Prop) (h₁ : ¬ (a ↔ b)) (h₂ : ¬ (c ↔ d)) :
    (¬ ((a ∧ c) ↔ (b ∧ d)) ∧ ¬ ((¬ a ∧ ¬ c) ↔ (¬ b ∧ ¬ d))) ∨
    (¬ ((a ∧ ¬ c) ↔ (b ∧ ¬ d)) ∧ ¬ ((¬ a ∧ c) ↔ (¬ b ∧ d))) := by
  classical
  tauto

private theorem crossing_noncrossing (a b c d : Prop) (h₁ : ¬ (a ↔ b)) (h₂ : ¬ ¬ (c ↔ d)) :
    (¬ ((a ∧ c) ↔ (b ∧ d)) ∧ ¬ ((¬ a ∧ c) ↔ (¬ b ∧ d))) ∨
    (¬ ((a ∧ ¬ c) ↔ (b ∧ ¬ d)) ∧ ¬ ((¬ a ∧ ¬ c) ↔ (¬ b ∧ ¬ d))) := by
  classical
  tauto

theorem cutEdges_strict_partition (G : Network V E) (S T : Set V)
    (h : G.cutEdges T ⊂ G.cutEdges S) (hne : (G.cutEdges T).Nonempty) :
    ((G.cutEdges (S ∩ T)).Nonempty ∧ (G.cutEdges (S \ T)).Nonempty) ∨
    ((G.cutEdges (Sᶜ ∩ T)).Nonempty ∧ (G.cutEdges (Sᶜ \ T)).Nonempty) := by
  classical
  obtain ⟨e, he⟩ := hne
  have hes := h.le he
  obtain ⟨f, hfs, hft⟩ : ∃ f, f ∈ G.cutEdges S ∧ f ∉ G.cutEdges T := by
    by_contra hn
    apply h.not_ge
    intro f hf
    by_contra hf2
    exact hn ⟨f, hf, hf2⟩
  rw [G.mem_cutEdges] at he hes hfs hft
  have he1 : e ∈ G.cutEdges (S ∩ T) ∧ e ∈ G.cutEdges (Sᶜ \ T) ∨ e ∈ G.cutEdges (S \ T)
      ∧ e ∈ G.cutEdges (Sᶜ ∩ T) := by
    simp only [G.mem_cutEdges, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_compl_iff]
    exact crossing_crossing _ _ _ _ hes he
  have hf1 : f ∈ G.cutEdges (S ∩ T) ∧ f ∈ G.cutEdges (Sᶜ ∩ T) ∨ f ∈ G.cutEdges (S \ T)
      ∧ f ∈ G.cutEdges (Sᶜ \ T) := by
    simp only [G.mem_cutEdges, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_compl_iff]
    exact crossing_noncrossing _ _ _ _ hfs hft
  rcases he1 with ⟨hea, heb⟩ | ⟨hea, heb⟩ <;> rcases hf1 with ⟨hfa, hfb⟩ | ⟨hfa, hfb⟩
  · exact Or.inr ⟨⟨f, hfb⟩, ⟨e, heb⟩⟩
  · exact Or.inl ⟨⟨e, hea⟩, ⟨f, hfa⟩⟩
  · exact Or.inl ⟨⟨f, hfa⟩, ⟨e, hea⟩⟩
  · exact Or.inr ⟨⟨e, heb⟩, ⟨f, hfb⟩⟩

end StrictCutPartition

section ConformalBondExtraction

variable {V E : Type*} [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
theorem signedCut_exists_conformal_bond (G : Network V E) (S : Set V)
    (hs : (G.cutEdges S).Nonempty) :
    ∃ T : Set V, IsBond G (G.cutEdges T) ∧
      ∀ e, signedCut G T e = 0 ∨ signedCut G T e = signedCut G S e := by
  classical
  let P := fun n : ℕ => ∀ A : Set V, (G.cutEdges A).card = n →
    (G.cutEdges A).Nonempty → ∃ T : Set V, IsBond G (G.cutEdges T) ∧
      ∀ e, signedCut G T e = 0 ∨ signedCut G T e = signedCut G A e
  have hall : ∀ n, P n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro A hn ha
      by_cases hb : IsBond G (G.cutEdges A)
      · exact ⟨A, hb, fun e => Or.inr rfl⟩
      have hex : ∃ U : Set V, (G.cutEdges U).Nonempty ∧ G.cutEdges U ⊂ G.cutEdges A := by
        by_contra h
        apply hb
        refine ⟨ha, ⟨A, rfl⟩, ?_⟩
        intro U hu hsub
        by_contra hne
        exact h ⟨U, hu, Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩⟩
      obtain ⟨U, hu, hsub⟩ := hex
      rcases cutEdges_strict_partition G A U hsub hu with hp | hp
      · have hc := (cutEdges_partition_card_lt G A U hsub.le hp.1 hp.2).1
        rw [hn] at hc
        obtain ⟨T, ht, hconf⟩ := ih _ hc (A ∩ U) rfl hp.1
        refine ⟨T, ht, fun e => ?_⟩
        rcases hconf e with hz | he
        · exact Or.inl hz
        · rw [he]
          exact (signedCut_partition_conformal G A U hsub.le e).1
      · have hsubc : G.cutEdges U ⊆ G.cutEdges Aᶜ := by
          rw [cutEdges_compl]
          exact hsub.le
        have hc := (cutEdges_partition_card_lt G Aᶜ U hsubc hp.1 hp.2).1
        rw [cutEdges_compl, hn] at hc
        obtain ⟨T, ht, hconf⟩ := ih _ hc (Aᶜ ∩ U) rfl hp.1
        refine ⟨Tᶜ, ?_, fun e => ?_⟩
        · rw [cutEdges_compl]
          exact ht
        · rw [signedCut_compl]
          rcases hconf e with hz | he
          · exact Or.inl (by rw [hz, neg_zero])
          · rw [he]
            rcases (signedCut_partition_conformal G Aᶜ U hsubc e).1 with hz | heq
            · exact Or.inl (by rw [hz, neg_zero])
            · exact Or.inr (by rw [heq, signedCut_compl, neg_neg])
  exact hall _ S rfl hs

end ConformalBondExtraction

section IntegralBondExtraction

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
theorem intCut_exists_conformal_bond (G : Network V E) (x : E → ℤ)
    (hx : x ∈ G.intCutLattice) (hn : x ≠ 0) :
    ∃ T : Set V, IsBond G (G.cutEdges T) ∧
      Conformal (signedCut G T) x := by
  classical
  obtain ⟨S, hs, hc⟩ := intCut_exists_conformal_cut G x hx hn
  have hne : (G.cutEdges S).Nonempty := by
    by_contra h
    apply hs
    funext e
    exact not_not.mp (fun he => h ⟨e, (signedCut_ne_zero_iff G S e).mp he⟩)
  obtain ⟨T, ht, hsub⟩ := signedCut_exists_conformal_bond G S hne
  refine ⟨T, ht, ?_⟩
  intro e
  obtain ⟨hp, hm⟩ := hc e
  rcases hsub e with hz | he
  · simp [hz]
  · rw [he]
    rcases signedCut_values G S e with hv | hv | hv <;> omega

end IntegralBondExtraction

section BondDecomposition

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- The signed cut associated with a bond. -/
def IsSignedBond (G : Network V E) (y : E → ℤ) : Prop :=
  ∃ S : Set V, IsBond G (G.cutEdges S) ∧ y = signedCut G S

omit [DecidableEq E] in
theorem D6_conformal_bond_decomposition (G : Network V E)
    (x : E → ℤ) (hx : x ∈ G.intCutLattice) :
    ∃ ys : List (E → ℤ), ys.sum = x ∧
      ∀ y ∈ ys, y ∈ G.intCutLattice ∧ IsSignedBond G y ∧ Conformal y x := by
  classical
  apply conformal_decomposition G.intCutLattice (IsSignedBond G) _ x hx
  intro z hz hn
  obtain ⟨S, hS, hc⟩ := intCut_exists_conformal_bond G z hz hn
  refine ⟨signedCut G S, signedCut_mem_intCutLattice G S,
    ⟨S, hS, rfl⟩, ?_, signedCut_values G S, hc⟩
  obtain ⟨e, he⟩ := hS.1
  intro hzero
  exact (signedCut_ne_zero_iff G S e).mpr he (congrFun hzero e)

omit [DecidableEq E] in
theorem D6_nonzero_conformal_bond_decomposition (G : Network V E)
    (x : E → ℤ) (hx : x ∈ G.intCutLattice) (hn : x ≠ 0) :
    ∃ ys : List (E → ℤ), ys ≠ [] ∧ ys.sum = x ∧
      ∀ y ∈ ys, y ∈ G.intCutLattice ∧ IsSignedBond G y ∧ Conformal y x := by
  classical
  obtain ⟨ys, hs, hy⟩ := D6_conformal_bond_decomposition G x hx
  refine ⟨ys, ?_, hs, hy⟩
  intro he
  subst ys
  exact hn hs.symm

end BondDecomposition

section CircuitCharacterization

variable {V E : Type*} [Fintype V] [DecidableEq E]

omit [Fintype V] in
theorem D1_circuit_erase_independent [Finite V] (G : Network V E)
    {C : Finset E} (hC : IsCircuit G C) {e : E} (he : e ∈ C) :
    G.IsEdgeIndependent (C.erase e) := by
  let := Fintype.ofFinite V
  apply (G.isEdgeIndependent_iff_forest _).mpr
  exact hC.2 _ (Finset.erase_ssubset he)

omit [Fintype V] in
theorem D1_circuit_edge_reaches [Finite V] (G : Network V E)
    {C : Finset E} (hC : IsCircuit G C) {e : E} (he : e ∈ C) :
    (G.restrictEdges (C.erase e)).Reaches (G.tail e) (G.head e) := by
  classical
  let := Fintype.ofFinite V
  have hi := D1_circuit_erase_independent G hC he
  have hd := (D2_circuit_iff_minimal_dependent G C).mp hC
  by_contra hn
  have hr := G.edgeRank_insert_eq_add_one_of_not_reaches (C.erase e) e hn
  rw [Finset.insert_erase he] at hr
  apply hd.1
  unfold Network.IsEdgeIndependent at hi ⊢
  rw [hr, hi, Finset.card_erase_of_mem he]
  have hp := Finset.card_pos.mpr (D1_circuit_nonempty G hC)
  omega

end CircuitCharacterization

section NormalizedCirculation

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [Fintype V] [DecidableEq V] in
theorem D3_exists_normalized_circulation (G : Network V E)
    (C : Finset E) (e : E) (he : e ∈ C)
    (hr : (G.restrictEdges (C.erase e)).Reaches (G.tail e) (G.head e)) :
    ∃ x : E → ℤ, x ∈ G.intCycleLattice ∧ x e = 1 ∧
      ∀ f ∉ C, x f = 0 := by
  classical
  obtain ⟨j, hj⟩ := (G.restrictEdges (C.erase e)).incidence_image_source_difference hr
  let z : E → ℤ := fun f => if hf : f ∈ C.erase e then j ⟨f, hf⟩ else 0
  have hz : ∀ f ∉ C.erase e, z f = 0 := by
    intro f hf
    exact dite_eq_right hf
  have hres : (fun f : ↥(C.erase e) => z f.val) = j := by
    funext f
    exact dite_eq_left f.property
  have hdiv := G.incidence_mulVec_restrict_of_support (C.erase e) z hz
  rw [hres, hj] at hdiv
  refine ⟨Pi.single (M := fun _ : E => ℤ) e 1 - z, ?_, ?_, ?_⟩
  · apply LinearMap.mem_ker.mpr
    change G.incidence ℤ *ᵥ (Pi.single (M := fun _ : E => ℤ) e 1 - z) = 0
    rw [Matrix.mulVec_sub, ← hdiv, Matrix.mulVec_single_one]
    funext v
    by_cases ht : G.tail e = v <;> by_cases hh : G.head e = v <;>
      simp [Matrix.col, Function.swap, Network.incidence, ht, hh]
  · change Pi.single (M := fun _ : E => ℤ) e 1 e - z e = 1
    rw [hz e (Finset.notMem_erase e C)]
    simp
  · intro f hf
    have hfe : f ≠ e := fun h => hf (h ▸ he)
    have hfn : f ∉ C.erase e := fun h => hf (Finset.mem_of_mem_erase h)
    change Pi.single (M := fun _ : E => ℤ) e 1 f - z f = 0
    rw [hz f hfn]
    simp [hfe]

end NormalizedCirculation

section ForestCirculation

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype V] in
theorem intCycle_eq_zero_of_forest_support [Finite V] (G : Network V E)
    (S : Finset E) (hS : G.IsEdgeForest S)
    (x : E → ℤ) (hx : x ∈ G.intCycleLattice)
    (hs : ∀ e ∉ S, x e = 0) : x = 0 := by
  classical
  let := Fintype.ofFinite V
  have hi := (G.isEdgeIndependent_iff_forest S).mpr hS
  have hb := (G.isEdgeIndependent_iff_cycleSpace_eq_bot ℚ S).mp hi
  let q : E → ℚ := fun e => (x e : ℚ)
  have hdiv : G.incidence ℤ *ᵥ x = 0 := LinearMap.mem_ker.mp hx
  have hq : G.incidence ℚ *ᵥ q = 0 := by
    funext v
    have hv := congrFun hdiv v
    change (∑ e : E, G.incidence ℤ v e * x e) = 0 at hv
    change (∑ e : E, G.incidence ℚ v e * (x e : ℚ)) = 0
    have hc : ∀ e : E, G.incidence ℚ v e = (G.incidence ℤ v e : ℚ) := by
      intro e
      by_cases ht : G.tail e = v <;> by_cases hh : G.head e = v <;>
        simp [Network.incidence, ht, hh]
    simp only [hc]
    exact_mod_cast hv
  have hqs : ∀ e ∉ S, q e = 0 := by
    intro e he
    simp [q, hs e he]
  have hmem : (fun e : ↥S => q e.val) ∈ (G.restrictEdges S).cycleSpace ℚ := by
    apply LinearMap.mem_ker.mpr
    change (G.restrictEdges S).incidence ℚ *ᵥ (fun e : ↥S => q e.val) = 0
    rw [G.incidence_mulVec_restrict_of_support S q hqs]
    exact hq
  rw [hb] at hmem
  have hz := (Submodule.mem_bot ℚ).mp hmem
  funext e
  by_cases he : e ∈ S
  · have h := congrFun hz ⟨e, he⟩
    change (x e : ℚ) = 0 at h
    exact_mod_cast h
  · exact hs e he

end ForestCirculation

section CircuitCirculation

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype V] in
theorem D3_circuit_support_minimal [Finite V] (G : Network V E)
    {C : Finset E} (hC : IsCircuit G C)
    (x : E → ℤ) (hx : x ∈ G.intCycleLattice) (hn : x ≠ 0)
    (hs : ∀ e ∉ C, x e = 0) :
    ∀ e, x e ≠ 0 ↔ e ∈ C := by
  let := Fintype.ofFinite V
  intro e
  constructor
  · intro h
    by_contra he
    exact h (hs e he)
  · intro he hz
    apply hn
    apply intCycle_eq_zero_of_forest_support G (C.erase e)
      (hC.2 _ (Finset.erase_ssubset he)) x hx
    intro f hf
    by_cases hfe : f = e
    · subst f
      exact hz
    · apply hs f
      intro hfc
      exact hf (Finset.mem_erase.mpr ⟨hfe, hfc⟩)

omit [Fintype V] in
theorem D3_circuit_generates_supported [Finite V] (G : Network V E)
    {C : Finset E} (hC : IsCircuit G C) {e : E} (he : e ∈ C)
    (u : E → ℤ) (hu : u ∈ G.intCycleLattice) (hun : u e = 1)
    (hus : ∀ f ∉ C, u f = 0)
    (x : E → ℤ) (hx : x ∈ G.intCycleLattice)
    (hxs : ∀ f ∉ C, x f = 0) :
    x = x e • u := by
  let := Fintype.ofFinite V
  have hz : x - x e • u = 0 := by
    apply intCycle_eq_zero_of_forest_support G (C.erase e)
      (hC.2 _ (Finset.erase_ssubset he))
    · exact G.intCycleLattice.sub_mem hx (G.intCycleLattice.smul_mem _ hu)
    · intro f hf
      change x f - x e * u f = 0
      by_cases hfe : f = e
      · subst f
        rw [hun, mul_one, sub_self]
      · have hfc : f ∉ C := fun h => hf (Finset.mem_erase.mpr ⟨hfe, h⟩)
        rw [hxs f hfc, hus f hfc, mul_zero, sub_self]
  exact sub_eq_zero.mp hz

end CircuitCirculation

section SignedCircuits

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype V] in
theorem D3_normalized_circuit_unitCoefficients [Finite V] (G : Network V E)
    {C : Finset E} (hC : IsCircuit G C) {e : E} (he : e ∈ C)
    (u : E → ℤ) (hu : u ∈ G.intCycleLattice) (hn : u e = 1)
    (hs : ∀ f ∉ C, u f = 0) : UnitCoefficients u := by
  classical
  let := Fintype.ofFinite V
  intro f
  by_cases hf : f ∈ C
  · obtain ⟨v, hv, hvn, hvs⟩ := D3_exists_normalized_circulation G C f hf
      (D1_circuit_edge_reaches G hC hf)
    have hg := D3_circuit_generates_supported G hC he u hu hn hs v hv hvs
    have hm := congrFun hg f
    change v f = v e * u f at hm
    rw [hvn] at hm
    have ha : (v e).natAbs * (u f).natAbs = 1 := by
      rw [← Int.natAbs_mul, ← hm]
      rfl
    have hb : (u f).natAbs = 1 := by
      exact Nat.eq_one_of_mul_eq_one_left ha
    omega
  · exact Or.inr (Or.inl (hs f hf))

/-- An integral circulation with coefficients in `{-1, 0, 1}` and support a graph circuit. -/
def IsSignedCircuit (G : Network V E) (u : E → ℤ) : Prop :=
  u ∈ G.intCycleLattice ∧ UnitCoefficients u ∧
    ∃ C : Finset E, IsCircuit G C ∧ (∀ e, u e ≠ 0 ↔ e ∈ C)

omit [Fintype V] in
theorem D3_exists_signed_circuit [Finite V] (G : Network V E)
    {C : Finset E} (hC : IsCircuit G C) {e : E} (he : e ∈ C) :
    ∃ u : E → ℤ, IsSignedCircuit G u ∧ u e = 1 ∧
      (∀ f, u f ≠ 0 ↔ f ∈ C) := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨u, hu, hn, hs⟩ := D3_exists_normalized_circulation G C e he
    (D1_circuit_edge_reaches G hC he)
  have hne : u ≠ 0 := by
    intro hz
    have h := congrFun hz e
    change u e = 0 at h
    omega
  have hsup := D3_circuit_support_minimal G hC u hu hne hs
  exact ⟨u, ⟨hu, D3_normalized_circuit_unitCoefficients G hC he u hu hn hs,
    ⟨C, hC, hsup⟩⟩, hn, hsup⟩

end SignedCircuits

section CircuitSupportExtraction

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype V] [Fintype E] in theorem exists_circuit_subset_of_not_forest (G : Network V E)
    (S : Finset E) (hs : ¬ G.IsEdgeForest S) :
    ∃ C : Finset E, C ⊆ S ∧ IsCircuit G C := by
  classical
  let A := S.powerset.filter (fun T => ¬ G.IsEdgeForest T)
  have hA : A.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hs⟩⟩
  obtain ⟨C, hC, hmin⟩ := Finset.exists_min_image A Finset.card hA
  have hCm := Finset.mem_filter.mp hC
  have hCS := Finset.mem_powerset.mp hCm.1
  refine ⟨C, hCS, hCm.2, ?_⟩
  intro U hU
  by_contra hf
  have hUA : U ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hU.le.trans hCS), hf⟩
  exact (not_lt_of_ge (hmin U hUA)) (Finset.card_lt_card hU)

omit [Fintype V] in
theorem intCycle_exists_circuit_support_subset [Finite V] (G : Network V E)
    (x : E → ℤ) (hx : x ∈ G.intCycleLattice) (hn : x ≠ 0) :
    ∃ C : Finset E, IsCircuit G C ∧ ∀ e ∈ C, x e ≠ 0 := by
  classical
  let := Fintype.ofFinite V
  let S := Finset.univ.filter (fun e => x e ≠ 0)
  have hs : ¬ G.IsEdgeForest S := by
    intro hf
    apply hn
    apply intCycle_eq_zero_of_forest_support G S hf x hx
    intro e he
    by_contra hne
    exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hne⟩)
  obtain ⟨C, hsub, hc⟩ := exists_circuit_subset_of_not_forest G S hs
  exact ⟨C, hc, fun e he => (Finset.mem_filter.mp (hsub he)).2⟩

end CircuitSupportExtraction

section StrictCircuitReduction

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype V] in
theorem intCycle_strict_conformal_reduction [Finite V] (G : Network V E)
    (x : E → ℤ) (hx : x ∈ G.intCycleLattice)
    {C : Finset E} (hC : IsCircuit G C) (hsub : C ⊂ integralSupport x) :
    ∃ z : E → ℤ, z ∈ G.intCycleLattice ∧ z ≠ 0 ∧
      Conformal z x ∧ integralSupport z ⊂ integralSupport x := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨e, he, hm⟩ := Finset.exists_min_image C (fun e => |x e|) (D1_circuit_nonempty G hC)
  have hp : 0 < |x e| := abs_pos.mpr ((mem_integralSupport x e).mp (hsub.le he))
  obtain ⟨u, hu, hun, hus⟩ := D3_exists_signed_circuit G hC he
  let z := x - x e • u
  have hz : z ∈ G.intCycleLattice :=
    G.intCycleLattice.sub_mem hx (G.intCycleLattice.smul_mem _ hu.1)
  have hc : Conformal z x := by
    by_cases h : 0 ≤ x e
    · apply unit_sub_multiple_conformal x u (x e) h hu.2.1
      intro f hf
      have hb := hm f ((hus f).mp hf)
      rwa [abs_of_nonneg h] at hb
    · have hneg : 0 ≤ -x e := by omega
      have heq : z = x - (-x e) • (-u) := by
        simp [z]
      rw [heq]
      apply unit_sub_multiple_conformal x (-u) (-x e) hneg
        (unitCoefficients_neg u hu.2.1)
      intro f hf
      have huf : u f ≠ 0 := by
        intro hh
        apply hf
        change -u f = 0
        simp [hh]
      have hb := hm f ((hus f).mp huf)
      rwa [abs_of_neg (lt_of_not_ge h)] at hb
  have hze : z e = 0 := by
    change x e - x e * u e = 0
    rw [hun, mul_one, sub_self]
  have hne : z ≠ 0 := by
    obtain ⟨f, hf, hfn⟩ := Finset.exists_of_ssubset hsub
    have huf : u f = 0 := by
      by_contra hh
      exact hfn ((hus f).mp hh)
    intro hzero
    have hh := congrFun hzero f
    change x f - x e * u f = 0 at hh
    rw [huf, mul_zero, sub_zero] at hh
    exact (mem_integralSupport x f).mp hf hh
  refine ⟨z, hz, hne, hc, ?_⟩
  apply lt_of_le_of_ne (conformal_integralSupport_subset hc)
  intro heq
  have hh : e ∈ integralSupport z := by
    rw [heq]
    exact hsub.le he
  exact (mem_integralSupport z e).mp hh hze

end StrictCircuitReduction

section ConformalCircuitExtraction

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype V] in theorem signedCircuit_ne_zero (G : Network V E) {u : E → ℤ}
    (hu : IsSignedCircuit G u) : u ≠ 0 := by
  obtain ⟨C, hC, hs⟩ := hu.2.2
  obtain ⟨e, he⟩ := D1_circuit_nonempty G hC
  intro hz
  exact (hs e).mpr he (congrFun hz e)

omit [Fintype V] in theorem signedCircuit_neg (G : Network V E) {u : E → ℤ}
    (hu : IsSignedCircuit G u) : IsSignedCircuit G (-u) := by
  obtain ⟨C, hC, hs⟩ := hu.2.2
  refine ⟨G.intCycleLattice.neg_mem hu.1, unitCoefficients_neg u hu.2.1,
    ⟨C, hC, ?_⟩⟩
  intro e
  change -u e ≠ 0 ↔ e ∈ C
  simpa only [neg_ne_zero] using hs e

omit [Fintype V] in
theorem intCycle_exists_conformal_circuit [Finite V] (G : Network V E)
    (x : E → ℤ) (hx : x ∈ G.intCycleLattice) (hn : x ≠ 0) :
    ∃ u : E → ℤ, IsSignedCircuit G u ∧ Conformal u x := by
  classical
  let := Fintype.ofFinite V
  let P := fun n : ℕ => ∀ y : E → ℤ, (integralSupport y).card = n →
    y ∈ G.intCycleLattice → y ≠ 0 →
    ∃ u : E → ℤ, IsSignedCircuit G u ∧ Conformal u y
  have hall : ∀ n, P n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro y hy hym hyn
      obtain ⟨C, hC, hs⟩ := intCycle_exists_circuit_support_subset G y hym hyn
      have hsub : C ⊆ integralSupport y := fun e he => (mem_integralSupport y e).mpr (hs e he)
      by_cases heq : C = integralSupport y
      · obtain ⟨e, he⟩ := D1_circuit_nonempty G hC
        obtain ⟨u, hu, hun, hus⟩ := D3_exists_signed_circuit G hC he
        have hg := D3_circuit_generates_supported G hC he u hu.1 hun
          (fun f hf => by_contra fun hh => hf ((hus f).mp hh)) y hym
          (fun f hf => by_contra fun hh => hf (heq.symm ▸ (mem_integralSupport y f).mpr hh))
        have hne := hs e he
        by_cases hp : 0 < y e
        · refine ⟨u, hu, ?_⟩
          intro f
          have hf := congrFun hg f
          change y f = y e * u f at hf
          constructor
          · intro hpos
            rw [hf]
            exact mul_pos hp hpos
          · intro hneg
            rw [hf]
            exact mul_neg_of_pos_of_neg hp hneg
        · have hm : y e < 0 := by omega
          refine ⟨-u, signedCircuit_neg G hu, ?_⟩
          intro f
          have hf := congrFun hg f
          change y f = y e * u f at hf
          change (0 < -u f → 0 < y f) ∧ (-u f < 0 → y f < 0)
          constructor
          · intro hpos
            rw [hf]
            exact mul_pos_of_neg_of_neg hm (by omega)
          · intro hneg
            rw [hf]
            exact mul_neg_of_neg_of_pos hm (by omega)
      · have hlt : C ⊂ integralSupport y := lt_of_le_of_ne hsub heq
        obtain ⟨z, hz, hzn, hconf, hstrict⟩ := intCycle_strict_conformal_reduction G y hym hC hlt
        have hcard := Finset.card_lt_card hstrict
        rw [hy] at hcard
        obtain ⟨u, hu, hc⟩ := ih _ hcard z rfl hz hzn
        exact ⟨u, hu, conformal_trans hc hconf⟩
  exact hall _ x rfl hx hn

end ConformalCircuitExtraction

section CycleDecomposition

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype V] in
theorem D5_conformal_circuit_decomposition [Finite V] (G : Network V E)
    (x : E → ℤ) (hx : x ∈ G.intCycleLattice) :
    ∃ ys : List (E → ℤ), ys.sum = x ∧
      ∀ y ∈ ys, y ∈ G.intCycleLattice ∧ IsSignedCircuit G y ∧ Conformal y x := by
  let := Fintype.ofFinite V
  apply conformal_decomposition G.intCycleLattice (IsSignedCircuit G) _ x hx
  intro z hz hne
  obtain ⟨u, hu, hc⟩ := intCycle_exists_conformal_circuit G z hz hne
  exact ⟨u, hu.1, hu, signedCircuit_ne_zero G hu, hu.2.1, hc⟩

omit [Fintype V] in
theorem D5_nonzero_conformal_circuit_decomposition [Finite V] (G : Network V E)
    (x : E → ℤ) (hx : x ∈ G.intCycleLattice) (hn : x ≠ 0) :
    ∃ ys : List (E → ℤ), ys ≠ [] ∧ ys.sum = x ∧
      ∀ y ∈ ys, y ∈ G.intCycleLattice ∧ IsSignedCircuit G y ∧ Conformal y x := by
  let := Fintype.ofFinite V
  obtain ⟨ys, hs, hy⟩ := D5_conformal_circuit_decomposition G x hx
  refine ⟨ys, ?_, hs, hy⟩
  intro he
  subst ys
  apply hn
  exact hs.symm

end CycleDecomposition

end Theorie.Reseaux
