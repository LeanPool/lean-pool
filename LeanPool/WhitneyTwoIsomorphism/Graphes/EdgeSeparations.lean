/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Reseaux.PolarEdgeCompletion
public import LeanPool.WhitneyTwoIsomorphism.Graphes.VertexSeparators
public import LeanPool.WhitneyTwoIsomorphism.Graphes.SimpleSupport

/-! # Edge-indexed separations
The boundary counts vertices incident to both parts, not edges in a cut.
The definition retains parallel edges and the extra polar edge. -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

namespace Theorie.Reseaux
namespace Network
variable {V E : Type*} (G : Network V E)

/-- Vertices incident to at least one edge in the given part. -/
def edgePartVertices (F : Set E) : Set V :=
  {v | ∃ e ∈ F, G.tail e = v ∨ G.head e = v}

/-- Vertices shared by the two parts of an edge bipartition. -/
def edgePartBoundary (F : Set E) : Set V :=
  G.edgePartVertices F ∩ G.edgePartVertices Fᶜ

/-- A nontrivial partition has at least two indexed edges on each side.
For finite networks this is exactly the usual two cardinal inequalities. -/
def IsEdgeSeparation (F : Set E) (k : ℕ) : Prop :=
  (∃ e ∈ F, ∃ f ∈ F, e ≠ f) ∧
  (∃ e ∉ F, ∃ f ∉ F, e ≠ f) ∧
  ∃ S : Finset V, S.card ≤ k ∧ G.edgePartBoundary F ⊆ (S : Set V)

/-- An edge bipartition with both parts nonempty and boundary of bounded size. -/
def HasEdgeSeparation (k : ℕ) : Prop := ∃ F : Set E, G.IsEdgeSeparation F k

theorem mem_edgePartVertices {F : Set E} {v : V} :
    v ∈ G.edgePartVertices F ↔ ∃ e ∈ F, G.tail e = v ∨ G.head e = v := Iff.rfl

theorem tail_mem_edgePartVertices {F : Set E} {e : E} (he : e ∈ F) :
    G.tail e ∈ G.edgePartVertices F := ⟨e, he, Or.inl rfl⟩

theorem head_mem_edgePartVertices {F : Set E} {e : E} (he : e ∈ F) :
    G.head e ∈ G.edgePartVertices F := ⟨e, he, Or.inr rfl⟩

theorem edgePartVertices_mono {F K : Set E} (h : F ⊆ K) :
    G.edgePartVertices F ⊆ G.edgePartVertices K := by
  rintro v ⟨e, he, hv⟩
  exact ⟨e, h he, hv⟩

theorem edgePartVertices_union (F K : Set E) :
    G.edgePartVertices (F ∪ K) = G.edgePartVertices F ∪ G.edgePartVertices K := by
  ext v
  constructor
  · rintro ⟨e, he, hv⟩
    rcases he with he | he
    · exact Or.inl ⟨e, he, hv⟩
    · exact Or.inr ⟨e, he, hv⟩
  · rintro (⟨e, he, hv⟩ | ⟨e, he, hv⟩)
    · exact ⟨e, Or.inl he, hv⟩
    · exact ⟨e, Or.inr he, hv⟩

theorem edgePartBoundary_compl (F : Set E) :
    G.edgePartBoundary Fᶜ = G.edgePartBoundary F := by
  unfold edgePartBoundary
  rw [compl_compl, Set.inter_comm]

theorem edgePartBoundary_subset_iff {F : Set E} {S : Set V} :
    G.edgePartBoundary F ⊆ S ↔
    ∀ e f : E, e ∈ F → f ∉ F → ∀ v : V,
      (G.tail e = v ∨ G.head e = v) →
      (G.tail f = v ∨ G.head f = v) → v ∈ S := by
  constructor
  · intro h e f he hf v hv hw
    exact h ⟨⟨e, he, hv⟩, ⟨f, hf, hw⟩⟩
  · rintro h v ⟨⟨e, he, hv⟩, ⟨f, hf, hw⟩⟩
    exact h e f he hf v hv hw

theorem isEdgeSeparation_compl_iff (F : Set E) (k : ℕ) :
    G.IsEdgeSeparation Fᶜ k ↔ G.IsEdgeSeparation F k := by
  classical
  simp only [IsEdgeSeparation, edgePartBoundary_compl, Set.mem_compl_iff, not_not]
  tauto

theorem isEdgeSeparation_mono {F : Set E} {k l : ℕ} (hkl : k ≤ l)
    (h : G.IsEdgeSeparation F k) : G.IsEdgeSeparation F l := by
  obtain ⟨hF, hC, S, hS, hB⟩ := h
  exact ⟨hF, hC, S, hS.trans hkl, hB⟩

/-- Either side can be chosen to avoid a distinguished edge. -/
theorem hasEdgeSeparation_iff_avoiding (k : ℕ) (e : E) :
    G.HasEdgeSeparation k ↔ ∃ F : Set E, e ∉ F ∧ G.IsEdgeSeparation F k := by
  classical
  constructor
  · rintro ⟨F, hF⟩
    by_cases he : e ∈ F
    · exact ⟨Fᶜ, fun hn => hn he, (G.isEdgeSeparation_compl_iff F k).mpr hF⟩
    · exact ⟨F, he, hF⟩
  · rintro ⟨F, _, hF⟩
    exact ⟨F, hF⟩

/-- Two parallel indexed edges form a small separation whenever at least
 two other indexed edges remain. No simplicity of the support is needed. -/
theorem hasEdgeSeparation_of_parallel {e f g h : E}
    (hef : e ≠ f) (hgh : g ≠ h)
    (hg : g ≠ e ∧ g ≠ f) (hh : h ≠ e ∧ h ≠ f)
    (hp : G.edgePair e = G.edgePair f) : G.HasEdgeSeparation 2 := by
  classical
  let F : Set E := {e, f}
  let S : Finset V := {G.tail e, G.head e}
  refine ⟨F, ⟨e, by simp [F], f, by simp [F], hef⟩,
    ⟨g, by simpa [F] using hg, h, by simpa [F] using hh, hgh⟩,
    S, ?_, ?_⟩
  · by_cases he : G.tail e = G.head e <;> simp [S, he]
  · rintro v ⟨⟨i, hi, hv⟩, _⟩
    have he : i = e ∨ i = f := by simpa [F] using hi
    rcases he with rfl | rfl
    · rcases hv with he | he
      · exact Finset.mem_insert.mpr (Or.inl he.symm)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr he.symm))
    · unfold edgePair at hp
      rw [Sym2.eq_iff] at hp
      have hv' : G.tail e = v ∨ G.head e = v := by
        rcases hp with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
        · rw [h₁, h₂]; exact hv
        · rw [h₁, h₂]; exact hv.elim Or.inr Or.inl
      rcases hv' with he | he
      · exact Finset.mem_insert.mpr (Or.inl he.symm)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr he.symm))

/-- If the two parts only meet in S, no edge joins their exclusive
 vertex sets outside S. -/
theorem not_adj_of_separated_vertices {F : Set E} {S : Set V}
    (hB : G.edgePartBoundary F ⊆ S) {u v : V}
    (hu : u ∈ G.edgePartVertices F) (huS : u ∉ S)
    (hv : v ∈ G.edgePartVertices Fᶜ) (hvS : v ∉ S) : ¬ G.Adj u v := by
  classical
  intro h
  obtain ⟨e, he⟩ : ∃ e : E, (G.tail e = u ∧ G.head e = v) ∨
      (G.tail e = v ∧ G.head e = u) := by
    rcases h with ⟨e, ht, hh⟩ | ⟨e, ht, hh⟩
    · exact ⟨e, Or.inl ⟨ht, hh⟩⟩
    · exact ⟨e, Or.inr ⟨ht, hh⟩⟩
  by_cases hm : e ∈ F
  · apply hvS
    exact hB ⟨⟨e, hm, he.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)⟩, hv⟩
  · apply huS
    exact hB ⟨hu, ⟨e, hm, he.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)⟩⟩

/-- The extra polar edge stays visible in the partition. -/
theorem polar_separation_avoiding_extra (a b : V) (k : ℕ) :
    (G.addPolarEdge a b).HasEdgeSeparation k ↔
      ∃ F : Set (Option E), none ∉ F ∧ (G.addPolarEdge a b).IsEdgeSeparation F k :=
  (G.addPolarEdge a b).hasEdgeSeparation_iff_avoiding k none

/-- Adding an already present adjacency does not change the simple support,
although it adds a distinct indexed edge. -/
theorem simpleSupport_addPolarEdge_eq_of_adj (a b : V)
    (hl : ∀ e, G.tail e ≠ G.head e)
    (hc : ∀ e, (G.addPolarEdge a b).tail e ≠ (G.addPolarEdge a b).head e)
    (hab : G.Adj a b) :
    (G.addPolarEdge a b).simpleSupport hc = G.simpleSupport hl := by
  ext u v
  change (G.addPolarEdge a b).Adj u v ↔ G.Adj u v
  constructor
  · intro h
    rcases h with ⟨e, he, hf⟩ | ⟨e, he, hf⟩
    · cases e with
      | none =>
        change a = u at he
        change b = v at hf
        rw [← he, ← hf]
        exact hab
      | some e => exact Or.inl ⟨e, he, hf⟩
    · cases e with
      | none =>
        change a = v at he
        change b = u at hf
        rw [← he, ← hf]
        rcases hab with ⟨e, ht, hh⟩ | ⟨e, ht, hh⟩
        · exact Or.inr ⟨e, ht, hh⟩
        · exact Or.inl ⟨e, ht, hh⟩
      | some e => exact Or.inr ⟨e, he, hf⟩
  · intro h
    rcases h with ⟨e, he, hf⟩ | ⟨e, he, hf⟩
    · exact Or.inl ⟨some e, he, hf⟩
    · exact Or.inr ⟨some e, he, hf⟩

end Network
end Theorie.Reseaux
