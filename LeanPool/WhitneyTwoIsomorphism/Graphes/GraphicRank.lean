/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Reseaux.RestrictedNetworks
public import LeanPool.WhitneyTwoIsomorphism.Graphes.IncidenceSpaces
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Graphic rank on indexed edge subsets
The full vertex type is retained, even for the empty edge set.
The rank is independent of the coefficient field. -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped Matrix

namespace Theorie.Reseaux

variable {V E : Type*}

/-- Rank of the incidence columns selected by S. -/
noncomputable def Network.edgeRank (G : Network V E) (S : Finset E) : ℕ :=
  ((G.restrictEdges S).incidence ℚ).rank

/-- Linear span of the indexed incidence columns in S. -/
noncomputable def Network.edgeColumnSpan (G : Network V E)
    (K : Type*) [Field K] (S : Finset E) : Submodule K (V → K) :=
  Submodule.span K (Set.range (fun e : ↥S => (G.incidence K).col e.val))

theorem Network.edgeColumnSpan_finrank (G : Network V E)
    (K : Type*) [Field K] (S : Finset E) :
    Module.finrank K (G.edgeColumnSpan K S) = ((G.restrictEdges S).incidence K).rank := by
  change Module.finrank K (Submodule.span K
    (Set.range ((G.restrictEdges S).incidence K).col)) = _
  exact (Matrix.rank_eq_finrank_span_cols ((G.restrictEdges S).incidence K)).symm

theorem Network.edgeColumnSpan_mono (G : Network V E)
    (K : Type*) [Field K] {S T : Finset E} (h : S ⊆ T) :
    G.edgeColumnSpan K S ≤ G.edgeColumnSpan K T := by
  apply Submodule.span_le.mpr
  rintro x ⟨e,rfl⟩
  apply Submodule.subset_span
  exact ⟨⟨e.val,h e.property⟩,rfl⟩

theorem Network.edgeColumnSpan_union [DecidableEq E] (G : Network V E)
    (K : Type*) [Field K] (S T : Finset E) :
    G.edgeColumnSpan K (S ∪ T) = G.edgeColumnSpan K S ⊔ G.edgeColumnSpan K T := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨e,rfl⟩
    rcases Finset.mem_union.mp e.property with hs | ht
    · have h : (G.incidence K).col e.val ∈ G.edgeColumnSpan K S :=
        Submodule.subset_span ⟨⟨e.val,hs⟩,rfl⟩
      exact (show G.edgeColumnSpan K S ≤ _ from le_sup_left) h
    · have h : (G.incidence K).col e.val ∈ G.edgeColumnSpan K T :=
        Submodule.subset_span ⟨⟨e.val,ht⟩,rfl⟩
      exact (show G.edgeColumnSpan K T ≤ _ from le_sup_right) h
  · exact sup_le (G.edgeColumnSpan_mono K Finset.subset_union_left)
      (G.edgeColumnSpan_mono K Finset.subset_union_right)

theorem Network.edgeRank_eq_span (G : Network V E) (S : Finset E) :
    G.edgeRank S = Module.finrank ℚ (G.edgeColumnSpan ℚ S) :=
  (G.edgeColumnSpan_finrank ℚ S).symm

theorem Network.edgeRank_le_card (G : Network V E) (S : Finset E) :
    G.edgeRank S ≤ S.card := by
  classical
  have h := Matrix.rank_le_card_width ((G.restrictEdges S).incidence ℚ)
  simpa [Network.edgeRank] using h

@[simp] theorem Network.edgeRank_empty (G : Network V E) :
    G.edgeRank ∅ = 0 := by
  have h := G.edgeRank_le_card ∅
  simpa using h

theorem Network.edgeRank_univ [Fintype E] (G : Network V E) :
    G.edgeRank Finset.univ = (G.incidence ℚ).rank := by
  rw [G.edgeRank_eq_span]
  have h : G.edgeColumnSpan ℚ Finset.univ = Submodule.span ℚ (Set.range (G.incidence ℚ).col) := by
    unfold Network.edgeColumnSpan
    apply congrArg (Submodule.span ℚ)
    ext x
    constructor
    · rintro ⟨e,rfl⟩
      exact ⟨e.val,rfl⟩
    · rintro ⟨e,rfl⟩
      exact ⟨⟨e,Finset.mem_univ _⟩,rfl⟩
  rw [h]
  exact (Matrix.rank_eq_finrank_span_cols (G.incidence ℚ)).symm

variable [Fintype V]

/-- Every vertex is counted, including isolated vertices. -/
theorem Network.edgeRank_eq_card_sub_components (G : Network V E) (S : Finset E) :
    G.edgeRank S = Fintype.card V -
      Nat.card (G.restrictEdges S).connectivityGraph.ConnectedComponent :=
  (G.restrictEdges S).incidence_rank ℚ

omit [Fintype V] in
theorem Network.edgeRank_eq_incidence_rank [Finite V] (G : Network V E)
    (K : Type*) [Field K] (S : Finset E) :
    G.edgeRank S = ((G.restrictEdges S).incidence K).rank := by
  let := Fintype.ofFinite V
  rw [G.edgeRank_eq_card_sub_components, (G.restrictEdges S).incidence_rank K]

omit [Fintype V] in
theorem Network.edgeRank_mono [Finite V] (G : Network V E) {S T : Finset E} (h : S ⊆ T) :
    G.edgeRank S ≤ G.edgeRank T := by
  let := Fintype.ofFinite V
  rw [G.edgeRank_eq_span, G.edgeRank_eq_span]
  exact Submodule.finrank_mono (G.edgeColumnSpan_mono ℚ h)

omit [Fintype V] in
/-- The three finite matroid rank axioms are the cardinal bound, monotonicity,
and this submodular inequality. -/
theorem Network.edgeRank_submodular [Finite V] [DecidableEq E] (G : Network V E) (S T : Finset E) :
    G.edgeRank (S ∪ T) + G.edgeRank (S ∩ T) ≤ G.edgeRank S + G.edgeRank T := by
  let := Fintype.ofFinite V
  simp only [G.edgeRank_eq_span]
  rw [G.edgeColumnSpan_union ℚ S T]
  have h : G.edgeColumnSpan ℚ (S ∩ T) ≤ G.edgeColumnSpan ℚ S ⊓ G.edgeColumnSpan ℚ T :=
    le_inf (G.edgeColumnSpan_mono ℚ Finset.inter_subset_left)
      (G.edgeColumnSpan_mono ℚ Finset.inter_subset_right)
  have hi := Submodule.finrank_mono h
  have hd := Submodule.finrank_sup_add_finrank_inf_eq
    (G.edgeColumnSpan ℚ S) (G.edgeColumnSpan ℚ T)
  omega

end Theorie.Reseaux
