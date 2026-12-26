/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Matroides.WhitneyBlockCycleTransport
public import LeanPool.WhitneyTwoIsomorphism.Reseaux.PolarEdgeCompletion

/-!
# Whitney virtual edge augmentation

Rank formulas for virtual edges, contact reachability, and transport of
augmented graphic matroids under matroid isomorphisms.
-/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

namespace Theorie.Reseaux
section WhitneyVirtualEdgeRank
variable {V E : Type*} [Fintype V]
open Classical in
omit [Fintype V] in
theorem whitney_virtualEdge_rank [Finite V] (G : Network V E)
    (a b : V) (S : Finset E) :
    (G.addPolarEdge a b).edgeRank (insert none (S.map Function.Embedding.some)) =
      G.edgeRank S + (if (G.restrictEdges S).Reaches a b then 0 else 1) := by
  classical
  let := Fintype.ofFinite V
  have hn : (none : Option E) ∉ S.map Function.Embedding.some := by simp
  have he : (S.map Function.Embedding.some).eraseNone = S := by
    ext e
    simp
  have hr := G.reaches_restrict_addPolarEdge_iff_of_not_mem a b (S.map Function.Embedding.some) hn
      a b
  rw [he] at hr
  have hRank := G.edgeRank_addPolarEdge_map_some a b S
  by_cases h : (G.restrictEdges S).Reaches a b
  · have hh := ((G.addPolarEdge a b).edgeRank_insert_eq_iff_reaches (S.map
      Function.Embedding.some) none).mpr (hr.mpr h)
    simp [hh, hRank, h]
  · have hh := (G.addPolarEdge a b).edgeRank_insert_eq_add_one_of_not_reaches (S.map
      Function.Embedding.some) none (fun hc => h (hr.mp hc))
    simp [hh, hRank, h]

end WhitneyVirtualEdgeRank
end Theorie.Reseaux

namespace Theorie.Reseaux
open scoped Matrix BigOperators
section WhitneyColumnSpanSupport
variable {V E : Type*}
open Classical in
theorem whitney_columnSpan_zero_outside
    (G : Network V E) (S : Finset E) (z : V → ℚ)
    (hz : z ∈ G.edgeColumnSpan ℚ S) (v : V)
    (hv : v ∉ G.edgePartVertices (S : Set E)) : z v = 0 := by
  classical
  unfold Network.edgeColumnSpan at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, rfl⟩ := hx
    have ht : G.tail e.val ≠ v := by
      intro h
      exact hv (h ▸ G.tail_mem_edgePartVertices e.property)
    have hh : G.head e.val ≠ v := by
      intro h
      exact hv (h ▸ G.head_mem_edgePartVertices e.property)
    change (G.incidence ℚ) v e.val = 0
    simp [Network.incidence, ht, hh]
  | zero => rfl
  | add x y hx hy ihx ihy =>
    change x v + y v = 0
    rw [ihx, ihy, add_zero]
  | smul c x hx ih =>
    change c * x v = 0
    rw [ih, mul_zero]

open Classical in
theorem whitney_columnSpan_sum_zero [Fintype V]
    (G : Network V E) (S : Finset E) (z : V → ℚ)
    (hz : z ∈ G.edgeColumnSpan ℚ S) :
    ∑ v : V, z v = 0 := by
  classical
  unfold Network.edgeColumnSpan at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, rfl⟩ := hx
    exact G.incidence_column_sum ℚ e.val
  | zero => simp
  | add x y hx hy ihx ihy =>
    change (∑ v : V, (x v + y v)) = 0
    rw [Finset.sum_add_distrib, ihx, ihy, add_zero]
  | smul c x hx ih =>
    change (∑ v : V, c * x v) = 0
    rw [← Finset.mul_sum, ih, mul_zero]

end WhitneyColumnSpanSupport
end Theorie.Reseaux

namespace Theorie.Reseaux
open scoped Matrix BigOperators
section WhitneyColumnSpanIntersection
variable {V E : Type*} [Fintype V]
open Classical in
omit [Fintype V] in
theorem whitney_columnSpan_inf_le_virtualLine [Finite V]
    (G : Network V E) (X T : Finset E) (a b : V) (hab : a ≠ b)
    (hboundary : G.edgePartVertices (X : Set E) ∩
      G.edgePartVertices (T : Set E) ⊆ ({a, b} : Set V)) :
    G.edgeColumnSpan ℚ X ⊓ G.edgeColumnSpan ℚ T ≤
      Submodule.span ℚ ({((G.addPolarEdge a b).incidence ℚ).col none} : Set (V → ℚ)) := by
  classical
  let := Fintype.ofFinite V
  intro z hz
  have hzX : z ∈ G.edgeColumnSpan ℚ X := hz.1
  have hzT : z ∈ G.edgeColumnSpan ℚ T := hz.2
  have hout : ∀ v : V, v ≠ a → v ≠ b → z v = 0 := by
    intro v hva hvb
    by_cases hX : v ∈ G.edgePartVertices (X : Set E)
    · apply whitney_columnSpan_zero_outside G T z hzT v
      intro hT
      have hm := hboundary ⟨hX, hT⟩
      simp [hva, hvb] at hm
    · exact whitney_columnSpan_zero_outside G X z hzX v hX
  have hs := whitney_columnSpan_sum_zero G X z hzX
  have hsum : (∑ v : V, z v) = ∑ v ∈ ({a, b} : Finset V), z v := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ hv
    exact hout v (fun h => hv (by simp [h])) (fun h => hv (by simp [h]))
  rw [hsum, Finset.sum_pair hab] at hs
  have hb : z b = -z a := by linarith
  apply Submodule.mem_span_singleton.mpr
  refine ⟨z a, ?_⟩
  funext v
  change z a * ((G.addPolarEdge a b).incidence ℚ) v none = z v
  by_cases hva : v = a
  · subst v
    simp [Network.incidence, Network.addPolarEdge, Ne.symm hab]
  · by_cases hvb : v = b
    · subst v
      simp [Network.incidence, Network.addPolarEdge, hab, hb]
    · rw [hout v hva hvb]
      simp [Network.incidence, Network.addPolarEdge, Ne.symm hva, Ne.symm hvb]

end WhitneyColumnSpanIntersection
end Theorie.Reseaux

namespace Theorie.Reseaux
open scoped Matrix
section WhitneyVirtualColumnMembership
variable {V E : Type*} [Fintype V]
open Classical in
omit [Fintype V] in
theorem whitney_virtualColumn_mem_iff_reaches [Finite V]
    (G : Network V E) (S : Finset E) (a b : V) :
    ((G.addPolarEdge a b).incidence ℚ).col none ∈ G.edgeColumnSpan ℚ S ↔
      (G.restrictEdges S).Reaches a b := by
  classical
  let := Fintype.ofFinite V
  let K := G.addPolarEdge a b
  let T := S.map Function.Embedding.some
  have hspan : K.edgeColumnSpan ℚ T = G.edgeColumnSpan ℚ S := by
    unfold Network.edgeColumnSpan
    apply congrArg (Submodule.span ℚ)
    ext x
    constructor
    · rintro ⟨e, rfl⟩
      obtain ⟨i, hi, he⟩ := Finset.mem_map.mp e.property
      refine ⟨⟨i, hi⟩, ?_⟩
      change (G.incidence ℚ).col i = (K.incidence ℚ).col e.val
      rw [← he]
      rfl
    · rintro ⟨e, rfl⟩
      exact ⟨⟨some e.val, Finset.mem_map.mpr ⟨e.val, e.property, rfl⟩⟩, rfl⟩
  have hle := K.edgeColumnSpan_mono ℚ (Finset.subset_insert none T)
  have hcol : (K.incidence ℚ).col none ∈ K.edgeColumnSpan ℚ (insert none T) :=
    Submodule.subset_span ⟨⟨none, Finset.mem_insert_self _ _⟩, rfl⟩
  constructor
  · intro hm
    have heq : K.edgeColumnSpan ℚ (insert none T) = K.edgeColumnSpan ℚ T := by
      apply le_antisymm _ hle
      apply Submodule.span_le.mpr
      rintro x ⟨e, rfl⟩
      rcases Finset.mem_insert.mp e.property with he | he
      · change (K.incidence ℚ).col e.val ∈ K.edgeColumnSpan ℚ T
        rw [he, hspan]
        exact hm
      · exact Submodule.subset_span ⟨⟨e.val, he⟩, rfl⟩
    have hr : K.edgeRank (insert none T) = K.edgeRank T := by
      rw [K.edgeRank_eq_span, K.edgeRank_eq_span, heq]
    have hh := (K.edgeRank_insert_eq_iff_reaches T none).mp hr
    have hn : (none : Option E) ∉ T := by simp [T]
    have hT : T.eraseNone = S := by ext e; simp [T]
    have h := G.reaches_restrict_addPolarEdge_iff_of_not_mem a b T hn a b
    rw [hT] at h
    exact h.mp hh
  · intro hr
    have heq : K.edgeRank (insert none T) = K.edgeRank T := by
      have h := whitney_virtualEdge_rank G a b S
      simp [hr] at h
      exact h.trans (G.edgeRank_addPolarEdge_map_some a b S).symm
    have hdim : Module.finrank ℚ (K.edgeColumnSpan ℚ T) =
        Module.finrank ℚ (K.edgeColumnSpan ℚ (insert none T)) := by
      rw [← K.edgeRank_eq_span, ← K.edgeRank_eq_span, heq]
    have hs := Submodule.eq_of_le_of_finrank_eq hle hdim
    rw [← hspan, hs]
    exact hcol

end WhitneyVirtualColumnMembership
end Theorie.Reseaux

namespace Theorie.Reseaux
open scoped Matrix
section WhitneyContactRankDefect
variable {V E : Type*} [Fintype V]
open Classical in
omit [Fintype V] in
theorem whitney_columnSpan_inf_finrank [Finite V]
    (G : Network V E) (X T : Finset E) (a b : V) (hab : a ≠ b)
    (hboundary : G.edgePartVertices (X : Set E) ∩
      G.edgePartVertices (T : Set E) ⊆ ({a, b} : Set V))
    (hT : (G.restrictEdges T).Reaches a b) :
    Module.finrank ℚ (G.edgeColumnSpan ℚ X ⊓ G.edgeColumnSpan ℚ T : Submodule ℚ (V → ℚ)) =
      (if (G.restrictEdges X).Reaches a b then 1 else 0) := by
  classical
  let := Fintype.ofFinite V
  let w : V → ℚ := ((G.addPolarEdge a b).incidence ℚ).col none
  let L : Submodule ℚ (V → ℚ) := Submodule.span ℚ ({w} : Set (V → ℚ))
  let I : Submodule ℚ (V → ℚ) := G.edgeColumnSpan ℚ X ⊓ G.edgeColumnSpan ℚ T
  have hle : I ≤ L := whitney_columnSpan_inf_le_virtualLine G X T a b hab hboundary
  have hwT : w ∈ G.edgeColumnSpan ℚ T := (whitney_virtualColumn_mem_iff_reaches G T a b).mpr hT
  have hwne : w ≠ 0 := by
    intro h
    have ha := congrFun h a
    change ((G.addPolarEdge a b).incidence ℚ) a none = 0 at ha
    simp [Network.incidence, Network.addPolarEdge, Ne.symm hab] at ha
  change Module.finrank ℚ I = _
  by_cases hX : (G.restrictEdges X).Reaches a b
  · have hwX : w ∈ G.edgeColumnSpan ℚ X := (whitney_virtualColumn_mem_iff_reaches G X a b).mpr hX
    have heq : I = L := by
      apply le_antisymm hle
      apply Submodule.span_le.mpr
      intro z hz
      have he : z = w := Set.mem_singleton_iff.mp hz
      subst z
      exact ⟨hwX, hwT⟩
    rw [heq]
    simpa [L, hX] using (finrank_span_singleton hwne : Module.finrank ℚ (Submodule.span ℚ ({w} :
        Set (V → ℚ))) = 1)
  · have hwn : w ∉ G.edgeColumnSpan ℚ X := fun h => hX ((whitney_virtualColumn_mem_iff_reaches G X
      a b).mp h)
    have heq : I = ⊥ := by
      apply le_antisymm _ bot_le
      intro z hz
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hle hz)
      have hc0 : c = 0 := by
        by_contra hn
        apply hwn
        have hh : c⁻¹ • z ∈ G.edgeColumnSpan ℚ X := (G.edgeColumnSpan ℚ X).smul_mem _ hz.1
        rw [← hc, smul_smul, inv_mul_cancel₀ hn, one_smul] at hh
        exact hh
      have hz0 : z = 0 := by rw [← hc, hc0, zero_smul]
      rw [hz0]
      exact Submodule.zero_mem _
    simp [heq, hX]

open Classical in
omit [Fintype V] in
theorem whitney_contact_rank_defect [Finite V]
    (G : Network V E) (X T : Finset E) (a b : V) (hab : a ≠ b)
    (hboundary : G.edgePartVertices (X : Set E) ∩
      G.edgePartVertices (T : Set E) ⊆ ({a, b} : Set V))
    (hT : (G.restrictEdges T).Reaches a b) :
    G.edgeRank X + G.edgeRank T =
      G.edgeRank (X ∪ T) + (if (G.restrictEdges X).Reaches a b then 1 else 0) := by
  classical
  let := Fintype.ofFinite V
  have h := Submodule.finrank_sup_add_finrank_inf_eq (G.edgeColumnSpan ℚ X) (G.edgeColumnSpan ℚ T)
  rw [← G.edgeColumnSpan_union, whitney_columnSpan_inf_finrank G X T a b hab hboundary hT] at h
  simpa only [G.edgeRank_eq_span] using h.symm

end WhitneyContactRankDefect
end Theorie.Reseaux
namespace Theorie.Reseaux
open Theorie.Matroides
open scoped Matroid
section WhitneyContactReachabilityTransport
variable {V W E F : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype F] [DecidableEq E] [dF :
    DecidableEq F]
open Classical in
omit [Fintype E] [Fintype F] in
theorem whitney_contact_reaches_map_iff [Finite E] [Finite F]
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)
    (X T : Finset E) (a b : V) (c d : W) (hab : a ≠ b) (hcd : c ≠ d)
    (hG : G.edgePartVertices (X : Set E) ∩ G.edgePartVertices (T : Set E) ⊆ ({a, b} : Set V))
    (hH : H.edgePartVertices (X.map f.toEmbedding : Set F) ∩
      H.edgePartVertices (T.map f.toEmbedding : Set F) ⊆ ({c, d} : Set W))
    (hTG : (G.restrictEdges T).Reaches a b)
    (hTH : (H.restrictEdges (T.map f.toEmbedding)).Reaches c d) :
    (G.restrictEdges X).Reaches a b ↔
      (H.restrictEdges (X.map f.toEmbedding)).Reaches c d := by
  classical
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  have hg := whitney_contact_rank_defect G X T a b hab hG hTG
  have hh := whitney_contact_rank_defect H (X.map f.toEmbedding) (T.map f.toEmbedding) c d hcd hH
      hTH
  have hrX := whitney_edgeRank_map_eq G H f hm X
  have hrT := whitney_edgeRank_map_eq G H f hm T
  have hrU := whitney_edgeRank_map_eq G H f hm
    (@max (Finset E) (@Finset.instMax E (fun a b => Classical.propDecidable (a = b))) X T)
  simp only [Finset.map_union] at hrU
  rw [hrX, hrT, hrU] at hg
  have hu : @max (Finset F) (@Finset.instMax F dF) (X.map f.toEmbedding) (T.map f.toEmbedding)
      = @max (Finset F) (@Finset.instMax F (fun a b => Classical.propDecidable (a
      = b))) (X.map f.toEmbedding) (T.map f.toEmbedding) := by
    have hi : dF = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
    rw [hi]
  rw [hu] at hg
  have heq := Nat.add_left_cancel (hg.symm.trans hh)
  constructor
  · intro h
    by_contra hn
    simp [h, hn] at heq
  · intro h
    by_contra hn
    simp [h, hn] at heq

end WhitneyContactReachabilityTransport
end Theorie.Reseaux
namespace Theorie.Reseaux
open Theorie.Matroides
open scoped Matroid
section WhitneyAugmentedRankTransport
variable {V W E F : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype F]
open Classical in
omit [Fintype E] [Fintype F] in
theorem whitney_augmented_rank_map_eq [Finite E] [Finite F]
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)
    (X T : Finset E) (a b : V) (c d : W) (hab : a ≠ b) (hcd : c ≠ d)
    (hG : G.edgePartVertices (X : Set E) ∩ G.edgePartVertices (T : Set E) ⊆ ({a, b} : Set V))
    (hH : H.edgePartVertices (X.map f.toEmbedding : Set F) ∩
      H.edgePartVertices (T.map f.toEmbedding : Set F) ⊆ ({c, d} : Set W))
    (hTG : (G.restrictEdges T).Reaches a b)
    (hTH : (H.restrictEdges (T.map f.toEmbedding)).Reaches c d) :
    (G.addPolarEdge a b).edgeRank (insert none (X.map Function.Embedding.some)) =
      (H.addPolarEdge c d).edgeRank (insert none ((X.map f.toEmbedding).map
          Function.Embedding.some)) := by
  classical
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  have hr := whitney_edgeRank_map_eq G H f hm X
  have hc := whitney_contact_reaches_map_iff G H f hm X T a b c d hab hcd hG hH hTG hTH
  rw [whitney_virtualEdge_rank, whitney_virtualEdge_rank, hr, hc]

open Classical in
omit [Fintype E] [Fintype F] in
theorem whitney_augmented_rank_without_virtual_map_eq [Finite E] [Finite F]
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)
    (X : Finset E) (a b : V) (c d : W) :
    (G.addPolarEdge a b).edgeRank (X.map Function.Embedding.some) =
      (H.addPolarEdge c d).edgeRank ((X.map f.toEmbedding).map Function.Embedding.some) := by
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  rw [Network.edgeRank_addPolarEdge_map_some, Network.edgeRank_addPolarEdge_map_some]
  exact whitney_edgeRank_map_eq G H f hm X

end WhitneyAugmentedRankTransport
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyAugmentedEdgeSets
variable {E F : Type*}
open Classical in
theorem whitney_optionFinset_decomposition (S : Finset (Option E)) :
    S = if none ∈ S then insert none (S.eraseNone.map Function.Embedding.some)
      else S.eraseNone.map Function.Embedding.some := by
  classical
  by_cases hn : none ∈ S
  · simp only [hn, ite_true]
    ext e
    cases e with
    | none => simp [hn]
    | some e => simp
  · simp only [hn, ite_false]
    ext e
    cases e with
    | none => simp [hn]
    | some e => simp

open Classical in
theorem whitney_optionCongr_map_some (f : E ≃ F) (S : Finset E) :
    (S.map Function.Embedding.some).map f.optionCongr.toEmbedding =
      (S.map f.toEmbedding).map Function.Embedding.some := by
  classical
  rw [Finset.map_map, Finset.map_map]
  congr 1

open Classical in
theorem whitney_optionCongr_map_insert_none (f : E ≃ F) (S : Finset E) :
    (insert none (S.map Function.Embedding.some)).map f.optionCongr.toEmbedding =
      insert none ((S.map f.toEmbedding).map Function.Embedding.some) := by
  classical
  rw [Finset.map_insert, whitney_optionCongr_map_some]
  rfl

end WhitneyAugmentedEdgeSets
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
open scoped Matroid
section WhitneyAugmentedRankUniform
variable {V W E F : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype F]
open Classical in
omit [Fintype E] [Fintype F] in
theorem whitney_augmented_rank_uniform_map_eq [Finite E] [Finite F]
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)
    (S : Finset (Option E)) (T : Finset E)
    (a b : V) (c d : W) (hab : a ≠ b) (hcd : c ≠ d)
    (hG : G.edgePartVertices (S.eraseNone : Set E) ∩ G.edgePartVertices (T : Set E) ⊆ ({a,
        b} : Set V))
    (hH : H.edgePartVertices (S.eraseNone.map f.toEmbedding : Set F) ∩
      H.edgePartVertices (T.map f.toEmbedding : Set F) ⊆ ({c, d} : Set W))
    (hTG : (G.restrictEdges T).Reaches a b)
    (hTH : (H.restrictEdges (T.map f.toEmbedding)).Reaches c d) :
    (G.addPolarEdge a b).edgeRank S =
      (H.addPolarEdge c d).edgeRank (S.map f.optionCongr.toEmbedding) := by
  classical
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  have hs := whitney_optionFinset_decomposition S
  by_cases hn : none ∈ S
  · simp only [hn, ite_true] at hs
    conv_lhs => rw [hs]
    conv_rhs => rw [hs, whitney_optionCongr_map_insert_none]
    exact whitney_augmented_rank_map_eq G H f hm S.eraseNone T a b c d hab hcd hG hH hTG hTH
  · simp only [hn, ite_false] at hs
    conv_lhs => rw [hs]
    conv_rhs => rw [hs, whitney_optionCongr_map_some]
    exact whitney_augmented_rank_without_virtual_map_eq G H f hm S.eraseNone a b c d

end WhitneyAugmentedRankUniform
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
open scoped Matroid
section WhitneyAugmentedIncidentMatroid
variable {V E : Type*} [Fintype V] [Fintype E]
omit [Fintype E] in
open Classical in
theorem whitney_augmented_incident_matroid_eq
    (G : Network V E) (P : Finset E)
    (a b : ↥(incidentVerticesFinset G P)) :
    ((G.incidentSubnetwork P).addPolarEdge a b).graphicMatroid =
      ((G.restrictEdges P).addPolarEdge a.val b.val).graphicMatroid := by
  classical
  apply network_graphicMatroid_eq_of_vertexEmbedding _ _ (Function.Embedding.subtype _)
  · intro e
    cases e <;> rfl
  · intro e
    cases e <;> rfl

omit [Fintype E] in
open Classical in
theorem whitney_augmented_incident_rank_eq
    (G : Network V E) (P : Finset E)
    (a b : ↥(incidentVerticesFinset G P)) (S : Finset (Option ↥P)) :
    ((G.incidentSubnetwork P).addPolarEdge a b).edgeRank S =
      ((G.restrictEdges P).addPolarEdge a.val b.val).edgeRank S := by
  rw [← Network.graphicMatroid_natRank, ← Network.graphicMatroid_natRank]
  unfold matroidNatRank
  rw [whitney_augmented_incident_matroid_eq G P a b]

end WhitneyAugmentedIncidentMatroid
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyAugmentedRestriction
variable {V E : Type*}
open Classical in
/-- Include the retained original edges into the augmented edge type. -/
def whitneyAugmentedEdgeEmbedding (P : Finset E) : Option ↥P ↪ Option E where
  toFun := Option.map Subtype.val
  inj' := by
    intro x y h
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y => change none = some y.val at h; contradiction
    | some x =>
      cases y with
      | none => change some x.val = none at h; contradiction
      | some y =>
        change some x.val = some y.val at h
        exact congrArg some (Subtype.ext (Option.some.inj h))

open Classical in
theorem whitney_augmented_restriction_embedding_range (P : Finset E) :
    Set.range (whitneyAugmentedEdgeEmbedding P) =
      (↑(insert none (P.map Function.Embedding.some)) : Set (Option E)) := by
  classical
  ext e
  cases e with
  | none =>
    constructor
    · intro _; simp
    · intro _; exact ⟨none, rfl⟩
  | some e =>
    constructor
    · rintro ⟨x, hx⟩
      cases x with
      | none => change none = some e at hx; contradiction
      | some x =>
        change some x.val = some e at hx
        have he : x.val = e := Option.some.inj hx
        simp [← he]
    · intro he
      have hp : e ∈ P := by simpa using he
      exact ⟨some ⟨e, hp⟩, rfl⟩

end WhitneyAugmentedRestriction
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyAugmentedRestrictionEquiv
variable {E : Type*}
open Classical in
/-- Augmenting an edge subtype gives the same edge type as restricting to the augmentations of its
edges. -/
noncomputable def whitneyAugmentedRestrictionEquiv (P : Finset E) :
    Option ↥P ≃ ↥(insert none (P.map Function.Embedding.some)) := by
  classical
  apply Equiv.ofBijective (fun e => (⟨whitneyAugmentedEdgeEmbedding P e, by
    have h : whitneyAugmentedEdgeEmbedding P e ∈ Set.range (whitneyAugmentedEdgeEmbedding P)
        := ⟨e, rfl⟩
    rw [whitney_augmented_restriction_embedding_range] at h
    exact h⟩ : ↥(insert none (P.map Function.Embedding.some))))
  constructor
  · intro x y h
    exact (whitneyAugmentedEdgeEmbedding P).injective (congrArg Subtype.val h)
  · intro y
    have hy : y.val ∈ Set.range (whitneyAugmentedEdgeEmbedding P) := by
      rw [whitney_augmented_restriction_embedding_range]
      exact y.property
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩

open Classical in
theorem whitneyAugmentedRestrictionEquiv_val (P : Finset E) (e : Option ↥P) :
    (whitneyAugmentedRestrictionEquiv P e).val = whitneyAugmentedEdgeEmbedding P e := rfl

end WhitneyAugmentedRestrictionEquiv
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyAugmentedRestrictionRank
variable {V E : Type*}
open Classical in
theorem whitney_augmented_restriction_rank
    (G : Network V E) (P : Finset E) (a b : V) (S : Finset (Option ↥P)) :
    ((G.restrictEdges P).addPolarEdge a b).edgeRank S =
      (G.addPolarEdge a b).edgeRank (S.map (whitneyAugmentedEdgeEmbedding P)) := by
  classical
  rw [Network.edgeRank_eq_span, Network.edgeRank_eq_span]
  have h : ((G.restrictEdges P).addPolarEdge a b).edgeColumnSpan ℚ S =
      (G.addPolarEdge a b).edgeColumnSpan ℚ (S.map (whitneyAugmentedEdgeEmbedding P)) := by
    unfold Network.edgeColumnSpan
    apply congrArg (Submodule.span ℚ)
    ext x
    constructor
    · rintro ⟨e, rfl⟩
      refine ⟨⟨whitneyAugmentedEdgeEmbedding P e.val, Finset.mem_map.mpr ⟨e.val, e.property,
          rfl⟩⟩, ?_⟩
      rcases e with ⟨e, he⟩
      cases e <;> rfl
    · rintro ⟨e, rfl⟩
      obtain ⟨g, hg, hge⟩ := Finset.mem_map.mp e.property
      refine ⟨⟨g, hg⟩, ?_⟩
      change (((G.restrictEdges P).addPolarEdge a b).incidence ℚ).col g =
        ((G.addPolarEdge a b).incidence ℚ).col e.val
      rw [← hge]
      cases g <;> rfl
  rw [h]

end WhitneyAugmentedRestrictionRank
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyAugmentedEmbeddingTransport
variable {E F : Type*}
open Classical in
theorem whitney_augmented_original_subset (P : Finset E) (S : Finset (Option ↥P)) :
    (S.map (whitneyAugmentedEdgeEmbedding P)).eraseNone ⊆ P := by
  classical
  intro e he
  have hs : some e ∈ S.map (whitneyAugmentedEdgeEmbedding P) := by simpa using he
  obtain ⟨x, hx, hxe⟩ := Finset.mem_map.mp hs
  cases x with
  | none => change none = some e at hxe; contradiction
  | some x =>
    change some x.val = some e at hxe
    exact (Option.some.inj hxe) ▸ x.property

open Classical in
theorem whitney_augmented_embedding_commutes (f : E ≃ F) (P : Finset E)
    (e : Option ↥P) :
    whitneyAugmentedEdgeEmbedding (P.map f.toEmbedding)
      ((whitneyLocalEdgeEquiv f P).optionCongr e) =
        f.optionCongr (whitneyAugmentedEdgeEmbedding P e) := by
  cases e <;> rfl

open Classical in
theorem whitney_augmented_embedding_map_commutes (f : E ≃ F) (P : Finset E)
    (S : Finset (Option ↥P)) :
    (S.map (whitneyLocalEdgeEquiv f P).optionCongr.toEmbedding).map
      (whitneyAugmentedEdgeEmbedding (P.map f.toEmbedding)) =
        (S.map (whitneyAugmentedEdgeEmbedding P)).map f.optionCongr.toEmbedding := by
  rw [Finset.map_map, Finset.map_map]
  congr 1
  apply Function.Embedding.ext
  intro e
  exact whitney_augmented_embedding_commutes f P e

end WhitneyAugmentedEmbeddingTransport
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
open scoped Matroid
section WhitneyAugmentedPieceRank
variable {V W E F : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype F]
open Classical in
omit [Fintype E] [Fintype F] in
theorem whitney_augmented_piece_rank_map_eq [Finite E] [Finite F]
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)
    (P T : Finset E)
    (a b : ↥(incidentVerticesFinset G P))
    (c d : ↥(incidentVerticesFinset H (P.map f.toEmbedding)))
    (hab : a.val ≠ b.val) (hcd : c.val ≠ d.val)
    (hG : G.edgePartVertices (P : Set E) ∩ G.edgePartVertices (T : Set E) ⊆ ({a.val,
        b.val} : Set V))
    (hH : H.edgePartVertices (P.map f.toEmbedding : Set F) ∩
      H.edgePartVertices (T.map f.toEmbedding : Set F) ⊆ ({c.val, d.val} : Set W))
    (hTG : (G.restrictEdges T).Reaches a.val b.val)
    (hTH : (H.restrictEdges (T.map f.toEmbedding)).Reaches c.val d.val)
    (S : Finset (Option ↥P)) :
    ((G.incidentSubnetwork P).addPolarEdge a b).edgeRank S =
      ((H.incidentSubnetwork (P.map f.toEmbedding)).addPolarEdge c d).edgeRank
        (S.map (whitneyLocalEdgeEquiv f P).optionCongr.toEmbedding) := by
  classical
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  rw [whitney_augmented_incident_rank_eq, whitney_augmented_incident_rank_eq]
  rw [whitney_augmented_restriction_rank, whitney_augmented_restriction_rank]
  rw [whitney_augmented_embedding_map_commutes]
  have hs := whitney_augmented_original_subset P S
  have hsF : (S.map (whitneyAugmentedEdgeEmbedding P)).eraseNone.map f.toEmbedding ⊆ P.map
      f.toEmbedding := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp he
    exact Finset.mem_map.mpr ⟨x, hs hx, rfl⟩
  apply whitney_augmented_rank_uniform_map_eq G H f hm _ T _ _ _ _ hab hcd _ _ hTG hTH
  · intro v hv
    exact hG ⟨G.edgePartVertices_mono (by exact_mod_cast hs) hv.1, hv.2⟩
  · intro v hv
    exact hH ⟨H.edgePartVertices_mono (by exact_mod_cast hsF) hv.1, hv.2⟩

end WhitneyAugmentedPieceRank
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
open scoped Matroid
section WhitneyAugmentedPieceMatroid
variable {V W E F : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype F]
open Classical in
omit [Fintype E] [Fintype F] in
theorem whitney_augmented_piece_matroid_equiv [Finite E] [Finite F]
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)
    (P T : Finset E)
    (a b : ↥(incidentVerticesFinset G P))
    (c d : ↥(incidentVerticesFinset H (P.map f.toEmbedding)))
    (hab : a.val ≠ b.val) (hcd : c.val ≠ d.val)
    (hG : G.edgePartVertices (P : Set E) ∩ G.edgePartVertices (T : Set E) ⊆ ({a.val,
        b.val} : Set V))
    (hH : H.edgePartVertices (P.map f.toEmbedding : Set F) ∩
      H.edgePartVertices (T.map f.toEmbedding : Set F) ⊆ ({c.val, d.val} : Set W))
    (hTG : (G.restrictEdges T).Reaches a.val b.val)
    (hTH : (H.restrictEdges (T.map f.toEmbedding)).Reaches c.val d.val) :
    ((G.incidentSubnetwork P).addPolarEdge a b).graphicMatroid.mapEquiv
      (whitneyLocalEdgeEquiv f P).optionCongr =
        ((H.incidentSubnetwork (P.map f.toEmbedding)).addPolarEdge c d).graphicMatroid := by
  classical
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  apply (Network.graphicMatroid_map_eq_iff_indep _ _ _).mpr
  intro I
  let S : Finset (Option ↥P) := I.toFinite.toFinset
  have hs : (S : Set (Option ↥P)) = I := Set.Finite.coe_toFinset _
  have hmap : (↑(S.map (whitneyLocalEdgeEquiv f P).optionCongr.toEmbedding) : Set (Option ↥(P.map
      f.toEmbedding))) = Set.image (whitneyLocalEdgeEquiv f P).optionCongr (S : Set (Option ↥P))
      := by
    exact Finset.coe_map _ _
  rw [← hs, ← hmap]
  rw [Network.graphicMatroid_indep_iff, Network.graphicMatroid_indep_iff]
  unfold Network.IsEdgeIndependent
  rw [Finset.card_map, whitney_augmented_piece_rank_map_eq G H f hm P T a b c d hab hcd hG hH hTG
      hTH S]

end WhitneyAugmentedPieceMatroid
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyContactConnection
variable {V E : Type*} [Fintype V]
open Classical in
theorem whitney_incident_reaches_restrict
    (G : Network V E) (P : Finset E)
    (a b : ↥(incidentVerticesFinset G P))
    (h : (G.incidentSubnetwork P).Reaches a b) :
    (G.restrictEdges P).Reaches a.val b.val := by
  exact (network_reaches_iff_of_vertexEmbedding
    (G.incidentSubnetwork P) (G.restrictEdges P)
    (Function.Embedding.subtype _) (fun _ => rfl) (fun _ => rfl) a b).mp h

end WhitneyContactConnection
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyComplementContactConnection
variable {V E : Type*} [Fintype V]
open Classical in
theorem whitney_contacts_reaches_of_incident_connected
    (G : Network V E) (T : Finset E) (a b : V)
    (ha : a ∈ G.edgePartVertices (T : Set E))
    (hb : b ∈ G.edgePartVertices (T : Set E))
    (hc : ∀ u v, (G.incidentSubnetwork T).Reaches u v) :
    (G.restrictEdges T).Reaches a b := by
  classical
  have haT : a ∈ incidentVerticesFinset G T := by
    change a ∈ (incidentVerticesFinset G T : Set V)
    rw [G.coe_incidentVerticesFinset_eq_edgePartVertices]
    exact ha
  have hbT : b ∈ incidentVerticesFinset G T := by
    change b ∈ (incidentVerticesFinset G T : Set V)
    rw [G.coe_incidentVerticesFinset_eq_edgePartVertices]
    exact hb
  exact whitney_incident_reaches_restrict G T ⟨a, haT⟩ ⟨b, hbT⟩ (hc _ _)

end WhitneyComplementContactConnection
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyPieceContactData
variable {V E : Type*} [Fintype V] [Fintype E]
open Classical in
theorem whitney_piece_contact_data
    (G : Network V E) (P : Finset E) (a b : V)
    (hb : G.edgePartBoundary (P : Set E) = ({a,b} : Set V))
    (hc : ∀ u v, (G.incidentSubnetwork (Finset.univ \ P)).Reaches u v) :
    ∃ (x y : ↥(incidentVerticesFinset G P)),
      x.val = a ∧ y.val = b ∧
      G.edgePartVertices (P : Set E) ∩
        G.edgePartVertices ((Finset.univ \ P : Finset E) : Set E) = ({a,b} : Set V) ∧
      (G.restrictEdges (Finset.univ \ P)).Reaches a b := by
  classical
  have hu : P ∪ (Finset.univ \ P) = Finset.univ := by ext e; simp
  have hd : Disjoint P (Finset.univ \ P) := by
    rw [Finset.disjoint_left]
    intro e he ht
    exact (Finset.mem_sdiff.mp ht).2 he
  have hi := whitney_partition_boundary_eq_inter G P (Finset.univ \ P) hu hd
  have hpair : G.edgePartVertices (P : Set E) ∩
      G.edgePartVertices ((Finset.univ \ P : Finset E) : Set E) = ({a,b} : Set V) := by
    rw [G.coe_incidentVerticesFinset_eq_edgePartVertices,
        G.coe_incidentVerticesFinset_eq_edgePartVertices] at hi
    exact hi.symm.trans hb
  have ha : a ∈ G.edgePartVertices (P : Set E) ∩
      G.edgePartVertices ((Finset.univ \ P : Finset E) : Set E) := by rw [hpair]; simp
  have hbmem : b ∈ G.edgePartVertices (P : Set E) ∩
      G.edgePartVertices ((Finset.univ \ P : Finset E) : Set E) := by rw [hpair]; simp
  have haP : a ∈ incidentVerticesFinset G P := by
    change a ∈ (incidentVerticesFinset G P : Set V)
    rw [G.coe_incidentVerticesFinset_eq_edgePartVertices]
    exact ha.1
  have hbP : b ∈ incidentVerticesFinset G P := by
    change b ∈ (incidentVerticesFinset G P : Set V)
    rw [G.coe_incidentVerticesFinset_eq_edgePartVertices]
    exact hbmem.1
  exact ⟨⟨a, haP⟩, ⟨b, hbP⟩, rfl, rfl, hpair,
    whitney_contacts_reaches_of_incident_connected G (Finset.univ \ P) a b ha.2 hbmem.2 hc⟩

end WhitneyPieceContactData
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
open scoped Matroid
section WhitneyAdmissiblePieceAugmentation
variable {V W E F : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype F]
open Classical in
omit [Fintype F] in
theorem whitney_admissible_piece_augmented_equiv [Finite F]
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)
    (hc : MatroidCircuitConnected G.graphicMatroid)
    (P : Finset E) (hp : G.IsGraphicBlockCandidate P)
    (hq : (Finset.univ \ P).Nonempty)
    (a b : V) (hab : a ≠ b)
    (hb : G.edgePartBoundary (P : Set E) = ({a,b} : Set V)) :
    ∃ (x y : ↥(incidentVerticesFinset G P))
      (u v : ↥(incidentVerticesFinset H (P.map f.toEmbedding))),
      x.val = a ∧ y.val = b ∧ x ≠ y ∧ u ≠ v ∧
      H.edgePartBoundary (P.map f.toEmbedding : Set F) = ({u.val,v.val} : Set W) ∧
      ((G.incidentSubnetwork P).addPolarEdge x y).graphicMatroid.mapEquiv
        (whitneyLocalEdgeEquiv f P).optionCongr =
        ((H.incidentSubnetwork (P.map f.toEmbedding)).addPolarEdge u v).graphicMatroid := by
  classical
  let := Fintype.ofFinite F
  obtain ⟨_, hcH, c, d, hcd, hbH⟩ := whitney_twoContact_piece_map G H f hm hc P hp hq a b hab hb
  have hcomp : ((P : Set E)ᶜ).Nonempty := by
    obtain ⟨e, he⟩ := hq
    exact ⟨e, (Finset.mem_sdiff.mp he).2⟩
  have hcG := whitney_piece_connected G hc P hcomp a b (le_of_eq hb)
  have hTcomp : (((Finset.univ \ P : Finset E) : Set E)ᶜ).Nonempty := by
    obtain ⟨e, he⟩ := hp.1
    exact ⟨e, fun ht => (Finset.mem_sdiff.mp ht).2 he⟩
  have hTboundary : G.edgePartBoundary ((Finset.univ \ P : Finset E) : Set E) ⊆ ({a,b} : Set V)
      := by
    have heq : ((Finset.univ \ P : Finset E) : Set E) = (P : Set E)ᶜ := by ext e; simp
    rw [heq]
    simpa [Network.edgePartBoundary, Set.inter_comm] using (le_of_eq hb : G.edgePartBoundary (P :
        Set E) ⊆ ({a,b} : Set V))
  have hcT := whitney_piece_connected G hc (Finset.univ \ P) hTcomp a b hTboundary
  obtain ⟨x, y, hx, hy, hiG, hrG⟩ := whitney_piece_contact_data G P a b hb hcT
  obtain ⟨u, v, hu, hv, hiH, hrH⟩ := whitney_piece_contact_data H (P.map f.toEmbedding) c d hbH hcH
  have hmap : (Finset.univ \ P).map f.toEmbedding = Finset.univ \ P.map f.toEmbedding := by
    ext e
    obtain ⟨z, rfl⟩ := f.surjective e
    simp
  have hxy : x.val ≠ y.val := by simpa [hx, hy] using hab
  have huv : u.val ≠ v.val := by simpa [hu, hv] using hcd
  refine ⟨x, y, u, v, hx, hy, fun h => hxy (congrArg Subtype.val h),
      fun h => huv (congrArg Subtype.val h), ?_, ?_⟩
  · simpa [hu, hv] using hbH
  · apply whitney_augmented_piece_matroid_equiv G H f hm P (Finset.univ \ P) x y u v hxy huv
    · rw [hx, hy, hiG]
    · rw [hmap, hu, hv, hiH]
    · simpa [hx, hy] using hrG
    · rw [hmap, hu, hv]
      exact hrH

end WhitneyAdmissiblePieceAugmentation
end Theorie.Reseaux

namespace Theorie.Reseaux
open scoped Matroid
section WhitneyAugmentedCircuitTransport
variable {V W E F : Type*} [Fintype V] [Fintype W]
open Classical in
theorem whitney_augmented_circuit_map_iff
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (a b : V) (c d : W)
    (hm : (G.addPolarEdge a b).graphicMatroid.mapEquiv f.optionCongr =
      (H.addPolarEdge c d).graphicMatroid)
    (C : Set (Option E)) :
    (G.addPolarEdge a b).graphicMatroid.IsCircuit C ↔
      (H.addPolarEdge c d).graphicMatroid.IsCircuit (Set.image f.optionCongr C) := by
  exact (Network.graphicMatroid_map_eq_iff_circuit _ _ _).mp hm C
end WhitneyAugmentedCircuitTransport

section WhitneyVirtualEdgeRemoval
variable {E F : Type*}
open Classical in
theorem whitney_virtual_mem_map_iff (f : E ≃ F) (S : Finset (Option E)) :
    none ∈ S.map f.optionCongr.toEmbedding ↔ none ∈ S := by
  constructor
  · intro h
    obtain ⟨e, he, heq⟩ := Finset.mem_map.mp h
    cases e with
    | none => exact he
    | some e => change some (f e) = none at heq; contradiction
  · intro h
    exact Finset.mem_map.mpr ⟨none, h, rfl⟩

open Classical in
theorem whitney_eraseNone_map_commutes (f : E ≃ F) (S : Finset (Option E)) :
    (S.map f.optionCongr.toEmbedding).eraseNone = S.eraseNone.map f.toEmbedding := by
  ext y
  constructor
  · intro h
    have hy : some y ∈ S.map f.optionCongr.toEmbedding := by simpa using h
    obtain ⟨e, he, heq⟩ := Finset.mem_map.mp hy
    cases e with
    | none => change none = some y at heq; contradiction
    | some e =>
      change some (f e) = some y at heq
      exact Finset.mem_map.mpr ⟨e, by simpa using he, Option.some.inj heq⟩
  · intro h
    obtain ⟨e, he, heq⟩ := Finset.mem_map.mp h
    have hs : some e ∈ S := by simpa using he
    have hy : some y ∈ S.map f.optionCongr.toEmbedding :=
      Finset.mem_map.mpr ⟨some e, hs, congrArg some heq⟩
    simpa using hy

end WhitneyVirtualEdgeRemoval
end Theorie.Reseaux
namespace Theorie.Reseaux
section WhitneyAugmentedPartitionProperties
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
open Classical in
theorem whitney_augmented_piece_noIsolated
    (G : Network V E) (A : Finset E)
    (a b v : ↥(incidentVerticesFinset G A)) :
    ∃ e : Option ↥A, ((G.incidentSubnetwork A).addPolarEdge a b).tail e = v ∨
      ((G.incidentSubnetwork A).addPolarEdge a b).head e = v := by
  obtain ⟨e, he⟩ := G.incidentSubnetwork_every_vertex_incident A v
  exact ⟨some e, he⟩

end WhitneyAugmentedPartitionProperties
end Theorie.Reseaux
namespace Theorie.Reseaux
section WhitneyAugmentedPartitionCard
variable {E : Type*} [Fintype E] [DecidableEq E]

open Classical in
theorem whitney_augmented_partition_card_lt
    (A B : Finset E)
    (hu : A ∪ B = Finset.univ) (hd : Disjoint A B)
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) :
    Fintype.card (Option ↥A) < Fintype.card E ∧
      Fintype.card (Option ↥B) < Fintype.card E := by
  have h := Finset.card_union_of_disjoint hd
  rw [hu, Finset.card_univ] at h
  simp only [Fintype.card_option, Fintype.card_coe]
  omega

end WhitneyAugmentedPartitionCard
end Theorie.Reseaux
namespace Theorie.Reseaux
section WhitneyBothAugmentedMatroids
variable {V W E F : Type*}
variable [Fintype V] [Fintype W] [Fintype E] [Fintype F]

open Classical in
omit [Fintype E] [Fintype F] in
theorem whitney_partition_augmented_matroid_equiv [Finite E] [Finite F]
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)
    (A B : Finset E)
    (a b : ↥(incidentVerticesFinset G A))
    (c d : ↥(incidentVerticesFinset G B))
    (x y : ↥(incidentVerticesFinset H (A.map f.toEmbedding)))
    (z w : ↥(incidentVerticesFinset H (B.map f.toEmbedding)))
    (hac : a.val = c.val) (hbd : b.val = d.val)
    (hxz : x.val = z.val) (hyw : y.val = w.val)
    (hab : a.val ≠ b.val) (hxy : x.val ≠ y.val)
    (hG : (incidentVerticesFinset G A : Set V) ∩
      (incidentVerticesFinset G B : Set V) = ({a.val, b.val} : Set V))
    (hH : (incidentVerticesFinset H (A.map f.toEmbedding) : Set W) ∩
      (incidentVerticesFinset H (B.map f.toEmbedding) : Set W) = ({x.val, y.val} : Set W))
    (hGA : (G.incidentSubnetwork A).Reaches a b)
    (hGB : (G.incidentSubnetwork B).Reaches c d)
    (hHA : (H.incidentSubnetwork (A.map f.toEmbedding)).Reaches x y)
    (hHB : (H.incidentSubnetwork (B.map f.toEmbedding)).Reaches z w) :
    ((G.incidentSubnetwork A).addPolarEdge a b).graphicMatroid.mapEquiv
      (whitneyLocalEdgeEquiv f A).optionCongr =
        ((H.incidentSubnetwork (A.map f.toEmbedding)).addPolarEdge x y).graphicMatroid ∧
    ((G.incidentSubnetwork B).addPolarEdge c d).graphicMatroid.mapEquiv
      (whitneyLocalEdgeEquiv f B).optionCongr =
        ((H.incidentSubnetwork (B.map f.toEmbedding)).addPolarEdge z w).graphicMatroid := by
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  have iG : G.edgePartVertices (A : Set E) ∩ G.edgePartVertices (B : Set E) = ({a.val,
      b.val} : Set V) := by
    simpa only [G.coe_incidentVerticesFinset_eq_edgePartVertices] using hG
  have iH : H.edgePartVertices (A.map f.toEmbedding : Set F) ∩ H.edgePartVertices (B.map
      f.toEmbedding : Set F) = ({x.val, y.val} : Set W) := by
    simpa only [H.coe_incidentVerticesFinset_eq_edgePartVertices] using hH
  have jG : G.edgePartVertices (B : Set E) ∩ G.edgePartVertices (A : Set E) = ({c.val,
      d.val} : Set V) := by
    calc
      _ = G.edgePartVertices (A : Set E) ∩ G.edgePartVertices (B : Set E) := Set.inter_comm _ _
      _ = ({a.val, b.val} : Set V) := iG
      _ = ({c.val, d.val} : Set V) := by rw [hac, hbd]
  have jH : H.edgePartVertices (B.map f.toEmbedding : Set F) ∩ H.edgePartVertices (A.map
      f.toEmbedding : Set F) = ({z.val, w.val} : Set W) := by
    calc
      _ = H.edgePartVertices (A.map f.toEmbedding : Set F) ∩ H.edgePartVertices (B.map
          f.toEmbedding : Set F) := Set.inter_comm _ _
      _ = ({x.val, y.val} : Set W) := iH
      _ = ({z.val, w.val} : Set W) := by rw [hxz, hyw]
  have hcd : c.val ≠ d.val := by simpa only [← hac, ← hbd] using hab
  have hzw : z.val ≠ w.val := by simpa only [← hxz, ← hyw] using hxy
  have rGB : (G.restrictEdges B).Reaches a.val b.val := by
    simpa only [← hac, ← hbd] using (whitney_incident_reaches_restrict G B c d hGB)
  have rGA : (G.restrictEdges A).Reaches c.val d.val := by
    simpa only [hac, hbd] using (whitney_incident_reaches_restrict G A a b hGA)
  have rHB : (H.restrictEdges (B.map f.toEmbedding)).Reaches x.val y.val := by
    simpa only [← hxz, ← hyw] using (whitney_incident_reaches_restrict H (B.map f.toEmbedding) z w
        hHB)
  have rHA : (H.restrictEdges (A.map f.toEmbedding)).Reaches z.val w.val := by
    simpa only [hxz, hyw] using (whitney_incident_reaches_restrict H (A.map f.toEmbedding) x y hHA)
  exact ⟨whitney_augmented_piece_matroid_equiv G H f hm A B a b x y hab hxy iG.le iH.le rGB rHB,
    whitney_augmented_piece_matroid_equiv G H f hm B A c d z w hcd hzw jG.le jH.le rGA rHA⟩

end WhitneyBothAugmentedMatroids
end Theorie.Reseaux
