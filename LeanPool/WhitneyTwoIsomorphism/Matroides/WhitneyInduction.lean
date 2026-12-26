/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Matroides.WhitneyVirtualEdges
public import LeanPool.WhitneyTwoIsomorphism.Matroides.WhitneyCircuitPermutations
public import LeanPool.WhitneyTwoIsomorphism.Graphes.WhitneyVirtualSubstitution

/-!
# Whitney induction and recomposition

Recomposition of augmented pieces and strong induction on the number of edges
for the Whitney two-isomorphism theorem.
-/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

namespace Theorie.Reseaux
section WhitneyPartitionConnectedParts
open Theorie.Matroides
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem whitney_partition_connected_parts
    (G : Network V E)
    (hc : MatroidCircuitConnected G.graphicMatroid)
    (A B : Finset E)
    (hu : A ∪ B = Finset.univ) (hd : Disjoint A B)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (a b : V)
    (hb : G.edgePartBoundary (A : Set E) = ({a, b} : Set V)) :
    (∀ u v, (G.incidentSubnetwork A).Reaches u v) ∧
      (∀ u v, (G.incidentSubnetwork B).Reaches u v) := by
  obtain ⟨e, he⟩ := hA
  obtain ⟨f, hf⟩ := hB
  have hAc : ((A : Set E)ᶜ).Nonempty := by
    refine ⟨f, ?_⟩
    change f ∉ A
    exact fun h => Finset.disjoint_left.mp hd h hf
  have hBc : ((B : Set E)ᶜ).Nonempty := by
    refine ⟨e, ?_⟩
    change e ∉ B
    exact fun h => Finset.disjoint_left.mp hd he h
  have hbB : G.edgePartBoundary (B : Set E) = ({a, b} : Set V) :=
    (whitney_partition_boundary_symm G A B hu hd).symm.trans hb
  exact ⟨whitney_piece_connected G hc A hAc a b hb.le,
    whitney_piece_connected G hc B hBc a b hbB.le⟩

end WhitneyPartitionConnectedParts
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyPartitionMapData
variable {E F : Type*} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]

theorem whitney_partition_map_data
    (f : E ≃ F) (A B : Finset E)
    (hu : A ∪ B = Finset.univ) (hd : Disjoint A B) :
    A.map f.toEmbedding ∪ B.map f.toEmbedding = Finset.univ ∧
      Disjoint (A.map f.toEmbedding) (B.map f.toEmbedding) ∧
      (A.map f.toEmbedding).card = A.card ∧
      (B.map f.toEmbedding).card = B.card := by
  refine ⟨?_, ?_, Finset.card_map _, Finset.card_map _⟩
  · ext y
    constructor
    · intro _
      exact Finset.mem_univ y
    · intro _
      have hx : f.symm y ∈ A ∪ B := by
        rw [hu]
        exact Finset.mem_univ _
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_map.mpr
          ⟨f.symm y, hx, f.apply_symm_apply y⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_map.mpr
          ⟨f.symm y, hx, f.apply_symm_apply y⟩))
  · apply Finset.disjoint_left.mpr
    intro y hyA hyB
    obtain ⟨x, hx, hxy⟩ := Finset.mem_map.mp hyA
    obtain ⟨z, hz, hzy⟩ := Finset.mem_map.mp hyB
    have he : x = z := f.injective (hxy.trans hzy.symm)
    subst z
    exact Finset.disjoint_left.mp hd hx hz

end WhitneyPartitionMapData
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyPartitionEquivNaturality
variable {E F : Type*} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]

theorem whitney_partition_edgeEquiv_naturality
    (f : E ≃ F) (A B : Finset E)
    (hu : A ∪ B = Finset.univ) (hd : Disjoint A B)
    (huF : A.map f.toEmbedding ∪ B.map f.toEmbedding = Finset.univ)
    (hdF : Disjoint (A.map f.toEmbedding) (B.map f.toEmbedding)) :
    (Equiv.sumCongr (whitneyLocalEdgeEquiv f A) (whitneyLocalEdgeEquiv f B)).trans
      (whitneyPartitionEdgeEquiv (A.map f.toEmbedding) (B.map f.toEmbedding) huF hdF) =
        (whitneyPartitionEdgeEquiv A B hu hd).trans f := by
  ext x
  cases x with
  | inl e => rfl
  | inr e => rfl

end WhitneyPartitionEquivNaturality
end Theorie.Reseaux
namespace Theorie.Reseaux
section WhitneyAugmentedPartitionRecomposition
universe u v
variable {V W : Type u} {E F : Type v}
variable [Fintype V] [Fintype W] [Fintype E] [Fintype F]
variable [DecidableEq E] [DecidableEq F]

open Classical in
omit [DecidableEq F] [Fintype F] in
theorem whitney_partition_augmented_recomposition [Finite F]
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (A B : Finset E)
    (hu : A ∪ B = Finset.univ) (hd : Disjoint A B)
    (hiG : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (hiH : ∀ v : W, ∃ e : F, H.tail e = v ∨ H.head e = v)
    (a b : ↥(incidentVerticesFinset G A))
    (c d : ↥(incidentVerticesFinset G B))
    (x y : ↥(incidentVerticesFinset H (A.map f.toEmbedding)))
    (z w : ↥(incidentVerticesFinset H (B.map f.toEmbedding)))
    (hac : a.val = c.val) (hbd : b.val = d.val)
    (hxz : x.val = z.val) (hyw : y.val = w.val)
    (hab : a ≠ b) (hcd : c ≠ d) (hxy : x ≠ y) (hzw : z ≠ w)
    (hG : (incidentVerticesFinset G A : Set V) ∩
      (incidentVerticesFinset G B : Set V) = ({a.val, b.val} : Set V))
    (hH : (incidentVerticesFinset H (A.map f.toEmbedding) : Set W) ∩
      (incidentVerticesFinset H (B.map f.toEmbedding) : Set W) = ({x.val, y.val} : Set W))
    (hA : WhitneyTwoIsomorphic ((G.incidentSubnetwork A).addPolarEdge a b)
      ((H.incidentSubnetwork (A.map f.toEmbedding)).addPolarEdge x y)
      (whitneyLocalEdgeEquiv f A).optionCongr)
    (hB : WhitneyTwoIsomorphic ((G.incidentSubnetwork B).addPolarEdge c d)
      ((H.incidentSubnetwork (B.map f.toEmbedding)).addPolarEdge z w)
      (whitneyLocalEdgeEquiv f B).optionCongr) :
    WhitneyTwoIsomorphic G H f := by
  classical
  let := Fintype.ofFinite F
  obtain ⟨huF, hdF, _, _⟩ := whitney_partition_map_data f A B hu hd
  have hg := whitney_partition_glue_twoIsomorphic G A B hu hd hiG a b c d hac hbd hG
  have hh := whitney_partition_glue_twoIsomorphic H _ _ huF hdF hiH x y z w hxz hyw hH
  have hl := whitneyGlue_transport_both
    (G.incidentSubnetwork A) (H.incidentSubnetwork (A.map f.toEmbedding))
    (G.incidentSubnetwork B) (H.incidentSubnetwork (B.map f.toEmbedding))
    a b x y c d z w (whitneyLocalEdgeEquiv f A) (whitneyLocalEdgeEquiv f B)
    hab hxy hcd hzw hA hB
  have glue_congr {X Y : Type u} {I J : Type v} (P : Network X I) (Q : Network Y J)
      (a b : X) (c d : Y) (i j : DecidableEq Y) :
      @whitneyGlue X Y I J i P Q a b c d =
        @whitneyGlue X Y I J j P Q a b c d := by
    have he : i = j := Subsingleton.elim _ _
    cases he
    rfl
  have hl2 : WhitneyTwoIsomorphic
      (whitneyGlue (G.incidentSubnetwork A) (G.incidentSubnetwork B) a b c d)
      (whitneyGlue (H.incidentSubnetwork (A.map f.toEmbedding))
        (H.incidentSubnetwork (B.map f.toEmbedding)) x y z w)
      (Equiv.sumCongr (whitneyLocalEdgeEquiv f A) (whitneyLocalEdgeEquiv f B)) := by
    convert hl using 1
    · exact glue_congr (G.incidentSubnetwork A) (G.incidentSubnetwork B) a b c d _ _
    · exact glue_congr (H.incidentSubnetwork (A.map f.toEmbedding)) (H.incidentSubnetwork (B.map
        f.toEmbedding)) x y z w _ _
  have ht := whitneyTwoIsomorphic_trans (whitneyTwoIsomorphic_symm hg)
    (whitneyTwoIsomorphic_trans hl2 hh)
  rw [whitney_partition_edgeEquiv_naturality f A B hu hd huF hdF] at ht
  simpa only [← Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.refl_trans] using ht

end WhitneyAugmentedPartitionRecomposition
end Theorie.Reseaux
namespace Theorie.Reseaux
section WhitneyPartitionInductionStep
open Theorie.Matroides
universe u v
variable {V W : Type u} {E F : Type v}
variable [Fintype V] [Fintype W] [Fintype E] [Fintype F]

omit [Fintype F] in
open Classical in
theorem whitney_augmented_piece_apply_induction
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (A : Finset E)
    (a b : ↥(incidentVerticesFinset G A))
    (x y : ↥(incidentVerticesFinset H (A.map f.toEmbedding)))
    (hs : Fintype.card (Option ↥A) < Fintype.card E)
    (hm : ((G.incidentSubnetwork A).addPolarEdge a b).graphicMatroid.mapEquiv
      (whitneyLocalEdgeEquiv f A).optionCongr =
      ((H.incidentSubnetwork (A.map f.toEmbedding)).addPolarEdge x y).graphicMatroid)
    (ih : ∀ {P Q : Type u} {I J : Type v}
      [Fintype P] [Fintype Q] [Fintype I] [Fintype J]
      (R : Network P I) (S : Network Q J) (p : I ≃ J),
      Fintype.card I < Fintype.card E →
      R.graphicMatroid.mapEquiv p = S.graphicMatroid →
      (∀ r : P, ∃ i : I, R.tail i = r ∨ R.head i = r) →
      (∀ s : Q, ∃ j : J, S.tail j = s ∨ S.head j = s) →
      WhitneyTwoIsomorphic R S p) :
    WhitneyTwoIsomorphic ((G.incidentSubnetwork A).addPolarEdge a b)
      ((H.incidentSubnetwork (A.map f.toEmbedding)).addPolarEdge x y)
      (whitneyLocalEdgeEquiv f A).optionCongr := by
  have hmClassical : (@Network.graphicMatroid _ _ _ (Classical.decEq _) ((G.incidentSubnetwork
      A).addPolarEdge a b)).mapEquiv (whitneyLocalEdgeEquiv f A).optionCongr
      = @Network.graphicMatroid _ _ _ (Classical.decEq _) ((H.incidentSubnetwork (A.map
      f.toEmbedding)).addPolarEdge x y) := by
    rw [whitney_graphicMatroid_decEq_congr ((G.incidentSubnetwork A).addPolarEdge a b)
        (Classical.decEq _) (inferInstance : DecidableEq (Option ↥A)),
        whitney_graphicMatroid_decEq_congr ((H.incidentSubnetwork (A.map
        f.toEmbedding)).addPolarEdge x y) (Classical.decEq _) (inferInstance : DecidableEq (Option
        ↥(A.map f.toEmbedding)))]
    exact hm
  exact ih ((G.incidentSubnetwork A).addPolarEdge a b)
    ((H.incidentSubnetwork (A.map f.toEmbedding)).addPolarEdge x y)
    (whitneyLocalEdgeEquiv f A).optionCongr hs hmClassical
    (whitney_augmented_piece_noIsolated G A a b)
    (whitney_augmented_piece_noIsolated H _ x y)

open Classical in
omit [Fintype F] in
theorem whitney_partition_induction_step [Finite F]
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)
    (hcG : MatroidCircuitConnected G.graphicMatroid)
    (hcH : MatroidCircuitConnected H.graphicMatroid)
    (hiG : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (hiH : ∀ v : W, ∃ e : F, H.tail e = v ∨ H.head e = v)
    (A B : Finset E)
    (hu : A ∪ B = Finset.univ) (hd : Disjoint A B)
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card)
    (a b : V) (x y : W) (hab : a ≠ b) (hxy : x ≠ y)
    (hbG : G.edgePartBoundary (A : Set E) = ({a,b} : Set V))
    (hbH : H.edgePartBoundary (A.map f.toEmbedding : Set F) = ({x,y} : Set W))
    (ih : ∀ {P Q : Type u} {I J : Type v}
      [Fintype P] [Fintype Q] [Fintype I] [Fintype J]
      (R : Network P I) (S : Network Q J) (p : I ≃ J),
      Fintype.card I < Fintype.card E →
      R.graphicMatroid.mapEquiv p = S.graphicMatroid →
      (∀ r : P, ∃ i : I, R.tail i = r ∨ R.head i = r) →
      (∀ s : Q, ∃ j : J, S.tail j = s ∨ S.head j = s) →
      WhitneyTwoIsomorphic R S p) :
    WhitneyTwoIsomorphic G H f := by
  let := Fintype.ofFinite F
  obtain ⟨huF, hdF, hAF, hBF⟩ := whitney_partition_map_data f A B hu hd
  have hnA : A.Nonempty := Finset.card_pos.mp (by omega)
  have hnB : B.Nonempty := Finset.card_pos.mp (by omega)
  have hnAF : (A.map f.toEmbedding).Nonempty := Finset.card_pos.mp (by omega)
  have hnBF : (B.map f.toEmbedding).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a₁, b₁, a₂, b₂, ha₁, hb₁, ha₂, hb₂, hne₁, hne₂, hI⟩ :=
    whitney_partition_contacts G A B hu hd a b hab hbG
  obtain ⟨x₁, y₁, x₂, y₂, hx₁, hy₁, hx₂, hy₂, hnf₁, hnf₂, hJ⟩ :=
    whitney_partition_contacts H _ _ huF hdF x y hxy hbH
  obtain ⟨hcA, hcB⟩ := whitney_partition_connected_parts G hcG A B hu hd hnA hnB a b hbG
  obtain ⟨hcAF, hcBF⟩ := whitney_partition_connected_parts H hcH _ _ huF hdF hnAF hnBF x y hbH
  have hac : a₁.val = a₂.val := ha₁.trans ha₂.symm
  have hbd : b₁.val = b₂.val := hb₁.trans hb₂.symm
  have hxz : x₁.val = x₂.val := hx₁.trans hx₂.symm
  have hyw : y₁.val = y₂.val := hy₁.trans hy₂.symm
  have hvG : a₁.val ≠ b₁.val := by simpa only [ha₁, hb₁] using hab
  have hvH : x₁.val ≠ y₁.val := by simpa only [hx₁, hy₁] using hxy
  obtain ⟨hmA, hmB⟩ := whitney_partition_augmented_matroid_equiv G H f hm A B
    a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ hac hbd hxz hyw hvG hvH hI hJ
    (hcA a₁ b₁) (hcB a₂ b₂) (hcAF x₁ y₁) (hcBF x₂ y₂)
  obtain ⟨hsA, hsB⟩ := whitney_augmented_partition_card_lt A B hu hd hA hB
  have hlocalA := whitney_augmented_piece_apply_induction G H f A a₁ b₁ x₁ y₁ hsA hmA ih
  have hlocalB := whitney_augmented_piece_apply_induction G H f B a₂ b₂ x₂ y₂ hsB hmB ih
  exact whitney_partition_augmented_recomposition G H f A B hu hd hiG hiH
    a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ hac hbd hxz hyw hne₁ hne₂ hnf₁ hnf₂ hI hJ hlocalA hlocalB

end WhitneyPartitionInductionStep
end Theorie.Reseaux
namespace Theorie.Reseaux
section WhitneyNontrivialPieceInduction
open Theorie.Matroides
universe u v
variable {V W : Type u} {E F : Type v}
variable [Fintype V] [Fintype W] [Fintype E] [Fintype F]

open Classical in
omit [Fintype F] in
theorem whitney_nontrivial_piece_induction [Finite F]
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)
    (hcG : MatroidCircuitConnected G.graphicMatroid)
    (hcH : MatroidCircuitConnected H.graphicMatroid)
    (hiG : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (hiH : ∀ v : W, ∃ e : F, H.tail e = v ∨ H.head e = v)
    (P : Finset E) (hp : G.IsGraphicBlockCandidate P)
    (hP : 2 ≤ P.card) (hsmall : P.card + 1 < Fintype.card E)
    (a b : V) (hab : a ≠ b)
    (hb : G.edgePartBoundary (P : Set E) = ({a,b} : Set V))
    (ih : ∀ {R S : Type u} {I J : Type v}
      [Fintype R] [Fintype S] [Fintype I] [Fintype J]
      (K : Network R I) (L : Network S J) (p : I ≃ J),
      Fintype.card I < Fintype.card E →
      K.graphicMatroid.mapEquiv p = L.graphicMatroid →
      (∀ r : R, ∃ i : I, K.tail i = r ∨ K.head i = r) →
      (∀ s : S, ∃ j : J, L.tail j = s ∨ L.head j = s) →
      WhitneyTwoIsomorphic K L p) :
    WhitneyTwoIsomorphic G H f := by
  let := Fintype.ofFinite F
  let Q : Finset E := Finset.univ \ P
  have hQ : 2 ≤ Q.card := by
    dsimp [Q]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega
  have hn : Q.Nonempty := Finset.card_pos.mp (by omega)
  have hu : P ∪ Q = Finset.univ := by
    ext e
    simp [Q]
  have hd : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro e he hq
    exact (Finset.mem_sdiff.mp hq).2 he
  obtain ⟨_, _, x, y, hxy, hbH⟩ :=
    whitney_twoContact_piece_map G H f hm hcG P hp hn a b hab hb
  exact whitney_partition_induction_step G H f hm hcG hcH hiG hiH
    P Q hu hd hP hQ a b x y hab hxy hb hbH ih

end WhitneyNontrivialPieceInduction
end Theorie.Reseaux
namespace Theorie.Reseaux
section WhitneyCircuitInduction
open Theorie.Matroides
universe u v
variable {V W : Type u} {E F : Type v}
variable [Fintype V] [Fintype W] [Fintype E] [Fintype F]

open Classical in
omit [Fintype F] in
theorem whitney_circuit_induction [Finite F]
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)
    (hC : G.graphicMatroid.IsCircuit (Set.univ : Set E))
    (hiG : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (hiH : ∀ w : W, ∃ j : F, H.tail j = w ∨ H.head j = w)
    (hcard : 4 ≤ Fintype.card E)
    (hn : ∃ e g : E, e ≠ g)
    (ih : ∀ {R S : Type u} {I J : Type v}
      [Fintype R] [Fintype S] [Fintype I] [Fintype J]
      (K : Network R I) (L : Network S J) (p : I ≃ J),
      Fintype.card I < Fintype.card E →
      K.graphicMatroid.mapEquiv p = L.graphicMatroid →
      (∀ r : R, ∃ i : I, K.tail i = r ∨ K.head i = r) →
      (∀ s : S, ∃ j : J, L.tail j = s ∨ L.head j = s) →
      WhitneyTwoIsomorphic K L p) :
    WhitneyTwoIsomorphic G H f := by
  let := Fintype.ofFinite F
  have hD : H.graphicMatroid.IsCircuit (Set.univ : Set F) := by
    have hh := (G.graphicMatroid_map_eq_iff_circuit H f).mp hm Set.univ
    simpa using hh.mp hC
  have hcG := whitney_circuit_matroid_connected G hC
  have hcH := whitney_circuit_matroid_connected H hD
  have hcardF := Fintype.card_congr f
  obtain ⟨e, e₀, he₀⟩ := hn
  have hnF : ∃ i j : F, i ≠ j := ⟨f e, f e₀, fun h => he₀ (f.injective h)⟩
  obtain ⟨g, a, b, heg, hab, hbG⟩ :=
    whitney_circuit_exists_adjacent_partition G hC hiG (by omega) ⟨e,e₀,he₀⟩ e
  obtain ⟨k, x, y, hek, hxy, hbH⟩ :=
    whitney_circuit_exists_adjacent_partition H hD hiH (by omega) hnF (f e)
  obtain ⟨q, hq, hqe, hqg⟩ :=
    whitney_circuit_align_pair H f hD hiH (by omega) e g k heg hek
  let p := f.trans q
  have hmp : G.graphicMatroid.mapEquiv p = H.graphicMatroid := by
    apply (G.graphicMatroid_map_eq_iff_historical_circuit H p).mpr
    intro C
    have h₁ := (G.graphicMatroid_map_eq_iff_historical_circuit H f).mp hm C
    have h₂ := (H.graphicMatroid_map_eq_iff_historical_circuit H q).mp
      (whitneyTwoIsomorphic_matroid hq) (C.map f.toEmbedding)
    have hemb : f.toEmbedding.trans q.toEmbedding = p.toEmbedding := by ext i; rfl
    simpa only [Finset.map_map, hemb] using h₁.trans h₂
  let A : Finset E := {e,g}
  let B : Finset E := Finset.univ \ A
  have hA : A.card = 2 := by simp [A, heg]
  have hB : 2 ≤ B.card := by
    dsimp [B]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega
  have hu : A ∪ B = Finset.univ := by ext i; simp [B]
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_sdiff.mp hj).2 hi
  have hmap : A.map p.toEmbedding = ({f e,k} : Finset F) := by
    change ({e,g} : Finset E).map p.toEmbedding = _
    rw [Finset.map_insert, Finset.map_singleton]
    change ({p e,p g} : Finset F) = _
    rw [show p e = f e from hqe, show p g = k from hqg]
  have hb₁ : G.edgePartBoundary (A : Set E) = ({a,b} : Set V) := by
    simpa [A] using hbG
  have hb₂ : H.edgePartBoundary (A.map p.toEmbedding : Set F) = ({x,y} : Set W) := by
    rw [hmap]
    simpa using hbH
  have hp := whitney_partition_induction_step G H p hmp hcG hcH hiG hiH
    A B hu hd (by omega) hB a b x y hab hxy hb₁ hb₂ ih
  have hr := whitneyTwoIsomorphic_trans hp (whitneyTwoIsomorphic_symm hq)
  have heq : p.trans q.symm = f := by ext i; simp [p]
  rw [heq] at hr
  exact hr

end WhitneyCircuitInduction
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneySeparationInduction
open Theorie.Matroides
universe u v
variable {V W : Type u} {E F : Type v}
variable [Fintype V] [Fintype W] [Fintype E] [Fintype F]

open Classical in
omit [Fintype F] in
theorem whitney_edgeSeparation_induction [Finite F]
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)
    (hcG : MatroidCircuitConnected G.graphicMatroid)
    (hcH : MatroidCircuitConnected H.graphicMatroid)
    (hiG : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (hiH : ∀ w : W, ∃ j : F, H.tail j = w ∨ H.head j = w)
    (hcard : 4 ≤ Fintype.card E)
    (hn : ∃ e g : E, e ≠ g)
    (hs : G.HasEdgeSeparation 2)
    (ih : ∀ {R S : Type u} {I J : Type v}
      [Fintype R] [Fintype S] [Fintype I] [Fintype J]
      (K : Network R I) (L : Network S J) (p : I ≃ J),
      Fintype.card I < Fintype.card E →
      K.graphicMatroid.mapEquiv p = L.graphicMatroid →
      (∀ r : R, ∃ i : I, K.tail i = r ∨ K.head i = r) →
      (∀ s : S, ∃ j : J, L.tail j = s ∨ L.head j = s) →
      WhitneyTwoIsomorphic K L p) :
    WhitneyTwoIsomorphic G H f := by
  let := Fintype.ofFinite F
  have hl := (G.loopless_bridgeless_of_graphicMatroid_connected hcG hn).1
  rcases whitney_edgeSeparation_dichotomy G hcG hl hs with hC | hp
  · exact whitney_circuit_induction G H f hm hC hiG hiH hcard hn ih
  · obtain ⟨P, a, b, hblock, hP, hsmall, hab, hb⟩ := hp
    exact whitney_nontrivial_piece_induction G H f hm hcG hcH hiG hiH
      P hblock hP hsmall a b hab hb ih

end WhitneySeparationInduction
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyLargeConnectedInduction
open Theorie.Matroides
universe u v
variable {V W : Type u} {E F : Type v}
variable [Fintype V] [Fintype W] [Fintype E] [Fintype F]

open Classical in
omit [Fintype F] in
theorem whitney_large_connected_induction [Finite F]
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)
    (hcG : MatroidCircuitConnected G.graphicMatroid)
    (hcH : MatroidCircuitConnected H.graphicMatroid)
    (hiG : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (hiH : ∀ w : W, ∃ j : F, H.tail j = w ∨ H.head j = w)
    (hcard : 4 ≤ Fintype.card E)
    (hn : ∃ e g : E, e ≠ g)
    (ih : ∀ {R S : Type u} {I J : Type v}
      [Fintype R] [Fintype S] [Fintype I] [Fintype J]
      (K : Network R I) (L : Network S J) (p : I ≃ J),
      Fintype.card I < Fintype.card E →
      K.graphicMatroid.mapEquiv p = L.graphicMatroid →
      (∀ r : R, ∃ i : I, K.tail i = r ∨ K.head i = r) →
      (∀ s : S, ∃ j : J, L.tail j = s ∨ L.head j = s) →
      WhitneyTwoIsomorphic K L p) :
    WhitneyTwoIsomorphic G H f := by
  let := Fintype.ofFinite F
  have hcardEq := Fintype.card_congr f
  have hcardF : 4 ≤ Fintype.card F := by omega
  rcases whitney_structural_alternative G hcG hiG hcard with hG | hsG
  · rcases whitney_structural_alternative H hcH hiH hcardF with hH | hsH
    · obtain ⟨hlG, hconnG, _⟩ := hG
      obtain ⟨hlH, hconnH, _⟩ := hH
      exact whitneyTwoIsomorphic_of_threeConnected G H f hlG hlH hconnG hconnH hm
    · have hmInv := whitney_mapEquiv_symm_eq G.graphicMatroid H.graphicMatroid f hm
      obtain ⟨e,g,heg⟩ := hn
      have hnF : ∃ i j : F, i ≠ j := ⟨f e,f g,fun h => heg (f.injective h)⟩
      have hr := whitney_edgeSeparation_induction H G f.symm hmInv hcH hcG
        hiH hiG hcardF hnF hsH (by
          intro R S I J _ _ _ _ K L p hs hmKL hiK hiL
          exact ih K L p (by omega) hmKL hiK hiL)
      simpa only [Equiv.symm_symm] using whitneyTwoIsomorphic_symm hr
  · exact whitney_edgeSeparation_induction G H f hm hcG hcH hiG hiH hcard hn hsG ih

end WhitneyLargeConnectedInduction
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyConnectedInduction
open Theorie.Matroides
universe u v
variable {V W : Type u} {E F : Type v}
variable [Fintype V] [Fintype W] [Fintype E] [Fintype F]

open Classical in
omit [Fintype F] in
theorem whitney_connected_induction [Finite F]
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)
    (hcG : MatroidCircuitConnected G.graphicMatroid)
    (hcH : MatroidCircuitConnected H.graphicMatroid)
    (hiG : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (hiH : ∀ w : W, ∃ j : F, H.tail j = w ∨ H.head j = w)
    (hn : ∃ e g : E, e ≠ g)
    (ih : ∀ {R S : Type u} {I J : Type v}
      [Fintype R] [Fintype S] [Fintype I] [Fintype J]
      (K : Network R I) (L : Network S J) (p : I ≃ J),
      Fintype.card I < Fintype.card E →
      K.graphicMatroid.mapEquiv p = L.graphicMatroid →
      (∀ r : R, ∃ i : I, K.tail i = r ∨ K.head i = r) →
      (∀ s : S, ∃ j : J, L.tail j = s ∨ L.head j = s) →
      WhitneyTwoIsomorphic K L p) :
    WhitneyTwoIsomorphic G H f := by
  let := Fintype.ofFinite F
  by_cases hs : Fintype.card E ≤ 3
  · exact whitneyTwoIsomorphic_of_small_connected G H f hm hcG hcH hiG hiH hn hs
  · exact whitney_large_connected_induction G H f hm hcG hcH hiG hiH
      (by omega) hn ih

end WhitneyConnectedInduction
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyProperBlockCard
open Theorie.Matroides
open scoped Matroid
variable {V E : Type*} [Fintype V] [Fintype E]

open Classical in
theorem whitney_block_card_lt_of_not_connected
    (G : Network V E)
    (hc : ¬ MatroidCircuitConnected G.graphicMatroid)
    (A : Finset E) (hA : G.IsGraphicBlock A) :
    Fintype.card ↥A < Fintype.card E := by
  have hne : A ≠ Finset.univ := by
    intro he
    subst A
    have hh := ((G.isGraphicBlockCandidate_iff_restrict_connected Finset.univ).mp hA.1).2
    have hground : ((Finset.univ : Finset E) : Set E) = G.graphicMatroid.E := by simp
    rw [hground, Matroid.restrict_ground_eq_self] at hh
    exact hc hh
  have hss : A ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne⟩
  simpa using Finset.card_lt_card hss

end WhitneyProperBlockCard
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyDisconnectedInduction
open Theorie.Matroides
universe u v
variable {V W : Type u} {E F : Type v}
variable [Fintype V] [Fintype W] [Fintype E] [Fintype F]

open Classical in
omit [Fintype F] in
theorem whitney_disconnected_induction [Finite F]
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)
    (hc : ¬ MatroidCircuitConnected G.graphicMatroid)
    (ih : ∀ {R S : Type u} {I J : Type v}
      [Fintype R] [Fintype S] [Fintype I] [Fintype J]
      (K : Network R I) (L : Network S J) (p : I ≃ J),
      Fintype.card I < Fintype.card E →
      K.graphicMatroid.mapEquiv p = L.graphicMatroid →
      (∀ r : R, ∃ i : I, K.tail i = r ∨ K.head i = r) →
      (∀ s : S, ∃ j : J, L.tail j = s ∨ L.head j = s) →
      WhitneyTwoIsomorphic K L p) :
    WhitneyTwoIsomorphic G H f := by
  let := Fintype.ofFinite F
  apply whitneyTwoIsomorphic_of_local_blocks G H f hm
  intro A hA
  have hs := whitney_block_card_lt_of_not_connected G hc A hA
  have hmA := incidentSubnetwork_matroid_equiv G H f hm A
  have hmClassical : (@Network.graphicMatroid _ _ _ (Classical.decEq _) (G.incidentSubnetwork
      A)).mapEquiv (whitneyLocalEdgeEquiv f A) = @Network.graphicMatroid _ _ _ (Classical.decEq _)
      (H.incidentSubnetwork (A.map f.toEmbedding)) := by
    rw [whitney_graphicMatroid_decEq_congr (G.incidentSubnetwork A) (Classical.decEq _)
        (inferInstance : DecidableEq ↥A), whitney_graphicMatroid_decEq_congr (H.incidentSubnetwork
        (A.map f.toEmbedding)) (Classical.decEq _) (inferInstance : DecidableEq ↥(A.map
        f.toEmbedding))]
    exact hmA
  exact ih (G.incidentSubnetwork A) (H.incidentSubnetwork (A.map f.toEmbedding))
    (whitneyLocalEdgeEquiv f A) hs hmClassical
    (G.incidentSubnetwork_every_vertex_incident A)
    (H.incidentSubnetwork_every_vertex_incident (A.map f.toEmbedding))

end WhitneyDisconnectedInduction
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyUniversalInduction
open Theorie.Matroides
universe u v
variable {V W : Type u} {E F : Type v}
variable [Fintype V] [Fintype W] [Fintype E] [Fintype F]

open Classical in
omit [Fintype F] in
theorem whitney_universal_induction_step [Finite F]
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)
    (hiG : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (hiH : ∀ w : W, ∃ j : F, H.tail j = w ∨ H.head j = w)
    (ih : ∀ {R S : Type u} {I J : Type v}
      [Fintype R] [Fintype S] [Fintype I] [Fintype J]
      (K : Network R I) (L : Network S J) (p : I ≃ J),
      Fintype.card I < Fintype.card E →
      K.graphicMatroid.mapEquiv p = L.graphicMatroid →
      (∀ r : R, ∃ i : I, K.tail i = r ∨ K.head i = r) →
      (∀ s : S, ∃ j : J, L.tail j = s ∨ L.head j = s) →
      WhitneyTwoIsomorphic K L p) :
    WhitneyTwoIsomorphic G H f := by
  let := Fintype.ofFinite F
  by_cases hne : Nonempty E
  · obtain ⟨e⟩ := hne
    by_cases hn : ∃ a b : E, a ≠ b
    · by_cases hc : MatroidCircuitConnected G.graphicMatroid
      · have hcH := (whitney_mapEquiv_connected_iff G.graphicMatroid f).mpr hc
        rw [hm] at hcH
        exact whitney_connected_induction G H f hm hc hcH hiG hiH hn ih
      · exact whitney_disconnected_induction G H f hm hc ih
    · have he : ∀ g : E, g = e := by
        intro g
        by_contra h
        exact hn ⟨g,e,h⟩
      exact whitneyTwoIsomorphic_of_singleEdge G H f hm e he hiG hiH
  · let : IsEmpty E := ⟨fun e => hne ⟨e⟩⟩
    let : IsEmpty F := ⟨fun j => hne ⟨f.symm j⟩⟩
    exact whitneyTwoIsomorphic_of_isEmpty_edges G H f

end WhitneyUniversalInduction
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyStrongInduction
open Theorie.Matroides
universe u v

open Classical in
theorem whitney_strong_induction (n : ℕ) :
    ∀ {V W : Type u} {E F : Type v}
      [Fintype V] [Fintype W] [Fintype E] [Finite F]
      (G : Network V E) (H : Network W F) (f : E ≃ F),
      Fintype.card E = n →
      G.graphicMatroid.mapEquiv f = H.graphicMatroid →
      (∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v) →
      (∀ w : W, ∃ j : F, H.tail j = w ∨ H.head j = w) →
      WhitneyTwoIsomorphic G H f := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V W E F _ _ _ _ G H f hn hm hiG hiH
    apply whitney_universal_induction_step G H f hm hiG hiH
    intro R S I J _ _ _ _ K L p hs hmKL hiK hiL
    exact ih (Fintype.card I) (by omega) K L p rfl hmKL hiK hiL

end WhitneyStrongInduction
end Theorie.Reseaux
