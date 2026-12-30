/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.CapacityCount
public import LeanPool.KalaiD5.Endpoints.SourceComponents
public import LeanPool.KalaiD5.Endpoints.SourceNeighbours
public import LeanPool.KalaiD5.Endpoints.SourceGeometry
public import LeanPool.KalaiD5.LocalGeometry.TypeATetrahedra

/-!
# Source capacity

Notation: `t = Nat.card (AntipodalPairs X 5)`, `mk = Quotient.mk _`, `A = simplexModel 3 ×ˢ
simplexModel 1`. `X` is a full-dimensional five-polytope centred at `0` with nine antipodal vertex
pairs.

* `CentralAt.source_capacity`: if `t ≤ 10` and some node is a source pair, then at most `t - 5`
  nodes are source pairs. The proof applies the graph lemma `ncard_add_five_le_of_supportBound`
  (capacity count) to the prism graph with `S` the set of source pairs.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace CentralAt

/-- **Source capacity**: a polytope `X` (full-dimensional, five-dimensional, centred at `0`,
with `18` vertices) with `t ≤ 10` nodes and a source pair has at most `t - 5` source pairs. The
bound is stated in `ℤ`. The graph lemma `ncard_add_five_le_of_supportBound` is applied at the prism
graph with `S` the set of source pairs: (`hdeg`) a source pair has four prism neighbours
(`prismNeighbours_of_source`); (`htri`) `not_isPrismAdjacent_of_isSourcePair`; (`hsupp`)
`ncard_add_five_le_of_connected`; (`htet`) a vertex of a source `F` lies in a ridge `T` of `F` with
four vertices (`CombEquiv.typeA_tetrahedra` (a)), and the tetrahedral neighbour across `T`
(`existsUnique_ridge_neighbour`) is a new, non-adjacent node with no common prism neighbour if it is
a source (`mk_ne_and_not_isPrismAdjacent_of_tetraRidge`, `not_isPrismAdjacent_of_tetraRidge`). -/
theorem source_capacity (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    (ht : Nat.card (AntipodalPairs X 5) ≤ 10) (hA : ∃ π : AntipodalPairs X 5, IsSourcePair π) :
    (Nat.card {π : AntipodalPairs X 5 // IsSourcePair π} : ℤ) ≤
      Nat.card (AntipodalPairs X 5) - 5 := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have key := ncard_add_five_le_of_supportBound (prismGraph X) {π | IsSourcePair π}
    (fun s hs ↦ ?hdeg) (fun u hu v _ huv x hux ↦ ?htri)
    (fun K hKS h3 hconn ↦ ?hsupp) (fun s hs ↦ ?htet) ht hA
  · rw [show Nat.card {π : AntipodalPairs X 5 // IsSourcePair π} = {π | IsSourcePair π}.ncard from
      Nat.card_coe_set_eq {π : AntipodalPairs X 5 | IsSourcePair π}]
    omega
  · obtain ⟨F, rfl, hF⟩ := hs
    have h4 := (prismNeighbours_of_source hX hfull hc h5 h18 F.property hF).1
    rw [← Nat.card_coe_set_eq]
    exact h4.ge
  · exact not_isPrismAdjacent_of_isSourcePair hX hfull hc h5 h18 hu huv hux
  · exact (ncard_add_five_le_of_connected hX hfull hc h5 h18 (fun π hπ ↦ hKS hπ) h3
      hconn).imp_right fun h b hb hbK hbK' ↦ h b hb hbK hbK'
  · obtain ⟨F, rfl, hF⟩ := hs
    have hFX := F.val.isFaceOf.polytopeSet hX
    obtain ⟨h8, -⟩ := exists_omittedPair_of_source hX hc h18 hF
    obtain ⟨x, hx⟩ : (extremePoints ℝ (F.val : Set E)).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨T', hT', hT4, -⟩ := (CombEquiv.typeA_tetrahedra hFX hF).1 x hx
    set T : Face X := F.val.ofFace T' with hTdef
    have hTF : T ≤ F.val := fun y hy ↦ T'.isFaceOf.isExtreme.subset hy
    have hT : T.rank = 4 := hT'
    obtain ⟨H, ⟨hH, hTH, hHF⟩, -⟩ := existsUnique_ridge_neighbour hX hfull (by omega)
      (F.property.trans h5.symm) (by rw [h5]; omega) hTF
    rw [h5] at hH
    obtain ⟨hne, hnadj⟩ :=
        mk_ne_and_not_isPrismAdjacent_of_tetraRidge hX hfull hc h5 F.property hF hT
      hT4 hTF hH hTH hHF
    refine ⟨Quotient.mk _ ⟨H, hH⟩, hne, fun h ↦ hnadj h, fun hτ y hy ↦ ?_⟩
    exact not_isPrismAdjacent_of_tetraRidge hX hfull hc h5 h18 F.property hF hT hT4 hTF hH hTH hHF
      ((isSourcePair_mk_iff ⟨H, hH⟩).1 hτ) hy

end CentralAt

end KalaiD5
