/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import LeanPool.KalaiD5.Endpoints.TetraNeighbours
public import LeanPool.KalaiD5.Endpoints.SourcePropagation
public import LeanPool.KalaiD5.Geometry.FewFacets

/-!
# The support bound for source components

Notation: `t = Nat.card (AntipodalPairs X 5)`, `mk = Quotient.mk _`, `A = simplexModel 3 ×ˢ
simplexModel 1`. `X` is a full-dimensional five-polytope centred at `0`.

* (a) `CentralAt.ncard_add_five_le_of_notMem`: for a vertex `w`, a set `K` of nodes none of whose
  facets contains `w` has `|K| + 5 ≤ t`. No `f₀ X = 18`.
* (b) `CentralAt.ncard_add_six_le_of_notMem`: if moreover a source pair `β ∉ K` is prism-adjacent
  to no member of `K`, then `|K| + 6 ≤ t`.
* (c) `CentralAt.ncard_add_five_le_of_connected`: a connected set `K` of source pairs with `|K| ≥ 3`
  has `|K| + 5 ≤ t`, and `|K| + 6 ≤ t` if a source pair outside `K` is prism-adjacent to no member.
* (d) `CentralAt.ncard_add_five_le_of_maximal`: C's form, for a maximal connected subset of a set
  `𝒜` of source pairs.
-/

@[expose] public section

open Set Module

open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### Private helpers -/

/-- Two members of the same antipodal pair of facets are equal or antipodal as sets. -/
private theorem coe_eq_or_eq_neg {G H : {G : Face X // G.rank = 5}}
    (h : Quotient.mk (antipodalSetoid X 5) G = Quotient.mk _ H) :
    (G.val : Set E) = H.val ∨ (G.val : Set E) = -(H.val : Set E) :=
  Quotient.exact h.symm

/-- The antipodal pairs of facets of a polytope are finitely many. -/
private theorem finite_antipodalPairs (hX : PolytopeSet X) : Finite (AntipodalPairs X 5) := by
  have := hX.finite_face
  exact Quotient.finite _

/-- Two distinct points `a, b` of a finite type, both outside a four-element set `S`, together
with `S` make six points. -/
private theorem ncard_insert_insert_eq_six {α : Type*} [Finite α] {a b : α} (hba : b ≠ a)
    {S : Set α} (ha : a ∉ S) (hb : b ∉ S) (hS : S.ncard = 4) :
    (insert a (insert b S)).ncard = 6 := by
  have h3 : a ∉ insert b S := by
    rintro (h | h)
    · exact hba h.symm
    · exact ha h
  rw [ncard_insert_of_notMem h3 (Set.toFinite _), ncard_insert_of_notMem hb (Set.toFinite _), hS]

namespace CentralAt

/-! ### (a): at least five nodes contain a vertex -/

/-- **Source support bound (a)**: let `w` be a vertex of a full-dimensional centrally symmetric
five-polytope `X`. At least five nodes `{H, -H}` have a facet through `w`
(`finrank_le_natCard_facets_mem`; two distinct facets through `w` give distinct nodes, since
`H' = -H` would put `w, -w` in `H` against `eq_of_mem_of_neg_mem`). Hence a set `K` of nodes none of
whose facets contains `w` has `|K| + 5 ≤ t`. This clause does not use `f₀ X = 18`. -/
theorem ncard_add_five_le_of_notMem (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) {w : E} (hw : w ∈ extremePoints ℝ X) {K : Set (AntipodalPairs X 5)}
    (hK : ∀ H : {H : Face X // H.rank = 5}, Quotient.mk _ H ∈ K → w ∉ (H.val : Set E)) :
    K.ncard + 5 ≤ Nat.card (AntipodalPairs X 5) := by
  have := finite_antipodalPairs hX
  have hdim : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
  have h1 := hX.finrank_le_natCard_facets_mem hw
  rw [hdim] at h1
  let f : {G : Face X // G.rank = 5 ∧ w ∈ (G : Set E)} → AntipodalPairs X 5 :=
    fun G ↦ Quotient.mk _ ⟨G.val, G.property.1⟩
  have hf : Function.Injective f := fun G G' h ↦ by
    rcases coe_eq_or_eq_neg h with h | h
    · exact Subtype.ext (SetLike.coe_injective h)
    · exfalso
      have hwG : -w ∈ (G.val : Set E) := by rw [h]; exact neg_mem_neg.2 G'.property.2
      have hGX := hc.eq_of_mem_of_neg_mem G.val.isFaceOf (x := w) G.property.2 hwG
      have hne := G.val.coe_ne_of_rank_eq_finrank (by rw [hdim]; exact G.property.1) (by omega)
      exact hne hGX
  have hsub : Set.range f ⊆ Kᶜ := by
    rintro _ ⟨G, rfl⟩ hG
    exact hK ⟨G.val, G.property.1⟩ hG G.property.2
  have h2 : (Set.range f).ncard ≤ Kᶜ.ncard := ncard_le_ncard hsub
  have h3 : (Set.range f).ncard = Nat.card {G : Face X // G.rank = 5 ∧ w ∈ (G : Set E)} := by
    rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hf]
  have h4 := ncard_add_ncard_compl K
  omega

/-! ### (b): a sixth node -/

/-- **Source support bound (b)**: let `w` be a vertex, `K` a set of nodes none of whose facets
contains `w`, and `β ∉ K` a source pair prism-adjacent to no member of `K`. Then `|K| + 6 ≤ t`.

If no facet of `β` contains `w`, then `K ∪ {β}` is again a set of nodes omitting `w`, and (a)
applies. Otherwise let `F ∈ β` with `w ∈ F`; it is a source (`isSourcePair_mk_iff`). By
`CombEquiv.typeA_tetrahedra` (a) in the polytope `F`, `w` lies in a tetrahedral ridge `T` of `F`;
let
`H` be the neighbour across `T` (`existsUnique_ridge_neighbour`). The six nodes `β`, its four prism
neighbours (`prismNeighbours_of_source`) and `{H, -H}`
(`mk_ne_and_not_isPrismAdjacent_of_tetraRidge`)
are distinct and none lies in `K`: `{H, -H}` contains `w ∈ T ⊆ H`. -/
theorem ncard_add_six_le_of_notMem (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18) {w : E}
    (hw : w ∈ extremePoints ℝ X) {K : Set (AntipodalPairs X 5)}
    (hK : ∀ H : {H : Face X // H.rank = 5}, Quotient.mk _ H ∈ K → w ∉ (H.val : Set E))
    {β : AntipodalPairs X 5} (hβ : IsSourcePair β) (hβK : β ∉ K)
    (hβK' : ∀ π ∈ K, ¬ IsPrismAdjacent β π) :
    K.ncard + 6 ≤ Nat.card (AntipodalPairs X 5) := by
  have := finite_antipodalPairs hX
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  by_cases hcase : ∃ H : {H : Face X // H.rank = 5}, Quotient.mk _ H = β ∧ w ∈ (H.val : Set E)
  · obtain ⟨F, rfl, hwF⟩ := hcase
    have hA := (isSourcePair_mk_iff F).1 hβ
    have hFp : PolytopeSet (F.val : Set E) := F.val.isFaceOf.polytopeSet hX
    have hwF' : w ∈ extremePoints ℝ (F.val : Set E) :=
      inter_extremePoints_subset_extremePoints_of_subset F.val.isFaceOf.isExtreme.subset ⟨hwF, hw⟩
    obtain ⟨T', hT'4, hT'f, hwT'⟩ := (CombEquiv.typeA_tetrahedra hFp hA).1 w hwF'
    set T : Face X := F.val.ofFace T' with hTdef
    have hT : T.rank = 4 := by rw [hTdef, Face.rank_ofFace]; exact hT'4
    have hT4 : (extremePoints ℝ (T : Set E)).ncard = 4 := hT'f
    have hwT : w ∈ (T : Set E) := hwT'
    have hTF : T ≤ F.val := fun x hx ↦ T'.isFaceOf.isExtreme.subset hx
    obtain ⟨H, ⟨hH, hTH, hHF⟩, -⟩ := existsUnique_ridge_neighbour hX hfull (by omega : 2 ≤
      finrank ℝ E)
      (F := F.val) (R := T) (F.property.trans h5.symm) (by rw [h5]; omega) hTF
    have hH5 : H.rank = 5 := hH.trans h5
    obtain ⟨hne, hnadj⟩ :=
        mk_ne_and_not_isPrismAdjacent_of_tetraRidge hX hfull hc h5 F.property hA hT hT4
      hTF hH5 hTH hHF
    obtain ⟨hcard, -⟩ := prismNeighbours_of_source hX hfull hc h5 h18 F.property hA
    let a : AntipodalPairs X 5 := Quotient.mk _ F
    let b : AntipodalPairs X 5 := Quotient.mk _ ⟨H, hH5⟩
    let N : Set (AntipodalPairs X 5) := insert a (insert b {π | IsPrismAdjacent a π})
    have hN : N.ncard = 6 :=
      ncard_insert_insert_eq_six (a := a) (b := b) hne (fun h ↦ h.1 rfl) hnadj hcard
    have hdisj : Disjoint K N := by
      rw [Set.disjoint_left]
      intro π hπK hπN
      rcases hπN with rfl | rfl | hadj
      · exact hβK hπK
      · exact hK ⟨H, hH5⟩ hπK (hTH hwT)
      · exact hβK' π hπK hadj
    have := ncard_union_eq hdisj
    have h2 := ncard_le_card (K ∪ N)
    omega
  · have := ncard_insert_of_notMem hβK (hs := K.toFinite)
    have h2 := ncard_add_five_le_of_notMem hX hfull hc h5 hw (K := insert β K) fun H hH hwH ↦ by
      rcases hH with hH | hH
      · exact hcase ⟨H, hH, hwH⟩
      · exact hK H hH hwH
    omega

/-! ### (c): connected sets of sources -/

/-- **Source support bound (c)**: a connected set `K` of source pairs with `|K| ≥ 3` has
`|K| + 5 ≤ t`, and `|K| + 6 ≤ t` if some source pair `β ∉ K` is prism-adjacent to no member of `K`.
The members of `K` omit a common pair `±w` (`exists_omittedPair_of_connected`); apply (a) and (b).
This is the hypothesis `hsupp` of capacity count at the prism graph. -/
theorem ncard_add_five_le_of_connected (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    {K : Set (AntipodalPairs X 5)} (hK : ∀ π ∈ K, IsSourcePair π) (h3 : 3 ≤ K.ncard)
    (hconn : ((prismGraph X).induce K).Connected) :
    K.ncard + 5 ≤ Nat.card (AntipodalPairs X 5) ∧
      ∀ β : AntipodalPairs X 5, IsSourcePair β → β ∉ K → (∀ π ∈ K, ¬ IsPrismAdjacent β π) →
        K.ncard + 6 ≤ Nat.card (AntipodalPairs X 5) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨w, hw, hwK⟩ := exists_omittedPair_of_connected hX hfull hc h5 h18 hK h3 hconn
  exact ⟨ncard_add_five_le_of_notMem hX hfull hc h5 hw hwK, fun β hβ hβK hβK' ↦
    ncard_add_six_le_of_notMem hX hfull hc h5 h18 hw hwK hβ hβK hβK'⟩

/-! ### (d): maximal connected subsets -/

/-- **Source support bound (d)** (C's form): let `K` be a maximal connected subset of a set `𝒜`
of source pairs, with `|K| ≥ 3`. Then `|K| + 5 ≤ t`, and `|K| + 5 = t` forces `𝒜 ⊆ K`. A source
pair `β ∈ 𝒜 ∖ K` is prism-adjacent to no member of `K`: otherwise `K ∪ {β} ⊆ 𝒜` would be connected
(`SimpleGraph.connected_induce_union`) and larger than `K`. So (c) gives `|K| + 6 ≤ t`. -/
theorem ncard_add_five_le_of_maximal (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    {𝒜 K : Set (AntipodalPairs X 5)} (h𝒜 : ∀ π ∈ 𝒜, IsSourcePair π)
    (hK : Maximal (fun s ↦ s ⊆ 𝒜 ∧ ((prismGraph X).induce s).Connected) K) (h3 : 3 ≤ K.ncard) :
    K.ncard + 5 ≤ Nat.card (AntipodalPairs X 5) ∧
      (K.ncard + 5 = Nat.card (AntipodalPairs X 5) → 𝒜 ⊆ K) := by
  obtain ⟨⟨hK𝒜, hconn⟩, hmax⟩ := hK
  obtain ⟨h1, h2⟩ := ncard_add_five_le_of_connected hX hfull hc h5 h18 (fun π hπ ↦ h𝒜 π (hK𝒜 hπ))
    h3 hconn
  refine ⟨h1, fun heq β hβ ↦ ?_⟩
  by_contra hβK
  by_cases hadj : ∃ π ∈ K, IsPrismAdjacent β π
  · obtain ⟨π, hπ, hβπ⟩ := hadj
    have hsub : K ∪ {β} ⊆ 𝒜 := union_subset hK𝒜 (singleton_subset_iff.2 hβ)
    have hconn' : ((prismGraph X).induce (K ∪ {β})).Connected :=
      SimpleGraph.connected_induce_union hconn.preconnected
        (SimpleGraph.Preconnected.of_subsingleton (V := ({β} : Set _)))
        hπ rfl hβπ.symm
    exact hβK (hmax ⟨hsub, hconn'⟩ subset_union_left (Or.inr rfl))
  · have := h2 β (h𝒜 β hβ) hβK fun π hπ h ↦ hadj ⟨π, hπ, h⟩
    omega

end CentralAt

end KalaiD5
