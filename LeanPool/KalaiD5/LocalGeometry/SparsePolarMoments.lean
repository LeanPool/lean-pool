/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.FullDifference
public import LeanPool.KalaiD5.LocalGeometry.LabelledFacetPairs
public import LeanPool.KalaiD5.LocalGeometry.PolarTypeWeights
public import LeanPool.KalaiD5.LocalGeometry.SparsePolarClassification
public import LeanPool.KalaiD5.LocalGeometry.SparsePolarFacets

/-!
# Sparse polar moments: ordered strictly antipodal pairs and the edge floor

Let `H` be a four-dimensional polytope with core point `0`, seven vertices, eighteen `2`-faces,
facets of type T or Z (`hTZ`) and `ζ = #Z(H) ∈ {2, 3}` (`hζ`), the common hypotheses (SP).
* `thirty_two_le_natCard_isStrictlyAntipodal_of_combEquiv_polar_sparse` (b): a polytope `X'`
  combinatorially equivalent to `polar H` has at least `32` ordered strictly antipodal pairs.
  The proof labels the vertices of `H` by `Fin 7` with the facet table `sparseFacets k`
  (`exists_sparseFacets_labelling`), pulls the zero-set family of
  `exists_zeroSet_family_of_combEquiv_polar` back to `Finset (Fin 7)`, rewrites the counts by
  the labelled bridges and concludes with `thirty_two_le_labelledOmitPairs_sparseFacets`.
* `CentralAt.le_natCard_edges_of_isFullFacet_polar_sparse` (c): if a full facet `F` of a centrally
  symmetric five-polytope `Q` centred at `0` is combinatorially `polar H`, then
  `f₁(Q) ≥ 76 - 2 #Z(H)` in `ℤ`, by `CentralAt.natCard_edges_of_isFullFacet`, the rank
  counts of the polar, `euler_four` and `natCard_facets_add_natCard_bipyramids_eq_eleven`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

/-- A vertex `σ i` lies in a facet iff `i` is in its label set. -/
private theorem mem_iff_of_labels {W : Type*} [AddCommGroup W] [Module ℝ W] {H : Set W}
    {σ : Fin 7 → W} (hσ : Function.Injective σ) (hr : Set.range σ = extremePoints ℝ H)
    {G : Face H} {s : Finset (Fin 7)} (hG : extremePoints ℝ (G : Set W) = σ '' ↑s) (i : Fin 7) :
    σ i ∈ (G : Set W) ↔ i ∈ s := by
  have hV : extremePoints ℝ (G : Set W) = (G : Set W) ∩ extremePoints ℝ H :=
    G.isFaceOf.extremePoints_eq
  have hi : σ i ∈ extremePoints ℝ H := hr ▸ Set.mem_range_self i
  constructor
  · intro h
    have : σ i ∈ σ '' ↑s := hG ▸ hV ▸ ⟨h, hi⟩
    exact Finset.mem_coe.1 ((hσ.mem_set_image).1 this)
  · intro h
    have : σ i ∈ extremePoints ℝ (G : Set W) := hG ▸ Set.mem_image_of_mem σ (Finset.mem_coe.2 h)
    exact (hV ▸ this).1

/-- For `v ≠ u`, `univ \ {v, u}` is a facet label set iff `{σ v, σ u}` is an omitted pair. -/
private theorem omit_pair_iff {W : Type*} [AddCommGroup W] [Module ℝ W] {H : Set W}
    (hH : PolytopeSet H) {σ : Fin 7 → W} (hσ : Function.Injective σ)
    (hr : Set.range σ = extremePoints ℝ H) {L : Finset (Finset (Fin 7))}
    (hL : ∀ S : Set W, (∃ G : Face H, G.rank = 4 ∧ extremePoints ℝ (G : Set W) = S) ↔
      ∃ s ∈ L, S = σ '' ↑s) {v u : Fin 7} (hvu : v ≠ u) :
    Finset.univ \ {v, u} ∈ L ↔ ({σ v, σ u} : Set W) ∈ omittedPairs H := by
  classical
  rw [PolytopeSet.pair_mem_omittedPairs_iff hH]
  have hcompl : ∀ (G : Face H) (s : Finset (Fin 7)), extremePoints ℝ (G : Set W) = σ '' ↑s →
      extremePoints ℝ H \ (G : Set W) = σ '' ↑(Finset.univ \ s) := by
    intro G s hG
    ext x
    constructor
    · rintro ⟨hx, hxG⟩
      obtain ⟨i, rfl⟩ : x ∈ Set.range σ := hr ▸ hx
      refine ⟨i, ?_, rfl⟩
      simpa [mem_iff_of_labels hσ hr hG] using hxG
    · rintro ⟨i, hi, rfl⟩
      refine ⟨hr ▸ Set.mem_range_self i, ?_⟩
      rw [mem_iff_of_labels hσ hr hG]
      simpa using hi
  constructor
  · intro h
    obtain ⟨G, hG, hGs⟩ := (hL _).2 ⟨_, h, rfl⟩
    refine ⟨hσ.ne hvu, G, hG, ?_⟩
    rw [hcompl G _ hGs]
    simp [Set.image_insert_eq]
  · rintro ⟨-, G, hG, hGc⟩
    obtain ⟨s, hs, hGs⟩ := (hL _).1 ⟨G, hG, rfl⟩
    have h1 := hcompl G s hGs
    rw [hGc] at h1
    have h2 : (↑(Finset.univ \ s) : Set (Fin 7)) = ↑({v, u} : Finset (Fin 7)) := by
      refine hσ.image_injective ?_
      rw [← h1]; simp [Set.image_insert_eq]
    have h3 : Finset.univ \ s = {v, u} := Finset.coe_injective h2
    have : s = Finset.univ \ {v, u} := by rw [← h3]; ext; simp
    exact this ▸ hs

/-- **(b).** Under (SP), a polytope combinatorially equivalent to the
polar of `H` has at least `32` ordered strictly antipodal pairs. -/
theorem thirty_two_le_natCard_isStrictlyAntipodal_of_combEquiv_polar_sparse
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {H : Set W}
    (hH : PolytopeSet H) (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ H) (hW : finrank ℝ W = 4)
    (h7 : (extremePoints ℝ H).ncard = 7) (h18 : Nat.card {K : Face H // K.rank = 2} = 18)
    (hTZ : ∀ G : Face H, G.rank = 4 → (extremePoints ℝ (G : Set W)).ncard = 4 ∨
      ((extremePoints ℝ (G : Set W)).ncard = 5 ∧ Nat.card {K : Face (G : Set W) // K.rank = 2} = 9))
    (hζ : Nat.card {G : Face H // G.rank = 4 ∧ (extremePoints ℝ (G : Set W)).ncard = 5 ∧
        Nat.card {K : Face (G : Set W) // K.rank = 2} = 9} = 2 ∨
      Nat.card {G : Face H // G.rank = 4 ∧ (extremePoints ℝ (G : Set W)).ncard = 5 ∧
        Nat.card {K : Face (G : Set W) // K.rank = 2} = 9} = 3)
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {X' : Set E}
    (hX' : PolytopeSet X') (hX'H : CombEquiv X' (polar H)) :
    32 ≤ Nat.card {p : E × E // IsStrictlyAntipodal X' p.1 p.2} := by
  classical
  have h4 : finrank ℝ (vectorSpan ℝ H) = 4 := by rw [vectorSpan_eq_top_of_core h0, finrank_top, hW]
  obtain ⟨σ, k, hσ, hr, hL⟩ := hH.exists_sparseFacets_labelling h4 h7 h18 hTZ hζ
  obtain ⟨𝓙, h3, hne, hdisj, hb, hc, hcount⟩ :=
    exists_zeroSet_family_of_combEquiv_polar hH h0 hW h7 hX' hX'H
  have hcard5 : ∀ k : Fin 3, ∀ s ∈ sparseFacets k, s.card ≤ 5 := by decide +kernel
  have hsix : ∀ u : Fin 7, (Finset.univ \ {u, u} : Finset (Fin 7)).card = 6 := by decide
  let pre : Set W → Finset (Fin 7) := fun J ↦ Finset.univ.filter fun i ↦ σ i ∈ J
  have hpre : ∀ J i, i ∈ pre J ↔ σ i ∈ J := fun J i ↦ by simp [pre]
  have himage : ∀ J ∈ 𝓙, σ '' ↑(pre J) = J := by
    intro J hJ
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩; exact (hpre J i).1 hi
    · intro hx
      obtain ⟨i, rfl⟩ : x ∈ Set.range σ := hr ▸ (hne J hJ).2 hx
      exact ⟨i, (hpre J i).2 hx, rfl⟩
  have hinj : Set.InjOn pre 𝓙 := fun J hJ J' hJ' h ↦ by
    rw [← himage J hJ, ← himage J' hJ']; exact congrArg _ (congrArg _ h)
  have hcard : (𝓙.image pre).card = 𝓙.card := Finset.card_image_of_injOn hinj
  have key := thirty_two_le_labelledOmitPairs_sparseFacets k (𝓙.image pre) (hcard ▸ h3)
    (by
      simp only [Finset.mem_image]
      rintro _ ⟨J, hJ, rfl⟩
      obtain ⟨x, hx⟩ := (hne J hJ).1
      obtain ⟨i, rfl⟩ : x ∈ Set.range σ := hr ▸ (hne J hJ).2 hx
      exact ⟨i, (hpre J i).2 hx⟩)
    (by
      simp only [Finset.mem_image]
      rintro _ ⟨J, hJ, rfl⟩ _ ⟨J', hJ', rfl⟩ hne'
      have hJJ' : J ≠ J' := fun h ↦ hne' (h ▸ rfl)
      refine Finset.disjoint_left.2 fun i hi hi' ↦ ?_
      exact Set.disjoint_left.1 (hdisj J hJ J' hJ' hJJ') ((hpre J i).1 hi) ((hpre J' i).1 hi'))
    (by
      simp only [Finset.mem_image]
      rintro _ ⟨J, hJ, rfl⟩ v hv v' hv' hvv'
      have hσv : σ v ≠ σ v' := hσ.ne hvv'
      obtain ⟨hb1, hb2⟩ := hb J hJ (σ v) ((hpre J v).1 hv) (σ v') ((hpre J v').1 hv') hσv
      have hfirst : ∀ s ∈ sparseFacets k, v ∈ s ∨ v' ∈ s := fun s hs ↦ by
        obtain ⟨G, hG, hGs⟩ := (hL _).2 ⟨s, hs, rfl⟩
        rcases hb1 G hG with h | h
        · exact Or.inl ((mem_iff_of_labels hσ hr hGs v).1 h)
        · exact Or.inr ((mem_iff_of_labels hσ hr hGs v').1 h)
      refine ⟨hfirst, fun u ↦ ?_⟩
      by_cases huv : u = v
      · subst huv
        refine iff_of_false (fun h ↦ ?_) fun h ↦ ?_
        · have := hcard5 k _ h
          rw [hsix u] at this
          omega
        · rcases hfirst _ h with h' | h' <;> simp at h'
      by_cases huv' : u = v'
      · subst huv'
        refine iff_of_false (fun h ↦ ?_) fun h ↦ ?_
        · rcases hfirst _ h with h' | h' <;> simp at h'
        · have := hcard5 k _ h
          rw [hsix u] at this
          omega
      rw [omit_pair_iff hH hσ hr hL (Ne.symm huv), omit_pair_iff hH hσ hr hL (Ne.symm huv')]
      exact hb2 (σ u))
    (by
      simp only [Finset.mem_image]
      rintro _ ⟨J, hJ, rfl⟩ v hv
      obtain ⟨G, hG, hvG, hout⟩ := hc J hJ (σ v) ((hpre J v).1 hv)
      obtain ⟨s, hs, hGs⟩ := (hL _).1 ⟨G, hG, rfl⟩
      refine ⟨s, hs, fun h ↦ hvG ((mem_iff_of_labels hσ hr hGs v).2 h), fun u hu ↦ ?_⟩
      obtain ⟨J', hJ', huJ'⟩ := hout (σ u) (hr ▸ Set.mem_range_self u)
        fun h ↦ hu ((mem_iff_of_labels hσ hr hGs u).1 h)
      exact ⟨pre J', ⟨J', hJ', rfl⟩, (hpre J' u).2 huJ'⟩)
  have hcov := hH.coverFacetPairs_eq_labelledOmitPairs_empty hσ hr hL h4
  have hsum : ∑ J ∈ 𝓙.image pre, labelledOmitPairs (sparseFacets k) J =
      ∑ J ∈ 𝓙, omitFacetPairs H J := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    rw [← hH.omitFacetPairs_image_eq_labelledOmitPairs hσ hr hL, himage J hJ]
  omega

/-- **(c).** Under (SP), a full facet `F` of a centrally symmetric
five-polytope `Q` (centre `0`) with `F` combinatorially `polar H` forces
`f₁(Q) ≥ 76 - 2 #Z(H)`, in `ℤ`. -/
theorem CentralAt.le_natCard_edges_of_isFullFacet_polar_sparse {E : Type*} [AddCommGroup E]
    [Module ℝ E] [FiniteDimensional ℝ E] {Q : Set E} (hQ : PolytopeSet Q) (hc : CentralAt 0 Q)
    (hfull : FullDim Q) (h5 : finrank ℝ E = 5) {F : Face Q} (hF : IsFullFacet F)
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {H : Set W}
    (hH : PolytopeSet H) (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ H) (hW : finrank ℝ W = 4)
    (h7 : (extremePoints ℝ H).ncard = 7) (h18 : Nat.card {K : Face H // K.rank = 2} = 18)
    (hTZ : ∀ G : Face H, G.rank = 4 → (extremePoints ℝ (G : Set W)).ncard = 4 ∨
      ((extremePoints ℝ (G : Set W)).ncard = 5 ∧ Nat.card {K : Face (G : Set W) // K.rank = 2} = 9))
    (hζ : Nat.card {G : Face H // G.rank = 4 ∧ (extremePoints ℝ (G : Set W)).ncard = 5 ∧
        Nat.card {K : Face (G : Set W) // K.rank = 2} = 9} = 2 ∨
      Nat.card {G : Face H // G.rank = 4 ∧ (extremePoints ℝ (G : Set W)).ncard = 5 ∧
        Nat.card {K : Face (G : Set W) // K.rank = 2} = 9} = 3)
    (hFH : CombEquiv (F : Set E) (polar H)) :
    76 - 2 * (Nat.card {G : Face H // G.rank = 4 ∧ (extremePoints ℝ (G : Set W)).ncard = 5 ∧
        Nat.card {K : Face (G : Set W) // K.rank = 2} = 9} : ℤ) ≤
      Nat.card {K : Face Q // K.rank = 2} := by
  have hFpoly : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hQ
  have h4 : finrank ℝ (vectorSpan ℝ H) = 4 := by rw [vectorSpan_eq_top_of_core h0, finrank_top, hW]
  have hedges := hc.natCard_edges_of_isFullFacet hQ hfull hF (by omega)
  have hpairs := thirty_two_le_natCard_isStrictlyAntipodal_of_combEquiv_polar_sparse hH h0 hW h7
    h18 hTZ hζ hFpoly hFH
  have hF2 : Nat.card {K : Face (F : Set E) // K.rank = 2} = Nat.card {K : Face H // K.rank = 3} :=
  by
    rw [CombEquiv.natCard_rank_eq hFpoly (hH.polytopeSet_polar h0) hFH 2]
    exact natCard_rank_polar hH h0 (j := 3) (k := 2) (by omega)
  have heul := hH.euler_four h4
  have hcount := hH.natCard_facets_add_natCard_bipyramids_eq_eleven h4 hTZ h7 h18
  rw [hH.natCard_rank_eq_one, h7, h18] at heul
  change Nat.card {K : Face Q // K.rank = 2} =
    2 * Nat.card {K : Face (F : Set E) // K.rank = 2} + _ at hedges
  rw [hF2] at hedges
  push_cast at heul ⊢
  omega

end KalaiD5
