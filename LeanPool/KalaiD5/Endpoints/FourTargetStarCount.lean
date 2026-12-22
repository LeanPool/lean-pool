/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.FourTargetStar

/-!
# The four-target star: counting

Notation: `mk = Quotient.mk _`, `A = simplexModel 3 ×ˢ simplexModel 1`. `X` is a full-dimensional
five-polytope centred at `0` with `f₀ X = 18`, `F` is a facet of type `A` that selects a `K₄`
(`SelectsK4`), and `t = Nat.card (AntipodalPairs X 5)`. The *star* of a node `π` is `{π}` together
with its prism neighbours; for a source pair it has five elements
(`CentralAt.prismNeighbours_of_source`).

* `CentralAt.star`, `CentralAt.ncard_star` and `CentralAt.disjoint_star_of_selectsK4`: the star,
  its five elements, and the disjointness of the stars of `mk F` and of a source pair `π ≠ mk F`
  (`CentralAt.not_isPrismAdjacent_of_selectsK4`). They are used in
  `KalaiD5.Endpoints.PacketRows`.
* `CentralAt.ten_le_natCard_of_selectsK4`: a source pair other than `mk F` gives `10 ≤ t`: its star
  and the star of `mk F` are disjoint.
* `CentralAt.eq_mk_of_selectsK4`: if `t ≤ 9`, then `mk F` is the only source pair.
* `CentralAt.natCard_sourcePairs_le_two_of_selectsK4`: if `t ≤ 10`, there are at most two source
  pairs. Two source pairs `π', π''` other than `mk F` have stars that fill the complement of the
  star of `mk F`, so `π''` and a third node of that complement are prism neighbours of `π'` that
  are prism-adjacent (`CentralAt.not_isPrismAdjacent_of_isSourcePair`).
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace CentralAt

/-- The *star* `S(π)` of a node `π` (four-target star (c)): `π`
together with its prism neighbours. -/
def star (π : AntipodalPairs X 5) : Set (AntipodalPairs X 5) :=
  insert π {ν | IsPrismAdjacent π ν}

private theorem finite_antipodalPairs (hX : PolytopeSet X) : Finite (AntipodalPairs X 5) := by
  have := hX.finite_face
  exact Quotient.finite _

/-- **Four-target star (c)**: the star of a source pair has five
elements, the pair and its four prism neighbours (`CentralAt.prismNeighbours_of_source`). -/
theorem ncard_star [FiniteDimensional ℝ E] (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    {π : AntipodalPairs X 5} (hπ : IsSourcePair π) : (star π).ncard = 5 := by
  have := finite_antipodalPairs hX
  obtain ⟨F, hFπ, hA⟩ := hπ
  have h4 := (prismNeighbours_of_source hX hfull hc h5 h18 F.2 hA).1
  rw [hFπ] at h4
  replace h4 : {ν : AntipodalPairs X 5 | IsPrismAdjacent π ν}.ncard = 4 := by
    rw [← Nat.card_coe_set_eq]; exact h4
  change (insert _ _ : Set (AntipodalPairs X 5)).ncard = 5
  rw [Set.ncard_insert_of_notMem (s := {ν : AntipodalPairs X 5 | IsPrismAdjacent π ν})
    (fun h ↦ h.1 rfl) (Set.toFinite _)]
  exact congrArg (· + 1) h4

/-- **Four-target star (c)**: let `F` be a facet of type `A` that selects a `K₄`. Then the
stars of `mk F` and of a source pair `π ≠ mk F` are disjoint
(`CentralAt.not_isPrismAdjacent_of_selectsK4`). -/
theorem disjoint_star_of_selectsK4 [FiniteDimensional ℝ E] (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    {F : Face X} (hF : F.rank = 5) (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hK4 : SelectsK4 F) {π : AntipodalPairs X 5} (hπ : IsSourcePair π)
    (hπF : π ≠ Quotient.mk _ ⟨F, hF⟩) : Disjoint (star (Quotient.mk _ ⟨F, hF⟩)) (star π) := by
  rw [Set.disjoint_left]
  intro ν h1 h2
  have key : ∀ ν : AntipodalPairs X 5, (ν = Quotient.mk _ ⟨F, hF⟩ ∨
      IsPrismAdjacent (Quotient.mk _ ⟨F, hF⟩) ν) → ¬ IsPrismAdjacent π ν := fun ν hν ↦
    not_isPrismAdjacent_of_selectsK4 hX hfull hc h5 h18 hF hA hK4 hπ hπF hν
  rcases h2 with rfl | h2
  · rcases h1 with h1 | h1
    · exact hπF h1
    · exact key _ (Or.inl rfl) h1.symm
  · exact key ν h1 h2

/-- **Four-target star (c), counting**: if `X` has a source pair `π` other than that of the
source `F` that selects a `K₄`, then `X` has at least ten antipodal pairs of facets: the stars of
`mk F` and `π` are disjoint sets of five. -/
theorem ten_le_natCard_of_selectsK4 [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) {F : Face X} (hF : F.rank = 5)
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) (hK4 : SelectsK4 F)
    {π : AntipodalPairs X 5} (hπ : IsSourcePair π) (hπF : π ≠ Quotient.mk _ ⟨F, hF⟩) :
    10 ≤ Nat.card (AntipodalPairs X 5) := by
  have := finite_antipodalPairs hX
  have hsF : IsSourcePair (Quotient.mk _ ⟨F, hF⟩ : AntipodalPairs X 5) :=
    ⟨⟨F, hF⟩, rfl, hA⟩
  have hd := disjoint_star_of_selectsK4 hX hfull hc h5 h18 hF hA hK4 hπ hπF
  have h := Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)
  rw [ncard_star hX hfull hc h5 h18 hsF, ncard_star hX hfull hc h5 h18 hπ] at h
  have := Set.ncard_le_ncard (Set.subset_univ (star (Quotient.mk _ ⟨F, hF⟩) ∪ star π))
    Set.finite_univ
  rw [Set.ncard_univ] at this
  omega

/-- **Four-target star (c), counting**: if `X` has at most nine antipodal pairs of facets,
then the only source pair is that of the source `F` that selects a `K₄`. -/
theorem eq_mk_of_selectsK4 [FiniteDimensional ℝ E] (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    {F : Face X} (hF : F.rank = 5)
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) (hK4 : SelectsK4 F)
    (ht : Nat.card (AntipodalPairs X 5) ≤ 9) {π : AntipodalPairs X 5} (hπ : IsSourcePair π) :
    π = Quotient.mk _ ⟨F, hF⟩ := by
  by_contra hπF
  have := ten_le_natCard_of_selectsK4 hX hfull hc h5 h18 hF hA hK4 hπ hπF
  omega

/-- **Four-target star (c), counting**: if `X` has at most ten antipodal pairs of facets, then
it has at most two source pairs. -/
theorem natCard_sourcePairs_le_two_of_selectsK4 [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) {F : Face X} (hF : F.rank = 5)
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) (hK4 : SelectsK4 F)
    (ht : Nat.card (AntipodalPairs X 5) ≤ 10) :
    Nat.card {π : AntipodalPairs X 5 // IsSourcePair π} ≤ 2 := by
  have := finite_antipodalPairs hX
  by_contra hlt
  rw [not_le] at hlt
  replace hlt : 2 < {π : AntipodalPairs X 5 | IsSourcePair π}.ncard := by
    rw [← Nat.card_coe_set_eq]; exact hlt
  rw [Set.two_lt_ncard_iff (Set.toFinite _)] at hlt
  -- two distinct source pairs different from `mk F`
  obtain ⟨π', π'', hπ', hπ'', hne, hF', hF''⟩ : ∃ π' π'' : AntipodalPairs X 5, IsSourcePair π' ∧
      IsSourcePair π'' ∧ π' ≠ π'' ∧ π' ≠ Quotient.mk _ ⟨F, hF⟩ ∧ π'' ≠ Quotient.mk _ ⟨F, hF⟩ := by
    obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ := hlt
    by_cases h1 : a = Quotient.mk _ ⟨F, hF⟩
    · exact ⟨b, c, hb, hc', hbc, fun h ↦ hab (h1.trans h.symm), fun h ↦ hac (h1.trans h.symm)⟩
    by_cases h2 : b = Quotient.mk _ ⟨F, hF⟩
    · exact ⟨a, c, ha, hc', hac, h1, fun h ↦ hbc (h2.trans h.symm)⟩
    · exact ⟨a, b, ha, hb, hab, h1, h2⟩
  have hsF : IsSourcePair (Quotient.mk _ ⟨F, hF⟩ : AntipodalPairs X 5) := ⟨⟨F, hF⟩, rfl, hA⟩
  have h10 := ten_le_natCard_of_selectsK4 hX hfull hc h5 h18 hF hA hK4 hπ' hF'
  have ht10 : Nat.card (AntipodalPairs X 5) = 10 := by omega
  have d' := disjoint_star_of_selectsK4 hX hfull hc h5 h18 hF hA hK4 hπ' hF'
  have d'' := disjoint_star_of_selectsK4 hX hfull hc h5 h18 hF hA hK4 hπ'' hF''
  -- the star of `mk F` and the star of `π'` fill the type
  have hunion : star (Quotient.mk _ ⟨F, hF⟩) ∪ star π' = Set.univ := by
    refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_ Set.finite_univ
    rw [Set.ncard_univ, ht10, Set.ncard_union_eq d' (Set.toFinite _) (Set.toFinite _),
      ncard_star hX hfull hc h5 h18 hsF, ncard_star hX hfull hc h5 h18 hπ']
  have hsub : star π'' ⊆ star π' := fun ν hν ↦ by
    have : ν ∈ star (Quotient.mk _ ⟨F, hF⟩) ∪ star π' := hunion ▸ Set.mem_univ ν
    exact this.resolve_left (Set.disjoint_right.1 d'' hν)
  have heq : star π'' = star π' := Set.eq_of_subset_of_ncard_le hsub
    (by rw [ncard_star hX hfull hc h5 h18 hπ', ncard_star hX hfull hc h5 h18 hπ'']) (Set.toFinite _)
  have hπ''mem : π'' ∈ star π' := hsub (Or.inl rfl)
  have hadj'' : IsPrismAdjacent π' π'' := hπ''mem.resolve_left hne.symm
  -- a third node of the star of `π'`
  obtain ⟨ν, hν, hν'⟩ : ∃ ν ∈ star π', ν ∉ ({π', π''} : Set (AntipodalPairs X 5)) := by
    refine Set.exists_mem_notMem_of_ncard_lt_ncard ?_ (Set.toFinite _)
    rw [ncard_star hX hfull hc h5 h18 hπ']
    have hpair : ({π', π''} : Set (AntipodalPairs X 5)).ncard ≤ 2 :=
      (Set.ncard_insert_le _ _).trans (by simp)
    omega
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hν'
  have hadjν : IsPrismAdjacent π' ν := hν.resolve_left hν'.1
  have hν'' : ν ∈ star π'' := heq ▸ hν
  have hadjν'' : IsPrismAdjacent π'' ν := hν''.resolve_left hν'.2
  exact not_isPrismAdjacent_of_isSourcePair hX hfull hc h5 h18 hπ' hadj'' hadjν hadjν''

end CentralAt

end KalaiD5
