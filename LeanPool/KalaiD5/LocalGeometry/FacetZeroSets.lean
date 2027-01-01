/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.FewFacets
public import LeanPool.KalaiD5.Geometry.PolygonEdges
public import LeanPool.KalaiD5.LocalGeometry.ExactZeroSets
public import LeanPool.KalaiD5.LocalGeometry.MissingFacetsProportional
public import LeanPool.KalaiD5.LocalGeometry.MissingFacetsSpan
public import LeanPool.KalaiD5.LocalGeometry.PositiveCircuits

/-!
# The facets of a dependency body of dimension at least one

This is the case `q ≥ d + 2` of `PolytopeSet.exists_polygon_zeroSets`. In the setting (S) of that
file (`F` a polytope with core point `0` in `W`, facets indexed by `e : ι ≃ {G : Face F // G.rank =
finrank ℝ W}`), the dependency body `K = depBody ν` is a polytope of dimension `k = q - d - 1 ≥ 1`
when `q = Fintype.card ι ≥ d + 2`. `PolytopeSet.exists_facet_zeroSets` collects the zero sets `z(L)`
of the facets `L` of `K` in a `Finset (Set ι)` of at least `q - d` members with the properties
(b)-(d)
of `exists_polygon_zeroSets`.

Proof. As for `exists_polygon_zeroSets`, with one change: the count of the edges of a polygon is
replaced by the count of the facets of `K`. `K` has a vertex `v` (`extremePoints_nonempty`),
which lies
in at least `k` facets of `K` (`finrank_le_natCard_facets_mem`) and not in all of them
(`natCard_facets_mem_add_one_le`), so `K` has at least `k + 1 = q - d` facets. The rest of the proof
concerns facets of `K` and uses `q ≥ d + 2` only.
-/

@[expose] public section

open Module Set

namespace KalaiD5.PolytopeSet

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {F : Set W}
  {ι : Type*} [Fintype ι] (e : ι ≃ {G : Face F // G.rank = finrank ℝ W})

/-- Part (a)-(d): in the setting (S) with `q ≥ d + 2`, so that the dependency body
`K` has dimension `q - d - 1 ≥ 1`, the zero sets of the facets of `K` form a family `𝓩` of at least
`q - d` nonempty, pairwise disjoint sets of labels such that: (b) two labels in one member are
positively proportional, lie in no common minimal positive circuit, and have the same two-element
minimal circuits; (c) every label of a member lies in a minimal positive circuit whose labels all
lie
in members; (d) the number `N ∅` of ordered pairs of distinct vertices of `F` with no common missing
facet, plus the numbers `N J` for `J ∈ 𝓩`, is at most the number of ordered strictly antipodal pairs
of `F`. -/
theorem exists_facet_zeroSets (hF : PolytopeSet F) (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F)
    (hq : finrank ℝ W + 2 ≤ Fintype.card ι) :
    let γ := depCoord fun i ↦ facetNormal F ((e i : Face F) : Set W)
    let N : Set ι → ℕ := fun J ↦ Nat.card {p : W × W // p.1 ∈ extremePoints ℝ F ∧
      p.2 ∈ extremePoints ℝ F ∧ p.1 ≠ p.2 ∧
      {l | p.1 ∉ ((e l : Face F) : Set W)} ∩ {l | p.2 ∉ ((e l : Face F) : Set W)} = J}
    ∃ 𝓩 : Finset (Set ι), Fintype.card ι ≤ finrank ℝ W + 𝓩.card ∧ (∀ J ∈ 𝓩, J.Nonempty) ∧
      (∀ J ∈ 𝓩, ∀ J' ∈ 𝓩, J ≠ J' → Disjoint J J') ∧
      (∀ J ∈ 𝓩, ∀ i ∈ J, ∀ j ∈ J, i ≠ j → (∃ c : ℝ, 0 < c ∧ γ j = c • γ i) ∧
        (∀ S, Minimal (IsPosCircuit γ) S → i ∈ S → j ∉ S) ∧
        ∀ k, Minimal (IsPosCircuit γ) {i, k} ↔ Minimal (IsPosCircuit γ) {j, k}) ∧
      (∀ J ∈ 𝓩, ∀ i ∈ J, ∃ S, Minimal (IsPosCircuit γ) S ∧ i ∈ S ∧
        ∀ j ∈ S, ∃ J' ∈ 𝓩, j ∈ J') ∧
      N ∅ + ∑ J ∈ 𝓩, N J ≤ Nat.card {p : W × W // IsStrictlyAntipodal F p.1 p.2} := by
  intro γ N
  classical
  obtain ⟨p, hp, hpos⟩ := exists_pos_mem_depBody e hF h0
  have hK := polytopeSet_depBody hp hpos
  have hdim := finrank_depDir_add e hF h0
  have hvs := vectorSpan_depBody hp hpos
  set ν : ι → Module.Dual ℝ W := fun i ↦ facetNormal F ((e i : Face F) : Set W) with hν
  have hk : finrank ℝ (vectorSpan ℝ (depBody ν)) + finrank ℝ W + 1 = Fintype.card ι := by
    rw [hvs]; exact hdim
  have := hK.finite_face
  -- the facets of the dependency body `K` and their zero sets
  let z : {L : Face (depBody ν) // L.rank = finrank ℝ (vectorSpan ℝ (depBody ν))} → Set ι :=
    fun L ↦ {i | ∀ x ∈ (L.val : Set (ι → ℝ)), x i = 0}
  have heq : ∀ L L' : {L : Face (depBody ν) // L.rank = finrank ℝ (vectorSpan ℝ (depBody ν))},
      ∀ i, i ∈ z L → i ∈ z L' → L = L' := fun L L' i hi hi' ↦
    Subtype.ext (SetLike.coe_injective ((eq_setOf_eq_zero_of_facet e hF h0 L.val L.property
        hi).trans
      (eq_setOf_eq_zero_of_facet e hF h0 L'.val L'.property hi').symm))
  have hzne : ∀ L, (z L).Nonempty := fun L ↦ exists_mem_zeroSet_of_facet e hF h0 L.val L.property
  have hzinj : Function.Injective z := fun L L' h ↦ by
    obtain ⟨i, hi⟩ := hzne L
    exact heq L L' i hi (h ▸ hi)
  have : Fintype {L : Face (depBody ν) // L.rank = finrank ℝ (vectorSpan ℝ (depBody ν))} :=
    Fintype.ofFinite _
  have hactive : ∀ i, (∃ L : Face (depBody ν), L.rank = finrank ℝ (vectorSpan ℝ (depBody ν)) ∧
      ∀ x ∈ (L : Set (ι → ℝ)), x i = 0) ↔ ∃ J ∈ Finset.univ.image z, i ∈ J := fun i ↦ by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨L, hL, hi⟩; exact ⟨z ⟨L, hL⟩, ⟨⟨L, hL⟩, rfl⟩, hi⟩
    · rintro ⟨_, ⟨L, rfl⟩, hi⟩; exact ⟨L.val, L.property, hi⟩
  refine ⟨Finset.univ.image z, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- at least `q - d` facets: a polytope of dimension `k` has at least `k + 1` facets
    rw [Finset.card_image_of_injective _ hzinj, Finset.card_univ]
    have hcf : Fintype.card {L : Face (depBody ν) // L.rank =
        finrank ℝ (vectorSpan ℝ (depBody ν))} =
        Nat.card {L : Face (depBody ν) // L.rank = finrank ℝ (vectorSpan ℝ (depBody ν))} :=
      Nat.card_eq_fintype_card.symm
    rw [hcf]
    obtain ⟨v, hv⟩ := hK.extremePoints_nonempty ⟨p, hp⟩
    have h1 := hK.finrank_le_natCard_facets_mem hv
    have h2 := hK.natCard_facets_mem_add_one_le hv
    omega
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨L, rfl⟩
    exact hzne L
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨L, rfl⟩ _ ⟨L', rfl⟩ hne
    exact Set.disjoint_left.2 fun i hi hi' ↦ hne (congrArg z (heq L L' i hi hi'))
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨L, rfl⟩ i hi j hj hij
    have hsm := depCoord_eq_smul_of_facet e hF h0 hq L.val L.property hi hj hp hpos
    have hγi := depCoord_ne_zero_of_facet e hF h0 hq L.val L.property hi
    have hγj := depCoord_ne_zero_of_facet e hF h0 hq L.val L.property hj
    have hc : 0 < p j / p i := div_pos (hpos j) (hpos i)
    have hsm' : depCoord ν i = (p j / p i)⁻¹ • depCoord ν j := by
      rw [hsm, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    refine ⟨⟨_, hc, hsm⟩, fun S hS hiS ↦ notMem_of_minimal_isPosCircuit_of_eq_smul hij hc hsm hS
      hiS,
      fun k ↦ ⟨minimal_isPosCircuit_pair_of_eq_smul hγi hc hsm,
        minimal_isPosCircuit_pair_of_eq_smul hγj (inv_pos.2 hc) hsm'⟩⟩
  · -- every active label lies in a minimal circuit of active labels
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨L, rfl⟩ i hi
    set s : Set ι := {i | ∃ J ∈ Finset.univ.image z, i ∈ J} with hs
    have hspan : ∀ φ : Module.Dual ℝ (depDir ν), ∃ c : s → ℝ, (∀ i, 0 ≤ c i) ∧
        φ = ∑ i : s, c i • (fun i : s ↦ depCoord ν i) i := fun φ ↦ by
      obtain ⟨c, hc0, hcact, hsum⟩ := exists_nonneg_sum_depCoord_active e hF h0 φ
      refine ⟨fun i ↦ c i, fun i ↦ hc0 i, ?_⟩
      rw [hsum, ← Fintype.sum_subtype_add_sum_subtype (fun i ↦ i ∈ s)]
      have hz : ∑ i : {i // ¬ i ∈ s}, c i • depCoord ν i = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have : c i = 0 := by
            by_contra hci
            exact i.property ((hactive i).1 (hcact i hci))
          rw [this, zero_smul]
      rw [hz, add_zero]
    have his : i ∈ s := ⟨z L, Finset.mem_image_of_mem z (Finset.mem_univ L), hi⟩
    obtain ⟨S, hS, hiS⟩ := exists_minimal_isPosCircuit_mem hspan ⟨i, his⟩
    refine ⟨Subtype.val '' S, minimal_isPosCircuit_image_val hS, ⟨⟨i, his⟩, hiS, rfl⟩, ?_⟩
    rintro _ ⟨j, -, rfl⟩
    obtain ⟨J, hJ, hjJ⟩ := j.property
    obtain ⟨L', -, rfl⟩ := Finset.mem_image.1 hJ
    exact ⟨z L', ⟨L', rfl⟩, hjJ⟩
  · -- the count, reading base 6.5 on the faces `K` and the facets
    have : Fintype {L : Face (depBody ν) // (L : Set (ι → ℝ)).Nonempty} := Fintype.ofFinite _
    rw [natCard_isStrictlyAntipodal_eq_finsum_depBodyFace e hF h0, finsum_eq_sum_of_fintype,
      Finset.sum_image fun L _ L' _ h ↦ hzinj h]
    let top : {L : Face (depBody ν) // (L : Set (ι → ℝ)).Nonempty} :=
      ⟨⟨depBody ν, IsFaceOf.self hK.convex⟩, ⟨p, hp⟩⟩
    have hLne : ∀ L : {L : Face (depBody ν) // L.rank = finrank ℝ (vectorSpan ℝ (depBody ν))},
        (L.val : Set (ι → ℝ)).Nonempty := fun L ↦ by
      rw [← ne_empty_iff_nonempty]
      intro hemp
      have := (Face.rank_eq_zero_iff L.val).2 hemp
      have := L.property
      omega
    let f : Option {L : Face (depBody ν) // L.rank = finrank ℝ (vectorSpan ℝ (depBody ν))} →
        {L : Face (depBody ν) // (L : Set (ι → ℝ)).Nonempty} :=
      fun o ↦ o.elim top fun L ↦ ⟨L.val, hLne L⟩
    have hztop : {i | ∀ x ∈ ((top.val : Face (depBody ν)) : Set (ι → ℝ)), x i = 0} = ∅ :=
      setOf_forall_mem_depBody_eq_zero e hF h0
    have hfinj : Function.Injective f := by
      rintro (_ | L) (_ | L') h
      · rfl
      · exfalso
        have h' := congrArg (fun L : {L : Face (depBody ν) // (L : Set (ι → ℝ)).Nonempty} ↦
          {i | ∀ x ∈ (L.val : Set (ι → ℝ)), x i = 0}) h
        simp only [f, Option.elim] at h'
        rw [hztop] at h'
        exact (hzne L').ne_empty h'.symm
      · exfalso
        have h' := congrArg (fun L : {L : Face (depBody ν) // (L : Set (ι → ℝ)).Nonempty} ↦
          {i | ∀ x ∈ (L.val : Set (ι → ℝ)), x i = 0}) h
        simp only [f, Option.elim] at h'
        rw [hztop] at h'
        exact (hzne L).ne_empty h'
      · simp only [f, Option.elim, Subtype.mk.injEq] at h
        exact congrArg some (Subtype.ext h)
    calc N ∅ + ∑ L, N (z L)
        = ∑ o : Option _, N {i | ∀ x ∈ ((f o).val : Set (ι → ℝ)), x i = 0} := by
          rw [Fintype.sum_option]
          simp only [f, Option.elim, hztop]
          rfl
      _ = ∑ L ∈ Finset.univ.image f, N {i | ∀ x ∈ (L.val : Set (ι → ℝ)), x i = 0} := by
          rw [Finset.sum_image fun o _ o' _ h ↦ hfinj h]
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end KalaiD5.PolytopeSet
