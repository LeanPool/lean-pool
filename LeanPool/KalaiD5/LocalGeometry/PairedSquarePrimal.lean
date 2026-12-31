/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.PairedSquarePrimalSetup
public import LeanPool.KalaiD5.LocalGeometry.PositiveSpanCount
public import LeanPool.KalaiD5.LocalGeometry.SpanningCircuits
public import LeanPool.KalaiD5.LocalGeometry.StrictPairCount

/-!
# Thirteen strictly antipodal pairs in the paired-square polytope

* `PolytopeSet.twenty_six_le_natCard_isStrictlyAntipodal_of_pairedSquare`: a polytope `H` with
  core point `0` in a four-dimensional space, with the face data (PQ) of
  the paired square structure lemma, has at least `26` ordered strictly antipodal pairs, that is
  `a(H) ≥ 13`.

Labels as in `PairedSquarePrimalSetup.lean` (from `PolytopeSet.exists_pairedSquare_labels`):
vertices `0, 1, 2, 3, X, Y, w` are `0, …, 6`, facets `Q₁, Q₂, Z₀, M_X, M_Y, M, B, D` are
`0, …, 7`, incidence `pairedSquareFacet`. The missing sets are `Ω_0 = {M_X, M_Y, M, D}`,
`Ω_1 = {Z₀, M_X, M_Y, M}`, `Ω_2 = {Z₀, B}`, `Ω_3 = {M, B, D}`, `Ω_X = {Q₂, M_Y}`, `Ω_Y = {Q₁, M_X}`,
`Ω_w = {Q₁, Q₂, B, D}`. A label is *active* (`IsActive`) if it vanishes on some facet of the
dependency body `K`; `A` is the set of active labels.

**Step 3, the count.** `pairsOn J` is the set of ordered pairs of distinct vertex labels whose
missing sets meet exactly in `J`; these sets are disjoint for distinct `J`. If every `J` of a family
is a realized exact zero set, the pairs of all `pairsOn J` are strictly antipodal through `ev`
(`card_le_natCard_isStrictlyAntipodal_of_labels`), so `∑ J, #pairsOn J` is a lower bound
(`sum_card_pairsOn_le`). By `decide` on the table, `#pairsOn ∅ = 14`, `#pairsOn {k} = wt k = 2 ω_k`
and `#pairsOn {B, D} = 2`. The realized sets: `∅` (`exists_pos_mem_depBody`), `{k}` for active `k`
(`exists_zeroSet_eq_singleton_of_active_pairedSquareFacet`) and `{B, D}` if `A = Ω_w`
(`exists_zeroSet_eq_BD`).

**Step 4.** Some `Ω_u ⊆ A` (`exists_missing_subset_active_pairedSquareFacet`, with `A ≠ ∅`). If
`|Ω_u| ≤ 3`, then `|A| ≥ 5`: the positive span count lemma with `U` the span of the `γ_k`, `k ∈
Ω_u`,
of dimension `|Ω_u| - 1` (`finrank_span_add_one_of_minimal_isPosCircuit`), in `K₀*` of dimension
`3` (`finrank_depDir_add`) (`card_active_add_le`).

**Step 5.** By `decide +kernel` over all sets `A` of labels (`cases_split`), either
`∑ k ∈ A, wt k ≥ 12`, or `A = Ω_w`.

**Step 6.** If `A = Ω_w`, the spanning circuit lemma at `v = w` with `J = {B, D}` gives a point of
`K`
with zero set `{B, D}`: it is positive at `M`, `Z₀` by the second criterion (`Ω_3 ⊆ J ∪ {M}`,
`Ω_2 ⊆ J ∪ {Z₀}`) and at `M_X`, `M_Y` by the first (`notMem_span_BD`): `γ_{M_X}` in the span of
`γ_B, γ_D` would put `γ_{Q₁}` there (circuit `Ω_Y`), against the independence of
`γ_{Q₁}, γ_B, γ_D` (circuit `Ω_w`); likewise with `Ω_X` and `Q₂`.

The helpers `IsActive`, `mem_of_isPosCircuit` and `notMem_span_of_insert_ssubset` are private
copies of those of `Recognition/StackedPrism/Antipodes.lean`.
-/

@[expose] public section

open Module Set

namespace KalaiD5

/-! ### Positive circuits -/

section Circuits

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι] {γ : ι → V}

/-- Part (b), in the form used for the relation `γ_{Q₁} ∈ span (γ_{M_X})`:
if `S` is a positive circuit and `j ∈ S`, then `γ j` lies in every submodule containing the `γ l`,
`l ∈ S ∖ {j}`, since `μ_j γ_j = -∑_{l ≠ j} μ_l γ_l`, `μ_j ≠ 0`. -/
private theorem mem_of_isPosCircuit {S : Set ι} (hS : IsPosCircuit γ S) {j : ι} (hj : j ∈ S)
    {U : Submodule ℝ V} (hU : ∀ l ∈ S, l ≠ j → γ l ∈ U) : γ j ∈ U := by
  classical
  obtain ⟨μ, -, hμS, -, hμ⟩ := hS
  have hμj : μ j ≠ 0 := by
    rw [← hμS] at hj
    exact hj
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hμ
  have h : μ j • γ j ∈ U := by
    rw [eq_neg_of_add_eq_zero_left hμ]
    refine U.neg_mem (U.sum_mem fun l hl ↦ ?_)
    by_cases hl0 : μ l = 0
    · rw [hl0, zero_smul]
      exact U.zero_mem
    · refine U.smul_mem _ (hU l ?_ (Finset.ne_of_mem_erase hl))
      rw [← hμS]
      exact hl0
  have := U.smul_mem (μ j)⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hμj, one_smul] at this

/-- Part (a): if `Z` is a minimal positive circuit, `j ∉ J` and
`insert j J ⊊ Z`, then `γ j` is not in the span of the `γ l`, `l ∈ J`. -/
private theorem notMem_span_of_insert_ssubset {Z J : Set ι} (hZ : Minimal (IsPosCircuit γ) Z)
    {j : ι} (hj : j ∉ J) (hJZ : insert j J ⊂ Z) : γ j ∉ Submodule.span ℝ (γ '' J) :=
  ((linearIndepOn_insert hj).1 (linearIndepOn_of_minimal_isPosCircuit hZ hJZ)).2

end Circuits

/-! ### The table -/

/-- The missing set `Ω_u` of the vertex label `u`: the facet labels `k` with
`u ∉ pairedSquareFacet k`. -/
private def missing (u : Fin 7) : Finset (Fin 8) :=
  Finset.univ.filter fun k ↦ u ∉ pairedSquareFacet k

/-- `Ω_u` as a set of labels. -/
private theorem coe_missing (u : Fin 7) :
    (missing u : Set (Fin 8)) = {k | u ∉ pairedSquareFacet k} := by
  ext k
  simp [missing]

/-- The ordered pairs of distinct vertex labels whose missing sets meet exactly in `J`. -/
private def pairsOn (J : Finset (Fin 8)) : Finset (Fin 7 × Fin 7) :=
  Finset.univ.filter fun q ↦ q.1 ≠ q.2 ∧ missing q.1 ∩ missing q.2 = J

/-- The weights `2 ω_k` of the labels `Q₁, Q₂, Z₀, M_X, M_Y, M, B, D`. -/
private def wt : Fin 8 → ℕ := ![2, 2, 2, 4, 4, 2, 4, 2]

/-- Step 1: `N_∅ = 14`, the seven pairs `{0, 2}, {1, w}, {X, Y}, {X, 2}, {X, 3}, {Y, 2}, {Y, 3}`. -/
private theorem card_pairsOn_empty : (pairsOn ∅).card = 14 := by decide

/-- Step 1: `N_{k} = 2 ω_k`. -/
private theorem card_pairsOn_singleton : ∀ k, (pairsOn {k}).card = wt k := by decide

/-- Step 1: `N_{B, D} = 2`, the pair `{3, w}`. -/
private theorem card_pairsOn_BD : (pairsOn {6, 7}).card = 2 := by decide

/-- Step 1: `ω(Ω_w) = 5`. -/
private theorem sum_wt_missing_w : ∑ k ∈ missing 6, wt k = 10 := by decide

/-- Step 5: the case split over all sets `A` of labels. If `A` contains some missing set, and has
at least five labels whenever it contains a missing set with at most three, then
`ω(A) ≥ 6` or `A = Ω_w`. -/
private theorem cases_split : ∀ A : Finset (Fin 8), (∃ u, missing u ⊆ A) →
    (∀ u : Fin 7, (missing u).card ≤ 3 → missing u ⊆ A → 5 ≤ A.card) →
    12 ≤ ∑ k ∈ A, wt k ∨ A = missing 6 := by
  decide +kernel

/-- Step 6: the labels of the facets through `w` are `Z₀, M_X, M_Y, M`. -/
private theorem eq_of_mem_facet_w :
    ∀ i, 6 ∈ pairedSquareFacet i → i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  decide

/-! ### The geometry -/

/-- A label `k` is *active* for `K` (the dependency body) if it vanishes on some facet of `K`. -/
private def IsActive {ι : Type*} (K : Set (ι → ℝ)) (k : ι) : Prop :=
  ∃ L : Face K, L.rank = finrank ℝ (vectorSpan ℝ K) ∧ ∀ y ∈ (L : Set (ι → ℝ)), y k = 0

namespace PolytopeSet

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {H : Set W}
  (ev : Fin 7 ≃ extremePoints ℝ H) (e : Fin 8 ≃ {G : Face H // G.rank = finrank ℝ W})

/-- The facet normals `ν i = facetNormal H (e i)`. -/
local notation "ν" => fun i ↦ facetNormal H ((e i : Face H) : Set W)

omit [FiniteDimensional ℝ W] in
/-- The missing set of the vertex `ev u` is the missing set of `u` in the table. -/
private theorem setOf_notMem_eq
    (hinc : ∀ u k, (ev u : W) ∈ ((e k : Face H) : Set W) ↔ u ∈ pairedSquareFacet k) (u) :
    {j | (ev u : W) ∉ ((e j : Face H) : Set W)} = (missing u : Set (Fin 8)) := by
  rw [coe_missing]
  exact Set.ext fun j ↦ (hinc u j).not

/-- The missing sets are the minimal positive circuits of the `γ_k`. -/
private theorem minimal_missing (hH : PolytopeSet H) (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ H)
    (hinc : ∀ u k, (ev u : W) ∈ ((e k : Face H) : Set W) ↔ u ∈ pairedSquareFacet k) (u : Fin 7) :
    Minimal (IsPosCircuit (depCoord ν)) (missing u : Set (Fin 8)) :=
  (minimal_isPosCircuit_depCoord_iff_pairedSquareFacet hH h0 ev e hinc _).2 ⟨u, coe_missing u⟩

/-- Step 3: if every set `J ∈ G` is a realized exact zero set, the ordered pairs of the
`pairsOn J` are strictly antipodal pairs, through `ev`
(`card_le_natCard_isStrictlyAntipodal_of_labels`). Pairs in different groups are different, as
their missing sets meet in different sets. -/
private theorem sum_card_pairsOn_le (hH : PolytopeSet H)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ H)
    (hinc : ∀ u k, (ev u : W) ∈ ((e k : Face H) : Set W) ↔ u ∈ pairedSquareFacet k)
    (G : Finset (Finset (Fin 8)))
    (hG : ∀ J ∈ G, ∃ z ∈ depBody ν, {i | z i = 0} = (J : Set (Fin 8))) :
    ∑ J ∈ G, (pairsOn J).card ≤ Nat.card {q : W × W // IsStrictlyAntipodal H q.1 q.2} := by
  classical
  rw [← Finset.card_biUnion]
  · refine card_le_natCard_isStrictlyAntipodal_of_labels hH h0 ev e _ fun q hq ↦ ?_
    obtain ⟨J, hJ, hq⟩ := Finset.mem_biUnion.1 hq
    simp only [pairsOn, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    obtain ⟨z, hz, hz0⟩ := hG J hJ
    refine ⟨hq.1, z, hz, ?_⟩
    rw [hz0, setOf_notMem_eq ev e hinc, setOf_notMem_eq ev e hinc, ← Finset.coe_inter, hq.2]
  · intro J _ J' _ hne
    refine Finset.disjoint_left.2 fun q hq hq' ↦ hne ?_
    simp only [pairsOn, Finset.mem_filter, Finset.mem_univ, true_and] at hq hq'
    exact hq.2.symm.trans hq'.2

/-- Step 4: let `U` be a subspace of `K₀*` of dimension less than `3`
containing the `γ_j`, `j ∈ T`. Then `4 ≤ dim U + |A ∖ T|`, `A` the set of active labels. -/
private theorem card_active_add_le (hH : PolytopeSet H)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ H) (hd : finrank ℝ W = 4) {A : Finset (Fin 8)}
    (hA : ∀ k, k ∈ A ↔ IsActive (depBody ν) k)
    (U : Submodule ℝ (Module.Dual ℝ (depDir ν))) (hU : finrank ℝ U < 3) (T : Finset (Fin 8))
    (hT : ∀ j ∈ T, depCoord ν j ∈ U) :
    4 ≤ finrank ℝ U + (A \ T).card := by
  classical
  have hV : finrank ℝ (Module.Dual ℝ (depDir ν)) = 3 := by
    rw [Subspace.dual_finrank_eq]
    have := finrank_depDir_add e hH h0
    simp only [hd, Fintype.card_fin] at this
    omega
  have hUtop : U ≠ ⊤ := by
    rintro rfl
    rw [finrank_top, hV] at hU
    exact lt_irrefl _ hU
  have key := finrank_add_one_le_finrank_add_ncard_notMem (γ := depCoord ν)
    (s := {k | IsActive (depBody ν) k}) (fun φ ↦ exists_nonneg_sum_depCoord_active e hH h0 φ)
    hUtop
  have hsub : {i | i ∈ {k | IsActive (depBody ν) k} ∧ depCoord ν i ∉ U} ⊆
      ((A \ T : Finset (Fin 8)) : Set (Fin 8)) := by
    rintro i ⟨hi, hiU⟩
    rw [Finset.coe_sdiff, mem_sdiff, Finset.mem_coe, Finset.mem_coe, hA]
    exact ⟨hi, fun hiT ↦ hiU (hT i hiT)⟩
  have hle := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at hle
  omega

/-- Step 6 (first criterion): if `Ω_u = {a, b}` and `insert a {B, D} ⊊ Ω_w`, then `γ_b` is not in
the span of `γ_B, γ_D`. Otherwise `γ_a` would be there (circuit `Ω_u`), against the independence of
`γ_a, γ_B, γ_D` (circuit `Ω_w`). -/
private theorem notMem_span_BD (hH : PolytopeSet H) (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ H)
    (hinc : ∀ u k, (ev u : W) ∈ ((e k : Face H) : Set W) ↔ u ∈ pairedSquareFacet k)
    {a b : Fin 8} (u : Fin 7) (ha : a ∈ missing u) (hu : ∀ l ∈ missing u, l ≠ a → l = b)
    (haBD : a ∉ ({6, 7} : Finset (Fin 8))) (hsub : insert a ({6, 7} : Finset (Fin 8)) ⊂ missing 6) :
    depCoord ν b ∉ Submodule.span ℝ (depCoord ν '' (({6, 7} : Finset (Fin 8)) : Set (Fin 8))) := by
  intro hmem
  have hmema := mem_of_isPosCircuit (minimal_missing ev e hH h0 hinc u).prop
    (Finset.mem_coe.2 ha) fun l hl hla ↦ (hu l hl hla) ▸ hmem
  refine notMem_span_of_insert_ssubset (minimal_missing ev e hH h0 hinc 6)
    (Finset.mem_coe.not.2 haBD) ?_ hmema
  rw [← Finset.coe_insert]
  exact Finset.coe_ssubset.2 hsub

/-- Step 6 (the spanning circuit lemma at `v = w`, `J = {B, D}`): if every active label lies in
`Ω_w = {Q₁, Q₂, B, D}`, then `{B, D}` is a realized exact zero set. The points `λ^{(k)}`,
`k ∈ {Q₁, Q₂}`, are positive at `k` (circuit `Ω_w`), so lie in `K`
(`mem_depBody_of_active_nonneg`). Their average is positive at `Z₀` and `M` by the second
criterion (`u = 2`, `u = 3`), and at `M_X`, `M_Y` by the first (`notMem_span_BD`). -/
private theorem exists_zeroSet_eq_BD (hH : PolytopeSet H)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ H)
    (hinc : ∀ u k, (ev u : W) ∈ ((e k : Face H) : Set W) ↔ u ∈ pairedSquareFacet k)
    (hd : finrank ℝ W = 4) (hact : ∀ i, IsActive (depBody ν) i → 6 ∉ pairedSquareFacet i) :
    ∃ z ∈ depBody ν, {i | z i = 0} = (({6, 7} : Finset (Fin 8)) : Set (Fin 8)) := by
  classical
  have hZ := setOf_notMem_eq ev e hinc
  have hcard : ({j | (ev 6 : W) ∉ ((e j : Face H) : Set W)} : Set (Fin 8)).ncard + finrank ℝ W =
      Fintype.card (Fin 8) := by
    rw [hZ, Set.ncard_coe_finset, hd]
    decide
  have hJ : (({6, 7} : Finset (Fin 8)) : Set (Fin 8)) ⊂
      {j | (ev 6 : W) ∉ ((e j : Face H) : Set W)} := by
    rw [hZ]
    exact Finset.coe_ssubset.2 (by decide)
  obtain ⟨z, hz, hzZ, hzi⟩ := exists_mem_depBody_zeroSet e hH h0 (ev 6).property hcard hJ
    fun k _ hk z hz hz0 ↦ mem_depBody_of_active_nonneg e hH h0 hz fun i hi ↦ by
      have hiw : (ev 6 : W) ∉ ((e i : Face H) : Set W) := (hinc 6 i).not.2 (hact i hi)
      by_cases hik : i = k
      · subst hik
        refine (pos_of_missing_subset e hH h0 (extremePoints_subset (ev 6).property)
          (J := {j | (ev 6 : W) ∉ ((e j : Face H) : Set W) ∧ j ≠ i}) (by simp)
          (fun j hj ↦ ?_) hz fun j hj ↦ hz0 j hj.1 hj.2).le
        by_cases hji : j = i
        · exact Or.inl hji
        · exact Or.inr ⟨hj, hji⟩
      · exact (hz0 i hiw hik).ge
  refine ⟨z, hz, Set.ext fun i ↦ ?_⟩
  by_cases hi : (ev 6 : W) ∈ ((e i : Face H) : Set W)
  · have hiJ : i ∉ (({6, 7} : Finset (Fin 8)) : Set (Fin 8)) := fun h ↦
      hJ.subset h hi
    refine iff_of_false (hzi i hi ?_) hiJ
    rcases eq_of_mem_facet_w i ((hinc 6 i).1 hi) with rfl | rfl | rfl | rfl
    · refine Or.inr ⟨ev 2, extremePoints_subset (ev 2).property, ?_⟩
      rw [hZ, ← Finset.coe_insert]
      exact Finset.coe_subset.2 (by decide)
    · exact Or.inl (notMem_span_BD ev e hH h0 hinc (a := 0) 5 (by decide) (by decide)
        (by decide) (by decide))
    · exact Or.inl (notMem_span_BD ev e hH h0 hinc (a := 1) 4 (by decide) (by decide)
        (by decide) (by decide))
    · refine Or.inr ⟨ev 3, extremePoints_subset (ev 3).property, ?_⟩
      rw [hZ, ← Finset.coe_insert]
      exact Finset.coe_subset.2 (by decide)
  · exact hzZ i hi

/-- Part (a), Steps 3-6, for a labelled realization: if `dim W = 4` and the
vertices and facets of `H` are labelled by the table `pairedSquareFacet`, then `H` has at least
`26` ordered strictly antipodal pairs. -/
private theorem le_natCard_of_labels (hH : PolytopeSet H)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ H)
    (hinc : ∀ u k, (ev u : W) ∈ ((e k : Face H) : Set W) ↔ u ∈ pairedSquareFacet k)
    (hd : finrank ℝ W = 4) :
    26 ≤ Nat.card {q : W × W // IsStrictlyAntipodal H q.1 q.2} := by
  classical
  set A := Finset.univ.filter fun k ↦ IsActive (depBody ν) k with hAdef
  have hmemA : ∀ k, k ∈ A ↔ IsActive (depBody ν) k := by simp [A]
  -- Step 3: the realized sets `∅` and `{k}`, `k ∈ A`
  set G : Finset (Finset (Fin 8)) := insert ∅ (A.image fun k ↦ {k}) with hG
  have hreal : ∀ J ∈ G, ∃ z ∈ depBody ν, {i | z i = 0} = (J : Set (Fin 8)) := by
    intro J hJ
    rcases Finset.mem_insert.1 hJ with rfl | hJ
    · obtain ⟨z, hz, hpos⟩ := exists_pos_mem_depBody e hH h0
      refine ⟨z, hz, ?_⟩
      rw [Finset.coe_empty]
      exact Set.eq_empty_of_forall_notMem fun i hi ↦ (hpos i).ne' hi
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hJ
      obtain ⟨z, hz, hz0⟩ := exists_zeroSet_eq_singleton_of_active_pairedSquareFacet hH h0 ev e
        hinc hd k ((hmemA k).1 hk)
      exact ⟨z, hz, by rw [hz0, Finset.coe_singleton]⟩
  have hnotin : ∅ ∉ A.image fun k ↦ ({k} : Finset (Fin 8)) := by
    simp
  have hsum : ∑ J ∈ G, (pairsOn J).card = 14 + ∑ k ∈ A, wt k := by
    rw [hG, Finset.sum_insert hnotin,
      Finset.sum_image fun _ _ _ _ h ↦ Finset.singleton_injective h, card_pairsOn_empty]
    simp only [card_pairsOn_singleton]
  have hcount := sum_card_pairsOn_le ev e hH h0 hinc G hreal
  -- Step 4: some missing set is active, and `|A| ≥ 5` if one with at most three labels is
  have hA4 := card_active_add_le e hH h0 hd hmemA ⊥ (by simp) ∅ (by simp)
  rw [finrank_bot, Finset.sdiff_empty] at hA4
  obtain ⟨k, hk⟩ : A.Nonempty := Finset.card_pos.1 (by omega)
  have hex : ∃ u, missing u ⊆ A := by
    obtain ⟨u, -, hu⟩ :=
      exists_missing_subset_active_pairedSquareFacet hH h0 ev e hinc k ((hmemA k).1 hk)
    exact ⟨u, fun j hj ↦ (hmemA j).2 (hu j (by simpa [missing] using hj))⟩
  have h5 : ∀ u, (missing u).card ≤ 3 → missing u ⊆ A → 5 ≤ A.card := by
    intro u hu hsub
    have hmin := minimal_missing ev e hH h0 hinc u
    have hU := finrank_span_add_one_of_minimal_isPosCircuit hmin
    rw [Set.ncard_coe_finset] at hU
    have h := card_active_add_le e hH h0 hd hmemA
      (Submodule.span ℝ (depCoord ν '' (missing u : Set (Fin 8)))) (by omega) (missing u)
      fun j hj ↦ Submodule.subset_span ⟨j, Finset.mem_coe.2 hj, rfl⟩
    have h' := Finset.card_sdiff_add_card_eq_card hsub
    omega
  -- Step 5
  rcases cases_split A hex h5 with h | hAw
  · omega
  -- Step 6: `A = Ω_w`, and `{B, D}` is realized
  have hBD := exists_zeroSet_eq_BD ev e hH h0 hinc hd fun i hi ↦ by
    have : i ∈ missing 6 := hAw ▸ (hmemA i).2 hi
    simpa [missing] using this
  have hreal' : ∀ J ∈ insert {6, 7} G, ∃ z ∈ depBody ν, {i | z i = 0} = (J : Set (Fin 8)) := by
    intro J hJ
    rcases Finset.mem_insert.1 hJ with rfl | hJ
    · exact hBD
    · exact hreal J hJ
  have hnotin' : ({6, 7} : Finset (Fin 8)) ∉ G := by
    rw [hG, hAw]
    decide
  have hcount' := sum_card_pairsOn_le ev e hH h0 hinc _ hreal'
  rw [Finset.sum_insert hnotin', hsum, card_pairsOn_BD, hAw, sum_wt_missing_w] at hcount'
  omega

end PolytopeSet

/-- **Part (a)**, intrinsic form: let `H` be a polytope with core point `0`
in a four-dimensional real vector space `W`, with seven vertices, seventeen `2`-faces and the face
data (PQ) of the paired square structure lemma: facets `Q₁ ≠ Q₂` with five vertices and five facets
each, sharing a square `C`; two facets of kind S, one of kind Z and five tetrahedra. Then `H` has at
least `26` ordered strictly antipodal pairs, that is `a(H) ≥ 13`. -/
theorem PolytopeSet.twenty_six_le_natCard_isStrictlyAntipodal_of_pairedSquare
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {H : Set W}
    (hH : PolytopeSet H) (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ H) (hW : finrank ℝ W = 4)
    (h7 : (extremePoints ℝ H).ncard = 7) (h17 : Nat.card {K : Face H // K.rank = 2} = 17)
    {Q₁ Q₂ C : Face H} (hQ₁ : Q₁.rank = 4) (hQ₂ : Q₂.rank = 4) (hne : Q₁ ≠ Q₂)
    (hS₁ : (extremePoints ℝ (Q₁ : Set W)).ncard = 5 ∧
      Nat.card {K : Face (Q₁ : Set W) // K.rank = 3} = 5)
    (hS₂ : (extremePoints ℝ (Q₂ : Set W)).ncard = 5 ∧
      Nat.card {K : Face (Q₂ : Set W) // K.rank = 3} = 5)
    (hC : C.rank = 3) (hC4 : (extremePoints ℝ (C : Set W)).ncard = 4) (hC₁ : C ≤ Q₁)
    (hC₂ : C ≤ Q₂)
    (hS : Nat.card {G : Face H // G.rank = 4 ∧ (extremePoints ℝ (G : Set W)).ncard = 5 ∧
      Nat.card {K : Face (G : Set W) // K.rank = 2} = 8} = 2)
    (hZ : Nat.card {G : Face H // G.rank = 4 ∧ (extremePoints ℝ (G : Set W)).ncard = 5 ∧
      Nat.card {K : Face (G : Set W) // K.rank = 2} = 9} = 1)
    (hT : Nat.card {G : Face H // G.rank = 4 ∧ (extremePoints ℝ (G : Set W)).ncard = 4} = 5) :
    26 ≤ Nat.card {p : W × W // IsStrictlyAntipodal H p.1 p.2} := by
  have h4 : finrank ℝ (vectorSpan ℝ H) = 4 := by
    rw [vectorSpan_eq_top_of_core h0, finrank_top, hW]
  obtain ⟨ev, ef, hinc⟩ := hH.exists_pairedSquare_labels h4 h7 h17 hQ₁ hQ₂ hne hS₁ hS₂ hC hC4
    hC₁ hC₂ hS hZ hT
  let e : Fin 8 ≃ {K : Face H // K.rank = finrank ℝ W} :=
    ef.trans (Equiv.subtypeEquivRight fun K ↦ by rw [hW])
  exact PolytopeSet.le_natCard_of_labels ev e hH h0 hinc hW

end KalaiD5
