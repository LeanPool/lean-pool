/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.FacetSumsPolar
public import LeanPool.KalaiD5.Endpoints.SourceSlots

/-!
# The source-square ledger and the source incidence budget

Notation as in `KalaiD5.Endpoints.SourceTargets`: `X` is a full-dimensional five-polytope centred
at `0` with `f₀ X = 18`, `𝒜` a selection of source pairs, `𝒪 = sourceSquares 𝒜`, `A = |𝒜|`,
`D = |selectedQP 𝒜|`, `a₀ = |privateSquares 𝒜|`, `b₀ = |sharedSquares 𝒜|`,
`K = |qpTargets 𝒜|`, `V_𝒮 = sourceSquareDefect 𝒜`, `V = polygonDefect X`. All counts are cast to
`ℤ`; there is no natural-number subtraction.

* `CentralAt.source_ledger`: (d) `12 A ≤ 2D + min(4, A) V_𝒮`; (e) `V_𝒮 ≤ V`,
  `V_𝒮 ≥ 2 (a₀ + b₀ - D)`, `D ≤ a₀`, `2 b₀ ≤ V_𝒮` and `V_𝒮 ≥ 2 (a₀ + b₀ - C(K, 2))`. The orbits
  of `𝒪` are the disjoint union of the private and the shared ones, since `m_σ ≥ 1`; the
  triangular ones are private (`squareMult_eq_one_of_orbitFacetMult_eq_three`) and there are
  exactly `D` of them (`ncard_selectedQP_eq`), so `|𝒪_{≥4}| = a₀ + b₀ - D` and every term of
  `V_𝒮` is at least `2`.
* `CentralAt.source_incidence_budget_of_shore`: `12 A + 2 n_E ≤ 4V + (3 S - Z_X)` for one shore,
  from `source_ledger` and `two_mul_ncard_selectedQP_add_le`.
* `CentralAt.polygonDefect_polar`: `V(P°) = V(P)`.
* `CentralAt.source_incidence_budget` and `CentralAt.source_incidence_budget_polar`: the budget
  `12 A + 2 n_E ≤ 4V + 4r - 2s` for the shore `P` (with `f₀ P = 18`) and `12 A + 2 n_E ≤ 4V + 4s
  - 2r`
  for the shore `Q = P°` (with `f₀ Q = fv P 5 = 18`); no identification of `polar (polar P)` with
  `P` is used.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace CentralAt

variable [FiniteDimensional ℝ E]

/-- Every source-square orbit lies in at least `3` facets: it has a lift `C` of rank `3` in a
facet, and `C` is contained in at least `3` facets
(`PolytopeSet.three_le_natCard_facets_ge_twoFace`). -/
theorem three_le_orbitFacetMult (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) {𝒜 : Set (AntipodalPairs X 5)} {σ : AntipodalPairs X 3}
    (hσ : σ ∈ sourceSquares 𝒜) : 3 ≤ orbitFacetMult σ := by
  obtain ⟨π, hπ, C, F, rfl, -, -, -⟩ := hσ
  have hcore : ∀ x : E, ∃ t : ℝ, 0 < t ∧ (0 : E) + t • x ∈ X := by
    simpa using hc.core_zero hX hfull
  rw [orbitFacetMult_mk hc, facetMult_coe]
  exact hX.three_le_natCard_facets_ge_twoFace h5 hcore C.val C.property

omit [FiniteDimensional ℝ E] in
/-- A source-square orbit has positive multiplicity: it lies in some selected pair. -/
theorem one_le_squareMult (hX : PolytopeSet X) {𝒜 : Set (AntipodalPairs X 5)}
    {σ : AntipodalPairs X 3} (hσ : σ ∈ sourceSquares 𝒜) : 1 ≤ squareMult 𝒜 σ := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  obtain ⟨π, hπ, hs⟩ := hσ
  exact (Set.ncard_pos (Set.toFinite _)).2 ⟨π, hπ, hs⟩

/-- **Source ledger (d), (e)**: the universal and the private/shared payments of the source
squares. In `ℤ`, with `A = |𝒜|`, `D = |selectedQP 𝒜|`, `a₀`, `b₀` the numbers of private and
shared source-square orbits, `K = |qpTargets 𝒜|` and `V_𝒮 = sourceSquareDefect 𝒜`:
`12 A ≤ 2D + min(4, A) V_𝒮`, `V_𝒮 ≤ V`, `2 (a₀ + b₀ - D) ≤ V_𝒮`, `D ≤ a₀`, `2 b₀ ≤ V_𝒮` and
`2 (a₀ + b₀ - C(K, 2)) ≤ V_𝒮`. -/
theorem source_ledger (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    {𝒜 : Set (AntipodalPairs X 5)} (h𝒜 : ∀ π ∈ 𝒜, IsSourcePair π) :
    12 * (𝒜.ncard : ℤ) ≤ 2 * (selectedQP 𝒜).ncard +
        min 4 (𝒜.ncard : ℤ) * sourceSquareDefect 𝒜 ∧
      sourceSquareDefect 𝒜 ≤ polygonDefect X ∧
      2 * (((privateSquares 𝒜).ncard : ℤ) + (sharedSquares 𝒜).ncard - (selectedQP 𝒜).ncard) ≤
        sourceSquareDefect 𝒜 ∧
      (selectedQP 𝒜).ncard ≤ (privateSquares 𝒜).ncard ∧
      2 * ((sharedSquares 𝒜).ncard : ℤ) ≤ sourceSquareDefect 𝒜 ∧
      2 * (((privateSquares 𝒜).ncard : ℤ) + (sharedSquares 𝒜).ncard -
        ((qpTargets 𝒜).ncard.choose 2 : ℕ)) ≤ sourceSquareDefect 𝒜 := by
  classical
  have := hX.finite_face
  have : Finite (AntipodalPairs X 3) := Quotient.finite _
  have := Fintype.ofFinite (AntipodalPairs X 3)
  have h3 : ∀ σ ∈ sourceSquares 𝒜, 3 ≤ orbitFacetMult σ := fun σ hσ ↦
    three_le_orbitFacetMult hX hfull hc h5 hσ
  have hD := ncard_selectedQP_eq hX hfull hc h5 h18 h𝒜
  have hDle := ncard_selectedQP_le_choose hX hfull hc h5 h18 h𝒜
  -- the finite sets: `𝒪`, its nontriangular part `T` and its triangular part `U`
  set S : Finset (AntipodalPairs X 3) := (sourceSquares 𝒜).toFinset with hS
  set T : Finset (AntipodalPairs X 3) := S.filter fun σ ↦ 4 ≤ orbitFacetMult σ with hTdef
  set U : Finset (AntipodalPairs X 3) := S.filter fun σ ↦ ¬ 4 ≤ orbitFacetMult σ with hUdef
  have hU3 : ∀ σ ∈ U, orbitFacetMult σ = 3 ∧ squareMult 𝒜 σ = 1 := fun σ hσ ↦ by
    obtain ⟨hσS, hσ4⟩ := Finset.mem_filter.1 hσ
    have hσ' := Set.mem_toFinset.1 hσS
    have : orbitFacetMult σ = 3 := by have := h3 σ hσ'; omega
    exact ⟨this, squareMult_eq_one_of_orbitFacetMult_eq_three hX hfull hc h5 h18 h𝒜 hσ' this⟩
  have hUcard : (U.card : ℤ) = (selectedQP 𝒜).ncard := by
    rw [hD]
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1
    ext σ
    simp only [hUdef, hS, Finset.coe_filter, Set.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h, h4⟩
      exact ⟨h, by have := h3 σ h; omega⟩
    · rintro ⟨h, h4⟩
      exact ⟨h, by omega⟩
  have hSTU : ∑ σ ∈ S, (squareMult 𝒜 σ : ℤ) =
      ∑ σ ∈ U, (squareMult 𝒜 σ : ℤ) + ∑ σ ∈ T, (squareMult 𝒜 σ : ℤ) := by
    rw [hUdef, hTdef, add_comm]
    exact (Finset.sum_filter_add_sum_filter_not S _ _).symm
  have hUsum : ∑ σ ∈ U, (squareMult 𝒜 σ : ℤ) = U.card := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_congr rfl fun σ hσ ↦ by simp [(hU3 σ hσ).2]
  -- the nontriangular part and the defect
  have hT4 : ∀ σ ∈ T, 4 ≤ orbitFacetMult σ := fun σ hσ ↦ (Finset.mem_filter.1 hσ).2
  have hTset : {σ ∈ sourceSquares 𝒜 | 4 ≤ orbitFacetMult σ} = ↑T := by
    ext σ
    simp [hTdef, hS]
  have hVS : sourceSquareDefect 𝒜 = 2 * ∑ σ ∈ T, ((orbitFacetMult σ : ℤ) - 3) := by
    rw [sourceSquareDefect, hTset, finsum_mem_coe_finset]
  have hTcard : (T.card : ℤ) ≤ ∑ σ ∈ T, ((orbitFacetMult σ : ℤ) - 3) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_le_sum fun σ hσ ↦ by have := hT4 σ hσ; simp; omega
  have hSTcard : (S.card : ℤ) = U.card + T.card := by
    rw [hUdef, hTdef, add_comm]
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := S) _).symm
  -- `6 A = D + ∑_{𝒪≥4} m_σ`
  have hA := finsum_squareMult hX hfull hc h5 𝒜 h𝒜
  rw [finsum_mem_eq_toFinset_sum, ← hS] at hA
  have hwle := sum_le_min_four_mul_sum_sub_three T (fun σ ↦ (orbitFacetMult σ : ℤ))
    (fun σ ↦ (squareMult 𝒜 σ : ℤ)) (M := 𝒜.ncard) (Nat.cast_nonneg _)
    (fun σ hσ ↦ by exact_mod_cast hT4 σ hσ)
    fun σ hσ ↦ le_min (by exact_mod_cast squareMult_le_ncard hX 𝒜 σ)
      (by exact_mod_cast squareMult_le_orbitFacetMult hX hc 𝒜 σ)
  -- `V_𝒮 ≤ V`
  obtain ⟨-, hVle⟩ := two_mul_finsum_le_polygonDefect hX hfull hc h5
    {σ ∈ sourceSquares 𝒜 | 4 ≤ orbitFacetMult σ}
    fun σ ⟨⟨_, _, C, _, hC, _, hC4, _⟩, _⟩ ↦ ⟨C, hC, hC4⟩
  have hVle' : sourceSquareDefect 𝒜 ≤ polygonDefect X := hVle
  -- private and shared orbits
  have hpriv : ((privateSquares 𝒜).ncard : ℤ) + (sharedSquares 𝒜).ncard = S.card := by
    have hdisj : Disjoint (privateSquares 𝒜) (sharedSquares 𝒜) :=
      Set.disjoint_left.2 fun σ h1 h2 ↦ by have := h1.2; have := h2.2; omega
    have hun : privateSquares 𝒜 ∪ sharedSquares 𝒜 = sourceSquares 𝒜 := by
      ext σ
      refine ⟨fun h ↦ h.elim (·.1) (·.1), fun h ↦ ?_⟩
      have := one_le_squareMult hX h
      by_cases h1 : squareMult 𝒜 σ = 1
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, by omega⟩
    have hfin := Set.toFinite (sourceSquares 𝒜)
    have hn : (privateSquares 𝒜).ncard + (sharedSquares 𝒜).ncard = S.card := by
      rw [← Set.ncard_union_eq hdisj (hfin.subset (hun ▸ subset_union_left))
        (hfin.subset (hun ▸ subset_union_right)), hun, Set.ncard_eq_toFinset_card _ hfin]
      congr 1
      ext σ
      simp [hS]
    exact_mod_cast hn
  have hshared : ((sharedSquares 𝒜).ncard : ℤ) ≤ T.card := by
    have hsub : sharedSquares 𝒜 ⊆ ↑T := fun σ hσ ↦ by
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Set.mem_toFinset.2 hσ.1, ?_⟩)
      by_contra h4
      have := (hU3 σ (Finset.mem_filter.2 ⟨Set.mem_toFinset.2 hσ.1, h4⟩)).2
      have := hσ.2
      omega
    exact_mod_cast (Set.ncard_le_ncard hsub (Finset.finite_toSet T)).trans_eq
      (Set.ncard_coe_finset T)
  have hprivge : (selectedQP 𝒜).ncard ≤ (privateSquares 𝒜).ncard := by
    rw [hD]
    refine Set.ncard_le_ncard (fun σ hσ ↦ ⟨hσ.1, squareMult_eq_one_of_orbitFacetMult_eq_three hX
      hfull hc h5 h18 h𝒜 hσ.1 hσ.2⟩) (Set.toFinite _)
  have hDle' : ((selectedQP 𝒜).ncard : ℤ) ≤ ((qpTargets 𝒜).ncard.choose 2 : ℕ) := by
    exact_mod_cast hDle
  have hmin : min 4 (𝒜.ncard : ℤ) * (∑ σ ∈ T, ((orbitFacetMult σ : ℤ) - 3)) ≥ 0 :=
    mul_nonneg (le_min (by norm_num) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun σ hσ ↦ by have := hT4 σ hσ; omega)
  refine ⟨?_, hVle', ?_, hprivge, ?_, ?_⟩
  · rw [hVS]
    nlinarith
  · rw [hVS]; omega
  · rw [hVS]; omega
  · rw [hVS]; omega

/-! ### The source incidence budget (source incidence budget) -/

/-- **Source incidence budget** for one shore `X`: `12 A + 2 n_E ≤ 4V + 4S - 2R`,
with the moment `4S - 2R` written as `3 * chargeSum X - Z_X`, `Z_X` the sum of `flagDefect` over
the facet pairs of `X`. From `source_ledger` (`12 A ≤ 2D + min(4, A) V_𝒮 ≤ 2D + 4 V_𝒮`, since
`V_𝒮 ≥ 0`, and `V_𝒮 ≤ V`) and `two_mul_ncard_selectedQP_add_le` (`2D + 2 n_E ≤ 4S - 2R`). -/
theorem source_incidence_budget_of_shore (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    {𝒜 : Set (AntipodalPairs X 5)} (h𝒜 : ∀ π ∈ 𝒜, IsSourcePair π) :
    12 * (𝒜.ncard : ℤ) + 2 * ((typeENodes X).ncard : ℤ) ≤ 4 * polygonDefect X +
      (3 * chargeSum X - ∑ᶠ π : AntipodalPairs X 5, pairLift flagDefect flagDefect_neg π) := by
  obtain ⟨h1, h2, -, -, h5', -⟩ := source_ledger hX hfull hc h5 h18 h𝒜
  have hV0 : 0 ≤ sourceSquareDefect 𝒜 := by
    have := sharedSquares 𝒜 |>.ncard.cast_nonneg (α := ℤ)
    omega
  have hm := mul_le_mul_of_nonneg_right (min_le_left 4 (𝒜.ncard : ℤ)) hV0
  have := two_mul_ncard_selectedQP_add_le hX hfull hc h5 h18 h𝒜
  linarith

omit [FiniteDimensional ℝ E] in
/-- **Cnt V (d)**: the polygon defect of the polar `Q = P°` of a centred five-polytope equals
that of `P`. The core-point-`0` case `finsum_polygonDefect_polar_zero`, up to
`polygonDefect_eq_finsum`. The instance `[FiniteDimensional ℝ E]` is not needed as a hypothesis:
`h5` implies it. -/
theorem polygonDefect_polar {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) : polygonDefect (polar P) = polygonDefect P := by
  rw [polygonDefect_eq_finsum, polygonDefect_eq_finsum]
  exact hP.finsum_polygonDefect_polar_zero h5 (by simpa using hc.core_zero hP hfull)

/-- **Source incidence budget**, shore `P`: `12 A + 2 n_E ≤ 4V + 4r - 2s`, for a
selection `𝒜` of source pairs of `P`, where `f₀ P = 18`, `V = V(P)`, `r = chargeSum P` and
`s = chargeSum (polar P)`. -/
theorem source_incidence_budget {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (h18 : fv P 1 = 18)
    (𝒜 : Set (AntipodalPairs P 5)) (h𝒜 : ∀ π ∈ 𝒜, IsSourcePair π) :
    12 * (𝒜.ncard : ℤ) + 2 * ((typeENodes P).ncard : ℤ) ≤
      4 * polygonDefect P + 4 * chargeSum P - 2 * chargeSum (polar P) := by
  have h18' : (extremePoints ℝ P).ncard = 18 := by
    have := hP.fv_one_eq_ncard_extremePoints
    omega
  have h := source_incidence_budget_of_shore hP hfull hc h5 h18' h𝒜
  rw [hc.finsum_pairLift_flagDefect hP hfull h5] at h
  simp only [chargeSum] at h ⊢
  linarith

/-- **Source incidence budget**, shore `Q = P°`: for a selection `𝒜`
of source pairs of `polar P`, where `f₀ (polar P) = fv P 5 = 18`,
`12 A + 2 n_E ≤ 4V + 4s - 2r` with `V = V(P) = V(Q)`. The shore `Q` is treated as a centred
five-polytope in `Module.Dual ℝ E` (`PolytopeSet.polytopeSet_polar`, `PolytopeSet.fullDim_polar`,
`centralAt_polar`); no identification of `polar (polar P)` with `P` is used. -/
theorem source_incidence_budget_polar {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (h18 : fv P 5 = 18)
    (𝒜 : Set (AntipodalPairs (polar P) 5)) (h𝒜 : ∀ π ∈ 𝒜, IsSourcePair π) :
    12 * (𝒜.ncard : ℤ) + 2 * ((typeENodes (polar P)).ncard : ℤ) ≤
      4 * polygonDefect P + 4 * chargeSum (polar P) - 2 * chargeSum P := by
  have h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ P := by simpa using hc.core_zero hP hfull
  have hQ := hP.polytopeSet_polar (hc.core_zero hP hfull)
  have h5' : finrank ℝ (Module.Dual ℝ E) = 5 := by rw [Subspace.dual_finrank_eq, h5]
  have h18' : (extremePoints ℝ (polar P)).ncard = 18 := by
    have h1 := hQ.fv_one_eq_ncard_extremePoints
    have h2 : fv (polar P) 1 = fv P 5 := by
      have := natCard_rank_polar hP h0 (j := 5) (k := 1) (by omega)
      simpa [fv] using this
    omega
  have h := source_incidence_budget_of_shore hQ hP.fullDim_polar (centralAt_polar hc) h5' h18'
    h𝒜
  rw [hc.finsum_pairLift_flagDefect_polar hP hfull h5, polygonDefect_polar hP hfull hc h5] at h
  simp only [chargeSum] at h ⊢
  linarith

end CentralAt

end KalaiD5
