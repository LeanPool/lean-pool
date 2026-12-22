/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.Ledger
public import LeanPool.KalaiD5.Counting.SlackBudget
public import LeanPool.KalaiD5.Counting.StressGap

/-!
# The sublevel ledger

All quantities are `ℤ`-valued and all subtractions are in `ℤ`. Face numbers are
`fv X k = Nat.card {K : Face X // K.rank = k}`, so `f_i = fv X (i + 1)`; `N = fv P 1 + fv P 5`.

* `fv`, `excess` (`x = 2 f₁ - 5 f₀`), `deficit` (`q = (243 - s(P)) / 4`), `flag04` (`f₀₄`),
  `incidenceSurplus` (`k = (f₀₄ - 4N + 8) / 2`), `polygonDefect` (`V`, in the `φ`-form) and
  `chargeSum` (`r = Σ_{P/±} κ`; `s = chargeSum (polar P)`).
* `PolytopeSet.fv_one_eq_ncard_extremePoints` and `polygonDefect_eq_finsum`: bridges to the
  forms used by the lemmas.
* `CentralAt.sublevel_ledger`: the nine clauses, each a lemma or a linear
  combination of lemmas (`CentralAt.excess_eq_deficit`, `CentralAt.excess_modEq_four`,
  `CentralAt.thirty_le_natCard_vertices_add_facets`, `CentralAt.even_natCard_flag_vertex_facet`,
  `CentralAt.four_mul_sub_eight_le_natCard_flag_vertex_facet`,
  `CentralAt.two_mul_natCard_flag_vertex_facet_eq`, `CentralAt.slack_budget`).
* `CentralAt.natCard_vertices_add_facets_le_forty_of_faceCount_le`: `s(P) ≤ 239` gives `N ≤ 40`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### Ledger parameters -/

/-- `f[X, k]`: the number of faces of rank `k` of `X`, as an integer. The face number `f_i` is
`fv X (i + 1)`. -/
noncomputable abbrev fv (X : Set E) (k : ℕ) : ℤ := Nat.card {K : Face X // K.rank = k}

/-- `fv X 1` is the number of vertices (`PolytopeSet.natCard_rank_eq_one`). -/
theorem PolytopeSet.fv_one_eq_ncard_extremePoints {X : Set E} (hX : PolytopeSet X) :
    fv X 1 = ((extremePoints ℝ X).ncard : ℤ) := by
  exact_mod_cast hX.natCard_rank_eq_one

/-- The graph excess `x(X) = 2 f₁ - 5 f₀` of a five-polytope (C 99). -/
noncomputable def excess (X : Set E) : ℤ := 2 * fv X 2 - 5 * fv X 1

/-- The face deficit `q = (243 - s(P)) / 4`; the division is exact for a centred
centrally symmetric five-polytope by `CentralAt.faceCount_mod_four`. -/
noncomputable def deficit (P : Set E) : ℤ := (243 - (faceCount P : ℤ)) / 4

/-- `f₀₄`: the number of vertex–facet incidences, the flags `v ≤ F` with `v` of rank `1` and `F`
of rank `5`. -/
noncomputable def flag04 (P : Set E) : ℤ :=
  Nat.card {p : Face P × Face P // p.1.rank = 1 ∧ p.2.rank = 5 ∧ p.1 ≤ p.2}

/-- The incidence surplus `k = (f₀₄ - 4N + 8) / 2`: half the excess of the vertex–facet
incidences over the lower bound `4N - 8`
(`CentralAt.four_mul_sub_eight_le_natCard_flag_vertex_facet`). -/
noncomputable def incidenceSurplus (P : Set E) : ℤ := (flag04 P - 4 * (fv P 1 + fv P 5) + 8) / 2

/-- The polygon defect `V`, in the `φ`-form: the quantity of the
lemmas `finsum_polygonDefect_nonneg`, `two_mul_polygonDefect_le` and
`finsum_polygonDefect_polar`. -/
noncomputable def polygonDefect (P : Set E) : ℤ :=
  ∑ᶠ C : {C : Face P // C.rank = 3}, (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) *
    ((Nat.card {F : Face P // C ≤ F ∧ F.rank = 5} : ℤ) - 3)

/-- The bridge from `polygonDefect` to the `finsum` form of the lemmas. -/
theorem polygonDefect_eq_finsum (P : Set E) :
    polygonDefect P = ∑ᶠ C : {C : Face P // C.rank = 3},
      (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) *
        ((Nat.card {F : Face P // C ≤ F ∧ F.rank = 5} : ℤ) - 3) := rfl

/-- The representative charge sum `r`: the sum of `pairCharge`
over the antipodal facet pairs of `P`. The sum `s` is `chargeSum (polar P)`. -/
noncomputable def chargeSum (P : Set E) : ℤ := ∑ᶠ π : AntipodalPairs P 5, pairCharge π

/-! ### The sublevel ledger -/

/-- **Sublevel ledger**: for a centred centrally
symmetric five-polytope `P` with polar `Q`, in the notation above,
`4q = 243 - s(P)`, `x + y = 240 - 5N - 4q`, `x ≡ n` and `y ≡ m (mod 4)`, `30 ≤ N`, `0 ≤ k` with
`2k = f₀₄ - 4N + 8`, `τ(P) + τ(Q) + V = 4k + 10` (that is, `a + b + c = 5 + 2k`) and
`2r + 2s + V + 6q = 378 - 9N`. Every clause is a lemma or a linear combination of
lemmas. -/
theorem CentralAt.sublevel_ledger [FiniteDimensional ℝ E] {P : Set E} (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    4 * deficit P = 243 - faceCount P ∧
    excess P + excess (polar P) = 240 - 5 * (fv P 1 + fv P 5) - 4 * deficit P ∧
    (excess P - fv P 1) % 4 = 0 ∧ (excess (polar P) - fv P 5) % 4 = 0 ∧
    30 ≤ fv P 1 + fv P 5 ∧
    0 ≤ incidenceSurplus P ∧ 2 * incidenceSurplus P = flag04 P - 4 * (fv P 1 + fv P 5) + 8 ∧
    toricTau P + toricTau (polar P) + polygonDefect P = 4 * incidenceSurplus P + 10 ∧
    2 * chargeSum P + 2 * chargeSum (polar P) + polygonDefect P + 6 * deficit P =
      378 - 9 * (fv P 1 + fv P 5) := by
  obtain ⟨hdvd, hE⟩ := hc.excess_eq_deficit hP hfull h5
  obtain ⟨hx, hy, -⟩ := hc.excess_modEq_four hP hfull h5
  have h30 := hc.thirty_le_natCard_vertices_add_facets hP hfull h5
  obtain ⟨t, ht⟩ := hc.even_natCard_flag_vertex_facet hP hfull h5
  have hk := hc.four_mul_sub_eight_le_natCard_flag_vertex_facet hP hfull h5
  have hI := hc.two_mul_natCard_flag_vertex_facet_eq hP hfull h5
  have hB := hc.slack_budget hP hfull h5
  simp only [Int.ModEq] at hx hy
  simp only [deficit, excess, incidenceSurplus, flag04, polygonDefect, chargeSum, fv]
  rw [ht] at hk hI ⊢
  push_cast at hk hI ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-! ### The strict range -/

/-- **Strict upper range**: a centred centrally symmetric
five-polytope with `s(P) ≤ 239` has `N ≤ 40`. From the slack budget
`2r + 2s + V + 6q = 378 - 9N` with `q ≥ 1` (`s(P) ≡ 3 mod 4`), `r, s, V ≥ 0` and `N` even. At
`s(P) = 243`, the bound `N ≤ 42` is `PolytopeSet.le_forty_two_of_faceCount_le`. -/
theorem CentralAt.natCard_vertices_add_facets_le_forty_of_faceCount_le [FiniteDimensional ℝ E]
    {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ E = 5) (h239 : faceCount P ≤ 239) :
    fv P 1 + fv P 5 ≤ 40 := by
  have hb := hc.slack_budget hP hfull h5
  obtain ⟨hr, hs⟩ := hc.finsum_pairCharge_nonneg hP hfull h5
  have hV := hP.finsum_polygonDefect_nonneg h5 (c := 0) (by simpa using hc.core_zero hP hfull)
  have hd5 : finrank ℝ (vectorSpan ℝ P) = 5 := by
    rw [vectorSpan_eq_top_of_core (hc.core_zero hP hfull), finrank_top, h5]
  have hmod := hc.faceCount_mod_four hP hd5
  obtain ⟨a, ha⟩ := hc.even_natCard_rank (k := 1) le_rfl (by omega)
  obtain ⟨b, hb5⟩ := hc.even_natCard_rank (k := 5) (by norm_num) (by omega)
  simp only [fv]
  omega

end KalaiD5
