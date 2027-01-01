/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.Coupling
public import LeanPool.KalaiD5.Counting.FacetSumsPolar
public import LeanPool.KalaiD5.Rigidity.FacetStress
public import LeanPool.KalaiD5.Rigidity.MiddleStress

/-!
# Actual facet stress sums and the universal stress gap

Face numbers are `f[X, k] = Nat.card {K : Face X // K.rank = k}` (so `f_i = f[X, i + 1]`) and flag
numbers `fl[X, a, b]`, as in `Counting/Coupling.lean`. For a centred centrally symmetric
five-polytope `P` with `Q = polar P`, write `V = ∑ᶠ C, (f_0(C) - 3) (φ(C) - 3)` for the polygon
defect in `φ`-form and `T = V + τ(P) + τ(Q)`; both are written inline, in `ℤ`. Facet sums run over
`{F : Face P // F.rank = 5}` and `{G : Face (polar P) // G.rank = 5}`.

* The facet stress sums:
  `CentralAt.two_mul_finsum_toricG2_facets` (`2 ∑_F g_F = 10 + 4 τ(P) - T`),
  `CentralAt.two_mul_finsum_toricG2_facets_polar` (`2 ∑_G g_G = 10 + 4 τ(Q) - T`),
  `CentralAt.exists_finsum_toricG2_facets_eq_two_mul` and its `_polar` form (both sums are
  nonnegative even integers), and `CentralAt.two_mul_polygonDefect_le` (`2 V ≤ T + 10`).
  The first identity is `∑_F g_F = 2 f_{03} - 3 f_{04} - 6 f_3 + 10 m` (`finsum_toricG2_facets`)
  rewritten with Euler's relation on face intervals, Euler's relation, the definition of `τ(P)` and
  the coupling identity. Evenness comes from `T ≡ 2 mod 4` (`coupling_sum_emod_four`), and
  nonnegativity from `toricG2_nonneg` on each facet.
* The stress gap:
  `CentralAt.toricTau_polar_eq_ten_of_toricTau_eq_zero` and its dual (`τ(P) = 0` forces
  `τ(Q) = 10` and `V = 0`), `CentralAt.fourteen_le_coupling_sum_of_toricTau_eq_two` and its dual
  (`τ(P) = 2` forces `T ≥ 14`; no hypothesis that neither `τ` vanishes is needed),
  `CentralAt.ten_le_coupling_sum` (`T ≥ 10`) and
  `CentralAt.four_mul_sub_eight_le_natCard_flag_vertex_facet` (`f_{04} ≥ 4N - 8`). The pairwise
  facet bound `2 (g_F + g_G) ≤ τ(P)` for `G ∉ {F, -F}` controls
  the facet stresses when `τ(P) ∈ {0, 2}`; `V = 0` when `τ(P) = 0`, by the vanishing of the middle
  stress.

Sanity check, the five-cube: `T = 10`, `τ(P) = 10`, `τ(Q) = 0`, `V = 0`, `∑_F g_F = 20`
(`2 · 20 = 10 + 40 - 10`), and every facet of the cross-polytope `Q` is a simplex, so
`∑_G g_G = 0 = (10 + 0 - 10) / 2`.
-/

@[expose] public section

open Set Module

open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

/-- `f[X, k]` is the number of faces of rank `k` of `X`. -/
local notation "f[" X "," k "]" => Nat.card {K : Face X // Face.rank K = k}

/-- `fl[X, a, b]` is the number of flags `G₁ ≤ G₂` of `X` with ranks `a` and `b`. -/
local notation "fl[" X "," a "," b "]" =>
  Nat.card {p : Face X × Face X //
    Face.rank (Prod.fst p) = a ∧ Face.rank (Prod.snd p) = b ∧ Prod.fst p ≤ Prod.snd p}

/-! ### Facets of a centred five-polytope -/

/-- A full-dimensional polytope in a five-dimensional space has dimension `5`. -/
private theorem finrank_vectorSpan_eq_five_of_fullDim (hfull : FullDim P)
    (h5 : finrank ℝ E = 5) : finrank ℝ (vectorSpan ℝ P) = 5 := by
  have h := congrArg AffineSubspace.direction hfull
  rw [direction_affineSpan, AffineSubspace.direction_top] at h
  rw [h, finrank_top, h5]

/-- A face of rank `5` has dimension `4`, so its toric `g₂` is nonnegative. -/
private theorem toricG2_facet_nonneg (hP : PolytopeSet P) (F : {F : Face P // F.rank = 5}) :
    0 ≤ toricG2 ((F : Face P) : Set E) := by
  have hne : ((F : Face P) : Set E).Nonempty :=
    ne_empty_iff_nonempty.1 fun h0 ↦ by
      have := (Face.rank_eq_zero_iff F.val).2 h0
      have := F.property
      omega
  have h1 := Face.rank_eq_finrank_vectorSpan_add_one F.val hne
  have h2 := F.property
  have h3 : finrank ℝ (vectorSpan ℝ ((F : Face P) : Set E)) = 4 := by omega
  exact (F.val.isFaceOf.polytopeSet hP).toricG2_nonneg ((by norm_num : 3 ≤ 4).trans h3.ge)

/-- The sum of the toric `g₂` over the facets is nonnegative. -/
private theorem finsum_toricG2_facets_nonneg (hP : PolytopeSet P) :
    0 ≤ ∑ᶠ F : {F : Face P // F.rank = 5}, toricG2 ((F : Face P) : Set E) :=
  finsum_nonneg fun F ↦ toricG2_facet_nonneg hP F

/-- For every face `F` of a centred centrally symmetric five-polytope there is a facet
`G ∉ {F, -F}`, since there are at least ten facets. -/
private theorem exists_facet_ne_ne (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ E = 5) (F : Face P) :
    ∃ G : {G : Face P // G.rank = 5},
      ((G : Face P) : Set E) ≠ F ∧ ((G : Face P) : Set E) ≠ -(F : Set E) := by
  classical
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hm := hc.two_mul_finrank_le_natCard_facets hP hfull
  rw [h5] at hm
  by_contra! h
  let g : {G : Face P // G.rank = 5} → Bool := fun G ↦ decide (((G : Face P) : Set E) = F)
  have hg : Function.Injective g := by
    intro G H hGH
    have hiff : ((G : Face P) : Set E) = F ↔ ((H : Face P) : Set E) = F := by
      simpa only [g, decide_eq_decide] using hGH
    refine Subtype.ext (SetLike.coe_injective ?_)
    by_cases hG : ((G : Face P) : Set E) = F
    · rw [hG, hiff.1 hG]
    · rw [h G hG, h H (mt hiff.2 hG)]
  have := Nat.card_le_card_of_injective g hg
  rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at this
  omega

/-- The pairwise facet stress bound (dimension five) for an
antipodal apex choice: `2 (g_F + g_G) ≤ τ(P)` for facets `G ∉ {F, -F}`. -/
private theorem two_mul_toricG2_add_le (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) {F G : {F : Face P // F.rank = 5}}
    (hGF : ((G : Face P) : Set E) ≠ F) (hGnF : ((G : Face P) : Set E) ≠ -((F : Face P) : Set E)) :
    2 * (toricG2 ((F : Face P) : Set E) + toricG2 ((G : Face P) : Set E)) ≤ toricTau P := by
  have hdP := finrank_vectorSpan_eq_five_of_fullDim hfull h5
  obtain ⟨a, ha⟩ := ApexChoice.exists_isAntipodal hP hc (by omega)
  exact PolytopeSet.two_mul_toricG2_add_toricG2_le_toricTau hP hc hdP ha (by rw [F.property, hdP])
    (by rw [G.property, hdP]) hGF hGnF

/-- If `τ(P) = 0`, every facet stress vanishes, so their sum is `0`. -/
private theorem finsum_toricG2_facets_eq_zero (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (h : toricTau P = 0) :
    ∑ᶠ F : {F : Face P // F.rank = 5}, toricG2 ((F : Face P) : Set E) = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun F ↦ ?_
  obtain ⟨G, hGF, hGnF⟩ := exists_facet_ne_ne hP hfull hc h5 F
  have := two_mul_toricG2_add_le hP hfull hc h5 hGF hGnF
  have := toricG2_facet_nonneg hP F
  have := toricG2_facet_nonneg hP G
  omega

/-- If `τ(P) = 2`, at most one antipodal pair of facets has positive stress, and that stress is at
most `1`; so the sum of the facet stresses is at most `2`. -/
private theorem finsum_toricG2_facets_le_two (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (h : toricTau P = 2) :
    ∑ᶠ F : {F : Face P // F.rank = 5}, toricG2 ((F : Face P) : Set E) ≤ 2 := by
  classical
  have := hP.finite_face
  have := Fintype.ofFinite {F : Face P // F.rank = 5}
  rw [finsum_eq_sum_of_fintype]
  by_cases h0 : ∀ F : {F : Face P // F.rank = 5}, toricG2 ((F : Face P) : Set E) = 0
  · simp [h0]
  push Not at h0
  obtain ⟨F, hF⟩ := h0
  have hF1 : 1 ≤ toricG2 ((F : Face P) : Set E) := by
    have := toricG2_facet_nonneg hP F
    omega
  let nF : {F : Face P // F.rank = 5} :=
    ⟨⟨-((F : Face P) : Set E), hc.isFaceOf_neg F.val.isFaceOf⟩,
      (Face.rank_eq_of_coe_eq_neg (F := F.val) rfl).trans F.property⟩
  -- every facet outside `{F, -F}` has stress `0`
  have hout : ∀ G ∈ (Finset.univ : Finset {F : Face P // F.rank = 5}), G ∉ ({F, nF} : Finset _) →
      toricG2 ((G : Face P) : Set E) = 0 := by
    intro G _ hG
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hG
    have hGF : ((G : Face P) : Set E) ≠ F := fun e ↦ hG.1 (Subtype.ext (SetLike.coe_injective e))
    have hGnF : ((G : Face P) : Set E) ≠ -((F : Face P) : Set E) :=
      fun e ↦ hG.2 (Subtype.ext (SetLike.coe_injective e))
    have := two_mul_toricG2_add_le hP hfull hc h5 hGF hGnF
    have := toricG2_facet_nonneg hP G
    omega
  -- every facet stress is at most `1`
  have hle : ∀ G : {F : Face P // F.rank = 5}, toricG2 ((G : Face P) : Set E) ≤ 1 := by
    intro G
    obtain ⟨H, hHG, hHnG⟩ := exists_facet_ne_ne hP hfull hc h5 G
    have := two_mul_toricG2_add_le hP hfull hc h5 hHG hHnG
    have := toricG2_facet_nonneg hP H
    omega
  rw [← Finset.sum_subset (Finset.subset_univ {F, nF}) hout]
  calc ∑ G ∈ {F, nF}, toricG2 ((G : Face P) : Set E) ≤ ∑ _G ∈ {F, nF}, (1 : ℤ) :=
        Finset.sum_le_sum fun G _ ↦ hle G
    _ ≤ 2 := by
        rw [Finset.sum_const, nsmul_one]
        exact_mod_cast Finset.card_le_two

/-! ### The facet stress sums -/

/-- `Δ₂(X) = f_{02}(X) - 3 f_2(X)`: the polygon excess of a polytope in flag form. -/
private theorem finsum_twoFace_excess_eq_flag {X : Set E} (hX : PolytopeSet X) :
    ∑ᶠ C : {C : Face X // C.rank = 3}, (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) =
      (fl[X, 1, 3] : ℤ) - 3 * f[X, 3] := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite {C : Face X // C.rank = 3}
  rw [hX.natCard_flag_vertex_twoFace_eq_finsum, Nat.cast_finsum, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Nat.card_eq_fintype_card, nsmul_eq_mul, mul_comm]

/-- `τ(P) = f_1 + f_{02} - 3 f_2 - 5 f_0 + 10` for a five-polytope. -/
private theorem toricTau_eq_flags (hP : PolytopeSet P) (hdP : finrank ℝ (vectorSpan ℝ P) = 5) :
    toricTau P = (f[P, 2] : ℤ) + fl[P, 1, 3] - 3 * f[P, 3] - 5 * f[P, 1] + 10 := by
  have hch : (((5 : ℕ) + 1).choose 2 : ℤ) = 15 := by decide
  rw [toricTau, toricG2, hdP, hch, finsum_twoFace_excess_eq_flag hP, ← hP.natCard_rank_eq_one]
  push_cast
  ring

/-- **The stress sum over the facets of `P`**: for a centred centrally symmetric five-polytope,
`2 ∑_F g₂^tor(F) = 10 + 4 τ(P) - T` with `T = V + τ(P) + τ(Q)`, in `ℤ`. -/
theorem CentralAt.two_mul_finsum_toricG2_facets (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    2 * ∑ᶠ F : {F : Face P // F.rank = 5}, toricG2 ((F : Face P) : Set E) =
      10 + 4 * toricTau P -
        (∑ᶠ C : {C : Face P // C.rank = 3}, (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) *
            ((Nat.card {F : Face P // C ≤ F ∧ F.rank = 5} : ℤ) - 3) +
          toricTau P + toricTau (polar P)) := by
  have hdP := finrank_vectorSpan_eq_five_of_fullDim hfull h5
  have hI := hc.two_mul_natCard_flag_vertex_facet_eq hP hfull h5
  have hS := hP.finsum_toricG2_facets hdP
  have hτ := toricTau_eq_flags hP hdP
  have i2 := PolytopeSet.natCard_flag_zero_three_eq hP hdP
  have he := PolytopeSet.euler_five hP hdP
  linarith

/-- **The stress sum over the facets of `Q = P°`**: for a centred
centrally symmetric five-polytope, `2 ∑_G g₂^tor(G) = 10 + 4 τ(Q) - T`, in `ℤ`. -/
theorem CentralAt.two_mul_finsum_toricG2_facets_polar (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    2 * ∑ᶠ G : {G : Face (polar P) // G.rank = 5},
        toricG2 ((G : Face (polar P)) : Set (Dual ℝ E)) =
      10 + 4 * toricTau (polar P) -
        (∑ᶠ C : {C : Face P // C.rank = 3}, (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) *
            ((Nat.card {F : Face P // C ≤ F ∧ F.rank = 5} : ℤ) - 3) +
          toricTau P + toricTau (polar P)) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hdP := finrank_vectorSpan_eq_five_of_fullDim hfull h5
  have h0 := hc.core_zero hP hfull
  have hQ := hP.polytopeSet_polar h0
  have hdQ : finrank ℝ (vectorSpan ℝ (polar P)) = 5 := by
    rw [vectorSpan_eq_top_of_core hP.core_polar, finrank_top, Subspace.dual_finrank_eq, h5]
  have hI := hc.two_mul_natCard_flag_vertex_facet_eq hP hfull h5
  have hS := hP.finsum_toricG2_facets_polar h5 h0
  have hτ : toricTau (polar P) =
      (f[P, 4] : ℤ) + (fl[P, 3, 5] - 3 * f[P, 3]) - 5 * f[P, 5] + 10 := by
    have hch : (((5 : ℕ) + 1).choose 2 : ℤ) = 15 := by decide
    rw [toricTau, toricG2_eq_twoFaceExcess, hdQ, hch, PolytopeSet.twoFaceExcess_polar hP h5 h0,
      ← hQ.natCard_rank_eq_one, natCard_rank_polar hP h0 (j := 4) (k := 2) (by omega),
      natCard_rank_polar hP h0 (j := 5) (k := 1) (by omega)]
    push_cast
    ring
  have i1 := PolytopeSet.natCard_flag_one_four_eq hP hdP
  have he := PolytopeSet.euler_five hP hdP
  linarith

/-- **Evenness over `P`**: the stress sum over the facets of `P` is a
nonnegative even integer. It is nonnegative facetwise, and `2 ∑_F g_F = 10 + 4 τ(P) - T` with
`T ≡ 2 mod 4`. -/
theorem CentralAt.exists_finsum_toricG2_facets_eq_two_mul (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    ∃ k : ℕ, ∑ᶠ F : {F : Face P // F.rank = 5}, toricG2 ((F : Face P) : Set E) = 2 * k := by
  have h := hc.two_mul_finsum_toricG2_facets hP hfull h5
  have hm := hc.coupling_sum_emod_four hP hfull h5
  have hn := finsum_toricG2_facets_nonneg hP
  refine ⟨(∑ᶠ F : {F : Face P // F.rank = 5}, toricG2 ((F : Face P) : Set E)).toNat / 2, ?_⟩
  omega

/-- **Evenness over `Q = P°`**: the stress sum over the facets of the
polar is a nonnegative even integer. -/
theorem CentralAt.exists_finsum_toricG2_facets_eq_two_mul_polar (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    ∃ k : ℕ, ∑ᶠ G : {G : Face (polar P) // G.rank = 5},
      toricG2 ((G : Face (polar P)) : Set (Dual ℝ E)) = 2 * k := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have h := hc.two_mul_finsum_toricG2_facets_polar hP hfull h5
  have hm := hc.coupling_sum_emod_four hP hfull h5
  have hn := finsum_toricG2_facets_nonneg (hP.polytopeSet_polar (hc.core_zero hP hfull))
  refine ⟨(∑ᶠ G : {G : Face (polar P) // G.rank = 5},
    toricG2 ((G : Face (polar P)) : Set (Dual ℝ E))).toNat / 2, ?_⟩
  omega

/-- **The polygon-defect bound**: `2 V ≤ T + 10`, since the two
doubled facet stress sums are nonnegative and add up to
`20 + 4 (τ(P) + τ(Q)) - 2 T = 2 (T + 10 - 2 V)`. -/
theorem CentralAt.two_mul_polygonDefect_le (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    2 * ∑ᶠ C : {C : Face P // C.rank = 3}, (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) *
          ((Nat.card {F : Face P // C ≤ F ∧ F.rank = 5} : ℤ) - 3) ≤
      ∑ᶠ C : {C : Face P // C.rank = 3}, (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) *
          ((Nat.card {F : Face P // C ≤ F ∧ F.rank = 5} : ℤ) - 3) +
        toricTau P + toricTau (polar P) + 10 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have h1 := hc.two_mul_finsum_toricG2_facets hP hfull h5
  have h2 := hc.two_mul_finsum_toricG2_facets_polar hP hfull h5
  have n1 := finsum_toricG2_facets_nonneg hP
  have n2 := finsum_toricG2_facets_nonneg (hP.polytopeSet_polar (hc.core_zero hP hfull))
  linarith

/-! ### The universal stress gap -/

/-- The polygon defect vanishes if `τ(P) = 0` or `τ(Q) = 0`, transferred
from the count of rank-`4` faces above a `2`-face to the count of facets above it. -/
private theorem polygonDefect_eq_zero (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (h : toricTau P = 0 ∨ toricTau (polar P) = 0) :
    ∑ᶠ C : {C : Face P // C.rank = 3}, (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) *
        ((Nat.card {F : Face P // C ≤ F ∧ F.rank = 5} : ℤ) - 3) = 0 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have h0 := hc.core_zero hP hfull
  rw [← PolytopeSet.finsum_mul_eq_zero_of_toricTau_eq_zero hP hfull hc h5 h]
  refine finsum_congr fun C ↦ ?_
  rw [natCard_rank_four_ge_eq_natCard_rank_five_ge hP h0 h5 C.val C.property]

/-- **`τ(P) = 0`**: if `τ(P) = 0` then
every facet stress of `P` vanishes, so `T = 10`; the vanishing of the middle stress gives `V = 0`,
hence `τ(Q) = 10`. -/
theorem CentralAt.toricTau_polar_eq_ten_of_toricTau_eq_zero (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (h : toricTau P = 0) :
    toricTau (polar P) = 10 ∧
      ∑ᶠ C : {C : Face P // C.rank = 3}, (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) *
        ((Nat.card {F : Face P // C ≤ F ∧ F.rank = 5} : ℤ) - 3) = 0 := by
  have hV := polygonDefect_eq_zero hP hfull hc h5 (Or.inl h)
  have h1 := hc.two_mul_finsum_toricG2_facets hP hfull h5
  rw [finsum_toricG2_facets_eq_zero hP hfull hc h5 h] at h1
  exact ⟨by linarith, hV⟩

/-- **`τ(Q) = 0`**: the polar case. If `τ(Q) = 0` then every facet stress of
`Q` vanishes, so `T = 10`, `V = 0`, and `τ(P) = 10`. -/
theorem CentralAt.toricTau_eq_ten_of_toricTau_polar_eq_zero (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (h : toricTau (polar P) = 0) :
    toricTau P = 10 ∧
      ∑ᶠ C : {C : Face P // C.rank = 3}, (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) *
        ((Nat.card {F : Face P // C ≤ F ∧ F.rank = 5} : ℤ) - 3) = 0 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hV := polygonDefect_eq_zero hP hfull hc h5 (Or.inr h)
  have h1 := hc.two_mul_finsum_toricG2_facets_polar hP hfull h5
  rw [finsum_toricG2_facets_eq_zero (hP.polytopeSet_polar (hc.core_zero hP hfull))
    hP.fullDim_polar (centralAt_polar hc) (by rw [Subspace.dual_finrank_eq, h5]) h] at h1
  exact ⟨by linarith, hV⟩

/-- **`τ(P) = 2`**: if `τ(P) = 2` then
`T ≥ 14`. The pairwise bound leaves at most one antipodal pair of facets with stress `1`, so
`∑_F g_F ≤ 2`, and `2 ∑_F g_F = 18 - T`. -/
theorem CentralAt.fourteen_le_coupling_sum_of_toricTau_eq_two (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (h : toricTau P = 2) :
    14 ≤ ∑ᶠ C : {C : Face P // C.rank = 3}, (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) *
          ((Nat.card {F : Face P // C ≤ F ∧ F.rank = 5} : ℤ) - 3) +
        toricTau P + toricTau (polar P) := by
  have h1 := hc.two_mul_finsum_toricG2_facets hP hfull h5
  have h2 := finsum_toricG2_facets_le_two hP hfull hc h5 h
  rw [h] at h1 ⊢
  linarith

/-- **`τ(Q) = 2`**: the polar case, `T ≥ 14`. -/
theorem CentralAt.fourteen_le_coupling_sum_of_toricTau_polar_eq_two (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (h : toricTau (polar P) = 2) :
    14 ≤ ∑ᶠ C : {C : Face P // C.rank = 3}, (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) *
          ((Nat.card {F : Face P // C ≤ F ∧ F.rank = 5} : ℤ) - 3) +
        toricTau P + toricTau (polar P) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have h1 := hc.two_mul_finsum_toricG2_facets_polar hP hfull h5
  have h2 := finsum_toricG2_facets_le_two (hP.polytopeSet_polar (hc.core_zero hP hfull))
    hP.fullDim_polar (centralAt_polar hc) (by rw [Subspace.dual_finrank_eq, h5]) h
  rw [h] at h1 ⊢
  linarith

/-- **The universal stress gap**:
`T = V + τ(P) + τ(Q) ≥ 10`. If `τ(P)` or `τ(Q)` is `0` then `T = 10`; if one is `2` then
`T ≥ 14`; otherwise both are at least `4` (they are even), so `T ≥ 8`, and `T ≡ 2 mod 4`. -/
theorem CentralAt.ten_le_coupling_sum (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    10 ≤ ∑ᶠ C : {C : Face P // C.rank = 3}, (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) *
          ((Nat.card {F : Face P // C ≤ F ∧ F.rank = 5} : ℤ) - 3) +
        toricTau P + toricTau (polar P) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hV := hP.finsum_polygonDefect_nonneg h5 (c := 0) (by simpa using hc.core_zero hP hfull)
  have hm := hc.coupling_sum_emod_four hP hfull h5
  obtain ⟨a, ha⟩ := hc.exists_toricTau_eq_two_mul hP hfull h5
  obtain ⟨b, hb⟩ := hc.exists_toricTau_polar_eq_two_mul hP hfull h5
  rcases Nat.lt_or_ge a 2 with ha2 | ha2
  · interval_cases a
    · have := hc.toricTau_polar_eq_ten_of_toricTau_eq_zero hP hfull h5 (by rw [ha]; rfl)
      linarith
    · exact hc.fourteen_le_coupling_sum_of_toricTau_eq_two hP hfull h5 (by rw [ha]; rfl) |>.trans'
        (by norm_num)
  rcases Nat.lt_or_ge b 2 with hb2 | hb2
  · interval_cases b
    · have := hc.toricTau_eq_ten_of_toricTau_polar_eq_zero hP hfull h5 (by rw [hb]; rfl)
      linarith
    · exact hc.fourteen_le_coupling_sum_of_toricTau_polar_eq_two hP hfull h5 (by rw [hb]; rfl)
        |>.trans' (by norm_num)
  rw [ha, hb] at hm ⊢
  omega

/-- **The incidence bound**:
`f_{04} ≥ 4N - 8` with `N = f_0 + f_4`, from `2 f_{04} = 8N - 26 + T` and `T ≥ 10`. -/
theorem CentralAt.four_mul_sub_eight_le_natCard_flag_vertex_facet (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    4 * ((f[P, 1] : ℤ) + f[P, 5]) - 8 ≤ (fl[P, 1, 5] : ℤ) := by
  have hI := hc.two_mul_natCard_flag_vertex_facet_eq hP hfull h5
  have hT := hc.ten_le_coupling_sum hP hfull h5
  linarith

end KalaiD5
