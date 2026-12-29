/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.FacetSums
public import LeanPool.KalaiD5.Counting.PairSums
public import LeanPool.KalaiD5.Endpoints.Assembly
public import LeanPool.KalaiD5.Endpoints.RowSixteenTwentyFour
public import LeanPool.KalaiD5.Endpoints.SixteenFlagLedger
public import LeanPool.KalaiD5.Endpoints.SixteenGap
public import LeanPool.KalaiD5.LocalGeometry.CostThree
public import LeanPool.KalaiD5.LocalGeometry.FullFacetVertices
public import LeanPool.KalaiD5.LocalGeometry.NoZeroFour
public import LeanPool.KalaiD5.Recognition.FullJoin
public import LeanPool.KalaiD5.Recognition.FullProducts

/-!
# The strict row `(16,16)`

Proved: `CentralAt.two_le_charge_of_isFullFacet` (full cost gap (a)),
`CentralAt.three_le_squareCost_of_isFullFacet` (full cost gap (b)) and
`CentralAt.finsum_three_sub_pairLift_vertexSurplus_eq` (sixteen sixteen deficiency (a)).

Proved:
* `CentralAt.excess_polar_le_thirty_two_of_excess_eq_thirty_six`:
  sixteen incidence obstruction (a), in node-wise form. With `v`, `u`, `κ`,
  `e` the vertex surplus, charge, square cost and facet surplus of a facet, `d = 3 - v` and
  `a = 3 [v = 0] + [u ≥ 2] κ`, every facet has `v ≤ 3` and `a + 3 d ≥ 3`
  (`three_le_nodeBudget_add`).
  `sixteen_slack` gives `3 k + Σ a ≤ 12` and `finsum_three_sub_pairLift_vertexSurplus_eq` gives
  `Σ d = 4 - k`, over the eight nodes, so `k = 0` and `a + 3 d = 3` at every node. Then
  `e ≤ 2 v - 3 = 3 - 2 d` at every node (`facetSurplus_le_of_nodeBudget_add_le`), so
  `Σ e ≤ 24 - 2 · 4 = 16` and, by
  `flag_ledger_of_ncard_eq_sixteen`, `x(X°) = 2 Σ e ≤ 32`. All arithmetic is in `ℤ`.

Derived from it:
* `CentralAt.excess_ne_thirty_six_of_faceCount_le`: sixteen incidence obstruction (b), from
  (a), sixteen gap (d) at the polar, and the recognition lemmas excluding full pyramids and
  full facets of type `Δ₃ × Δ₁` when `s(X) ≤ 239`;
* `strictRow_sixteen_sixteen`: row sixteen sixteen, from (b) at `P` and at its polar and the
  sublevel ledger.
-/

@[expose] public section

open Set Module Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- **Full cost gap (a)**: in a centrally symmetric five-polytope `X` with centre `0` and
sixteen vertices, a full facet `F` not of type `Δ₃ × Δ₁` has charge `u(F) ≥ 2`. -/
theorem CentralAt.two_le_charge_of_isFullFacet {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16) {F : Face X} (hF : IsFullFacet F)
    (hA : ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) :
    2 ≤ charge (F : Set E) := by
  have hFp : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hX
  have h5F : F.rank = 5 := by rw [hF.1, h5]
  have hFne : (F : Set E).Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, ← Face.rank_eq_zero_iff, h5F]; omega
  have h4 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 := by
    have := Face.rank_eq_finrank_vectorSpan_add_one F hFne
    omega
  have h8 := CentralAt.ncard_extremePoints_eq_two_mul_of_isFullFacet hX hfull hc hF
  rw [h16] at h8
  have hv : vertexSurplus (F : Set E) = 3 := by simp only [vertexSurplus]; omega
  have hu0 := hFp.charge_nonneg_of_finrank_eq_four h4
  by_contra hlt
  rcases (by omega : charge (F : Set E) = 0 ∨ charge (F : Set E) = 1) with h0 | h1
  · rcases vertexSurplus_le_or_isFullFacet_of_ncard_eq_sixteen hX hfull hc h5 h16 h5F with
      ⟨hle, -⟩ | ⟨-, hT⟩
    · omega
    · exact hA hT
  · have := (hFp.signature_of_charge_eq_one h4 h1 (by omega)).2.2
    omega

/-- **Full cost gap (b)**: in a centrally symmetric five-polytope `X` with centre `0`,
sixteen vertices, at most sixteen facets and fewer than `64` edges, a full facet `F` that is not
of type `Δ₃ × Δ₁` and not a pyramid has square cost `κ(F) ≥ 3`. -/
theorem CentralAt.three_le_squareCost_of_isFullFacet {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16) (hm : fv X 5 ≤ 16) (h64 : fv X 2 < 64)
    {F : Face X} (hF : IsFullFacet F)
    (hA : ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a) :
    3 ≤ squareCost (F : Set E) := by
  have hFp : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hX
  have h5F : F.rank = 5 := by rw [hF.1, h5]
  have hFne : (F : Set E).Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, ← Face.rank_eq_zero_iff, h5F]; omega
  have h4 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 := by
    have := Face.rank_eq_finrank_vectorSpan_add_one F hFne
    omega
  have h8 := CentralAt.ncard_extremePoints_eq_two_mul_of_isFullFacet hX hfull hc hF
  rw [h16] at h8
  have hv : vertexSurplus (F : Set E) = 3 := by simp only [vertexSurplus]; omega
  have hu := hc.two_le_charge_of_isFullFacet hX hfull h5 h16 hF hA
  have hk0 := hFp.three_sub_vertexSurplus_le_squareCost h4 (by omega) hu (fun _ ↦ hnp)
  have hg := hFp.toricG2_nonneg (by omega)
  have hρ := hFp.squareRemainder_nonneg
  have hρ' := hFp.squareRemainder_ne
  have hne : squareCost (F : Set E) ≠ 0 := by
    intro hz
    obtain ⟨-, -, h | h⟩ := hFp.signature_of_squareCost_eq_zero h4 (by omega) hu (fun _ ↦ hnp) hz
    · have := hc.sixty_four_le_natCard_edges_of_isFullFacet_P0 hX hfull h5 hF hv h.1 h.2.1 h.2.2
        hnp
      have h2 : fv X 2 = Nat.card {K : Face X // K.rank = 2} := rfl
      omega
    · exact hc.squareCost_ne_zero_of_charge_eq_four hX hfull h5 hm h5F (by omega) hnp h.1 hz
  by_cases hu3 : charge (F : Set E) ≤ 3
  · have := hFp.squareCost_eq_of_vertexSurplus_eq_three h4 hv hu hu3 hnp
    omega
  · by_cases hu4 : charge (F : Set E) = 4
    · have := hFp.squareCost_eq_of_finrank_eq_four h4
      omega
    · have := hFp.le_squareCost h4
      omega

/-- **Sixteen sixteen deficiency (a)**: in a centrally symmetric five-polytope `X` with
centre `0`, sixteen vertices and sixteen facets, the deficiencies `3 - e` of the eight antipodal
facet pairs sum to `4 - h`, `h` the incidence surplus of `X`. -/
theorem CentralAt.finsum_three_sub_pairLift_vertexSurplus_eq {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16) (hm : fv X 5 = 16) :
    ∑ᶠ π : AntipodalPairs X 5, (3 - pairLift vertexSurplus vertexSurplus_neg π) =
      4 - incidenceSurplus X := by
  have h5X : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [vectorSpan_eq_top_of_core (hc.core_zero hX hfull), finrank_top, h5]
  have hcard := hc.natCard_eq_two_mul_natCard_antipodalPairs hX (k := 5) (by omega) (by omega)
  have hfv : Nat.card {G : Face X // G.rank = 5} = 16 := by exact_mod_cast hm
  have h8 : Nat.card (AntipodalPairs X 5) = 8 := by omega
  obtain ⟨hB, -⟩ := hc.flag_ledger_of_ncard_eq_sixteen hX hfull h5 h16
  rw [hm] at hB
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, h8]
  rw [finsum_eq_sum_of_fintype] at hB
  simp only [nsmul_eq_mul]
  push_cast at hB ⊢
  linarith

omit [FiniteDimensional ℝ E] in
/-- The vertex surplus, the facet-surplus step and the finiteness facts of a facet `F` of a
sixteen-vertex shore: `F` is a four-dimensional polytope with `v ≤ 3` (`2 f₀(F) ≤ f₀(X) = 16`),
and `v = 3` makes `F` a full facet with `8` vertices. No bound on the facet count
is used. -/
private theorem facet_facts {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16) {F : Face X} (hF : F.rank = 5) :
    PolytopeSet (F : Set E) ∧ finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 ∧
      vertexSurplus (F : Set E) ≤ 3 ∧
      (vertexSurplus (F : Set E) = 3 →
        IsFullFacet F ∧ (extremePoints ℝ (F : Set E)).ncard = 8) := by
  obtain ⟨hFp, h4⟩ := CentralAt.polytopeSet_facet hX ⟨F, hF⟩
  have hB : 2 * (extremePoints ℝ (F : Set E)).ncard ≤ 16 :=
    h16 ▸ CentralAt.two_mul_ncard_facet_le hX hfull hc h5 ⟨F, hF⟩
  refine ⟨hFp, h4, by simp only [vertexSurplus]; omega, fun hv ↦ ?_⟩
  have h8 : (extremePoints ℝ (F : Set E)).ncard = 8 := by simp only [vertexSurplus] at hv; omega
  exact ⟨CentralAt.isFullFacet_of_two_mul_ncard_extremePoints_eq hX hfull hc (by rw [hF, h5])
    (by omega), h8⟩

/-- The node budget `a = 3 [v = 0] + [u ≥ 2] κ` of a facet: its contribution to the left side of
`sixteen_slack`, `3 σ + K_high`. -/
private noncomputable def nodeBudget (F : Set E) : ℤ :=
  (if vertexSurplus F = 0 then 3 else 0) + (if 2 ≤ charge F then squareCost F else 0)

/-- **Sixteen incidence obstruction (a), step 3** (pointwise): every facet has
`a + 3 (3 - v) ≥ 3`. A full facet has `a = κ ≥ 3`; a nonfull one has `3 - v ≥ 1` and
`a ≥ 0`, since `u ≥ 2` gives `κ ≥ 3 - v ≥ 0`, the pyramid premise being needed only at
`v = 3`. -/
private theorem three_le_nodeBudget_add {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16) (hm : fv X 5 = 16) (h64 : fv X 2 < 64)
    (hA : ∀ F : Face X, IsFullFacet F →
      ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
    {F : Face X} (hF : F.rank = 5) :
    3 ≤ nodeBudget (F : Set E) + 3 * (3 - vertexSurplus (F : Set E)) := by
  obtain ⟨hFp, h4, hv3, hfv⟩ := facet_facts hX hfull hc h5 h16 hF
  have hu0 := hFp.charge_nonneg_of_finrank_eq_four h4
  by_cases hv : vertexSurplus (F : Set E) = 3
  · obtain ⟨hfF, -⟩ := hfv hv
    have hu := hc.two_le_charge_of_isFullFacet hX hfull h5 h16 hfF (hA F hfF)
    have hκ := hc.three_le_squareCost_of_isFullFacet hX hfull h5 h16 hm.le h64 hfF (hA F hfF)
      (hpyr F hfF)
    simp only [nodeBudget, hv, hu, ite_true]
    omega
  · by_cases hu : 2 ≤ charge (F : Set E)
    · have := hFp.three_sub_vertexSurplus_le_squareCost h4 hv3 hu fun h ↦ absurd h hv
      simp only [nodeBudget, hu, ite_true]
      split_ifs <;> omega
    · simp only [nodeBudget, hu, ite_false]
      split_ifs <;> omega

/-- **Sixteen incidence obstruction (a), step 5** (pointwise): a facet with
`a + 3 (3 - v) ≤ 3` has facet surplus `e ≤ 2 v - 3` (`= 3 - 2 (3 - v)`). At `v = 3` the facet is
full
with `κ = 3` and `e ≤ 3`. Otherwise `v = 2`, `a = 0`, so `u ≤ 1`; `u = 0` would give `v = 0`,
so `u = 1` and `e = 1`. -/
private theorem facetSurplus_le_of_nodeBudget_add_le {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16) (hm : fv X 5 = 16) (h64 : fv X 2 < 64)
    (hA : ∀ F : Face X, IsFullFacet F →
      ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
    {F : Face X} (hF : F.rank = 5)
    (hle : nodeBudget (F : Set E) + 3 * (3 - vertexSurplus (F : Set E)) ≤ 3) :
    facetSurplus (F : Set E) ≤ 2 * vertexSurplus (F : Set E) - 3 := by
  obtain ⟨hFp, h4, hv3, hfv⟩ := facet_facts hX hfull hc h5 h16 hF
  have hu0 := hFp.charge_nonneg_of_finrank_eq_four h4
  by_cases hv : vertexSurplus (F : Set E) = 3
  · obtain ⟨hfF, h8⟩ := hfv hv
    have hu := hc.two_le_charge_of_isFullFacet hX hfull h5 h16 hfF (hA F hfF)
    have hκ := hc.three_le_squareCost_of_isFullFacet hX hfull h5 h16 hm.le h64 hfF (hA F hfF)
      (hpyr F hfF)
    simp only [nodeBudget, hv, hu, ite_true] at hle
    have := hc.facetSurplus_le_three_of_squareCost_eq_three hX hfull h5 hm.le hF h8 (hpyr F hfF) hu
      (by simp at hle; omega)
    omega
  · have hnp : vertexSurplus (F : Set E) = 3 → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a :=
      fun h ↦ absurd h hv
    have hκ : 2 ≤ charge (F : Set E) → 3 - vertexSurplus (F : Set E) ≤ squareCost (F : Set E) :=
      fun hu ↦ hFp.three_sub_vertexSurplus_le_squareCost h4 hv3 hu hnp
    have hv2 : vertexSurplus (F : Set E) = 2 := by
      by_cases hu : 2 ≤ charge (F : Set E) <;> by_cases hz : vertexSurplus (F : Set E) = 0 <;>
        simp only [nodeBudget, hu, hz, ite_true, ite_false] at hle <;> have := hκ <;> omega
    have hu1 : charge (F : Set E) = 1 := by
      have hlt : ¬ 2 ≤ charge (F : Set E) := fun hu ↦ by
        have := hκ hu
        simp only [nodeBudget, hu, hv2, ite_true] at hle
        omega
      rcases hc.vertexSurplus_le_or_isFullFacet_of_ncard_eq_sixteen hX hfull h5 h16 hF with
        ⟨h, -⟩ | ⟨hfF, hT⟩
      · omega
      · exact absurd hT (hA F hfF)
    have := (hFp.signature_of_charge_eq_one h4 hu1 hv3).1
    omega

/-- **Sixteen incidence obstruction (a)**: in a centrally symmetric five-polytope `X` with
centre `0`, sixteen vertices and sixteen facets, with no full facet of type `Δ₃ × Δ₁` and no full
facet a pyramid, excess `x(X) = 36` forces `x(X°) ≤ 32` for the polar. -/
theorem CentralAt.excess_polar_le_thirty_two_of_excess_eq_thirty_six {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16) (hm : fv X 5 = 16)
    (hA : ∀ F : Face X, IsFullFacet F →
      ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
    (hx : excess X = 36) : excess (polar X) ≤ 32 := by
  classical
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  have h1 : fv X 1 = 16 := by rw [hX.fv_one_eq_ncard_extremePoints, h16]; rfl
  have h64 : fv X 2 < 64 := by simp only [excess] at hx; omega
  have hk0 := (hc.sublevel_ledger hX hfull h5).2.2.2.2.2.1
  have hS := sixteen_slack hX hfull hc h5 h16 hA
  have hD := hc.finsum_three_sub_pairLift_vertexSurplus_eq hX hfull h5 h16 hm
  obtain ⟨-, -, hE, -⟩ := hc.flag_ledger_of_ncard_eq_sixteen hX hfull h5 h16
  -- the per-node budget, as a function on the nodes
  let a : AntipodalPairs X 5 → ℤ := fun π ↦
    (if pairLift vertexSurplus vertexSurplus_neg π = 0 then 3 else 0) +
      (if 2 ≤ pairCharge π then pairLift squareCost squareCost_neg π else 0)
  let d : AntipodalPairs X 5 → ℤ := fun π ↦ 3 - pairLift vertexSurplus vertexSurplus_neg π
  have ha : ∀ G : {G : Face X // G.rank = 5}, a (Quotient.mk _ G) = nodeBudget (G.val : Set E) :=
    fun G ↦ rfl
  have hd : ∀ G : {G : Face X // G.rank = 5},
      d (Quotient.mk _ G) = 3 - vertexSurplus (G.val : Set E) := fun G ↦ rfl
  have hS' : 3 * incidenceSurplus X + ∑ π, a π ≤ 3 * (excess X - 32) := by
    have e1 : (Nat.card {π : AntipodalPairs X 5 //
          pairLift vertexSurplus vertexSurplus_neg π = 0} : ℤ) =
        ∑ π : AntipodalPairs X 5, if pairLift vertexSurplus vertexSurplus_neg π = 0 then 1
          else 0 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
      push_cast
      rfl
    have e2 : ∑ᶠ π : {π : AntipodalPairs X 5 // 2 ≤ pairCharge π},
          pairLift squareCost squareCost_neg π.val =
        ∑ π : AntipodalPairs X 5, if 2 ≤ pairCharge π then pairLift squareCost squareCost_neg π
          else 0 := by
      rw [finsum_eq_sum_of_fintype, ← Finset.sum_filter (fun π : AntipodalPairs X 5 ↦ 2 ≤
        pairCharge π)
        (fun π ↦ pairLift squareCost squareCost_neg π),
        Finset.sum_subtype (p := fun π : AntipodalPairs X 5 ↦ 2 ≤ pairCharge π)
          (Finset.univ.filter fun π : AntipodalPairs X 5 ↦ 2 ≤ pairCharge π) (fun π ↦ by simp)
            (fun π ↦ pairLift squareCost squareCost_neg π)]
    have e3 : ∑ π : AntipodalPairs X 5, (if pairLift vertexSurplus vertexSurplus_neg π = 0 then
          (3 : ℤ) else 0) =
        3 * ∑ π : AntipodalPairs X 5, if pairLift vertexSurplus vertexSurplus_neg π = 0 then
          (1 : ℤ) else 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun π _ ↦ by split_ifs <;> simp
    rw [e1, e2] at hS
    simp only [a, Finset.sum_add_distrib, e3]
    linarith
  have hD' : ∑ π, d π = 4 - incidenceSurplus X := by
    rw [← hD, finsum_eq_sum_of_fintype]
  have hpt : ∀ π : AntipodalPairs X 5, 3 ≤ a π + 3 * d π := by
    intro π
    induction π using Quotient.inductionOn with
    | h G =>
      rw [ha, hd]
      exact three_le_nodeBudget_add hX hfull hc h5 h16 hm h64 hA hpyr G.property
  have hcard : (Fintype.card (AntipodalPairs X 5) : ℤ) = 8 := by
    have h2 := hc.natCard_eq_two_mul_natCard_antipodalPairs hX (k := 5) (by omega)
      (by rw [vectorSpan_eq_top_of_core (hc.core_zero hX hfull), finrank_top, h5])
    have hfv : Nat.card {G : Face X // G.rank = 5} = 16 := by exact_mod_cast hm
    rw [← Nat.card_eq_fintype_card]
    omega
  have hsum : ∑ π, (a π + 3 * d π - 3) = ∑ π, a π + 3 * ∑ π, d π - 24 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hcard]
    ring
  have hnn : ∀ π ∈ Finset.univ, 0 ≤ a π + 3 * d π - 3 := fun π _ ↦ by linarith [hpt π]
  have hsn := Finset.sum_nonneg hnn
  rw [hx] at hS'
  have hk : incidenceSurplus X = 0 := by linarith
  have hzero : ∀ π : AntipodalPairs X 5, a π + 3 * d π ≤ 3 := fun π ↦ by
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (by linarith) π (Finset.mem_univ π)
    linarith
  have hpe : ∀ π : AntipodalPairs X 5,
      pairLift facetSurplus facetSurplus_neg π ≤ 3 - 2 * d π := by
    intro π
    induction π using Quotient.inductionOn with
    | h G =>
      have h := hzero (Quotient.mk _ G)
      rw [ha, hd] at h
      have := facetSurplus_le_of_nodeBudget_add_le hX hfull hc h5 h16 hm h64 hA hpyr G.property h
      change facetSurplus (G.val : Set E) ≤ 3 - 2 * d (Quotient.mk _ G)
      rw [hd]
      omega
  have hle : ∑ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π ≤ 16 := by
    calc _ ≤ ∑ π : AntipodalPairs X 5, (3 - 2 * d π) := Finset.sum_le_sum fun π _ ↦ hpe π
      _ = 16 := by
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, hD', hcard, hk]
        ring
  rw [← hE, finsum_eq_sum_of_fintype]
  omega

/-- **Sixteen incidence obstruction (b)** (strict form): a centrally symmetric
five-polytope `X` with centre `0`, sixteen vertices, sixteen facets and `s(X) ≤ 239` has excess
`x(X) ≠ 36`. From (a), the exclusion of full pyramids and of full facets of type
`Δ₃ × Δ₁` when `s(X) ≤ 239`, polarity of face numbers, and sixteen gap (d) at the polar. -/
theorem CentralAt.excess_ne_thirty_six_of_faceCount_le {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16) (hm : fv X 5 = 16) (h239 : faceCount X ≤ 239) :
    excess X ≠ 36 := by
  intro hx
  have hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E),
      ¬ IsPyramid (F : Set E) R a := fun F hF R a hp ↦ by
    have := hc.two_hundred_forty_three_le_faceCount_of_isFullFacet_isPyramid hX hfull h5 hF hp
    omega
  have hA : ∀ F : Face X, IsFullFacet F →
      ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1) := fun F hF hT ↦ by
    have := hc.two_hundred_forty_three_le_faceCount_of_combEquiv_three_one hX hfull hF hT
    omega
  have hle := hc.excess_polar_le_thirty_two_of_excess_eq_thirty_six hX hfull h5 h16 hm hA hpyr hx
  have h0 := hc.core_zero hX hfull
  have hQ := hX.polytopeSet_polar h0
  have hfQ := hX.fullDim_polar
  have hcQ := centralAt_polar hc
  have h5Q : finrank ℝ (Module.Dual ℝ E) = 5 := by rw [Subspace.dual_finrank_eq, h5]
  have e1 : fv (polar X) 1 = fv X 5 := by
    exact_mod_cast natCard_rank_polar hX h0 (j := 5) (k := 1) (by omega)
  have h16Q : (extremePoints ℝ (polar X)).ncard = 16 := by
    have := hQ.fv_one_eq_ncard_extremePoints
    omega
  have hsQ : faceCount (polar X) ≤ 239 := by rw [faceCount_polar hX hfull hc]; exact h239
  have := hcQ.thirty_six_le_excess_of_faceCount_le hQ hfQ h5Q h16Q hsQ
  omega

end KalaiD5

/-- **Row sixteen sixteen**: the strict row contract `(16,16)` holds: no residual
full-dimensional five-polytope centred at `0` has sixteen vertices, sixteen facets and
`s(P) ≤ 239`. From the strict form
`excess_ne_thirty_six_of_faceCount_le` at `P` and at `polar P`, sixteen gap (d) and
the sublevel ledger. -/
theorem KalaiD5.strictRow_sixteen_sixteen : KalaiD5.StrictRow 16 16 := by
  intro F _ _ _ P hP hfull hc h5 _ h239 hn hm
  have h0 := hc.core_zero hP hfull
  have hQ := hP.polytopeSet_polar h0
  have hfQ := hP.fullDim_polar
  have hcQ := KalaiD5.centralAt_polar hc
  have h5Q : Module.finrank ℝ (Module.Dual ℝ F) = 5 := by rw [Subspace.dual_finrank_eq, h5]
  have e1 : KalaiD5.fv (KalaiD5.polar P) 1 = KalaiD5.fv P 5 := by
    exact_mod_cast KalaiD5.natCard_rank_polar hP h0 (j := 5) (k := 1) (by omega)
  have e5 : KalaiD5.fv (KalaiD5.polar P) 5 = KalaiD5.fv P 1 := by
    exact_mod_cast KalaiD5.natCard_rank_polar hP h0 (j := 1) (k := 5) (by omega)
  have h16P : (Set.extremePoints ℝ P).ncard = 16 := by
    have := hP.fv_one_eq_ncard_extremePoints
    omega
  have h16Q : (Set.extremePoints ℝ (KalaiD5.polar P)).ncard = 16 := by
    have := hQ.fv_one_eq_ncard_extremePoints
    omega
  have hsQ : KalaiD5.faceCount (KalaiD5.polar P) ≤ 239 := by
    rw [KalaiD5.faceCount_polar hP hfull hc]; exact h239
  have hx := hc.thirty_six_le_excess_of_faceCount_le hP hfull h5 h16P h239
  have hy := hcQ.thirty_six_le_excess_of_faceCount_le hQ hfQ h5Q h16Q hsQ
  have hneP := hc.excess_ne_thirty_six_of_faceCount_le hP hfull h5 h16P hm h239
  have hneQ := hcQ.excess_ne_thirty_six_of_faceCount_le hQ hfQ h5Q h16Q (by omega) hsQ
  obtain ⟨hq, hE, hxm, hym, -⟩ := hc.sublevel_ledger hP hfull h5
  omega
