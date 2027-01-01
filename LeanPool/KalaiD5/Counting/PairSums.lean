/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.FacetSumsPolar
public import LeanPool.KalaiD5.Counting.SlackBudget

/-!
# Antipodal-pair sums of the local signature

Faces and antipodal pairs are distinct counting units. A function `φ : Set E → ℤ` with
`φ (-Y) = φ Y` descends to the antipodal pairs `{G, -G}` of faces of rank `k` (`AntipodalPairs P k`)
as `pairLift φ hφ`; `pairCharge` is its instance `φ = charge`. For a polytope centred at `0`, the
sum of `φ` over the faces of rank `k` is twice the sum of `pairLift φ hφ` over the pairs
(`CentralAt.finsum_eq_two_mul_finsum_pairLift`).

For a centred centrally symmetric five-polytope `P` with polar `Q = polar P`, write
`Σ_{P/±} φ` and `Σ_{Q/±} φ` for the sums of `pairLift φ` over the antipodal facet pairs (rank
`5`) of
`P` and of `Q`, `r` and `s` for the `pairCharge` sums of `CentralAt.flag_charge_eq_two_mul`, and
`V` for the `φ`-form polygon defect of `finsum_polygonDefect_eq_flags`. All in `ℤ`, no division:

* `2 B_P = f_{04} - 5 m`, `2 B_Q = f_{04} - 5 n` (`two_mul_finsum_pairLift_vertexSurplus`,
`_polar`);
* `2 Σ e = y`, `x` (`two_mul_finsum_pairLift_facetSurplus`, `_polar`);
* `2 Σ Δ₂ = 3 Δ₂ + V` (`two_mul_finsum_pairLift_twoFaceExcess`, `_polar`);
* `Σ_{P/±} z = 2 s - r`, `Σ_{Q/±} z = 2 r - s` (`finsum_pairLift_flagDefect`, `_polar`);
* `G_P = B_P - 3 Σ_{P/±} e + 2 s`, `G_Q = B_Q - 3 Σ_{Q/±} e + 2 r`
  (`finsum_pairLift_toricG2`, `_polar`), from `g = v - 3 e + z + u` on each facet.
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

/-! ### The generic descent -/

/-- The descent of a negation-invariant `φ : Set E → ℤ` to the antipodal pairs `{G, -G}` of faces
of rank `k`: the common value `φ G = φ (-G)`. -/
noncomputable def pairLift {P : Set E} {k : ℕ} (φ : Set E → ℤ) (hφ : ∀ Y, φ (-Y) = φ Y) :
    AntipodalPairs P k → ℤ :=
  Quotient.lift (fun G ↦ φ ((G.val : Face P) : Set E)) fun G H h ↦ by
    rcases h with h | h
    · rw [h]
    · rw [h, hφ]

/-- The value of `pairLift φ hφ` on the pair `{G, -G}` is `φ G`. -/
@[simp]
theorem pairLift_mk {k : ℕ} (φ : Set E → ℤ) (hφ : ∀ Y, φ (-Y) = φ Y)
    (G : {G : Face P // G.rank = k}) :
    pairLift φ hφ (Quotient.mk (antipodalSetoid P k) G) = φ ((G : Face P) : Set E) :=
  rfl

/-- `pairCharge` is the descent `pairLift charge charge_neg`. -/
theorem pairCharge_eq_pairLift {k : ℕ} :
    (pairCharge : AntipodalPairs P k → ℤ) = pairLift charge charge_neg :=
  rfl

/-! ### The factor of two -/

/-- The antipode `G ↦ -G` on the faces of rank `k` of a set centred at `0`. -/
private def antipode (hc : CentralAt 0 P) {k : ℕ} (G : {G : Face P // G.rank = k}) :
    {G : Face P // G.rank = k} :=
  ⟨⟨-(G.val : Set E), hc.isFaceOf_neg G.val.isFaceOf⟩,
    (Face.rank_eq_of_coe_eq_neg (F := G.val) rfl).trans G.property⟩

private theorem antipode_involutive (hc : CentralAt 0 P) {k : ℕ} :
    Function.Involutive (antipode hc (k := k)) := fun G ↦
  Subtype.ext (SetLike.coe_injective (neg_neg (G.val : Set E)))

private theorem antipode_ne_self (hc : CentralAt 0 P) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ finrank ℝ (vectorSpan ℝ P)) (G : {G : Face P // G.rank = k}) :
    antipode hc G ≠ G := by
  intro h
  have hG : (G.val : Set E).Nonempty :=
    ne_empty_iff_nonempty.1 fun h0 ↦ by
      have := (Face.rank_eq_zero_iff G.val).2 h0
      omega
  refine hc.neg_ne_self G.val.isFaceOf hG (fun hGP ↦ ?_) (congrArg (fun K ↦ (K.val : Set E)) h)
  have := Face.rank_eq_finrank_vectorSpan_add_one G.val hG
  have hGP' : (G.val : Set E) = P := hGP
  rw [hGP'] at this
  omega

private theorem antipodalSetoid_r_iff (hc : CentralAt 0 P) {k : ℕ}
    (G H : {G : Face P // G.rank = k}) :
    (antipodalSetoid P k).r G H ↔ H = G ∨ H = antipode hc G := by
  change (H.val : Set E) = G.val ∨ (H.val : Set E) = -(G.val : Set E) ↔ _
  rw [Subtype.ext_iff, Subtype.ext_iff, SetLike.coe_set_eq, ← SetLike.coe_set_eq (q := (antipode hc
    G).val)]
  rfl

/-- **The factor of two**: for `1 ≤ k ≤ dim P` and a negation-invariant
`φ`, the sum of `φ` over the faces of rank `k` of a polytope centred at `0` is twice the sum of
`pairLift φ hφ` over the antipodal pairs. Generalizes `CentralAt.finsum_charge_eq_two_mul`. -/
theorem CentralAt.finsum_eq_two_mul_finsum_pairLift (hP : PolytopeSet P) (hc : CentralAt 0 P)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ finrank ℝ (vectorSpan ℝ P)) (φ : Set E → ℤ)
    (hφ : ∀ Y, φ (-Y) = φ Y) :
    ∑ᶠ G : {G : Face P // G.rank = k}, φ ((G : Face P) : Set E) =
      2 * ∑ᶠ π : AntipodalPairs P k, pairLift φ hφ π := by
  have := hP.finite_face
  exact finsum_eq_two_mul_finsum_quotient_of_involutive (antipode_involutive hc)
    (antipode_ne_self hc hk1 hk) (antipodalSetoid_r_iff hc)
    (g := fun G ↦ φ ((G.val : Face P) : Set E)) (funext fun G ↦ hφ _)

/-! ### The pair sums of a centred centrally symmetric five-polytope -/

namespace CentralAt

/-- A centred centrally symmetric full-dimensional five-polytope and its polar both have
dimension `5`, the polar is a polytope centred at `0`, and `0` is a core point of `P`. -/
private theorem setup (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ E = 5) :
    (∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ P) ∧ finrank ℝ (vectorSpan ℝ P) = 5 ∧
      PolytopeSet (polar P) ∧ CentralAt 0 (polar P) ∧
      finrank ℝ (vectorSpan ℝ (polar P)) = 5 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have h0 := hc.core_zero hP hfull
  refine ⟨h0, ?_, hP.polytopeSet_polar h0, centralAt_polar hc, ?_⟩
  · rw [vectorSpan_eq_top_of_core h0, finrank_top, h5]
  · rw [vectorSpan_eq_top_of_core hP.core_polar, finrank_top, Subspace.dual_finrank_eq, h5]

/-- `2 B_P = f_{04} - 5 m`. -/
theorem two_mul_finsum_pairLift_vertexSurplus (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    2 * ∑ᶠ π : AntipodalPairs P 5, pairLift vertexSurplus vertexSurplus_neg π =
      fl[P, 1, 5] - 5 * f[P, 5] := by
  obtain ⟨-, hd, -⟩ := setup hP hfull hc h5
  rw [← hc.finsum_eq_two_mul_finsum_pairLift hP (by norm_num) hd.ge,
    hP.finsum_vertexSurplus_facets]

/-- `2 B_Q = f_{04} - 5 n`. -/
theorem two_mul_finsum_pairLift_vertexSurplus_polar (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    2 * ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift vertexSurplus vertexSurplus_neg π =
      fl[P, 1, 5] - 5 * f[P, 1] := by
  obtain ⟨h0, -, hQ, hcQ, hdQ⟩ := setup hP hfull hc h5
  rw [← hcQ.finsum_eq_two_mul_finsum_pairLift hQ (by norm_num) hdQ.ge,
    hP.finsum_vertexSurplus_facets_polar h5 h0]

/-- `2 Σ_{P/±} e = 2 f_3 - 5 m = y`. -/
theorem two_mul_finsum_pairLift_facetSurplus (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    2 * ∑ᶠ π : AntipodalPairs P 5, pairLift facetSurplus facetSurplus_neg π =
      2 * f[P, 4] - 5 * f[P, 5] := by
  obtain ⟨-, hd, -⟩ := setup hP hfull hc h5
  rw [← hc.finsum_eq_two_mul_finsum_pairLift hP (by norm_num) hd.ge,
    hP.finsum_facetSurplus_facets hd]

/-- `2 Σ_{Q/±} e = 2 f_1 - 5 n = x`. -/
theorem two_mul_finsum_pairLift_facetSurplus_polar (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    2 * ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift facetSurplus facetSurplus_neg π =
      2 * f[P, 2] - 5 * f[P, 1] := by
  obtain ⟨h0, -, hQ, hcQ, hdQ⟩ := setup hP hfull hc h5
  rw [← hcQ.finsum_eq_two_mul_finsum_pairLift hQ (by norm_num) hdQ.ge,
    hP.finsum_facetSurplus_facets_polar h5 h0]

/-- `2 Σ_{P/±} Δ₂ = 3 Δ₂(P) + V`, with `V` the `φ`-form polygon
defect of `finsum_polygonDefect_eq_flags`. -/
theorem two_mul_finsum_pairLift_twoFaceExcess (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    2 * ∑ᶠ π : AntipodalPairs P 5, pairLift twoFaceExcess twoFaceExcess_neg π =
      3 * twoFaceExcess P +
        ∑ᶠ C : {C : Face P // C.rank = 3}, (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) *
          ((Nat.card {F : Face P // C ≤ F ∧ F.rank = 5} : ℤ) - 3) := by
  obtain ⟨-, hd, -⟩ := setup hP hfull hc h5
  rw [← hc.finsum_eq_two_mul_finsum_pairLift hP (by norm_num) hd.ge,
    hP.finsum_twoFaceExcess_facets]

/-- `2 Σ_{Q/±} Δ₂ = 3 Δ₂(Q) + V`, with `V` the `φ`-form polygon
defect of `P`. -/
theorem two_mul_finsum_pairLift_twoFaceExcess_polar (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    2 * ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift twoFaceExcess twoFaceExcess_neg π =
      3 * twoFaceExcess (polar P) +
        ∑ᶠ C : {C : Face P // C.rank = 3}, (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) *
          ((Nat.card {F : Face P // C ≤ F ∧ F.rank = 5} : ℤ) - 3) := by
  obtain ⟨h0, -, hQ, hcQ, hdQ⟩ := setup hP hfull hc h5
  rw [← hcQ.finsum_eq_two_mul_finsum_pairLift hQ (by norm_num) hdQ.ge,
    hP.finsum_twoFaceExcess_facets_polar h5 h0]

/-- `Σ_{P/±} z = 2 s - r`, where `r` and `s` are the `pairCharge`
sums over the antipodal facet pairs of `P` and of `Q = polar P`. From
`2 Σ_{P/±} z = 2 f_{03} - 2 f_{04} - f_{14} = 4 s - 2 r`, cancelling `2` in `ℤ`. -/
theorem finsum_pairLift_flagDefect (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    ∑ᶠ π : AntipodalPairs P 5, pairLift flagDefect flagDefect_neg π =
      2 * ∑ᶠ π : AntipodalPairs (polar P) 5, pairCharge π -
        ∑ᶠ π : AntipodalPairs P 5, pairCharge π := by
  obtain ⟨-, hd, -⟩ := setup hP hfull hc h5
  have h := hc.finsum_eq_two_mul_finsum_pairLift hP (by norm_num) hd.ge flagDefect flagDefect_neg
  rw [hP.finsum_flagDefect_facets hd] at h
  obtain ⟨hr, hs⟩ := hc.flag_charge_eq_two_mul hP hfull h5
  omega

/-- `Σ_{Q/±} z = 2 r - s`. From
`2 Σ_{Q/±} z = 2 f_{14} - 2 f_{04} - f_{03} = 4 r - 2 s`, cancelling `2` in `ℤ`. -/
theorem finsum_pairLift_flagDefect_polar (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift flagDefect flagDefect_neg π =
      2 * ∑ᶠ π : AntipodalPairs P 5, pairCharge π -
        ∑ᶠ π : AntipodalPairs (polar P) 5, pairCharge π := by
  obtain ⟨h0, -, hQ, hcQ, hdQ⟩ := setup hP hfull hc h5
  have h := hcQ.finsum_eq_two_mul_finsum_pairLift hQ (by norm_num) hdQ.ge flagDefect
    flagDefect_neg
  rw [hP.finsum_flagDefect_facets_polar h5 h0] at h
  obtain ⟨hr, hs⟩ := hc.flag_charge_eq_two_mul hP hfull h5
  omega

end CentralAt

/-- On the antipodal facet pairs of any polytope, `g = v - 3 e + z + u` (on a representative
facet, of dimension `4`), summed over the pairs. -/
private theorem finsum_pairLift_toricG2_eq {F : Type*} [AddCommGroup F] [Module ℝ F] {X : Set F}
    (hX : PolytopeSet X) :
    ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π =
      ∑ᶠ π : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg π -
        3 * ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π +
        ∑ᶠ π : AntipodalPairs X 5, pairLift flagDefect flagDefect_neg π +
        ∑ᶠ π : AntipodalPairs X 5, pairCharge π := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  have hπ : ∀ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π =
      pairLift vertexSurplus vertexSurplus_neg π - 3 * pairLift facetSurplus facetSurplus_neg π +
        pairLift flagDefect flagDefect_neg π + pairCharge π := by
    intro π
    induction π using Quotient.inductionOn with
    | h G =>
      have hne : ((G : Face X) : Set F).Nonempty :=
        ne_empty_iff_nonempty.1 fun h0 ↦ by
          have := G.property
          simp [(Face.rank_eq_zero_iff G.val).2 h0] at this
      have h4 : finrank ℝ (vectorSpan ℝ ((G : Face X) : Set F)) = 4 := by
        have := Face.rank_eq_finrank_vectorSpan_add_one G.val hne
        have := G.property
        omega
      rw [pairCharge_eq_pairLift]
      exact (G.val.isFaceOf.polytopeSet hX).toricG2_eq_of_finrank_eq_four h4
  simp only [finsum_eq_sum_of_fintype, hπ, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.mul_sum]

namespace CentralAt

/-- `G_P = B_P - 3 Σ_{P/±} e + 2 s`, from `g = v - 3 e + z + u` on
each facet and `Σ_{P/±} z = 2 s - r`. -/
theorem finsum_pairLift_toricG2 (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    ∑ᶠ π : AntipodalPairs P 5, pairLift toricG2 toricG2_neg π =
      ∑ᶠ π : AntipodalPairs P 5, pairLift vertexSurplus vertexSurplus_neg π -
        3 * ∑ᶠ π : AntipodalPairs P 5, pairLift facetSurplus facetSurplus_neg π +
        2 * ∑ᶠ π : AntipodalPairs (polar P) 5, pairCharge π := by
  rw [finsum_pairLift_toricG2_eq hP, hc.finsum_pairLift_flagDefect hP hfull h5]
  ring

/-- `G_Q = B_Q - 3 Σ_{Q/±} e + 2 r`, from `g = v - 3 e + z + u` on
each facet of `Q` and `Σ_{Q/±} z = 2 r - s`. -/
theorem finsum_pairLift_toricG2_polar (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) :
    ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift toricG2 toricG2_neg π =
      ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift vertexSurplus vertexSurplus_neg π -
        3 * ∑ᶠ π : AntipodalPairs (polar P) 5, pairLift facetSurplus facetSurplus_neg π +
        2 * ∑ᶠ π : AntipodalPairs P 5, pairCharge π := by
  obtain ⟨-, -, hQ, -⟩ := setup hP hfull hc h5
  rw [finsum_pairLift_toricG2_eq hQ, hc.finsum_pairLift_flagDefect_polar hP hfull h5]
  ring

end CentralAt

end KalaiD5
