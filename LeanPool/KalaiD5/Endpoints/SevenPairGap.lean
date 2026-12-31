/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.IncidenceLabels
public import LeanPool.KalaiD5.LocalGeometry.OmittedPairs
public import LeanPool.KalaiD5.LocalGeometry.SmallFacetEdges
public import LeanPool.KalaiD5.LocalGeometry.SmallSignatures
public import LeanPool.KalaiD5.LocalGeometry.VertexCharge
public import LeanPool.KalaiD5.Recognition.FullJoin
public import LeanPool.KalaiD5.Recognition.SectionFacet

/-!
# Seven-pair local gaps on a fourteen-vertex shore

Let `X` be a full-dimensional polytope centred at `0` and centrally symmetric in a `5`-dimensional
real space, with `f₀(X) = 14`, and `F` a facet of `X` (a face of rank `5`), with signature
`(v, u, z, e, g)` = (`vertexSurplus`, `charge`, `flagDefect`, `facetSurplus`, `toricG2`) of `F`.

* (a) `CentralAt.ncard_extremePoints_facet_of_ncard_eq_fourteen`: `5 ≤ f₀(F) ≤ 7`, and `F` is full
  iff `f₀(F) = 7` (`two_mul_ncard_extremePoints_le_of_isFaceOf`,
  `isFullFacet_of_two_mul_ncard_extremePoints_eq`, and `natCard_rank_of_isFullFacet` at `r = 0`).
* (b) `CentralAt.vertexSurplus_le_charge_of_ncard_eq_fourteen`: `v ≤ u`, and `v + 1 ≤ u` if `F` is
  full.
* (c) `CentralAt.vertexSurplus_add_toricG2_le_facetSurplus_of_ncard_eq_fourteen`: `v + g ≤ e`.
* (d) `CentralAt.ncard_extremePoints_ridge_le_five_of_isFullFacet` and
  `CentralAt.ncard_omittedPairs_of_isFullFacet`: for a full `F`, every facet of `F` has at most five
  vertices, and `F` has `4 - (e - v - g)` omitted pairs.
* (e) `CentralAt.exists_labels_omittedPairs_of_isFullFacet`: for a full `F` with `e = v + g`, the
  omitted-pair graph is `P₃ ⊔ K₂ ⊔ K₂` or `P₃ ⊔ P₃ ⊔ K₁`.

From (b) on, the hypothesis `faceCount X ≤ 239` is used once: a full facet is not a pyramid, by
`CentralAt.two_hundred_forty_three_le_faceCount_of_isFullFacet_isPyramid`. Each of (b)-(e)
therefore has an equality-form sibling `..._of_noFullPyramid`, which replaces `faceCount X ≤ 239`
by the hypothesis `hpyr` that no full facet of `X` is a pyramid; the `≤ 239` lemmas are derived from
the siblings. The proof of (b) and (c) goes through the three values `f₀(F) ∈ {5, 6, 7}`; for
`f₀(F) = 6` and `e = 1` some vertex
has `β_w ≥ 1 = e` (`sum_facetExcess`), so `F` is a pyramid (`facetExcess_eq_facetSurplus_iff`) and
`g = 0` (`IsPyramid.toricG2_eq_zero`). No `Residual` hypothesis is used. All signature values are
in `ℤ`.
-/

@[expose] public section

open Set Module Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `V S`: the vertices (extreme points) of `S`. -/
local notation "V" => extremePoints ℝ

namespace CentralAt

variable [FiniteDimensional ℝ E] {X : Set E} (hX : PolytopeSet X) (hfull : FullDim X)
  (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h14 : (V X).ncard = 14) {F : Face X}
  (hF : F.rank = 5)

omit [FiniteDimensional ℝ E] in
include hX hfull h5 hF in
/-- A facet of a full-dimensional polytope in a `5`-dimensional space is a nonempty proper
four-dimensional polytope. -/
private theorem facet_basics :
    PolytopeSet (F : Set E) ∧ (F : Set E).Nonempty ∧ (F : Set E) ≠ X ∧
      finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 := by
  have hFne : (F : Set E).Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, ← Face.rank_eq_zero_iff, hF]; omega
  have hrk := Face.rank_eq_finrank_vectorSpan_add_one F hFne
  refine ⟨F.isFaceOf.polytopeSet hX, hFne, fun h ↦ ?_, by omega⟩
  rw [h, ← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5] at hrk
  omega

include hX hfull hc h5 h14 hF in
omit [FiniteDimensional ℝ E] in
/-- **Seven local gap (a)**: a facet `F` of `X` has `5 ≤ f₀(F) ≤ 7`, and `F` is full if and
only if `f₀(F) = 7`. The upper bound is `2 f₀(F) ≤ f₀(X)` (section facet (ii)); a facet
with `f₀(F) = 7` is full (half vertices full); a full facet has `f₀(X) = 2 f₀(F)`
(full difference identity (a) at `k = 0`). -/
theorem ncard_extremePoints_facet_of_ncard_eq_fourteen :
    5 ≤ (V (F : Set E)).ncard ∧ (V (F : Set E)).ncard ≤ 7 ∧
      ((V (F : Set E)).ncard = 7 ↔ IsFullFacet F) := by
  obtain ⟨hFP, -, hFX, h4⟩ := facet_basics hX hfull h5 hF
  have hv := hFP.vertexSurplus_nonneg h4
  have h2 : 2 * (V (F : Set E)).ncard ≤ (V X).ncard :=
    two_mul_ncard_extremePoints_le_of_isFaceOf hX hc F.isFaceOf hFX
  rw [vertexSurplus] at hv
  refine ⟨by omega, by omega, fun h7 ↦ ?_, fun hfF ↦ ?_⟩
  · exact isFullFacet_of_two_mul_ncard_extremePoints_eq hX hfull hc (by rw [hF, h5]) (by omega)
  · have h := hc.natCard_rank_of_isFullFacet hX hfull hfF 0
    have h0 : Nat.card {Y : Face ((F : Set E) - (F : Set E)) // Y.rank = 0 ∧
        (Y : Set E).Nonempty} = 0 := by
      rw [Nat.card_eq_zero]
      left
      exact ⟨fun ⟨Y, hY, hYne⟩ ↦ hYne.ne_empty ((Face.rank_eq_zero_iff Y).1 hY)⟩
    rw [h0, hX.natCard_rank_eq_one, hFP.natCard_rank_eq_one] at h
    omega

variable (hpyr : ∀ G : Face X, IsFullFacet G → ∀ (R : Set E) (a : E), ¬ IsPyramid (G : Set E) R a)
  (h239 : faceCount X ≤ 239)

include hX hfull hc h5 h239 in
/-- The hypothesis `s(X) ≤ 239` gives the non-pyramid hypothesis of the `_of_noFullPyramid`
siblings: a full pyramid facet would give `s(X) ≥ 243` (rec full join (4)). -/
theorem noFullPyramid_of_faceCount_le_239 :
    ∀ G : Face X, IsFullFacet G → ∀ (R : Set E) (a : E), ¬ IsPyramid (G : Set E) R a :=
  fun _ hG R a hp ↦ by
    have := two_hundred_forty_three_le_faceCount_of_isFullFacet_isPyramid hX hfull hc h5 hG hp
    omega

include hX hfull hc h5 h14 hF hpyr in
omit [FiniteDimensional ℝ E] in
/-- A full facet `F` has seven vertices (by (a)), it is not a pyramid (the hypothesis `hpyr`), and
every facet of `F` has at most five vertices (small facet edges (d)). -/
private theorem seven_and_cap_of_isFullFacet (hfF : IsFullFacet F) :
    (V (F : Set E)).ncard = 7 ∧ (∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a) ∧
      ∀ G : Face (F : Set E), G.rank = 4 → (V (G : Set E)).ncard ≤ 5 := by
  obtain ⟨hFP, -, -, h4⟩ := facet_basics hX hfull h5 hF
  have h7 := (ncard_extremePoints_facet_of_ncard_eq_fourteen hX hfull hc h5 h14 hF).2.2.2 hfF
  have hnp := hpyr F hfF
  exact ⟨h7, hnp, fun G hG ↦ hFP.ncard_extremePoints_facet_le_five_of_seven h4 h7 hnp hG⟩

include hX hfull hc h5 h14 hF hpyr in
omit [FiniteDimensional ℝ E] in
/-- **Seven local gap (b)**, equality form: `v ≤ u` for a facet `F` of `X`, and `v + 1 ≤ u`
if `F` is full, assuming that no full facet of `X` is a pyramid. This is the sibling of
`vertexSurplus_le_charge_of_ncard_eq_fourteen` with `s(X) ≤ 239` replaced by the only fact it
supplies (`hpyr`). At `f₀(F) = 5`, `u ≥ 0` (local identities (f)); at `f₀(F) = 6`, `u = 0`
would give `f₀(F) = 5` or `f₀(F) ≥ 8` (small signatures (d)); at `f₀(F) = 7`, `F` is full and
not a pyramid, and `u ≥ 3` (small facet edges (d)). -/
theorem vertexSurplus_le_charge_of_ncard_eq_fourteen_of_noFullPyramid :
    vertexSurplus (F : Set E) ≤ charge (F : Set E) ∧
      (IsFullFacet F → vertexSurplus (F : Set E) + 1 ≤ charge (F : Set E)) := by
  obtain ⟨hFP, -, -, h4⟩ := facet_basics hX hfull h5 hF
  obtain ⟨h5le, h7le, hiff⟩ := ncard_extremePoints_facet_of_ncard_eq_fourteen hX hfull hc h5 h14 hF
  have hu := hFP.charge_nonneg_of_finrank_eq_four h4
  have hfull7 : IsFullFacet F → vertexSurplus (F : Set E) + 1 ≤ charge (F : Set E) := fun hfF ↦ by
    obtain ⟨h7, hnp, -⟩ := seven_and_cap_of_isFullFacet hX hfull hc h5 h14 hF hpyr hfF
    have h3 := hFP.three_le_charge_of_seven h4 h7 hnp
    rw [vertexSurplus, h7]
    omega
  refine ⟨?_, hfull7⟩
  rw [vertexSurplus]
  rcases (by omega : (V (F : Set E)).ncard = 5 ∨ (V (F : Set E)).ncard = 6 ∨
      (V (F : Set E)).ncard = 7) with h | h | h
  · rw [h]; omega
  · have : charge (F : Set E) ≠ 0 := fun hu0 ↦ by
      have := hFP.ncard_extremePoints_of_charge_eq_zero h4 hu0
      omega
    rw [h]; omega
  · have := hfull7 (hiff.1 h)
    rw [vertexSurplus] at this
    omega

include hX hfull hc h5 h14 hF h239 in
/-- **Seven local gap (b)**: `v ≤ u` for a facet `F` of `X`, and `v + 1 ≤ u` if `F` is
full. A full facet is not a pyramid because a full pyramid facet would give `s(X) ≥ 243`
(rec full join (4)), against `s(X) ≤ 239`; the rest is the sibling
`vertexSurplus_le_charge_of_ncard_eq_fourteen_of_noFullPyramid`. -/
theorem vertexSurplus_le_charge_of_ncard_eq_fourteen :
    vertexSurplus (F : Set E) ≤ charge (F : Set E) ∧
      (IsFullFacet F → vertexSurplus (F : Set E) + 1 ≤ charge (F : Set E)) :=
  vertexSurplus_le_charge_of_ncard_eq_fourteen_of_noFullPyramid hX hfull hc h5 h14 hF
    (noFullPyramid_of_faceCount_le_239 hX hfull hc h5 h239)

omit [FiniteDimensional ℝ E] in
/-- The six-vertex, one-short case of (c): a four-polytope `F` with `u ≥ 1` and `e = 1` is a
pyramid, so `g = 0`. Since `∑_w β_w = u + z ≥ 1` (incidence identities (d)), some vertex
has `β_w ≥ 1 = e`, and `β_w ≤ e` with equality only at the apex of a pyramid
(vertex charge (b)); then `g = 0` (vertex charge (c)). -/
private theorem toricG2_eq_zero_of_facetSurplus_eq_one {F : Set E} (hFP : PolytopeSet F)
    (h4 : finrank ℝ (vectorSpan ℝ F) = 4) (hu : 1 ≤ charge F) (he : facetSurplus F = 1) :
    toricG2 F = 0 := by
  have hsum := hFP.sum_facetExcess h4
  have hz := hFP.flagDefect_nonneg h4
  obtain ⟨w, hw, hβ⟩ : ∃ w ∈ hFP.extremePoints_finite.toFinset, 1 ≤ facetExcess F w := by
    by_contra! hlt
    have := Finset.sum_nonpos fun w hw ↦ (by have := hlt w hw; omega : facetExcess F w ≤ 0)
    omega
  rw [Finite.mem_toFinset] at hw
  have hle := hFP.facetExcess_le_facetSurplus h4 hw
  obtain ⟨R, hpyr⟩ := (hFP.facetExcess_eq_facetSurplus_iff h4 hw).1 (by omega)
  exact hpyr.toricG2_eq_zero h4

include hX hfull hc h5 h14 hF hpyr in
omit [FiniteDimensional ℝ E] in
/-- **Seven local gap (c)**, equality form: `v + g ≤ e` for a facet `F` of `X`, assuming
that no full facet of `X` is a pyramid. This is the sibling of
`vertexSurplus_add_toricG2_le_facetSurplus_of_ncard_eq_fourteen` with `s(X) ≤ 239` replaced by
`hpyr`. At `f₀(F) = 5`, `2 g ≤ v (v + 1) = 0` (local bounds (d)). At `f₀(F) = 6`, `e ≥ 1`
since a four-polytope with five facets has five vertices (d plus one); `e ≥ 2` gives
`g ≤ 1` by local bounds (d), and `e = 1` makes `F` a pyramid with `g = 0`
(vertex charge). At `f₀(F) = 7`, `F` is full and not a pyramid, and
two omission count (d) applies. -/
theorem vertexSurplus_add_toricG2_le_facetSurplus_of_ncard_eq_fourteen_of_noFullPyramid :
    vertexSurplus (F : Set E) + toricG2 (F : Set E) ≤ facetSurplus (F : Set E) := by
  obtain ⟨hFP, hFne, -, h4⟩ := facet_basics hX hfull h5 hF
  obtain ⟨h5le, h7le, hiff⟩ := ncard_extremePoints_facet_of_ncard_eq_fourteen hX hfull hc h5 h14 hF
  have hb :=
    (vertexSurplus_le_charge_of_ncard_eq_fourteen_of_noFullPyramid hX hfull hc h5 h14 hF hpyr).1
  have he := hFP.facetSurplus_nonneg h4
  have hg := hFP.two_mul_toricG2_le_of_finrank_eq_four h4
  rcases (by omega : (V (F : Set E)).ncard = 5 ∨ (V (F : Set E)).ncard = 6 ∨
      (V (F : Set E)).ncard = 7) with h | h | h
  · have hv : vertexSurplus (F : Set E) = 0 := by rw [vertexSurplus, h]; rfl
    rw [hv] at hg ⊢
    omega
  · have hv : vertexSurplus (F : Set E) = 1 := by rw [vertexSurplus, h]; rfl
    rw [hv] at hg hb ⊢
    have he0 : facetSurplus (F : Set E) ≠ 0 := fun he0 ↦ by
      have := hFP.ncard_extremePoints_of_natCard_facets_eq_add_one hFne h4
        (by rw [facetSurplus] at he0; omega)
      omega
    rcases (by omega : facetSurplus (F : Set E) = 1 ∨ 2 ≤ facetSurplus (F : Set E)) with he1 | he2
    · rw [toricG2_eq_zero_of_facetSurplus_eq_one hFP h4 hb he1, he1]
      rfl
    · omega
  · obtain ⟨h7, -, hcap⟩ := seven_and_cap_of_isFullFacet hX hfull hc h5 h14 hF hpyr (hiff.1 h)
    exact hFP.vertexSurplus_add_toricG2_le_facetSurplus_of_seven h4 h7 hcap

include hX hfull hc h5 h14 hF h239 in
/-- **Seven local gap (c)**: `v + g ≤ e` for a facet `F` of `X`. This is the sibling
`vertexSurplus_add_toricG2_le_facetSurplus_of_ncard_eq_fourteen_of_noFullPyramid`, with the
non-pyramid hypothesis supplied by `s(X) ≤ 239` (rec full join (4)). -/
theorem vertexSurplus_add_toricG2_le_facetSurplus_of_ncard_eq_fourteen :
    vertexSurplus (F : Set E) + toricG2 (F : Set E) ≤ facetSurplus (F : Set E) :=
  vertexSurplus_add_toricG2_le_facetSurplus_of_ncard_eq_fourteen_of_noFullPyramid hX hfull hc h5 h14
    hF (noFullPyramid_of_faceCount_le_239 hX hfull hc h5 h239)

include hX hfull hc h5 h14 hF hpyr in
omit [FiniteDimensional ℝ E] in
/-- **Seven local gap (d)**, second clause, equality form: every facet of a full facet `F`
of `X` has at most five vertices, assuming that no full facet of `X` is a pyramid. Sibling of
`ncard_extremePoints_ridge_le_five_of_isFullFacet` with `s(X) ≤ 239` replaced by `hpyr`. `F` has
seven vertices and is not a pyramid, so small facet edges (d) applies. -/
theorem ncard_extremePoints_ridge_le_five_of_isFullFacet_of_noFullPyramid (hfF : IsFullFacet F)
    {G : Face (F : Set E)} (hG : G.rank = 4) : (V (G : Set E)).ncard ≤ 5 :=
  (seven_and_cap_of_isFullFacet hX hfull hc h5 h14 hF hpyr hfF).2.2 G hG

include hX hfull hc h5 h14 hF h239 in
/-- **Seven local gap (d)**, second clause: every facet of a full facet `F` of `X` has at
most five vertices. Derived from the sibling
`ncard_extremePoints_ridge_le_five_of_isFullFacet_of_noFullPyramid`; `F` is not a pyramid
(rec full join (4) against `s(X) ≤ 239`). -/
theorem ncard_extremePoints_ridge_le_five_of_isFullFacet (hfF : IsFullFacet F)
    {G : Face (F : Set E)} (hG : G.rank = 4) : (V (G : Set E)).ncard ≤ 5 :=
  ncard_extremePoints_ridge_le_five_of_isFullFacet_of_noFullPyramid hX hfull hc h5 h14 hF
    (noFullPyramid_of_faceCount_le_239 hX hfull hc h5 h239) hfF hG

include hX hfull hc h5 h14 hF hpyr in
omit [FiniteDimensional ℝ E] in
/-- **Seven local gap (d)**, third clause, equality form: a full facet `F` of `X` has exactly
`4 - (e - v - g)` omitted pairs, assuming that no full facet of `X` is a pyramid. Sibling of
`ncard_omittedPairs_of_isFullFacet` with `s(X) ≤ 239` replaced by `hpyr`
(two omission count (d) at `n = 7`). -/
theorem ncard_omittedPairs_of_isFullFacet_of_noFullPyramid (hfF : IsFullFacet F) :
    ((omittedPairs (F : Set E)).ncard : ℤ) =
      4 - (facetSurplus (F : Set E) - vertexSurplus (F : Set E) - toricG2 (F : Set E)) := by
  obtain ⟨hFP, -, -, h4⟩ := facet_basics hX hfull h5 hF
  obtain ⟨h7, -, hcap⟩ := seven_and_cap_of_isFullFacet hX hfull hc h5 h14 hF hpyr hfF
  exact hFP.ncard_omittedPairs_eq_of_seven h4 h7 hcap

include hX hfull hc h5 h14 hF h239 in
/-- **Seven local gap (d)**, third clause: a full facet `F` of `X` has exactly
`4 - (e - v - g)` omitted pairs, that is, facets with five vertices (two omission count (d)
at `n = 7`). Derived from the sibling `ncard_omittedPairs_of_isFullFacet_of_noFullPyramid`. -/
theorem ncard_omittedPairs_of_isFullFacet (hfF : IsFullFacet F) :
    ((omittedPairs (F : Set E)).ncard : ℤ) =
      4 - (facetSurplus (F : Set E) - vertexSurplus (F : Set E) - toricG2 (F : Set E)) :=
  ncard_omittedPairs_of_isFullFacet_of_noFullPyramid hX hfull hc h5 h14 hF
    (noFullPyramid_of_faceCount_le_239 hX hfull hc h5 h239) hfF

include hX hfull hc h5 h14 hF hpyr in
omit [FiniteDimensional ℝ E] in
/-- **Seven local gap (e)**, equality form: for a full facet `F` of `X` with `e = v + g`,
assuming that no full facet of `X` is a pyramid, `F` has four omitted pairs by (d), and its
omitted-pair graph is `P₃ ⊔ K₂ ⊔ K₂` or `P₃ ⊔ P₃ ⊔ K₁` (two omission count (e)): the vertices
of `F` are seven distinct points `a, b, c, d₁, d₂, d₃, d₄` with omitted pairs
`{ac, bc, d₁d₂, d₃d₄}` or `{ac, bc, d₁d₃, d₂d₃}`. Sibling of
`exists_labels_omittedPairs_of_isFullFacet` with `s(X) ≤ 239` replaced by `hpyr`. -/
theorem exists_labels_omittedPairs_of_isFullFacet_of_noFullPyramid (hfF : IsFullFacet F)
    (heq : facetSurplus (F : Set E) = vertexSurplus (F : Set E) + toricG2 (F : Set E)) :
    ∃ a b c d1 d2 d3 d4 : E, [a, b, c, d1, d2, d3, d4].Nodup ∧
      V (F : Set E) = {a, b, c, d1, d2, d3, d4} ∧
      (omittedPairs (F : Set E) = {{a, c}, {b, c}, {d1, d2}, {d3, d4}} ∨
        omittedPairs (F : Set E) = {{a, c}, {b, c}, {d1, d3}, {d2, d3}}) := by
  obtain ⟨hFP, -, -, h4⟩ := facet_basics hX hfull h5 hF
  have hN := ncard_omittedPairs_of_isFullFacet_of_noFullPyramid hX hfull hc h5 h14 hF hpyr hfF
  rw [heq] at hN
  exact hFP.exists_labels_of_ncard_omittedPairs_eq_four h4
    (seven_and_cap_of_isFullFacet hX hfull hc h5 h14 hF hpyr hfF).1 (by omega)

include hX hfull hc h5 h14 hF h239 in
/-- **Seven local gap (e)**: for a full facet `F` of `X` with `e = v + g`, `F` has four
omitted pairs by (d), and its omitted-pair graph is `P₃ ⊔ K₂ ⊔ K₂` or `P₃ ⊔ P₃ ⊔ K₁`
(two omission count (e)): the vertices of `F` are seven distinct points
`a, b, c, d₁, d₂, d₃, d₄` with omitted pairs `{ac, bc, d₁d₂, d₃d₄}` or `{ac, bc, d₁d₃, d₂d₃}`.
Derived from the sibling `exists_labels_omittedPairs_of_isFullFacet_of_noFullPyramid`. -/
theorem exists_labels_omittedPairs_of_isFullFacet (hfF : IsFullFacet F)
    (heq : facetSurplus (F : Set E) = vertexSurplus (F : Set E) + toricG2 (F : Set E)) :
    ∃ a b c d1 d2 d3 d4 : E, [a, b, c, d1, d2, d3, d4].Nodup ∧
      V (F : Set E) = {a, b, c, d1, d2, d3, d4} ∧
      (omittedPairs (F : Set E) = {{a, c}, {b, c}, {d1, d2}, {d3, d4}} ∨
        omittedPairs (F : Set E) = {{a, c}, {b, c}, {d1, d3}, {d2, d3}}) :=
  exists_labels_omittedPairs_of_isFullFacet_of_noFullPyramid hX hfull hc h5 h14 hF
    (noFullPyramid_of_faceCount_le_239 hX hfull hc h5 h239) hfF heq

end CentralAt

end KalaiD5
