/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.FlagFibres
public import LeanPool.KalaiD5.Counting.VertexDegree
public import LeanPool.KalaiD5.Geometry.CentralFaces
public import LeanPool.KalaiD5.Geometry.FaceCovers
public import LeanPool.KalaiD5.LocalGeometry.DifferenceBody
public import LeanPool.KalaiD5.LocalGeometry.FullDifference
public import LeanPool.KalaiD5.Rigidity.SymmetricToricG2

/-!
# Full-facet degree, ridge and stress bounds

Write `f[X, k]` for the number of faces of `X` of rank `k` (rank `= dim + 1`), so `m = f[Q, 5]` is
the number of facets of a five-dimensional `Q`, and `a2(F)` for the number of ordered strictly
antipodal pairs of `F` (`IsStrictlyAntipodal`), that is `2 a(F)`.

* `CentralAt.full_face_degree_bound`: for a full facet `F` of a
  centred centrally symmetric full-dimensional polytope `Q` with `finrank E = 5`,
  `s(Q) ≥ 2 s(F) + 8 a(F) + 2 m - 3`. The difference body `D = F - F` is a four-polytope
  (`vectorSpan_sub_self`) with `f_0(D) = 2 a(F)` (`PolytopeSet.ncard_extremePoints_sub_self`) and
  `f_3(D) = m - 2` (`CentralAt.natCard_facets_of_isFullFacet`); then
  `s(Q) = 2 s(F) + s(D)` (`CentralAt.faceCount_of_isFullFacet`) and
  `s(D) ≥ 1 + 4 f_0(D) + 2 f_3(D)` (`PolytopeSet.le_faceCount_of_finrank_eq_four`).
* `CentralAt.full_face_stress_bound`: under the same hypotheses,
  `2 s(Q) ≥ 4 s(F) + 14 a(F) + 7 m - 20`. The difference body `D` is centred centrally symmetric
  (`centralAt_zero_sub_self`), so `2 s(D) ≥ 7 f_0(D) + 7 f_3(D) - 6`
  (`CentralAt.le_two_mul_faceCount_of_finrank_eq_four`, from `g₂^tor(D) ≥ 2` and the charge
  bound); the rest is as for the degree bound. For the `5`-cube both sides equal `486`.
* `CentralAt.two_mul_card_add_one_le_natCard_facets`: if `Y` is
  a finite set of pairwise intersecting ridges contained in a facet `F` (full or not) of a centred
  centrally symmetric full-dimensional polytope, then `m ≥ 2 (|Y| + 1)`. Each `R ∈ Y` lies in
  exactly
  one other facet `F_R` (`PolytopeSet.natCard_facets_ge_ridge`), with `F ∩ F_R = R`
  (`Face.coe_inter_eq_of_rank_eq_add_one`); the facets `F`, `-F`, `F_R`, `-F_R` are pairwise
  distinct, because any two of `F`, `F_R` meet while `G ∩ -G = ∅` for a proper face
  (`CentralAt.inter_neg_eq_empty`).
* `CentralAt.full_face_ridge_bound`: under the hypotheses of (b)
  for a full facet in dimension five, `s(Q) ≥ 2 s(F) + 8 a(F) + 4 max(4, |Y|) + 1`, from
  `m ≥ 10` (clause (a), `CentralAt.two_mul_finrank_le_natCard_facets`) and (b).

All inequalities are in `ℤ`. Faces are the geometric `IsFaceOf`, and ranks are `Face.rank`.
-/

@[expose] public section

open Set Module Pointwise

namespace KalaiD5

/-- `f[X, k]`: the number of faces of `X` of rank `k`. -/
local notation "f[" X ", " k "]" => Nat.card {K : Face X // Face.rank K = k}

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {Q : Set E}

/-- A face of rank `finrank E` of a full-dimensional set is nonempty and proper. -/
private theorem nonempty_and_ne_of_rank_eq (hfull : FullDim Q) (hd : 1 ≤ finrank ℝ E)
    {G : Face Q} (hG : G.rank = finrank ℝ E) : (G : Set E).Nonempty ∧ (G : Set E) ≠ Q := by
  have hne : (G : Set E).Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, ← Face.rank_eq_zero_iff, hG]
    omega
  refine ⟨hne, fun h ↦ ?_⟩
  have := Face.rank_eq_finrank_vectorSpan_add_one G hne
  rw [hG, h, ← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top] at this
  omega

/-- The difference body `D = F - F` of a full facet `F` of a centred centrally symmetric
full-dimensional polytope `Q` in dimension five: `D` is a four-polytope with `f_0(D) = 2 a(F)`
and `f_3(D) = m - 2`. -/
private theorem differenceBody_of_isFullFacet (hQ : PolytopeSet Q) (hc : CentralAt 0 Q)
    (hfull : FullDim Q) {F : Face Q} (hF : IsFullFacet F) (h5 : finrank ℝ E = 5) :
    PolytopeSet ((F : Set E) - (F : Set E)) ∧
      finrank ℝ (vectorSpan ℝ ((F : Set E) - (F : Set E))) = 4 ∧
      (extremePoints ℝ ((F : Set E) - (F : Set E))).ncard =
        Nat.card {p : E × E // IsStrictlyAntipodal (F : Set E) p.1 p.2} ∧
      f[Q, 5] = 2 + f[(F : Set E) - (F : Set E), 4] := by
  have hFpoly : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hQ
  have hFne : (F : Set E).Nonempty :=
    (nonempty_and_ne_of_rank_eq hfull (by omega) hF.1).1
  have hFd : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 := by
    have := Face.rank_eq_finrank_vectorSpan_add_one F hFne
    rw [hF.1, h5] at this
    omega
  have hFnt : (F : Set E).Nontrivial := by
    rw [← not_subsingleton_iff, ← vectorSpan_eq_bot_iff_subsingleton ℝ]
    intro h
    rw [h, finrank_bot] at hFd
    omega
  refine ⟨hFpoly.sub hFpoly, by rw [vectorSpan_sub_self, hFd],
    hFpoly.ncard_extremePoints_sub_self hFnt, ?_⟩
  have := hc.natCard_facets_of_isFullFacet hQ hfull hF (by omega)
  rw [h5] at this
  rw [this]
  exact congrArg _ (Nat.card_congr (Equiv.subtypeEquivRight fun X ↦ by omega))

/-- **Degree bound through a full facet**: for a full
facet `F` of a centred centrally symmetric full-dimensional polytope `Q` in dimension five,
`s(Q) ≥ 2 s(F) + 8 a(F) + 2 m - 3`, where `m = f[Q, 5]` is the number of facets and `2 a(F)` the
number of ordered strictly antipodal pairs of `F`. -/
theorem CentralAt.full_face_degree_bound (hQ : PolytopeSet Q) (hc : CentralAt 0 Q)
    (hfull : FullDim Q) {F : Face Q} (hF : IsFullFacet F) (h5 : finrank ℝ E = 5) :
    2 * (faceCount (F : Set E) : ℤ) +
        4 * (Nat.card {p : E × E // IsStrictlyAntipodal (F : Set E) p.1 p.2} : ℤ) +
        2 * (f[Q, 5] : ℤ) - 3 ≤ faceCount Q := by
  obtain ⟨hDpoly, hDd, hv, hm⟩ := differenceBody_of_isFullFacet hQ hc hfull hF h5
  have hD := hDpoly.le_faceCount_of_finrank_eq_four hDd
  rw [hv] at hD
  rw [hc.faceCount_of_isFullFacet hQ hfull hF, hm]
  push_cast
  linarith

/-- **Ridge bound through a facet**: let `F` be a
facet of a centred centrally symmetric full-dimensional polytope `Q`, and `Y` a finite set of ridges
of `Q` contained in `F` that pairwise intersect. Then `Q` has at least `2 (|Y| + 1)` facets. The
facet `F` need not be full. The hypothesis `1 ≤ finrank E` is necessary: for `finrank E = 0` there
is only one face of rank `0`. -/
theorem CentralAt.two_mul_card_add_one_le_natCard_facets (hQ : PolytopeSet Q)
    (hc : CentralAt 0 Q) (hfull : FullDim Q) (hd : 1 ≤ finrank ℝ E) {F : Face Q}
    (hF : F.rank = finrank ℝ E) (Y : Finset (Face Q))
    (hY : ∀ R ∈ Y, R.rank + 1 = finrank ℝ E ∧ R ≤ F)
    (hYY : ∀ R ∈ Y, ∀ R' ∈ Y, ((R : Set E) ∩ (R' : Set E)).Nonempty) :
    2 * (Y.card + 1) ≤ f[Q, finrank ℝ E] := by
  have hdQ : finrank ℝ (vectorSpan ℝ Q) = finrank ℝ E := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top]
  -- each ridge `R ∈ Y` lies in a facet `F_R ≠ F`
  have hother : ∀ R ∈ Y, ∃ G : Face Q, G.rank = finrank ℝ E ∧ R ≤ G ∧ G ≠ F := by
    intro R hR
    have hRr := (hY R hR).1
    have hR0 : R.rank ≠ 0 := by
      rw [Ne, Face.rank_eq_zero_iff, ← Ne, ne_empty_iff_nonempty]
      simpa using hYY R hR R hR
    obtain ⟨k, hk⟩ : ∃ k, R.rank = k + 1 := ⟨R.rank - 1, by omega⟩
    obtain ⟨x, y, hxy, -⟩ := Nat.card_eq_two_iff.1 (hQ.natCard_facets_ge_ridge (k := k)
      (by omega) R hk)
    by_cases hx : x.val = F
    · exact ⟨y.val, by omega, y.property.1, fun hy ↦ hxy (Subtype.ext (hx.trans hy.symm))⟩
    · exact ⟨x.val, by omega, x.property.1, hx⟩
  choose! G hGr hRG hGF using hother
  -- the facets `g none = F` and `g (some R) = F_R`, with witnesses `W o ≤ g o`
  let g : Option Y → Face Q := fun o ↦ o.elim F fun R ↦ G R.val
  let W : Option Y → Face Q := fun o ↦ o.elim F fun R ↦ R.val
  have hgr : ∀ o, (g o).rank = finrank ℝ E := by
    rintro (_ | ⟨R, hR⟩)
    exacts [hF, hGr R hR]
  have hW : ∀ o, W o ≤ g o := by
    rintro (_ | ⟨R, hR⟩)
    exacts [le_rfl, hRG R hR]
  have hFne := (nonempty_and_ne_of_rank_eq hfull hd hF).1
  have hWW : ∀ o o', ((W o : Set E) ∩ (W o' : Set E)).Nonempty := by
    rintro (_ | ⟨R, hR⟩) (_ | ⟨R', hR'⟩)
    · simpa [W] using hFne
    · simpa [W, inter_eq_right.2 (SetLike.coe_subset_coe.2 (hY R' hR').2)] using hYY R' hR' R' hR'
    · simpa [W, inter_eq_left.2 (SetLike.coe_subset_coe.2 (hY R hR).2)] using hYY R hR R hR
    · exact hYY R hR R' hR'
  have hgg : ∀ o o', ((g o : Set E) ∩ (g o' : Set E)).Nonempty := fun o o' ↦
    (hWW o o').mono (inter_subset_inter (SetLike.coe_subset_coe.2 (hW o))
      (SetLike.coe_subset_coe.2 (hW o')))
  -- `F ∩ F_R = R`, so `R ↦ F_R` is injective and `F_R ≠ F`
  have hginj : ∀ o o', g o = g o' → o = o' := by
    have hcap : ∀ R ∈ Y, (F : Set E) ∩ (G R : Set E) = R := fun R hR ↦
      Face.coe_inter_eq_of_rank_eq_add_one hQ (hY R hR).2 (hRG R hR) (by rw [hF, (hY R hR).1])
        (by rw [hGr R hR, (hY R hR).1]) (hGF R hR).symm
    rintro (_ | ⟨R, hR⟩) (_ | ⟨R', hR'⟩) h
    · rfl
    · exact absurd h.symm (hGF R' hR')
    · exact absurd h (hGF R hR)
    · have : (R : Set E) = R' := by
        rw [← hcap R hR, ← hcap R' hR']
        exact congrArg (fun K : Face Q ↦ (F : Set E) ∩ K) h
      obtain rfl := SetLike.coe_set_eq.1 this
      rfl
  -- the facets `F`, `-F`, `F_R`, `-F_R` are pairwise distinct
  have hneg : ∀ o o', (g o : Set E) ≠ -(g o' : Set E) := by
    intro o o' h
    have hempty : (g o' : Set E) ∩ -(g o' : Set E) = ∅ := hc.inter_neg_eq_empty (g o').isFaceOf
      (nonempty_and_ne_of_rank_eq hfull hd (hgr o')).2
    rw [← h, inter_comm] at hempty
    exact (hgg o o').ne_empty hempty
  let s : Option Y × Bool → Set E := fun p ↦ cond p.2 (g p.1) (-(g p.1 : Set E))
  have hs : ∀ p, IsFaceOf (s p) Q := by
    rintro ⟨o, _ | _⟩
    exacts [hc.isFaceOf_neg (g o).isFaceOf, (g o).isFaceOf]
  have hsr : ∀ p, (⟨s p, hs p⟩ : Face Q).rank = finrank ℝ E := by
    rintro ⟨o, _ | _⟩
    · exact (Face.rank_eq_of_coe_eq_neg (F := g o) rfl).trans (hgr o)
    · exact hgr o
  let φ : Option Y × Bool → {K : Face Q // K.rank = finrank ℝ E} := fun p ↦ ⟨⟨s p, hs p⟩, hsr p⟩
  have hφ : Function.Injective φ := by
    rintro ⟨o, b⟩ ⟨o', b'⟩ h
    have h' : s (o, b) = s (o', b') := congrArg (fun K : {K : Face Q // _} ↦ (K.val : Set E)) h
    cases b <;> cases b' <;> simp only [s, Bool.cond_true, Bool.cond_false, neg_inj] at h'
    · rw [hginj o o' (SetLike.coe_set_eq.1 h')]
    · exact absurd h'.symm (hneg o' o)
    · exact absurd h' (hneg o o')
    · rw [hginj o o' (SetLike.coe_set_eq.1 h')]
  have := hQ.finite_face
  have hcard := Nat.card_le_card_of_injective φ hφ
  rw [Nat.card_eq_fintype_card (α := Option Y × Bool), Fintype.card_prod, Fintype.card_option,
    Fintype.card_bool, Fintype.card_coe] at hcard
  omega

/-- **Ridge bound through a full facet**: for a full
facet `F` of a centred centrally symmetric full-dimensional polytope `Q` in dimension five and a
finite set `Y` of pairwise intersecting ridges contained in `F`,
`s(Q) ≥ 2 s(F) + 8 a(F) + 4 max(4, |Y|) + 1`, where `2 a(F)` is the number of ordered strictly
antipodal pairs of `F`. -/
theorem CentralAt.full_face_ridge_bound (hQ : PolytopeSet Q) (hc : CentralAt 0 Q)
    (hfull : FullDim Q) {F : Face Q} (hF : IsFullFacet F) (h5 : finrank ℝ E = 5)
    (Y : Finset (Face Q)) (hY : ∀ R ∈ Y, R.rank = 4 ∧ R ≤ F)
    (hYY : ∀ R ∈ Y, ∀ R' ∈ Y, ((R : Set E) ∩ (R' : Set E)).Nonempty) :
    2 * (faceCount (F : Set E) : ℤ) +
        4 * (Nat.card {p : E × E // IsStrictlyAntipodal (F : Set E) p.1 p.2} : ℤ) +
        4 * max 4 (Y.card : ℤ) + 1 ≤ faceCount Q := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ h5
  have ha := hc.two_mul_finrank_le_natCard_facets hQ hfull
  have hb := hc.two_mul_card_add_one_le_natCard_facets hQ hfull (by omega) hF.1 Y
    (fun R hR ↦ ⟨by rw [(hY R hR).1, h5], (hY R hR).2⟩) hYY
  have hI := hc.full_face_degree_bound hQ hfull hF h5
  rw [h5] at ha hb
  have ha' : (10 : ℤ) ≤ f[Q, 5] := by exact_mod_cast ha
  have hb' : 2 * ((Y.card : ℤ) + 1) ≤ f[Q, 5] := by exact_mod_cast hb
  rcases max_cases 4 (Y.card : ℤ) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

/-- **Stress bound through a full facet**: for a full
facet `F` of a centred centrally symmetric full-dimensional polytope `Q` in dimension five,
`2 s(Q) ≥ 4 s(F) + 14 a(F) + 7 m - 20`, where `m = f[Q, 5]` is the number of facets and `2 a(F)`
the number of ordered strictly antipodal pairs of `F`. For the `5`-cube both sides equal `486`. -/
theorem CentralAt.full_face_stress_bound (hQ : PolytopeSet Q) (hc : CentralAt 0 Q)
    (hfull : FullDim Q) {F : Face Q} (hF : IsFullFacet F) (h5 : finrank ℝ E = 5) :
    4 * (faceCount (F : Set E) : ℤ) +
        7 * (Nat.card {p : E × E // IsStrictlyAntipodal (F : Set E) p.1 p.2} : ℤ) +
        7 * (f[Q, 5] : ℤ) - 20 ≤ 2 * faceCount Q := by
  obtain ⟨hDpoly, hDd, hv, hm⟩ := differenceBody_of_isFullFacet hQ hc hfull hF h5
  have hD := (centralAt_zero_sub_self (F : Set E)).le_two_mul_faceCount_of_finrank_eq_four
    hDpoly hDd
  rw [hv] at hD
  rw [hc.faceCount_of_isFullFacet hQ hfull hF, hm]
  push_cast
  linarith

end KalaiD5
