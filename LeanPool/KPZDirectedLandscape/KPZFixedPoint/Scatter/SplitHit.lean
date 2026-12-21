/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Scatter.TransformSections

/-! First hits on the two half-grids, with the origin included in both. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

open Classical in
/-- A hit on the chosen closed half-line. -/
def scatterSideHit (h : FiniteWedge) (left : Bool) (z : ℝ) (w : wedgeGrid h → ℝ) : Prop :=
  ∃ i : h.sites, 0 ≤ sideDistance left i ∧
    z + gridBrownian (wedgeGrid h) w (scatterSite h i) ≤ h.height i

open Classical in
/-- A specified first hit, ordered outward from zero. -/
def scatterFirstHit (h : FiniteWedge) (left : Bool) (i : h.sites) (z : ℝ)
    (w : wedgeGrid h → ℝ) : Prop :=
  0 ≤ sideDistance left i ∧
    z + gridBrownian (wedgeGrid h) w (scatterSite h i) ≤ h.height i ∧
    ∀ j : h.sites, 0 ≤ sideDistance left j → sideDistance left j < sideDistance left i →
      h.height j < z + gridBrownian (wedgeGrid h) w (scatterSite h j)

open Classical in
theorem scatterHit_iff_sideHit (h : FiniteWedge) (z : ℝ) (w : wedgeGrid h → ℝ) :
    scatterHit h z w ↔ scatterSideHit h true z w ∨ scatterSideHit h false z w := by
  constructor
  · rintro ⟨i, hi⟩
    rcases le_or_gt 0 (i : ℝ) with hs | hs
    · exact Or.inr ⟨i, hs, hi⟩
    · exact Or.inl ⟨i, neg_nonneg.mpr hs.le, hi⟩
  · rintro (⟨i, _, hi⟩ | ⟨i, _, hi⟩) <;> exact ⟨i, hi⟩

open Classical in
theorem scatterSideHit_iff_firstHit (h : FiniteWedge) (left : Bool) (z : ℝ)
    (w : wedgeGrid h → ℝ) :
    scatterSideHit h left z w ↔ ∃ i : h.sites, scatterFirstHit h left i z w := by
  let S := Finset.univ.filter fun i : h.sites =>
    0 ≤ sideDistance left i ∧ z + gridBrownian (wedgeGrid h) w (scatterSite h i) ≤ h.height i
  constructor
  · rintro ⟨i, hi⟩
    have hS : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    obtain ⟨j, hj, hjmin⟩ := Finset.exists_max_image S (fun j => -(sideDistance left j)) hS
    obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.mp hj).2
    refine ⟨j, h₁, h₂, fun k hk hkj => lt_of_not_ge fun hbar => ?_⟩
    have hmem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, hbar⟩
    linarith [hjmin k hmem]
  · rintro ⟨i, hi, hbar, _⟩
    exact ⟨i, hi, hbar⟩

open Classical in
theorem scatterFirstHit_unique {h : FiniteWedge} {left : Bool} {i j : h.sites} {z : ℝ}
    {w : wedgeGrid h → ℝ} (hi : scatterFirstHit h left i z w)
    (hj : scatterFirstHit h left j z w) : i = j := by
  rcases lt_trichotomy (sideDistance left i) (sideDistance left j) with hij | hij | hij
  · exact (not_lt_of_ge hi.2.1 (hj.2.2 i hi.1 hij)).elim
  · apply Subtype.ext
    cases left
    · exact hij
    · exact neg_injective hij
  · exact (not_lt_of_ge hj.2.1 (hi.2.2 j hj.1 hij)).elim

open Classical in
theorem scatterSideHit_if_eq_sum (h : FiniteWedge) (left : Bool) (z : ℝ)
    (w : wedgeGrid h → ℝ) (b : ℂ) :
    (if scatterSideHit h left z w then b else 0) =
      ∑ i : h.sites, if scatterFirstHit h left i z w then b else 0 := by
  by_cases hh : scatterSideHit h left z w
  · obtain ⟨i, hi⟩ := (scatterSideHit_iff_firstHit h left z w).1 hh
    rw [ite_eq_left hh, Finset.sum_eq_single i, ite_eq_left hi]
    · intro j _ hj
      exact ite_eq_right (fun hj' => hj (scatterFirstHit_unique hj' hi))
    · simp
  · rw [ite_eq_right hh]
    symm
    apply Finset.sum_eq_zero
    intro i _
    exact ite_eq_right (fun hi => hh ((scatterSideHit_iff_firstHit h left z w).2 ⟨i, hi⟩))

open Classical in
/-- The selected increments are exactly the strictly outward coordinates through the site. -/
theorem scatterCell_condition (left : Bool) (x j : ℝ) (hx : 0 ≤ sideDistance left x) :
    (0 < x * j ∧ |j| ≤ |x|) ↔
      (0 < sideDistance left j ∧ sideDistance left j ≤ sideDistance left x) := by
  cases left
  · change 0 ≤ x at hx
    change (0 < x * j ∧ |j| ≤ |x|) ↔ (0 < j ∧ j ≤ x)
    constructor
    · rintro ⟨hp, hl⟩
      have hj := ((mul_pos_iff.mp hp).resolve_right (fun h => hx.not_gt h.1)).2
      exact ⟨hj, by simpa only [abs_of_pos hj, abs_of_nonneg hx] using hl⟩
    · rintro ⟨hj, hjx⟩
      exact ⟨mul_pos (hj.trans_le hjx) hj, by simpa only [abs_of_pos hj, abs_of_nonneg hx]⟩
  · change 0 ≤ -x at hx
    change (0 < x * j ∧ |j| ≤ |x|) ↔ (0 < -j ∧ -j ≤ -x)
    have hx' := neg_nonneg.mp hx
    constructor
    · rintro ⟨hp, hl⟩
      have hj := ((mul_pos_iff.mp hp).resolve_left (fun h => hx'.not_gt h.1)).2
      exact ⟨neg_pos.mpr hj, by simpa only [abs_of_neg hj, abs_of_nonpos hx'] using hl⟩
    · rintro ⟨hj, hjx⟩
      have hj' := neg_pos.mp hj
      exact ⟨mul_pos_of_neg_of_neg (neg_pos.mp (hj.trans_le hjx)) hj',
        by simpa only [abs_of_neg hj', abs_of_nonpos hx']⟩

open Classical in
theorem scatterGridBrownian_congr_prefix {J : Finset ℝ} (left : Bool)
    (i j : J) {w w' : J → ℝ}
    (hj : 0 ≤ sideDistance left j) (hji : sideDistance left j ≤ sideDistance left i)
    (hw : ∀ k : J, 0 < sideDistance left k →
      sideDistance left k ≤ sideDistance left i → w k = w' k) :
    gridBrownian J w j = gridBrownian J w' j := by
  unfold gridBrownian
  simp_rw [scatterCell_condition left _ _ hj]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs with hk
  · exact hw k hk.1 (hk.2.trans hji)
  · rfl

open Classical in
theorem scatterFirstHit_congr_prefix (h : FiniteWedge) (left : Bool)
    (i : h.sites) (z : ℝ) {w w' : wedgeGrid h → ℝ}
    (hw : ∀ k : wedgeGrid h, 0 < sideDistance left k →
      sideDistance left k ≤ sideDistance left i → w k = w' k) :
    scatterFirstHit h left i z w ↔ scatterFirstHit h left i z w' := by
  have he (j : h.sites) (hj : 0 ≤ sideDistance left j)
      (hji : sideDistance left j ≤ sideDistance left i) :
      gridBrownian (wedgeGrid h) w (scatterSite h j) =
        gridBrownian (wedgeGrid h) w' (scatterSite h j) :=
    scatterGridBrownian_congr_prefix left (scatterSite h i) (scatterSite h j) hj hji hw
  constructor <;> intro ⟨hi, hbar, hprior⟩
  · exact ⟨hi, he i hi le_rfl ▸ hbar, fun j hj hji => he j hj hji.le ▸ hprior j hj hji⟩
  · exact ⟨hi, (he i hi le_rfl).symm ▸ hbar, fun j hj hji =>
      (he j hj hji.le).symm ▸ hprior j hj hji⟩

open Classical in
theorem measurableSet_scatterFirstHit {Ω : Type*} [MeasurableSpace Ω] (h : FiniteWedge)
    (left : Bool) (i : h.sites) {z : Ω → ℝ} {w : Ω → wedgeGrid h → ℝ}
    (hz : Measurable z) (hw : Measurable w) :
    MeasurableSet {p | scatterFirstHit h left i (z p) (w p)} := by
  let E (j : h.sites) (p : Ω) := z p + gridBrownian (wedgeGrid h) (w p) (scatterSite h j)
  have hE (j : h.sites) := measurable_scatterGridHeight hz hw (scatterSite h j)
  let A (j : h.sites) : Set Ω := {p | 0 ≤ sideDistance left j →
    sideDistance left j < sideDistance left i → h.height j < E j p}
  have hA (j : h.sites) : MeasurableSet (A j) := by
    by_cases hj : 0 ≤ sideDistance left j ∧ sideDistance left j < sideDistance left i
    · simpa only [A, hj.1, hj.2, true_implies] using
        measurableSet_lt (measurable_const (a := h.height j)) (hE j)
    · have he : A j = univ := by
        ext p
        simp only [A, mem_ofPred_eq, mem_univ, iff_true]
        exact fun h₁ h₂ => (hj ⟨h₁, h₂⟩).elim
      exact he ▸ MeasurableSet.univ
  have he : {p | scatterFirstHit h left i (z p) (w p)} =
      {p | 0 ≤ sideDistance left i} ∩ ({p | E i p ≤ h.height i} ∩ ⋂ j, A j) := by
    ext p
    simp [scatterFirstHit, A, E]
  rw [he]
  exact (measurableSet_le (measurable_const (a := (0 : ℝ)))
    (measurable_const (a := sideDistance left i))).inter
    ((measurableSet_le (hE i) measurable_const).inter (MeasurableSet.iInter hA))

open Classical in
/-- The hit union is the sum of the two half-grid indicators minus their intersection.
If zero is hit, the intersection term removes one copy. -/
theorem scatterHit_inclusion_exclusion (h : FiniteWedge) (z : ℝ) (w : wedgeGrid h → ℝ)
    (f g : ℂ) :
    (if scatterHit h z w then f * g else 0) =
      (if scatterSideHit h true z w then f else 0) * g +
      f * (if scatterSideHit h false z w then g else 0) -
      (if scatterSideHit h true z w then f else 0) *
        (if scatterSideHit h false z w then g else 0) := by
  rw [show scatterHit h z w = (scatterSideHit h true z w ∨ scatterSideHit h false z w) from
    propext (scatterHit_iff_sideHit h z w)]
  by_cases hl : scatterSideHit h true z w <;> by_cases hr : scatterSideHit h false z w <;>
    simp [hl, hr]

end KPZDirectedLandscape.KPZFixedPoint
