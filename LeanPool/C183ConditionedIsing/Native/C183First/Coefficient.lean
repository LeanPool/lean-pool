/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183First.Boundary

/-! The actual native one-label logarithmic coefficient is matched,
without overcounting, to the exact B113 support formula. -/

@[expose] public section

namespace C183First
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183Cold C183Walls C183Skeleton C183Compat C183Color C183Dipole C183X in
open C183Screened C183LogLaw C183Gradient in
theorem actual_elementary_shape_exists {P : Finset (Point L)} (h : P ∈ elementaryShapes L) :
    ∃ k : PocketShape,∃ x : Point L,shapeSites k x=P := by
  rcases mem_union.mp h with h|h
  · rcases mem_union.mp h with h|h
    · obtain ⟨x,_,e⟩ := mem_image.mp h
      exact ⟨.single,x,e⟩
    · obtain ⟨x,_,e⟩ := mem_image.mp h
      exact ⟨.east,x,e⟩
  · obtain ⟨x,_,e⟩ := mem_image.mp h
    exact ⟨.north,x,e⟩

open Classical Finset C183Cold C183Walls C183Skeleton C183Compat C183Color C183Dipole C183X in
open C183Screened C183LogLaw C183Gradient in
/-- The canonical short pocket grids with at most seven cut bonds. -/
abbrev ActualSmallPockets {R : ℕ} (r : R ≤ L) :=
  {u : {z : Grid L // canonicalShort r z} // (gridCuts u.val).card≤7}

open Classical Finset C183Cold C183Walls C183Skeleton C183Compat C183Color C183Dipole C183X in
open C183Screened C183LogLaw C183Gradient in
/-- The bijection between small canonical pocket grids and elementary site sets. -/
def actualSmallPocketEquiv {R : ℕ} (r : R ≤ L) (hR : 6 < R) (L3 : 3 ≤ L) :
    ActualSmallPockets r ≃ ↥(elementaryShapes L) where
  toFun u := ⟨physicalPocketSites u.val.val,
    actual_pocket_classification_below_eight L3 u.val.property u.property⟩
  invFun p :=
    ⟨⟨pocketGridOf p.val,by
      obtain ⟨k,x,eq⟩ := actual_elementary_shape_exists p.property
      rw [←eq]
      exact native_elementary_grid_is_canonical r k
        (by cases k <;> simp_all [shapeSize]; omega) L3 x⟩,by
      change (gridCuts (pocketGridOf p.val)).card≤7
      obtain ⟨k,x,eq⟩ := actual_elementary_shape_exists p.property
      rw [←eq,actual_shape_perimeter L3]
      cases k <;> decide⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    exact actual_physical_pocket_grid_roundtrip _
  right_inv x := Subtype.ext (actual_physical_pocket_sites_roundtrip _)

open Classical Finset C183Cold C183Walls C183Skeleton C183Compat C183Color C183Dipole C183X in
open C183Screened C183LogLaw C183Gradient in
theorem native_short_below_eight_exact_inventory {R : ℕ} (r : R ≤ L) (hR : 6 < R) (L3 : 3 ≤ L)
    (u : Grid L) :
    (canonicalShort r u ∧ (gridCuts u).card<8) ↔
      ∃ k : PocketShape,∃ x : Point L,
        u=pocketGridOf (shapeSites k x) ∧ (gridCuts u).card=shapeSize k := by
  constructor
  · rintro ⟨cu,c8⟩
    obtain ⟨k,x,eq⟩ := actual_elementary_shape_exists
      (actual_pocket_classification_below_eight L3 cu (by omega))
    have ue : u=pocketGridOf (shapeSites k x) := by
      rw [eq,actual_physical_pocket_grid_roundtrip]
    exact ⟨k,x,ue,ue ▸ actual_shape_perimeter L3 k x⟩
  · rintro ⟨k,x,rfl,he⟩
    have ss : shapeSize k≤6 := by cases k <;> decide
    exact ⟨native_elementary_grid_is_canonical r k (ss.trans_lt hR) L3 x,by omega⟩

open Classical Finset C183Cold C183Walls C183Skeleton C183Compat C183Color C183Dipole C183X in
open C183Screened C183LogLaw C183Gradient in
/-- The signed first-order logarithmic contribution of one pocket grid. -/
def actualOneOccurrenceTerm (β J t : ℝ) (a : Mark L) (u : Grid L) : ℝ :=
  -2*Real.exp (-2*β*J*((gridCuts u).card:ℝ))*Real.sinh (pocketTheta β t a u)

open Classical Finset C183Cold C183Walls C183Skeleton C183Compat C183Color C183Dipole C183X in
open C183Screened C183LogLaw C183Gradient in
theorem native_physical_pocket_theta (β t : ℝ) (a : Mark L) (u : Grid L) :
    pocketTheta β t a u=2*β*(∑ x∈physicalPocketSites u,physicalField t a x.1 x.2) := by
  unfold pocketTheta gridCuts
  rw [mul_assoc,←cut_field_exact,actual_physical_pocket_gridspin_support u,support_interaction]
  change β*(-2*(-1:ℝ)*(∑ x∈physicalPocketSites u,physicalField t a x.1 x.2))=_
  ring

open Classical Finset C183Cold C183Walls C183Skeleton C183Compat C183Color C183Dipole C183X in
open C183Screened C183LogLaw C183Gradient in
theorem actual_one_occurrence_is_native_support_contrast (β J t : ℝ) (a : Mark L) (u : Grid L) :
    actualOneOccurrenceTerm β J t a u=supportContrast β J t a (physicalPocketSites u) := by
  rw [actualOneOccurrenceTerm,native_physical_pocket_theta,
    actual_physical_pocket_perimeter_from_internal,
    support_contrast_exact]

open Classical Finset C183Cold C183Walls C183Skeleton C183Compat C183Color C183Dipole C183X in
open C183Screened C183LogLaw C183Gradient in
theorem actual_low_one_occurrence_quantum {R : ℕ} (r : R ≤ L) (hR : 6 < R) (L3 : 3 ≤ L)
    (β J t : ℝ) (a : Mark L) :
    (∑ u : ActualSmallPockets r,actualOneOccurrenceTerm β J t a u.val.val)=
      quantum β J t*verticalCurrent a := by
  let e := actualSmallPocketEquiv r hR L3
  calc
    _=∑ p : ↥(elementaryShapes L),supportContrast β J t a p.val := by
      simp_rw [actual_one_occurrence_is_native_support_contrast]
      exact e.sum_comp (fun p=>supportContrast β J t a p.val)
    _=∑ p∈elementaryShapes L,supportContrast β J t a p := by
      symm
      exact Finset.sum_subtype _ (fun _=>Iff.rfl) _
    _=quantum β J t*verticalCurrent a := by
      rw [←small_atom_sum L3 β J t a]
      apply sum_congr rfl
      intro p hp
      obtain ⟨k,x,rfl⟩ := actual_elementary_shape_exists hp
      have hs : (shapeSites k x).card≤2 := by
        cases k
        · simp [shapeSites]
        · exact (card_insert_le _ _).trans (by simp)
        · exact (card_insert_le _ _).trans (by simp)
      rw [ite_eq_left hs]

open Classical Finset C183Cold C183Walls C183Skeleton C183Compat C183Color C183Dipole C183X in
open C183Screened C183LogLaw C183Gradient in
/-- The sum of first-order pocket contributions with at least eight cut bonds. -/
def actualHighOneOccurrence (β J t : ℝ) (a : Mark L) {R : ℕ} (r : R ≤ L) : ℝ :=
  ∑ u : {z : Grid L // canonicalShort r z},
    if 8≤(gridCuts u.val).card then actualOneOccurrenceTerm β J t a u.val else 0

open Classical Finset C183Cold C183Walls C183Skeleton C183Compat C183Color C183Dipole C183X in
open C183Screened C183LogLaw C183Gradient in
theorem exact_original_first_occurrence_decomposition {R : ℕ} (r : R ≤ L) (hR : 6 < R) (L3 : 3 ≤ L)
    (β J t : ℝ) (a : Site L → Bool) :
    nativeFirstOccurrenceContrast β J t r a =
      quantum β J t*verticalCurrent (curryMarks a)+actualHighOneOccurrence β J t
        (curryMarks a) r := by
  rw [exact_one_occurrence_is_original_physical_flux,←actual_low_one_occurrence_quantum r hR L3]
  unfold actualHighOneOccurrence
  let P (u : {z : Grid L // canonicalShort r z}) := (gridCuts u.val).card≤7
  have e : (∑ u : ActualSmallPockets r,actualOneOccurrenceTerm β J t (curryMarks a) u.val.val)=
      ∑ u∈(univ.filter P),actualOneOccurrenceTerm β J t (curryMarks a) u.val := by
    exact (Finset.sum_subtype _ (fun u=>by simp [P])
      (fun u : {z : Grid L // canonicalShort r z}=>
        actualOneOccurrenceTerm β J t (curryMarks a) u.val)).symm
  rw [e,Finset.sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro u _
  change actualOneOccurrenceTerm β J t (curryMarks a) u.val = _
  by_cases h : (gridCuts u.val).card≤7
  · have h8 : ¬8≤(gridCuts u.val).card := by omega
    simp [h,h8]
  · have h8 : 8≤(gridCuts u.val).card := by omega
    simp [h,h8]

end
end C183First
