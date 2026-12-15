/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
import Mathlib.Algebra.BigOperators.Field
public import LeanPool.C183ConditionedIsing.Native.C183Screened.Support

/-! Exact decomposition of the actual native anchor into the CP43
finite truncation and its genuine complement on literal rooted labels. -/

@[expose] public section

namespace C183Mixed
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color C183Walls in
open C183Skeleton C183Compat C183Coeff C183Rooted C183Penrose C183Exp C183Screened in
/-- The signed connected coefficient for an atom tuple times the product of its atom weights. -/
def connectedTupleWeight (β J t : ℝ) (a : Mark L)
    {B : Mark L} {R : ℕ} {r : R ≤ L} {n : ℕ} (xs : AtomSequence B r n) : ℝ :=
  nativeConnectedSigned xs*(∏ j,atomWeight β J t a (xs j))

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color C183Walls in
open C183Skeleton C183Compat C183Coeff C183Rooted C183Penrose C183Exp C183Screened in
/-- The sum of the perimeters of the atoms in the tuple. -/
def totalTuplePerimeter {B : Mark L} {R : ℕ} {r : R ≤ L} {n : ℕ}
    (xs : AtomSequence B r n) : ℕ := ∑ j,atomPerimeter (xs j)

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color C183Walls in
open C183Skeleton C183Compat C183Coeff C183Rooted C183Penrose C183Exp C183Screened in
theorem native_sum_by_distinguished_physical_anchor (B : Mark L) {R : ℕ} (r : R ≤ L)
    (x : Point L) (m : ℕ) (f : AtomSequence B r (m + 1) → ℝ) :
    (∑ xs : AtomSequence B r (m+1),if physicalAnchor (xs 0).val.1=x then f xs else 0)=
      ∑ v∈rootsAt B r x,∑ ys : ↥(nonrootIndices m)→Atom B r,
        f (extendLabels (nonrootIndices m) v ys) := by
  let F (xs : AtomSequence B r (m+1)) := if physicalAnchor (xs 0).val.1=x then f xs else 0
  change (∑ xs,F xs)=_
  rw [←(splitDistinguishedLabels m (Atom B r)).sum_comp F,Fintype.sum_prod_type]
  unfold rootsAt
  rw [sum_filter]
  apply sum_congr rfl
  intro v _
  have at0 (ys : ↥(nonrootIndices m)→Atom B r) :
      extendLabels (nonrootIndices m) v ys 0=v := by simp [extendLabels,nonrootIndices]
  change (∑ ys,F (extendLabels (nonrootIndices m) v ys))=
    if physicalAnchor v.val.1=x then ∑ ys,f (extendLabels (nonrootIndices m) v ys) else 0
  by_cases h : physicalAnchor v.val.1=x <;> simp [F,at0,h]

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color C183Walls in
open C183Skeleton C183Compat C183Coeff C183Rooted C183Penrose C183Exp C183Screened in
theorem actual_anchor_charge_all_ordered_labels (β J t : ℝ) (a B : Mark L)
    {R : ℕ} (r : R ≤ L) (x : Point L) (m : ℕ) :
    anchorCharge β J t a B r x m=
      (∑ xs : AtomSequence B r (m+1),if physicalAnchor (xs 0).val.1=x then
        connectedTupleWeight β J t a xs else 0)/(Nat.factorial (m+1):ℝ) := by
  rw [native_sum_by_distinguished_physical_anchor]
  unfold anchorCharge
  rw [sum_div]
  apply sum_congr rfl
  intro v _
  rw [signed_root_charge_literal_full_product]
  rfl

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color C183Walls in
open C183Skeleton C183Compat C183Coeff C183Rooted C183Penrose C183Exp C183Screened in
theorem actual_truncation_all_ordered_labels (β J t : ℝ) (a B : Mark L)
    {R : ℕ} (r : R ≤ L) (x : Point L) (D m : ℕ) :
    nativeTruncatedAnchorCharge β J t a B r x D m=
      (∑ xs : AtomSequence B r (m+1),if physicalAnchor (xs 0).val.1=x ∧
        totalTuplePerimeter xs≤D then connectedTupleWeight β J t a xs else 0)/
        (Nat.factorial (m+1):ℝ) := by
  let P (xs : AtomSequence B r (m+1)) :=
    physicalAnchor (xs 0).val.1=x ∧ totalTuplePerimeter xs≤D ∧ nativeConnectedSigned xs≠0
  let W := connectedTupleWeight (B:=B) (r:=r) (n:=m+1) β J t a
  have e : (∑ y : Subtype P,W y.val)=(∑ y∈(univ : Finset (AtomSequence B r (m+1))).filter P,W y) :=
    (Finset.sum_subtype _ (fun y=>by simp [P]) W).symm
  change (∑ y : Subtype P,W y.val)/_=_
  rw [e,sum_filter]
  congr 1
  apply sum_congr rfl
  intro xs _
  by_cases live : nativeConnectedSigned xs=0
  · simp [W,connectedTupleWeight,live]
  · simp [W,live]

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color C183Walls in
open C183Skeleton C183Compat C183Coeff C183Rooted C183Penrose C183Exp C183Screened in
/-- The factorial-normalized charge of anchored tuples whose total perimeter exceeds `D`. -/
def nativeTailAnchorCharge (β J t : ℝ) (a B : Mark L)
    {R : ℕ} (r : R ≤ L) (x : Point L) (D m : ℕ) : ℝ :=
  (∑ xs : AtomSequence B r (m+1),if physicalAnchor (xs 0).val.1=x ∧
    D<totalTuplePerimeter xs then connectedTupleWeight β J t a xs else 0)/
    (Nat.factorial (m+1):ℝ)

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color C183Walls in
open C183Skeleton C183Compat C183Coeff C183Rooted C183Penrose C183Exp C183Screened in
theorem native_anchor_exact_truncated_plus_tail (β J t : ℝ) (a B : Mark L)
    {R : ℕ} (r : R ≤ L) (x : Point L) (D m : ℕ) :
    anchorCharge β J t a B r x m=
      nativeTruncatedAnchorCharge β J t a B r x D m+nativeTailAnchorCharge β J t a B r x D m := by
  rw [actual_anchor_charge_all_ordered_labels,actual_truncation_all_ordered_labels]
  unfold nativeTailAnchorCharge
  rw [←add_div,←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro xs _
  by_cases h : physicalAnchor (xs 0).val.1=x
  · by_cases p : totalTuplePerimeter xs≤D <;> simp [h,p,Nat.lt_of_not_ge,Nat.not_lt.mpr]
  · simp [h]

open Classical Finset C183Dipole C183Cold C183Reach C183Local C183Color C183Walls in
open C183Skeleton C183Compat C183Coeff C183Rooted C183Penrose C183Exp C183Screened in
theorem native_tail_groups_exact_roots (β J t : ℝ) (a B : Mark L)
    {R : ℕ} (r : R ≤ L) (x : Point L) (D m : ℕ) :
    nativeTailAnchorCharge β J t a B r x D m=
      (∑ v∈rootsAt B r x,∑ ys : ↥(nonrootIndices m)→Atom B r,
        let xs := extendLabels (nonrootIndices m) v ys
        if D<totalTuplePerimeter xs then connectedTupleWeight β J t a xs else 0)/
        (Nat.factorial (m+1):ℝ) := by
  unfold nativeTailAnchorCharge
  let f (xs : AtomSequence B r (m+1)) :=
    if D<totalTuplePerimeter xs then connectedTupleWeight β J t a xs else 0
  rw [←native_sum_by_distinguished_physical_anchor B r x m f]
  congr 1
  apply sum_congr rfl
  intro xs _
  simp [f,ite_and]

end
end C183Mixed
