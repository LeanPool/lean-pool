/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Local.Distance
public import LeanPool.C183ConditionedIsing.Native.C183Gradient.Influence

/-! The physical wrapped radius and the inverse-gradient folded square
radius are actually the same integer geometry on the same torus. -/

@[expose] public section

namespace C183Screened
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183Cold C183Reach C183Local C183Gradient in
theorem folded_integer_representative_bound (j : ℤ) :
    gapIndex (j:ZMod L)≤j.natAbs := by
  cases j with
  | ofNat n =>
    change gapIndex (((n:ℕ):ℤ):ZMod L)≤n
    rw [Int.cast_natCast]
    exact (min_le_left _ _).trans (by rw [ZMod.val_natCast]; exact Nat.mod_le _ _)
  | negSucc n =>
    have a : ((Int.negSucc n:ℤ):ZMod L)=-((n+1:ℕ):ZMod L) := by simp
    rw [a]
    let z := ((n+1:ℕ):ZMod L)
    have h : z.val≤n+1 := by unfold z; rw [ZMod.val_natCast]; exact Nat.mod_le _ _
    change gapIndex (-z)≤n+1
    by_cases hz : z=0
    · rw [hz,neg_zero,(gap_eq_zero (L:=L) (0:ZMod L)).2 rfl]
      exact Nat.zero_le _
    let _ : NeZero z := ⟨hz⟩
    have hval : L-(-z).val=z.val := by
      rw [ZMod.val_neg_of_ne_zero]
      have zL := ZMod.val_lt z
      omega
    exact (min_le_right _ _).trans (hval.le.trans h)

open Classical Finset C183Cold C183Reach C183Local C183Gradient in
theorem folded_exact_signed_representative (z : ZMod L) :
    ∃ j : ℤ,(j:ZMod L)=z ∧ j.natAbs=gapIndex z := by
  by_cases le : z.val≤L-z.val
  · refine ⟨(z.val:ℤ),(by rw [Int.cast_natCast,ZMod.natCast_zmod_val]),?_⟩
    change z.val=gapIndex z
    exact (min_eq_left le).symm
  · have hz : z.val≤L := (ZMod.val_lt z).le
    refine ⟨-(L-z.val:ℕ),?_,?_⟩
    · rw [Int.cast_neg,Int.cast_natCast,Nat.cast_sub hz,ZMod.natCast_self,ZMod.natCast_zmod_val]
      ring
    · simp [gapIndex,min_eq_right (le_of_not_ge le)]

open Classical Finset C183Cold C183Reach C183Local C183Gradient in
theorem native_axis_shift_iff_folded (u v : ZMod L) (n : ℕ) :
    axisShift n u v↔gapIndex (v-u)≤n := by
  constructor
  · rintro ⟨j,hj,e⟩
    have d : v-u=(j:ZMod L) := by rw [e]; abel
    rw [d]
    exact (folded_integer_representative_bound j).trans hj
  · intro h
    obtain ⟨j,e,r⟩ := folded_exact_signed_representative (v-u)
    exact ⟨j,r ▸ h,by rw [e]; abel⟩

open Classical Finset C183Cold C183Reach C183Local C183Gradient in
theorem exact_native_square_distance_is_folded_ring (x y : Point L) :
    nativeSquareDistance x y=ringIndex (y-x) := by
  have iff (n : ℕ) : squareShift n x y↔ringIndex (y-x)≤n := by
    change (axisShift n x.1 y.1 ∧ axisShift n x.2 y.2)↔
      max (gapIndex (y.1-x.1)) (gapIndex (y.2-x.2))≤n
    rw [max_le_iff,native_axis_shift_iff_folded,native_axis_shift_iff_folded]
  apply le_antisymm
  · exact (native_square_radius_iff _ _ _).mp ((iff _).mpr le_rfl)
  · exact (iff _).mp ((native_square_radius_iff _ _ _).mpr le_rfl)

open Classical Finset C183Cold C183Reach C183Local C183Gradient in
theorem native_spatial_exponential_bounded_by_folded_product {A : ℝ} (A0 : 0 ≤ A)
    (x i : Point L) :
    A*Real.exp (-(nativeSquareDistance x i:ℝ)/14)≤torusEnvelope A (1/28) (x-i) := by
  unfold torusEnvelope
  apply mul_le_mul_of_nonneg_left _ A0
  apply Real.exp_le_exp.mpr
  rw [native_distance_symm x i,exact_native_square_distance_is_folded_ring]
  let v := x-i
  have first : gapIndex v.1≤ringIndex v := le_max_left _ _
  have second : gapIndex v.2≤ringIndex v := le_max_right _ _
  have a : (gapIndex v.1:ℝ)≤(ringIndex v:ℝ) := by exact_mod_cast first
  have b : (gapIndex v.2:ℝ)≤(ringIndex v:ℝ) := by exact_mod_cast second
  change -(ringIndex v:ℝ)/14 ≤ -(1/28:ℝ)*((gapIndex v.1:ℝ)+(gapIndex v.2:ℝ))
  linarith

end
end C183Screened
