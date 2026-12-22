/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.FreeRank

/-! # Second moments of the free step-two system -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
namespace FreeTwo
variable {ι : Type*} [LinearOrder ι] [Fintype ι]
local notation "D" => Axis ι
local notation "X" => (Axis ι → ℝ)
local notation "J" => 𝓘(ℝ,Axis ι → ℝ)

/-- Projection onto a degree-one coordinate of the free step-two model. -/
def coord (i : ι) : X →L[ℝ] ℝ := ContinuousLinearMap.proj (.inl i)

/-- The oriented bracket coordinate, with reversed sign under exchange of the indices. -/
def signed (i j : ι) : X →L[ℝ] ℝ :=
  if h : i < j then ContinuousLinearMap.proj (.inr ⟨(i,j),h⟩)
  else if g : j < i then -ContinuousLinearMap.proj (.inr ⟨(j,i),g⟩) else 0

omit [Fintype ι] in
theorem signed_frame (i j k : ι) (x : X) :
    signed i j (frame k x) = coord i x * unit k j - coord j x * unit k i := by
  rcases lt_trichotomy i j with h|rfl|h
  · simp [signed,h,frame,area,coord]
  · simp [signed]
  simp [signed,h,h.not_gt,frame,area,coord]

/-- The degree-two moment combining a product of first coordinates with the oriented bracket
coordinate. -/
def moment (i j : ι) (x : X) := (coord i x * coord j x + signed i j x) / 2

omit [Fintype ι] in
theorem smooth_moment [Fintype D] (i j : ι) : ContDiff ℝ ∞ (moment i j) :=
  (((coord i).contDiff.mul (coord j).contDiff).add (signed i j).contDiff).div_const _

omit [Fintype ι] in
theorem moment_frame [Finite D] (i j k : ι) (x : X) :
    let _ := Fintype.ofFinite D
    fderiv ℝ (moment i j) x (frame k x) = coord i x * unit k j := by
  let _ := Fintype.ofFinite D
  unfold moment
  simp only [div_eq_mul_inv]
  rw [fderiv_mul_const (by fun_prop),fderiv_fun_add (by fun_prop) (by fun_prop),
    fderiv_fun_mul (by fun_prop) (by fun_prop),(coord i).hasFDerivAt.fderiv,
    (coord j).hasFDerivAt.fderiv,(signed i j).hasFDerivAt.fderiv]
  simp [signed_frame,show ∀ l, coord l (frame k x) = unit k l from fun _ => rfl]
  ring

end FreeTwo

end
end LiYau.VectorForm
