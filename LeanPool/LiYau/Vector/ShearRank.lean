/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.PowerShear

/-! # Iterated brackets of polynomial shears -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {κ ι : Type*} [Fintype κ]
local notation "M" => 𝓘(ℝ,κ → ℝ)
local notation "Z" => (κ → ℝ)
local notation "ν" => (volume : Measure (κ → ℝ))
namespace Shear
variable {V : ι → Field 𝓘(ℝ, κ → ℝ) (κ → ℝ)}
  {i j : κ} {r s : ι} {c : ℝ} {k : ℕ}
local notation "e" => Pi.basisFun ℝ κ

theorem derivative (a : V r = axis i) (w : Word ι) (u : Z)
    (h : ∀ x, coordinateWord V w x = u + (c * x i ^ (k + 1)) • e j) (x : Z) :
    coordinateWord V (.bracket (.leaf r) w) x =
      (c * (k+1:ℝ) * x i ^ k) • e j := by
  have g : coordinateWord V (.leaf r) = fun _ => e i := by
    funext y
    change (V r).val y = _
    rw [a]
    rfl
  rw [coordinate_bracket,g,funext h,fderiv_const_apply]
  simp
  simpa using shear_deriv i j c k u x

theorem repeated_val (a : V r = axis i) (w : Word ι)
    (h : ∀ x, coordinateWord V w x = (c * x i ^ k) • e j) (x : Z) :
    coordinateWord V (repeated r w k) x = (c * k.factorial) • e j := by
  induction k generalizing w c with
  | zero => simp [repeated,h]
  | succ k ih =>
    rw [repeated_succ,ih _ (derivative a w 0 (c:=c) (k:=k) (j:=j) (by simpa using h))]
    simp [Nat.factorial_succ,mul_assoc]

theorem vertical (a : V r = axis i) (u : Z) (l : V s = shear u i j c (k + 1)) (x : Z) :
    coordinateWord V (repeated r (.leaf s) (k+1)) x =
      (c * (k+1).factorial) • e j := by
  have h (y : Z) : coordinateWord V (.leaf s) y = u + (c * y i ^ (k+1)) • e j := by
    change (V s).val y = _
    rw [l]
    rfl
  have g := derivative a _ u h
  have q (z : Z) : coordinateWord V (.bracket (.leaf r) (.leaf s)) z =
      ((c * (k+1:ℝ)) * z i ^ k) • e j := by rw [g,mul_assoc]
  rw [repeated_succ,repeated_val a _ q]
  simp [Nat.factorial_succ,mul_assoc]

end Shear

end
end LiYau.VectorForm
