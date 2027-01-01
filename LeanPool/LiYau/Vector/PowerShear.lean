/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.WeightedTwo

/-! # Coordinate shear fields and the polynomial bracket identity -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {κ ι : Type*} [Fintype κ] [Fintype ι]
local notation "M" => 𝓘(ℝ,κ → ℝ)
local notation "Z" => (κ → ℝ)
local notation "ν" => (volume : Measure (κ → ℝ))
namespace Shear
variable [DecidableEq κ] {V : ι → Field 𝓘(ℝ, κ → ℝ) (κ → ℝ)}
  {i j : κ} {r s : ι} {c : ℝ} {k : ℕ}
local notation "e" => Pi.basisFun ℝ κ

/-- The constant coordinate vector field along axis `i`. -/
def axis (i : κ) : Field M Z :=
  ⟨fun _ => e i,contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const⟩

/-- A constant field with a power of coordinate `i` added in direction `j`. -/
def shear (u : Z) (i j : κ) (c : ℝ) (k : ℕ) : Field M Z :=
  ⟨fun x => u + (c * x i ^ k) • e j,contMDiff_vectorSpace_iff_contDiff.mpr
    (contDiff_const.add ((contDiff_const.mul
      ((contDiff_apply ℝ (fun _ : κ => ℝ) i).pow k)).smul contDiff_const))⟩

omit [DecidableEq κ] in
theorem axis_val (i : κ) (x : Z) :
    (axis i).val x = e i := rfl

omit [DecidableEq κ] [Fintype κ] in
theorem shear_deriv [Finite κ] (i j : κ) (c : ℝ) (k : ℕ) (u x : Z) :
    let _ := Fintype.ofFinite κ
    fderiv ℝ (fun y : Z => u + (c * y i ^ (k+1)) • e j) x (e i) =
      (c * (k+1:ℝ) * x i ^ k) • e j := by
  let _ := Fintype.ofFinite κ
  let L : Z →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have g := (((L.hasFDerivAt (x:=x)).pow (k+1)).const_mul c).smul_const (e j)
  have h := g.const_add u
  change fderiv ℝ (fun y => u + (c * L y ^ (k+1)) • e j) x (e i) = _
  rw [h.fderiv]
  classical
  simp [L,Pi.basisFun_apply]
  ring_nf

/-- The iterated bracket of the word with the fixed generator on the left. -/
def repeated (r : ι) (w : Word ι) : ℕ → Word ι
  | 0 => w
  | n+1 => .bracket (.leaf r) (repeated r w n)

omit [Fintype ι] [DecidableEq κ] in
theorem repeated_succ (r : ι) (w : Word ι) (n : ℕ) :
    repeated r w (n+1) = repeated r (.bracket (.leaf r) w) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [repeated,ih,← repeated]

end Shear

end
end LiYau.VectorForm
