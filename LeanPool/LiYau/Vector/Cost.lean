/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import LeanPool.LiYau.Vector.Graph

/-! # Quadratic penalties in smooth coordinates -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable {y z : X} {r : ℝ} {a : ι → ℝ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {φ : X → F}

/-- The squared Euclidean distance between the images of two points. -/
def cost (φ : X → F) (x y : X) := ‖φ x - φ y‖^2

/-- The differential of the observation applied to the indicated vector field. -/
def push (φ : X → F) (v : Field I X) (x : X) := mvfderiv I φ x (v.val x)

theorem push_smooth (c : CMDiff ∞ φ) (v : Field I X) : CMDiff ∞ (push φ v) :=
  c.mvfderiv v.property (by simp)

omit [MetricSpace X] [InnerProductSpace ℝ F] in
theorem cost_comm (φ : X → F) (x y : X) : cost φ x y = cost φ y x := by
  rw [cost,cost,norm_sub_rev]

omit [InnerProductSpace ℝ F] in
theorem cost_cont (c : Continuous φ) : Continuous (Function.uncurry (cost φ)) :=
  ((c.comp continuous_fst).sub (c.comp continuous_snd)).norm.pow 2

omit [IsManifold I ∞ X] in
theorem cost_smooth (c : CMDiff ∞ φ) (y : X) : CMDiff ∞ (fun x => cost φ x y) :=
  (contDiff_norm_sq ℝ (E:=F)).contMDiff.comp (c.sub contMDiff_const)

theorem cost_diff (c : CMDiff ∞ φ) (v : Field I X) (x y : X) :
    horizontal v (fun z => cost φ z y) x = 2 * inner ℝ (φ x - φ y) (push φ v x) := by
  let g : X → F := φ - fun _ => φ y
  have b : CMDiff ∞ g := c.sub contMDiff_const
  have t : ContDiff ℝ ∞ (fun z : F => ‖z‖^2) := contDiff_norm_sq ℝ
  change mvfderiv I ((fun z : F => ‖z‖^2) ∘ g) x (v.val x) = _
  rw [mvfderiv_comp_apply x ((t.contMDiff _).mdifferentiableAt (by simp))
    ((b x).mdifferentiableAt (by simp)),mvfderiv_eq_fderiv,fderiv_norm_sq_apply]
  have e : mfderiv I 𝓘(ℝ,F) g x (v.val x) = push φ v x := by
    change mvfderiv I g x (v.val x) = _
    unfold g
    rw [mvfderiv_sub ((c x).mdifferentiableAt (by simp)) mdifferentiableAt_const,
      mvfderiv_const,sub_zero]
    rfl
  rw [e]
  change (2:ℕ) • inner ℝ (φ x - φ y) (push φ v x) = _
  rw [two_smul,two_mul]

theorem cost_error (c : CMDiff ∞ φ) (v : Field I X) {L : ℝ}
    (l : ‖push φ v x - push φ v y‖ ≤ L * ‖φ x - φ y‖) :
    |horizontal v (fun z => cost φ z y) x + horizontal v (fun z => cost φ z x) y|
      ≤ 2 * L * cost φ x y := by
  rw [cost_diff c,cost_diff c,← neg_sub (φ x) (φ y),inner_neg_left,
    ← mul_add,← sub_eq_add_neg,← inner_sub_right,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have p := (abs_real_inner_le_norm (φ x - φ y) (push φ v x - push φ v y)).trans
    (mul_le_mul_of_nonneg_left l (norm_nonneg _))
  unfold cost
  nlinarith

end VectorForm
end
end LiYau
