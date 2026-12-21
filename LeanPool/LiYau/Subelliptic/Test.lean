/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Probability.Distributions.Gaussian.Real
public import LeanPool.LiYau.Vector.Euclidean

/-! # Smooth vector fields acting on a fixed space of compactly supported tests -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Subelliptic
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : TopologicalSpace.Compacts E}
local notation "D" => 𝓓_{K}(E, ℝ)

/-- A smooth Euclidean vector field. -/
abbrev VF (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  {V : E → E // ContDiff ℝ ∞ V}
/-- A smooth real coefficient on the ambient Euclidean space. -/
abbrev Coeff (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  {a : E → ℝ // ContDiff ℝ ∞ a}

/-- Differentiate a test function along a smooth vector field. -/
def diff (V : VF E) : D →ₗ[ℝ] D where
  toFun f := ⟨fun x => fderiv ℝ f x (V.val x),
    (f.contDiff.fderiv_right (by simp)).clm_apply V.property,by
      intro x i
      have t : x ∉ Function.support (fderiv ℝ f) :=
        mt (fun j => f.tsupport_subset (support_fderiv_subset ℝ j)) i
      simp [Function.notMem_support.mp t]⟩
  map_add' f g := by
    ext x
    change fderiv ℝ (f + g : E → ℝ) x _ = _ + _
    rw [fderiv_add (f.contDiff.differentiable (by simp) x) (g.contDiff.differentiable (by simp) x)]
    rfl
  map_smul' c f := by
    ext x
    change fderiv ℝ (c • (f : E → ℝ)) x _ = c • _
    rw [fderiv_const_smul (f.contDiff.differentiable (by simp) x)]
    rfl

/-- Multiply a test function by a smooth coefficient. -/
def mul (a : Coeff E) : D →ₗ[ℝ] D where
  toFun f := ⟨fun x => a.val x * f x,a.property.mul f.contDiff,by
    intro x i
    simp [f.zero_on_compl i]⟩
  map_add' f g := by ext x; exact mul_add _ _ _
  map_smul' c f := by ext x; exact mul_left_comm _ _ _

theorem diff_apply (V : VF E) (f : D) (x : E) :
    diff V f x = fderiv ℝ f x (V.val x) := rfl
theorem mul_apply (a : Coeff E) (f : D) (x : E) : mul a f x = a.val x * f x := rfl

open VectorField
/-- The Lie bracket of two smooth vector fields. -/
def bracket (V W : VF E) : VF E :=
  ⟨lieBracket ℝ V.val W.val,V.property.lieBracket_vectorField W.property (by simp)⟩

theorem comm (V W : VF E) (f : D) :
    diff (bracket V W) f = diff V (diff W f) - diff W (diff V f) := by
  ext x
  exact fderiv_apply_lieBracket f.contDiff.contDiffAt (by simp)
    (V.property.differentiable (by simp) x) (W.property.differentiable (by simp) x)

end
end LiYau.Subelliptic
