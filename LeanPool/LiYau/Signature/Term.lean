/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Signature.Iterate

/-! # Differentiating a homogeneous term removes one letter -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Signature
noncomputable section
open VectorForm
variable {ι : Type*} [Fintype ι] {N k : ℕ}

local notation "Z" => (Axis ι N → ℝ)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {U : ι → VectorForm.Field 𝓘(ℝ, E) E} {V : ι → VectorForm.Field 𝓘(ℝ, F) F}
  {φ : E → Axis ι N → ℝ}

variable {f : F → F} {y : F}

omit [FiniteDimensional ℝ E] in
theorem term_derivative (V : ι → VectorForm.Field 𝓘(ℝ, F) F)
    (h : ScaledMap U fields φ 1) (l : k < N) (f : F → F) (i : ι) (y : F) (x : E) :
    fderiv ℝ (term V φ f (k+1) y) x ((U i).val x) =
      term V φ (along V i f) k y x := by
  classical
  let R (w : Fin (k+1) → ι) := read N w ∘ φ
  have d (w) : DifferentiableAt ℝ (R w) x :=
    ((smooth_read _ w).comp h.smooth.contDiff).differentiable (by simp) x
  have e (w) := (d w).hasFDerivAt.smul_const (iterate V w f y)
  let direction : E := (U i).val x
  have coefficient (w : Fin (k + 1) → ι) :
      fderiv ℝ (R w) x direction = if w 0 = i then read N (Fin.tail w) (φ x) else 0 :=
    read_derivative h w l i x
  change fderiv ℝ (fun z => ∑ w, R w z • iterate V w f y) x direction = _
  rw [fderiv_fun_sum (fun w _ => (e w).differentiableAt)]
  simp only [fun w => (e w).fderiv, sum_apply, ContinuousLinearMap.smulRight_apply, coefficient]
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => ι)).sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
  unfold term
  apply Finset.sum_congr rfl
  intro w _
  change (∑ j : ι, (if Fin.cons (α:=fun _ : Fin (k+1) => ι) j w 0 = i then
    read N (Fin.tail (Fin.cons (α:=fun _ : Fin (k+1) => ι) j w)) (φ x) else 0)
      • iterate V (Fin.cons (α:=fun _ : Fin (k+1) => ι) j w) f y) = _
  simp [iterate,ite_smul]

end
end LiYau.Signature
