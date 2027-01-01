/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.FreePolynomial

/-! # A projection to affine systems with vanishing products -/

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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : ι → Field 𝓘(ℝ, E) E} {L : ι → E →L[ℝ] E}

/-- Evaluation of a horizontal field at the base point. -/
def value (V : ι → Field 𝓘(ℝ, E) E) (y : E) (i : ι) : E := (V i).val y

/-- The projection from the free step-two model given by its first- and second-degree terms. -/
def project (V : ι → Field 𝓘(ℝ, E) E) (L : ι → E →L[ℝ] E) (y : E) (a : ℝ) (x : X) :=
  y + a • first (value V y) x + a^2 • second (fun i j => L j (value V y i)) x

theorem project_zero (y : E) (a : ℝ) : project V L y a 0 = y := by
  simp [project,first,second,moment]

theorem project_frame (y : E) (a : ℝ) (k : ι) (x : X) :
    fderiv ℝ (project V L y a) x (frame k x) =
      a • value V y k + a^2 • first (fun i => L k (value V y i)) x := by
  have g := (smooth_first (value V y)).differentiable (by simp) x
  have h := (smooth_second (fun i j => L j (value V y i))).differentiable (by simp) x
  unfold project
  rw [fderiv_fun_add (by fun_prop) (by fun_prop),fderiv_const_add,
    fderiv_fun_const_smul g,fderiv_fun_const_smul h]
  simp [first_frame,second_frame]

theorem scaled (b : ∀ i x y, value V (x + y) i = value V x i + L i y)
    (n : ∀ i j x, L i (L j x) = 0) (y : E) (a : ℝ) :
    ScaledMap fields V (project V L y a) a := by
  have c := smooth_first (value V y)
  have g := smooth_second (fun i j => L j (value V y i))
  refine ⟨ContDiff.contMDiff (by unfold project; fun_prop),fun k x => ?_⟩
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ (project V L y a) x (frame k x) = a • value V (project V L y a x) k
  rw [project_frame]
  simp [project,b,first,second,n,smul_add,smul_smul,sq]

theorem models (b : ∀ i x y, value V (x + y) i = value V x i + L i y)
    (n : ∀ i j x, L i (L j x) = 0) (y : E) (a : ℝ) (_ : 0 < a) :
    ∃ φ : X → E, ScaledMap fields V φ a ∧ φ 0 = y :=
  ⟨_,scaled b n y a,project_zero y a⟩

end FreeTwo

end
end LiYau.VectorForm
