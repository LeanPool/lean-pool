/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.AdODE

/-! # Left trivialization of the differential of a product -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
namespace Horizontal
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}


variable [I.Boundaryless]
variable [FiniteDimensional ℝ E]

local notation "T" => tangentSpaceCastModel I (1:X)
local notation "𝔤" => GroupLieAlgebra I X
local notation "U" => adLayer V
local notation "κ" => Fin (Module.finrank ℝ E)
namespace Weighted
variable (W : Weights (adLayer V))
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {f₁ f₂ : P → X} {p : P} {A B : P →L[ℝ] E}

omit [Fintype ι] [I.Boundaryless] [FiniteDimensional ℝ E]

/-- Differentiability in left-invariant frame coordinates with the specified linear map. -/
def Body (I : ModelWithCorners ℝ E H) {X : Type*} [MetricSpace X] [ChartedSpace H X]
    [Group X] (f : P → X) (p : P) (A : P →L[ℝ] E) :=
  MDifferentiableAt 𝓘(ℝ, P) I f p ∧ ∀ u : P, mfderiv 𝓘(ℝ,P) I f p u =
    mulInvariantVectorField ((tangentSpaceCastModel I (1:X)).symm (A u)) (f p)

omit [Fintype ι] [I.Boundaryless] [FiniteDimensional ℝ E] [LieGroup I ∞ X] in
/-- The constant map has zero derivative in the left-invariant frame. -/
theorem body_const (p : P) (x : X) : Body I (fun _ => x) p 0 := by
  refine ⟨mdifferentiableAt_const, fun u => ?_⟩
  simp [mfderiv_const, mulInvariantVectorField]
  rfl

theorem leftD (x y : X) : MDifferentiableAt I I (x * ·) y :=
  (contMDiff_mul_left (n:=∞)).contMDiffAt.mdifferentiableAt (by simp)

theorem rightD (x y : X) : MDifferentiableAt I I (· * x) y :=
  (contMDiff_mul_right (n:=∞)).contMDiffAt.mdifferentiableAt (by simp)

theorem frame_left (x y : X) (v : GroupLieAlgebra I X) :
    mfderiv I I (x * ·) y (mulInvariantVectorField v y) =
      mulInvariantVectorField v (x*y) := by
  have j := mfderiv_comp_apply_of_eq (1:X) (leftD (I:=I) x y) (leftD y 1) (mul_one _) v
  rw [show (x * ·) ∘ (y * ·) = (x*y * ·) by ext; simp [mul_assoc]] at j
  exact j.symm

theorem frame_right (x y : X) (w : E) :
    mfderiv I I (· * y) x (mulInvariantVectorField ((T).symm w) x) =
      mulInvariantVectorField ((T).symm (Ad I y⁻¹ w)) (x*y) := by
  have j := mfderiv_comp_apply_of_eq (1:X) (rightD (I:=I) y x) (leftD x 1)
    (mul_one _) ((T).symm w)
  have e : (· * y) ∘ (x * ·) = (x*y * ·) ∘ conjugate y⁻¹ := by
    ext z
    simp [conjugate,mul_assoc]
  have k := mfderiv_comp_apply_of_eq (1:X) (leftD (I:=I) (x*y) 1)
    (((conjugate_diff (I:=I) y⁻¹) 1).mdifferentiableAt one_ne_zero)
    (by simp [conjugate] : conjugate y⁻¹ 1 = 1) ((T).symm w)
  rw [e] at j
  exact j.symm.trans k

theorem Body.mul (h : Body I f₁ p A) (k : Body I f₂ p B) :
    Body I (fun z => f₁ z * f₂ z) p ((Ad I (f₂ p)⁻¹).comp A + B) := by
  have c : MDifferentiableAt (I.prod I) I (fun z : X × X => z.1 * z.2) (f₁ p,f₂ p) :=
    ((contMDiff_fst.mul contMDiff_snd : ContMDiff (I.prod I) I ∞ (fun z : X × X => z.1*z.2))
      _).mdifferentiableAt (by simp)
  have a := h.1.prodMk k.1
  refine ⟨c.comp p a,fun u => ?_⟩
  have i := mfderiv_comp_apply p c a u
  rw [mfderiv_prod_eq_add_comp c,mfderiv_prodMk h.1 k.1] at i
  refine i.trans ?_
  change mfderiv I I (· * f₂ p) (f₁ p) (mfderiv 𝓘(ℝ,P) I f₁ p u) +
    mfderiv I I (f₁ p * ·) (f₂ p) (mfderiv 𝓘(ℝ,P) I f₂ p u) =
    mulInvariantVectorField ((T).symm (Ad I (f₂ p)⁻¹ (A u) + B u)) (f₁ p*f₂ p)
  rw [h.2,k.2,frame_left,frame_right,map_add,mulInvariantVectorField_add]
  rfl

end Weighted
end Horizontal
end
end LiYau
