/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.GradedSolve

/-! # Brackets as triangular bilinear maps in homogeneous coordinates -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {κ ι : Type*} [Fintype κ] [Fintype ι]
local notation "M" => 𝓘(ℝ,κ → ℝ)
local notation "Z" => (κ → ℝ)
local notation "ν" => (volume : Measure (κ → ℝ))
variable {V : ι → Field 𝓘(ℝ, κ → ℝ) (κ → ℝ)} {σ : κ → ℕ}

namespace Graded
variable {m : ℕ} {f : (κ → ℝ) → (κ → ℝ)}
variable {β : Type*} [Fintype β] {w : β → Word ι}
local notation "P" => (β → ℝ)
local notation "J" => 𝓘(ℝ,β → ℝ)

namespace BasisWords
variable (b : BasisWords V w)
include b


omit [Fintype ι] in
theorem twist_scale (d : DegreeOne V (Homeomorph.refl Z) (anisotropic σ))
    (x y : P) (a : ℝ) (p : 0 < a) :
    let G := anisotropic (degrees w) a p
    G (b.twist x y) = b.twist (G x) (G y) := by
  simp only [twist,map_sum,map_smul,b.scale_coeff d,Word.length,pow_add,
    anisotropic_apply,degrees,smul_smul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  ring

omit [Fintype ι] in
theorem twist_zero (x : P) : b.twist x 0 = 0 := by simp [twist]

omit b [Fintype ι] in
theorem field_deriv (V : ι → Field M Z) (w : β → Word ι) (x : P) (z v : Z) :
    fderiv ℝ (field V w x) z v =
      ∑ i, x i • fderiv ℝ (coordinateWord V (w i)) z v := by
  have g (i : β) := (smooth V (w i)).differentiable (by simp) z
  rw [field,Fintype.linearCombination_apply,fderiv_sum (fun i _ => (g i).const_smul _)]
  simp [fun i => fderiv_const_smul (g i) (x i)]

omit [Fintype ι] in
theorem twist_eval (x y : P) (z : Z) :
    field V w (b.twist x y) z =
      fderiv ℝ (field V w x) z (field V w y z) -
      fderiv ℝ (field V w y) z (field V w x z) := by
  conv_lhs => simp only [twist,map_sum,map_smul,b.recover,Finset.sum_apply,Pi.smul_apply,
      coordinate_bracket]
  conv_rhs => simp only [field_deriv,field_apply,map_sum,map_smul,Finset.smul_sum]
  conv_rhs => lhs; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_sub,smul_smul,smul_smul,mul_comm (y k)]

end BasisWords

end Graded

end
end LiYau.VectorForm
