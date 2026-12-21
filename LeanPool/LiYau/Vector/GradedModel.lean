/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.GradedInverse

/-! # Homogeneity of the lifted fields in exponential coordinates -/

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
variable (d : DegreeOne V (Homeomorph.refl (κ → ℝ)) (anisotropic σ))
include d


omit d [Fintype ι] in
theorem twist_smul (x h : P) (a : ℝ) : b.twist x (a • h) = a • b.twist x h := by
  simp only [twist,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_left_comm]

omit [Fintype ι] in
theorem change_smul (x h : P) (a t : ℝ) :
    b.change x (a • h) t = a • b.change x h t := by
  have e : b.change x (a • h) = fun t => a • b.change x h t := by
    refine triangular_unique (fun _ => b.velocity_triangular d x (a • h)) (b.change_deriv d _ _)
      ?_ ?_
    · intro s
      have g := (b.change_deriv d x h s).const_smul a
      rw [smul_add,← b.twist_smul] at g
      exact g
    simp [b.change_zero d]
  exact congrFun e t

/-- The model field for a generator in the coordinates of the chosen word basis. -/
def model (b : BasisWords V w) (i : ι) : Field J P :=
  ⟨fun x => b.inverse x (b.coeff (.leaf i)),
    contMDiff_vectorSpace_iff_contDiff.mpr (b.inverse_smooth _)⟩

omit [Fintype ι] in
theorem scales (a : ℝ) (p : 0 < a) :
    Scales b.model (anisotropic (degrees w) a p) a := by
  let G := anisotropic (degrees w) a p
  refine ⟨G.contDiff.contMDiff,fun i x => ?_⟩
  rw [mfderiv_eq_fderiv,G.hasFDerivAt.fderiv]
  change G (b.inverse x (b.coeff (.leaf i))) = a • b.inverse (G x) (b.coeff (.leaf i))
  apply b.unique d (G x)
  rw [b.change_smul d,b.right d,← show G (b.change x _ 1) = _ from b.change_scale d x _ a p 1,
    b.right d]
  simpa only [Word.length,pow_one] using b.scale_coeff d (.leaf i) a p

omit [Fintype ι] in
theorem degree : DegreeOne b.model (Homeomorph.refl P) (anisotropic (degrees w)) := by
  intro a p i f c x
  exact (b.scales d a p).first i (c _)

end BasisWords

end Graded

end
end LiYau.VectorForm
