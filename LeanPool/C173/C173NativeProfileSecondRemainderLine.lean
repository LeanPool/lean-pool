/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Second nonlinear Taylor remainder along an exact affine segment -/
@[expose] public section
noncomputable section
open Set
namespace C173.Call47

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Quantitative remainder around an actual center, bounded by the
directional Hessian on the segment. This is the appropriate unweighted
mean-value bound when the pure spring–spring Hessian vanishes and the
other physical displacements are of strictly higher grade. -/
theorem nativeProfile_linear_remainder_of_directional_hessian
    (f : E → F) (D : E → E →L[ℝ] F) (H : E → E →L[ℝ] (E →L[ℝ] F))
    (x d : E) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt f (D (x + t • d)) (x + t • d))
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt D (H (x + t • d)) (x + t • d))
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ‖H (x + t • d) d d‖ ≤ C) :
    ‖f (x+d)-f x-D x d‖ ≤ C := by
  let l (t : ℝ) := x+t • d
  let f₁ (t : ℝ) := D (l t) d
  let r (t : ℝ) := f (l t)-f x-t • D x d
  have hl (t : ℝ) : HasDerivAt l d t := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const d).const_add x
  have hD₁ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt f₁ (H (l t) d d) t :=
    (ContinuousLinearMap.apply ℝ F d).hasFDerivAt.comp_hasDerivAt t
      ((hD t ht).comp_hasDerivAt t (hl t))
  have hE (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖f₁ t-D x d‖ ≤ C := by
    have ht' : t ∈ Icc (0:ℝ) 1 := ht
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s hs ↦ (hD₁ s hs).hasDerivWithinAt)
      (fun s hs ↦ hH s ⟨hs.1,hs.2.le⟩) t ht'
    have h0 : f₁ 0 = D x d := by simp [f₁,l]
    rw [h0,sub_zero] at h
    exact h.trans (mul_le_of_le_one_right hC ht.2)
  have hR (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt r (f₁ t-D x d) (Icc 0 1) t := by
    have hh : HasDerivAt (fun s : ℝ ↦ s • D x d) (D x d) t := by
      simpa only [id_eq,one_smul] using (hasDerivAt_id t).smul_const (D x d)
    exact ((((hf t ht).comp_hasDerivAt t (hl t)).sub_const (f x)).sub hh).hasDerivWithinAt
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' hR
    (fun t ht ↦ hE t ⟨ht.1,ht.2.le⟩)
  simpa only [r,l,zero_smul,one_smul,add_zero,sub_self,sub_zero] using h

end C173.Call47
