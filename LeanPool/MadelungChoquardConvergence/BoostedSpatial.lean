/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMadelungDerivation. -/
module
public import LeanPool.MadelungChoquardConvergence.BoostedRays

/-! # Spatial consistency for the complex moving envelope -/

@[expose] public section

namespace C19Madelung

open Complex Set LeanDirac C19SchrodingerPoisson C19Core.CoarseGraining Stage1Native.SharedAction
noncomputable section

theorem boostedMatter_space_smooth (A : MacroPoint → ℝ) (hA : ContDiff ℝ 4 A)
    (freq k τ : ℝ) : ContDiff ℝ 4 (boostedMatter A freq k τ) := by
  have hangle : ContDiff ℝ 4 (boostAngle freq k τ) := by
    unfold boostAngle
    have hcoord : ContDiff ℝ 4 (fun x : MacroPoint => x 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).contDiff
    fun_prop
  have htrans : ContDiff ℝ 4 (fun x : MacroPoint => x - τ • boostVelocity k) := by fun_prop
  exact ((ofRealCLM.contDiff.comp hangle).mul contDiff_const).cexp.mul
    (ofRealCLM.contDiff.comp (hA.comp htrans))

private theorem real_ray_trace (f : MacroPoint → ℝ) (hf : ContDiff ℝ 4 f)
    (x : MacroPoint) :
    (∑ d : C19Neighbor, c19Weight d * iteratedDeriv 2 (spatialLine f x d) 0) =
      12 * continuumLap f x := by
  simp_rw [spatialLine_curvature f x _ (hf.of_le (by norm_num))]
  exact curvature_sum (macroHessian f x)

private theorem scaled_stencil_re_im (mesh : ℝ) (f : MacroPoint → ℂ) (i : CubicSite) :
    scaledStencil infiniteC19 (mesh ^ 2) (fun j => f (samplePoint mesh j)) i =
      scaledStencil infiniteC19 (mesh ^ 2) (realSample mesh (fun x => (f x).re)) i +
      I * scaledStencil infiniteC19 (mesh ^ 2) (realSample mesh (fun x => (f x).im)) i := by
  have h : (fun j => f (samplePoint mesh j)) =
      fun j => realSample mesh (fun x => (f x).re) j +
        I * realSample mesh (fun x => (f x).im) j := by
    funext j
    exact (Complex.re_add_im (f (samplePoint mesh j))).symm.trans (by
      dsimp only [realSample]; ring)
  rw [h]
  unfold scaledStencil
  rw [stencil_add, stencil_scale]
  ring

/-- The real Taylor bound applies separately to both coordinates of the
boosted matter wave. The C19 trace identity supplies its exact target. -/
theorem boosted_matter_scaled_stencil {A : MacroPoint → ℝ} (hA : ContDiff ℝ 4 A)
    (freq k τ mesh M : ℝ) (hm : 0 < mesh) (i : CubicSite)
    (hD : ∀ d s, s ∈ Icc (-mesh) mesh →
      ‖iteratedDeriv 4 (macroRay (boostedMatter A freq k τ) (samplePoint mesh i) d) s‖ ≤ M) :
    ‖scaledStencil infiniteC19 (mesh ^ 2) (fun j => boostedMatter A freq k τ (samplePoint mesh j))
      i -
      12 * boostedLap A freq k τ (samplePoint mesh i)‖ ≤ 4 * M * mesh ^ 2 := by
  let f := boostedMatter A freq k τ
  let x := samplePoint mesh i
  let fr : MacroPoint → ℝ := fun y => (f y).re
  let fi : MacroPoint → ℝ := fun y => (f y).im
  have hf := boostedMatter_space_smooth A hA freq k τ
  have hr : ContDiff ℝ 4 fr := reCLM.contDiff.comp hf
  have hi : ContDiff ℝ 4 fi := imCLM.contDiff.comp hf
  have hray (d : C19Neighbor) : ContDiff ℝ 4 (macroRay f x d) := by
    unfold macroRay
    exact hf.comp (by fun_prop)
  have hR (d : C19Neighbor) (m : ℕ) (hm' : m ≤ 4) (s : ℝ) :
      iteratedDeriv m (spatialLine fr x d) s = (iteratedDeriv m (macroRay f x d) s).re :=
    iteratedDeriv_linear reCLM _ m ((hray d).of_le (by exact_mod_cast hm')) s
  have hI (d : C19Neighbor) (m : ℕ) (hm' : m ≤ 4) (s : ℝ) :
      iteratedDeriv m (spatialLine fi x d) s = (iteratedDeriv m (macroRay f x d) s).im :=
    iteratedDeriv_linear imCLM _ m ((hray d).of_le (by exact_mod_cast hm')) s
  have htrace : 12 * boostedLap A freq k τ x =
      ((12 * continuumLap fr x : ℝ) : ℂ) + I * ((12 * continuumLap fi x : ℝ) : ℂ) := by
    rw [boostedLap_eq_c19_trace A hA]
    apply Complex.ext
    · change reCLM (∑ d : C19Neighbor, (c19Weight d : ℂ) *
        iteratedDeriv 2 (macroRay f x d) 0) = _
      rw [map_sum]
      simp only [reCLM_apply, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, add_re, I_re,
        I_im, mul_zero, add_zero]
      simp_rw [← hR _ 2 (by decide)]
      exact real_ray_trace fr hr x
    · change imCLM (∑ d : C19Neighbor, (c19Weight d : ℂ) *
        iteratedDeriv 2 (macroRay f x d) 0) = _
      rw [map_sum]
      simp only [imCLM_apply, mul_im, ofReal_re, ofReal_im, mul_zero, zero_mul, zero_add,
        add_im, I_re, I_im, one_mul, add_zero]
      simp_rw [← hI _ 2 (by decide)]
      exact real_ray_trace fi hi x
  have hRe := sample_scaled_stencil_of_local_fourth mesh M hm fr hr i (fun d s hs =>
    (show |iteratedDeriv 4 (spatialLine fr x d) s| ≤ M by
      rw [hR d 4 (by decide)]
      exact (abs_re_le_norm _).trans (hD d s hs)))
  have hIm := sample_scaled_stencil_of_local_fourth mesh M hm fi hi i (fun d s hs =>
    (show |iteratedDeriv 4 (spatialLine fi x d) s| ≤ M by
      rw [hI d 4 (by decide)]
      exact (abs_im_le_norm _).trans (hD d s hs)))
  change ‖scaledStencil infiniteC19 (mesh ^ 2) (fun j => f (samplePoint mesh j)) i -
    12 * boostedLap A freq k τ x‖ ≤ _
  rw [scaled_stencil_re_im, htrace]
  push_cast
  calc
    _ = ‖(scaledStencil infiniteC19 (mesh ^ 2) (realSample mesh fr) i - 12 * continuumLap fr x) +
      I * (scaledStencil infiniteC19 (mesh ^ 2) (realSample mesh fi) i - 12 * continuumLap fi x)‖
        := by
        congr 1
        ring
    _ ≤ _ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_I, one_mul]
      exact (add_le_add hRe hIm).trans_eq (by ring)

end
end C19Madelung
