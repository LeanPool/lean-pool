/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Smooth Mixed Variations Within -/

@[expose] public section

open Set Filter
open scoped ContDiff Topology

namespace Hilbert16

/-- Commute parameter and time derivatives using a time equation on a set with unique
 derivatives, including its boundary. Source: §2.3, line 243, of
 `literature/source/Hilbert16_PowerLowerBound_Proof.tex`.
 The joint derivative restricted to each coordinate computes the corresponding slice
 derivative. Uniqueness of derivatives within the time set identifies its time component
 with the supplied equation at nearby parameters. Differentiate this parameter germ and
 use symmetry of the second derivative. Joint C² regularity supplies the full derivative
 of the parameter-derivative curve, even at a boundary point of the time set. -/
theorem smoothTimeParameterDerivativeWithin
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : P → ℝ → E) (g : P → E) (p : P) (t : ℝ) (S : Set ℝ)
    (hS : UniqueDiffWithinAt ℝ S t)
    (hf : ContDiffAt ℝ 2 (fun z : P × ℝ ↦ f z.1 z.2) (p, t))
    (hode : ∀ᶠ a in 𝓝 p, HasDerivWithinAt (f a) (g a) S t)
    (L : P →L[ℝ] E) (hg : HasFDerivAt g L p) :
    HasDerivAt (fun u ↦ fderiv ℝ (fun a ↦ f a u) p) L t := by
  let F : P × ℝ → E := fun z ↦ f z.1 z.2
  let i : P →L[ℝ] P × ℝ := ContinuousLinearMap.inl ℝ P ℝ
  have hdat := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hcurve := hdat.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t p).prodMk (hasDerivAt_id t))
  have hop := hcurve.clm_comp (hasDerivAt_const t i)
  have hnear := hf.eventually (by norm_num)
  have heq : (fun u ↦ (fderiv ℝ F (p, u)).comp i) =ᶠ[𝓝 t]
      (fun u ↦ fderiv ℝ (fun a ↦ f a u) p) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually hnear]
      with u hu
    exact ((hu.differentiableAt (by norm_num)).hasFDerivAt.comp p
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) p u)).fderiv.symm
  have hid : (fderiv ℝ (fderiv ℝ F) (p, t) (0, 1)).comp i = L := by
    ext v
    have he : (fun a ↦ fderiv ℝ F (a, t) (0, 1)) =ᶠ[𝓝 p] g := by
      filter_upwards [hode,
        (continuous_id.prodMk continuous_const).continuousAt.eventually hnear] with a ha hfa
      exact hS.eq_deriv _
        (((hfa.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_const t a).prodMk (hasDerivAt_id t))).hasDerivWithinAt) ha
    have hd := (hdat.hasFDerivAt.clm_apply (hasFDerivAt_const (0, 1) (p, t))).comp p
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) p t)
    have hv := congrArg (fun M : P →L[ℝ] E ↦ M v)
      (hd.unique (hg.congr_of_eventuallyEq he))
    exact (hf.isSymmSndFDerivAt (by norm_num) (0, 1) (v, 0)).trans
      (by simpa [F] using hv)
  have hop' : HasDerivAt (fun u ↦ (fderiv ℝ F (p, u)).comp i) L t := by
    rw [← hid]
    simpa only [Function.comp_def, zero_add, ContinuousLinearMap.comp_zero, add_zero] using hop
  exact hop'.congr_of_eventuallyEq heq.symm

end Hilbert16
