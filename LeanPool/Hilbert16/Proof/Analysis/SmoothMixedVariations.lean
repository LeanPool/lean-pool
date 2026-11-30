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

/-! # Mixed variations of smooth flows -/

@[expose] public section

open Set
open scoped ContDiff Topology

namespace Hilbert16

/-- Differentiating a smooth time equation in its other variable commutes with time
differentiation, including the operator-valued derivative.

Source: expansion of §2.4, lines 265–274, of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`.
Write the derivative of the first-variable slice as the joint derivative composed with
the first-coordinate inclusion. Differentiate this operator-valued curve in time.
The time equation identifies the joint derivative in direction `(0,1)` with `g` locally.
Differentiate that identity in each direction `(v,0)`. Symmetry of the second derivative
exchanges the two directions, giving the asserted operator equality by extensionality.
Openness makes all identities identities of germs, so total extensions are irrelevant. -/
theorem smoothTimeParameterDerivative
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set P) (J : Set ℝ) (hU : IsOpen U) (hJ : IsOpen J)
    (f g : P → ℝ → E)
    (hf : ContDiffOn ℝ ∞ (fun z : P × ℝ ↦ f z.1 z.2) (U ×ˢ J))
    (hode : ∀ p ∈ U, ∀ t ∈ J, HasDerivAt (f p) (g p t) t)
    (p : P) (hp : p ∈ U) (t : ℝ) (ht : t ∈ J)
    (L : P →L[ℝ] E) (hg : HasFDerivAt (fun p ↦ g p t) L p) :
    HasDerivAt (fun t ↦ fderiv ℝ (fun p ↦ f p t) p) L t := by
  let F : P × ℝ → E := fun z ↦ f z.1 z.2
  let i : P →L[ℝ] P × ℝ := ContinuousLinearMap.inl ℝ P ℝ
  have hfat := hf.contDiffAt (x := (p, t)) ((hU.prod hJ).mem_nhds ⟨hp, ht⟩)
  have hdsm := hf.fderiv_of_isOpen (hU.prod hJ) (m := 1) (by simp)
  have hdat := (hdsm.contDiffAt (x := (p, t))
    ((hU.prod hJ).mem_nhds ⟨hp, ht⟩)).differentiableAt (by simp)
  have hcurve := hdat.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t p).prodMk (hasDerivAt_id t))
  have hop := hcurve.clm_comp (hasDerivAt_const t i)
  have heq : (fun u ↦ (fderiv ℝ F (p, u)).comp i) =ᶠ[𝓝 t]
      (fun u ↦ fderiv ℝ (fun a ↦ f a u) p) := by
    filter_upwards [hJ.mem_nhds ht] with u hu
    have h := (hf.contDiffAt (x := (p, u)) ((hU.prod hJ).mem_nhds ⟨hp, hu⟩)).differentiableAt
      (by simp)
    exact (h.hasFDerivAt.comp p (hasFDerivAt_prodMk_left (𝕜 := ℝ) p u)).fderiv.symm
  have hid : (fderiv ℝ (fderiv ℝ F) (p, t) (0, 1)).comp i = L := by
    ext v
    have he : (fun a ↦ fderiv ℝ F (a, t) (0, 1)) =ᶠ[𝓝 p]
        (fun a ↦ g a t) := by
      filter_upwards [hU.mem_nhds hp] with a ha
      have h := (hf.contDiffAt (x := (a, t)) ((hU.prod hJ).mem_nhds ⟨ha, ht⟩)).differentiableAt
        (by simp)
      exact (h.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t a).prodMk (hasDerivAt_id t))).unique (hode a ha t ht)
    have hd := (hdat.hasFDerivAt.clm_apply (hasFDerivAt_const (0, 1) (p, t))).comp p
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) p t)
    have hv := congrArg (fun M : P →L[ℝ] E ↦ M v)
      (hd.unique (hg.congr_of_eventuallyEq he))
    have hs := hfat.isSymmSndFDerivAt (by simp)
    exact (hs (0, 1) (v, 0)).trans (by simpa [F] using hv)
  have hop' : HasDerivAt (fun u ↦ (fderiv ℝ F (p, u)).comp i) L t := by
    rw [← hid]
    simpa only [Function.comp_def, zero_add, ContinuousLinearMap.comp_zero, add_zero] using hop
  exact hop'.congr_of_eventuallyEq heq.symm

end Hilbert16
