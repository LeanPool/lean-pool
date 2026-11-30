/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-! # Pulling integral curves back through a supplied smooth chart

Source: corrected manuscript §2.4, lines 253–267, the coordinate ODE in the saddle chart.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace OpenPartialHomeomorph

/-- A differentiable chart conjugacy pulls back every contained integral curve, including
within-derivatives at endpoints. Source: corrected §2.4, lines 253–267.
Differentiate the local identity `e.symm ∘ e = id`, evaluate it on the coordinate field,
and compose the physical curve with the inverse chart. No uniqueness or existence
theorem for ODEs is required. -/
theorem integralCurveOn_symm
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : OpenPartialHomeomorph E F) (U : Set E) (hU : IsOpen U)
    (hsub : U ⊆ e.source) (he : DifferentiableOn ℝ e U)
    (hinv : DifferentiableOn ℝ e.symm (e '' U))
    (V : F → F) (W : E → E)
    (hfield : ∀ z ∈ U, fderiv ℝ e z (W z) = V (e z))
    (S : Set ℝ) (path : ℝ → F)
    (hpath : IsIntegralCurveOn path (fun _ ↦ V) S)
    (hcontained : ∀ t ∈ S, path t ∈ e '' U) :
    IsIntegralCurveOn (fun t ↦ e.symm (path t)) (fun _ ↦ W) S := by
  have hopen : IsOpen (e '' U) := e.isOpen_image_of_subset_source hU hsub
  intro t ht
  obtain ⟨z, hz, hez⟩ := hcontained t ht
  have hback : e.symm (path t) = z := by rw [← hez, e.left_inv (hsub hz)]
  have hd := (he.differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  have hi := (hinv.differentiableAt (hopen.mem_nhds (hcontained t ht))).hasFDerivAt
  have hi' := hi
  rw [← hez] at hi'
  have hcomp := hi'.comp z hd
  have hid : HasFDerivAt (id : E → E)
      ((fderiv ℝ e.symm (path t)).comp (fderiv ℝ e z)) z := by
    rw [← hez]
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hz] with w hw
    exact (e.left_inv (hsub hw)).symm
  have hlinear := congrArg (fun L : E →L[ℝ] E ↦ L (W z))
    (hid.unique (hasFDerivAt_id z))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    hfield z hz, hez] at hlinear
  have hactual := hi.comp_hasDerivWithinAt t (hpath t ht)
  simpa only [Function.comp_def, hlinear, hback] using hactual

end OpenPartialHomeomorph
