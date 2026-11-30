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

/-! # Smooth variation of flows -/

@[expose] public section

open Set
open scoped ContDiff Topology

namespace Hilbert16

/-- Differentiate a smooth family of autonomous trajectories in any fixed direction.

Source: expansion of source §2.4, lines 265–280. Write D for the derivative of F,
e for the time direction (1,0), and w for a fixed variation direction. The ODE says
D(z)e = X(F(z)) on the open solution domain. Differentiate this identity in direction
w. The chain rule gives D²F(z)[w,e] = DX(F(z))[DF(z)w]. Symmetry of the second
Frechet derivative exchanges e and w. The left side is then the time derivative of
DF(t,r)w. Openness permits all these identities to be differentiated locally. -/
theorem smoothFlowVariation
    (S O : Set (ℝ × ℝ)) (hS : IsOpen S) (hO : IsOpen O)
    (F X : (ℝ × ℝ) → (ℝ × ℝ))
    (hF : ContDiffOn ℝ ∞ F S) (hX : ContDiffOn ℝ ∞ X O)
    (hmaps : MapsTo F S O)
    (hode : ∀ z ∈ S, HasDerivAt (fun u ↦ F (u, z.2)) (X (F z)) z.1)
    (z : ℝ × ℝ) (hz : z ∈ S) (w : ℝ × ℝ) :
    HasDerivAt (fun u ↦ fderiv ℝ F (u, z.2) w)
      (fderiv ℝ X (F z) (fderiv ℝ F z w)) z.1 := by
  have hFat := hF.contDiffAt (hS.mem_nhds hz)
  have hDat := (hFat.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have heq : (fun q ↦ fderiv ℝ F q (1, 0)) =ᶠ[𝓝 z] (fun q ↦ X (F q)) := by
    filter_upwards [hS.mem_nhds hz] with q hq
    have hqF := (hF.contDiffAt (hS.mem_nhds hq)).differentiableAt (by simp)
    have hc := hqF.hasFDerivAt.comp_hasDerivAt q.1
      ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
    exact hc.unique (hode q hq)
  have hcomp := ((hX.contDiffAt (hO.mem_nhds (hmaps hz))).differentiableAt
    (by simp)).hasFDerivAt.comp z (hFat.differentiableAt (by simp)).hasFDerivAt
  have he := hDat.hasFDerivAt.clm_apply (hasFDerivAt_const (1, 0) z)
  have he' := hcomp.congr_of_eventuallyEq heq
  have hid := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦ L w)
    (he.unique he')
  have hw := (hDat.hasFDerivAt.clm_apply (hasFDerivAt_const w z)).comp_hasDerivAt z.1
    ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))
  have hs := hFat.isSymmSndFDerivAt (by simp)
  have hv : fderiv ℝ (fderiv ℝ F) z (1, 0) w =
      fderiv ℝ X (F z) (fderiv ℝ F z w) :=
    (hs (1, 0) w).trans (by simpa using hid)
  simpa [Function.comp_def, hv] using hw

end Hilbert16
