/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Continuous ordinary derivatives of scalar fibers

Source: §2.4, lines 269–280, joint regularity of the regular transition factors.
This is the elementary calculus step used after translating a moving section center.
-/

@[expose] public section

open Set

namespace Hilbert16

/-- A jointly C¹ scalar function on an open product-space domain has ordinary
derivatives in its real coordinate, and these derivatives are jointly continuous.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–280.
Proof: compose the Fréchet derivative with the affine curve `x ↦ (p,x)`. The
ordinary derivative is evaluation of the Fréchet derivative on `(0,1)`.
The Fréchet derivative is continuous on the open domain, and evaluation at this
fixed vector is continuous. No product shape or finite dimension is needed. -/
theorem scalarFiberDerivative
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (F : Q × ℝ → ℝ) (Ω : Set (Q × ℝ)) (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ 1 F Ω) :
    (∀ z ∈ Ω, HasDerivAt (fun x ↦ F (z.1, x))
      (deriv (fun x ↦ F (z.1, x)) z.2) z.2) ∧
    ContinuousOn (fun z : Q × ℝ ↦ deriv (fun x ↦ F (z.1, x)) z.2) Ω := by
  have hd (z : Q × ℝ) (hz : z ∈ Ω) :
      HasDerivAt (fun x ↦ F (z.1, x)) (fderiv ℝ F z (0, 1)) z.2 :=
    ((hF.contDiffAt (hΩ.mem_nhds hz)).differentiableAt_one.hasFDerivAt).comp_hasDerivAt
      z.2 ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
  refine ⟨fun z hz ↦ (hd z hz).deriv ▸ hd z hz, ?_⟩
  have hc : ContinuousOn (fun z ↦ fderiv ℝ F z (0, 1)) Ω :=
    (hF.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const
  exact hc.congr (fun z hz ↦ (hd z hz).deriv)

end Hilbert16
