/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.ExactPowerFlows
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-! # The first variation of an arbitrary finite source path

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.3, lines 330–348.
This calculation uses only the charts at the reference input, and imposes neither
word representations nor a common invariant interval. It includes `m = 0`.
-/

@[expose] public section

namespace Hilbert16.FinitePathRegularity

/-- Moving-input chain rule for a source conjugate. Source: §3.3, lines 330–334.
The exact power flow contributes `-δ B(x)^(-m)` after differentiating the inner
chart, and the inverse chart contributes the reciprocal of `B'(x)`.
-/
theorem conjugate_moving_first_variation (m : ℕ) (δ : ℝ)
    (B : OpenPartialHomeomorph ℝ ℝ) (y : ℝ → ℝ) (v : ℝ)
    (hy : y 0 ∈ B.source) (hpos : 0 < B (y 0))
    (hB : DifferentiableAt ℝ B (y 0)) (hne : deriv B (y 0) ≠ 0)
    (hd : HasDerivAt y v 0) :
    HasDerivAt (fun η ↦ B.symm ((ExactPowerFlows.word m (-δ) η).eval (B (y η))))
      (v - δ * Real.rpow (B (y 0)) (-(m : ℝ)) / deriv B (y 0)) 0 := by
  have hsymm : HasDerivAt B.symm (deriv B (y 0))⁻¹ (B (y 0)) :=
    B.hasDerivAt_symm (B.map_source hy) hne (by
      simpa only [B.left_inv hy] using hB.hasDerivAt)
  have hinner := hB.hasDerivAt.comp 0 hd
  have hflow := ExactPowerFlows.word_moving_deriv m (-δ) (fun η ↦ B (y η))
    (deriv B (y 0) * v) hpos hinner
  have h := hsymm.comp_of_eq 0 hflow
    (ExactPowerFlows.word_zero m (-δ) (B (y 0)) hpos).symm
  convert h using 1
  · rfl
  · field_simp
    ring

end Hilbert16.FinitePathRegularity
