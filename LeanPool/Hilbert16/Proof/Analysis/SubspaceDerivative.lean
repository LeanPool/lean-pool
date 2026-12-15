/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Differentiating a function that vanishes on a parameter subspace

Source: the elementary differentiation step in G05_ConnectionDecoupling, expanding
§2.3 line 232 of `literature/source/Hilbert16_PowerLowerBound_Proof.tex`.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace Hilbert16

/-- A differentiable scalar function that vanishes near zero on a linear subspace
has zero directional derivatives along it, and its Fréchet derivative annihilates it.

Source: G05_ConnectionDecoupling, proof step 4, expanding source §2.3 line 232.
Proof: for `v ∈ L`, continuity of `t ↦ t • v` puts it in `U` near zero, and linearity
puts it in `L`. The composition therefore agrees near zero with the constant zero
function. Its derivative is zero. The chain rule computes that same derivative as
`fderiv ℝ f 0 v`, and uniqueness of the derivative proves the second conclusion.
No finite-dimensional hypothesis or closedness of `L` is needed.
-/
theorem derivative_zero_on_submodule
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {U : Set Q} (hU : U ∈ 𝓝 (0 : Q)) (f : Q → ℝ)
    (hf : DifferentiableAt ℝ f 0) (L : Submodule ℝ Q)
    (hzero : ∀ q ∈ U, q ∈ L → f q = 0) :
    (∀ v ∈ L, HasDerivAt (fun t : ℝ ↦ f (t • v)) 0 0) ∧
    (∀ v ∈ L, fderiv ℝ f 0 v = 0) := by
  have hline (v : Q) (hv : v ∈ L) :
      HasDerivAt (fun t : ℝ ↦ f (t • v)) 0 0 := by
    have ht : Tendsto (fun t : ℝ ↦ t • v) (𝓝 0) (𝓝 (0 : Q)) := by
      have hc : Continuous (fun t : ℝ ↦ t • v) := continuous_id.smul continuous_const
      simpa only [ContinuousAt, zero_smul] using hc.continuousAt (x := (0 : ℝ))
    apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [ht hU] with t htU
    exact hzero (t • v) htU (L.smul_mem t hv)
  refine ⟨hline, ?_⟩
  intro v hv
  have hsmul : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (t • v)) (fderiv ℝ f 0 v) 0 := by
    exact hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hsmul (zero_smul ℝ v).symm
  exact hcomp.unique (hline v hv)

end Hilbert16
