/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.Neighborhoods

/-! Identity Accumulation for the selected C153 scope. -/

@[expose] public section


open Filter Set
open scoped Topology

namespace C153.IdentityAccumulation

/-- A local analytic function with zeros along a sequence approaching `1` is
identically zero on its preconnected analytic domain. The nontrivial approach
condition excludes a sequence constantly equal to `1`. -/
theorem analytic_eq_zero_of_sequence {U : Set ℂ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hU : IsPreconnected U)
    (h1 : (1 : ℂ) ∈ U) (z : ℕ → ℂ)
    (hz : Tendsto z atTop (𝓝 (1 : ℂ)))
    (hne : ∀ n, z n ≠ 1)
    (hzero : ∀ n, f (z n) = 0) : EqOn f 0 U := by
  have hclosure : (1 : ℂ) ∈ closure ({x : ℂ | f x = 0} \ {(1 : ℂ)}) := by
    apply mem_closure_of_tendsto hz
    exact Filter.Eventually.of_forall (fun n => by
      simp [hzero n, hne n])
  exact hf.eqOn_zero_of_preconnected_of_mem_closure hU h1 hclosure


end C153.IdentityAccumulation
