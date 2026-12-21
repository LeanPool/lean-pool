/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.C201.TiltedCellScalarJoin

/-! # Tilted Cell Pulse Limit -/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace C201.TiltedCell

/-- Shrinking pulse widths give the literal derivative jump, from the differential equation.
-/
theorem cell_endpoint_transfer_tendsto (m b ε : ℝ) (n : ℤ) {L : ℝ} (hL : 0 ≤ L) {δ : ℕ → ℝ}
    (hδ : ∀ k, 0 ≤ δ k) (hδ0 : Tendsto δ atTop (𝓝 0)) {q ρ : ℕ → ℝ → ℝ} {U : ℕ → ℝ → State}
    {v : State} (hinit : ∀ k, U k 0 = v) (hq0 : ∀ k, q k 0 = 0) (hqδ : ∀ k, q k (δ k) = L)
    (hq : ∀ k t, t ∈ Icc 0 (δ k) → HasDerivAt (q k) (ρ k t) t)
    (hU :
      ∀ k t,
        t ∈ Icc 0 (δ k) → HasDerivAt (U k) (cellA m b ε n (U k t) + ρ k t • cellJ (U k t)) t)
    (hmass : ∀ k t, t ∈ Icc 0 (δ k) → |q k t| ≤ L) :
    Tendsto (fun k => U k (δ k)) atTop (𝓝 (v.1, v.2.1 + (L : ℂ) * (v.1 - v.2.2), v.2.2)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hB :
    Tendsto
      (fun k =>
        pulseFactor L * pulseRate m b ε n L * ‖v‖ * Real.exp (pulseRate m b ε n L * δ k) *
          δ k)
      atTop (𝓝 0) := by
    have hc :
      ContinuousAt
        (fun d : ℝ =>
          pulseFactor L * pulseRate m b ε n L * ‖v‖ * Real.exp (pulseRate m b ε n L * d) * d)
        0 :=
      by fun_prop
    simpa only [mul_zero, Function.comp_def] using hc.tendsto.comp hδ0
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hB
  simpa only [hinit, sub_zero] using
    cell_endpoint_transfer_bound m b ε n (hδ k) hL (hq0 k) (hqδ k) (hq k) (hU k) (hmass k)

end C201.TiltedCell
