/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith

/-! # Derivative cancellation on a single baseline ray
Source: Hilbert16 manuscript §2.3, endpoint boundary terms, lines 244–250.
DAG node G06A_SignedRayDerivativeZero.
-/

@[expose] public section

open Set Filter
open scoped Topology
namespace Hilbert16
/-- A zero identity on one punctured ray kills the radial derivative on that ray
and at the endpoint, assuming continuity of the derivative at the endpoint.
Source: G06A_FixedJetBranchBound proof step 7.
Proof: at each nonzero point the zero identity holds on a neighborhood, so the
derivative is zero. Take the limit of these zero derivatives from the selected
side to zero; continuity identifies the limit with the derivative at zero.
-/
theorem signedRayDerivativeZero (f : ℝ → ℝ) (b σ : ℝ) (hb : 0 < b)
    (hσ : σ = 1 ∨ σ = -1) (hc : ContinuousAt (deriv f) 0)
    (hz : ∀ r, 0 < σ * r → |r| < b → f r = 0) :
    ∀ r, 0 ≤ σ*r → |r| < b → deriv f r = 0 := by
  have hi (r : ℝ) (hs : 0 < σ*r) (hr : |r| < b) : deriv f r = 0 := by
    have heq : f =ᶠ[𝓝 r] (fun _ ↦ 0) := by
      filter_upwards [((continuous_const.mul continuous_id).continuousAt.eventually
        (eventually_gt_nhds hs)), (continuous_abs.continuousAt.eventually
        (eventually_lt_nhds hr))] with t ht ht'
      exact hz t ht ht'
    exact ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq heq).deriv
  have hzero : deriv f 0 = 0 := by
    rcases hσ with rfl | rfl
    · have heq : (deriv f) =ᶠ[𝓝[>] (0 : ℝ)] (fun _ ↦ 0) := by
        filter_upwards [self_mem_nhdsWithin,
          (eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds] with t ht ht'
        change 0 < t at ht
        exact hi t (by simpa using ht) (by simpa [abs_of_pos ht] using ht')
      exact tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' heq.symm)
    · have heq : (deriv f) =ᶠ[𝓝[<] (0 : ℝ)] (fun _ ↦ 0) := by
        filter_upwards [self_mem_nhdsWithin,
          (eventually_gt_nhds (show -b < (0 : ℝ) by linarith)).filter_mono
            nhdsWithin_le_nhds] with t ht ht'
        change t < 0 at ht
        exact hi t (by simp only [neg_mul, one_mul]; linarith)
          (by rw [abs_of_neg ht]; linarith)
      exact tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' heq.symm)
  intro r hs hr
  rcases hs.eq_or_lt with h | h
  · have hr0 : r = 0 := by rcases hσ with rfl | rfl <;> simpa using h.symm
    simpa [hr0] using hzero
  · exact hi r h hr
end Hilbert16
