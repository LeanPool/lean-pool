/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.UniformSpace.Uniformizable

/-! # The common scalar cutoff, retaining the original interval namespace -/

@[expose] public section

open Set Filter Topology
namespace LiYau.Interval
noncomputable section

/-- The smooth cutoff transition rescaled to the interval from one quarter to three quarters. -/
def transition (t : ℝ) := Real.smoothTransition (2*t - 1/2)

lemma transition_zero {t : ℝ} (h : t ≤ 1 / 4) : transition t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma transition_one {t : ℝ} (h : 3 / 4 ≤ t) : transition t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma transition_smooth : ContDiff ℝ 2 transition :=
  Real.smoothTransition.contDiff.comp (f := fun t : ℝ => 2*t-1/2) (by fun_prop)

lemma transition_compact : HasCompactSupport (deriv transition) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1:ℝ)/4) (b := 3/4))
  intro t ht
  constructor
  · by_contra! h
    have e : transition =ᶠ[𝓝 t] fun _ => 0 :=
      (gt_mem_nhds h).mono fun _ i => transition_zero (le_of_lt i)
    exact ht (e.deriv_eq.trans (deriv_const _ _))
  by_contra! h
  have e : transition =ᶠ[𝓝 t] fun _ => 1 :=
    (lt_mem_nhds h).mono fun _ i => transition_one (le_of_lt i)
  exact ht (e.deriv_eq.trans (deriv_const _ _))

lemma transition_bounds : ∃ a b : ℝ, (∀ t, |deriv transition t| ≤ a) ∧
    ∀ t, |deriv (deriv transition) t| ≤ b := by
  obtain ⟨a,ha⟩ := transition_compact.exists_bound_of_continuous
    (transition_smooth.continuous_deriv (by norm_num))
  have d : ContDiff ℝ 1 (deriv transition) := transition_smooth.deriv'
  obtain ⟨b,hb⟩ := transition_compact.deriv.exists_bound_of_continuous
    (d.continuous_deriv le_rfl)
  exact ⟨a,b,ha,hb⟩

lemma transition_deriv_zero : deriv transition 0 = 0 := by
  have e : transition =ᶠ[𝓝 0] fun _ => 0 :=
    (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num)).mono fun _ i => transition_zero (le_of_lt i)
  exact e.deriv_eq.trans (deriv_const _ _)

end
end LiYau.Interval
