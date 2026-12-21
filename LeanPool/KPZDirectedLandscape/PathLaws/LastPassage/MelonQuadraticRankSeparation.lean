/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.MelonJumpInverseAsymptotic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

/-! # Melon quadratic rank separation -/

@[expose] public section

/-! Rank separation from the three quadratic inverse asymptotics (DOV E:close). -/

open Filter
open scoped Topology

namespace PathLaws.DL

/-- Hosted Kimi Low proof provenance:
`OPEN-MATH-OS-PRODUCTION/melon-quadratic-rank-separation/Draft.lean.txt`.
The ordered quadratic limits put the earlier, central, and later ranks in the
three comparisons `r₁ t < r t`, `r₁ t < 2*x*t^2`, and `2*x*t^2 < r₂ t`
simultaneously on one common `atBot` tail, as in the comparison step of DOV E:close. -/
theorem eventually_melon_rank_separation
    (r₁ r r₂ : ℝ → ℕ) {x₁ x x₂ : ℝ} (h₁x : x₁ < x) (hx₂ : x < x₂)
    (h₁ : Tendsto (fun t => (r₁ t : ℝ) / t ^ 2) atBot (𝓝 (2 * x₁)))
    (h : Tendsto (fun t => (r t : ℝ) / t ^ 2) atBot (𝓝 (2 * x)))
    (h₂ : Tendsto (fun t => (r₂ t : ℝ) / t ^ 2) atBot (𝓝 (2 * x₂))) :
    ∀ᶠ t in atBot,
      r₁ t < r t ∧ (r₁ t : ℝ) < 2*x*t^2 ∧ 2*x*t^2 < (r₂ t : ℝ) := by
  -- Strictly ordered slopes order the earlier and central limits, and the central and later limits.
  have hlim₁ : 2 * x₁ < 2 * x := by linarith
  have hlim₂ : 2 * x < 2 * x₂ := by linarith
  -- Also compare the earlier limit with the constant central slope.
  have hc : Tendsto (fun _ : ℝ => 2 * x) atBot (𝓝 (2 * x)) := tendsto_const_nhds
  filter_upwards [h₁.eventually_lt h hlim₁, h₁.eventually_lt hc hlim₁,
    hc.eventually_lt h₂ hlim₂, eventually_lt_atBot (0 : ℝ)] with
    t hmid hleft hright ht
  -- On the common negative tail, the quadratic denominator is positive.
  have ht2 : 0 < t ^ 2 := sq_pos_of_neg ht
  -- Cancel it in the three comparisons and cast the first natural inequality.
  have hcast : (r₁ t : ℝ) < (r t : ℝ) :=
    (div_lt_div_iff_of_pos_right ht2).mp hmid
  exact ⟨by exact_mod_cast hcast, (div_lt_iff₀ ht2).mp hleft,
    (lt_div_iff₀ ht2).mp hright⟩

/-- DOV E:close: under the three E:asym-Z slope limits, the left-limit path's
strict threshold rank, central weak threshold rank, and right weak threshold
rank satisfy the stated eventual quadratic rank separation. The Airy-limit
jump-time asymptotics remain the input needed to instantiate these hypotheses. -/
theorem melon_rank_separation_from_jump_asymptotics
    (Z₁ Z Z₂ : ℕ → ℝ) {x₁ x x₂ : ℝ}
    (hx₁ : 0 < x₁) (hx : 0 < x) (hx₂ : 0 < x₂)
    (h₁x : x₁ < x) (hxx₂ : x < x₂)
    (hmono₁ : Antitone Z₁) (hmono : Antitone Z) (hmono₂ : Antitone Z₂)
    (hZ₁ : Tendsto (fun k => Z₁ k / Real.sqrt k) atTop
      (𝓝 (-1 / Real.sqrt (2 * x₁))))
    (hZ : Tendsto (fun k => Z k / Real.sqrt k) atTop
      (𝓝 (-1 / Real.sqrt (2 * x))))
    (hZ₂ : Tendsto (fun k => Z₂ k / Real.sqrt k) atTop
      (𝓝 (-1 / Real.sqrt (2 * x₂)))) :
    ∀ᶠ t in atBot,
      strictJumpInverse Z₁ (jump_times_tendsto_atBot hx₁ hZ₁) t <
        weakJumpInverse Z (jump_times_tendsto_atBot hx hZ) t ∧
      (strictJumpInverse Z₁ (jump_times_tendsto_atBot hx₁ hZ₁) t : ℝ) < 2*x*t^2 ∧
      2*x*t^2 < (weakJumpInverse Z₂ (jump_times_tendsto_atBot hx₂ hZ₂) t : ℝ) := by
  -- These accepted inverse asymptotics consume jump_times_tendsto_atBot internally
  -- to supply the threshold witnesses for the earlier strict and two weak ranks.
  have hasym₁ := strictJumpInverse_asymptotic hx₁ hmono₁ hZ₁
  have hasym := weakJumpInverse_asymptotic hx hmono hZ
  have hasym₂ := weakJumpInverse_asymptotic hx₂ hmono₂ hZ₂
  -- Apply the common comparison to those three normalized rank limits.
  exact eventually_melon_rank_separation _ _ _ h₁x hxx₂ hasym₁ hasym hasym₂

end PathLaws.DL
