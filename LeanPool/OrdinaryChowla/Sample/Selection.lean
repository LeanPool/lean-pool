/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sample.Fitting
public import LeanPool.OrdinaryChowla.Sample.Construction
public import LeanPool.OrdinaryChowla.Prefix.Construction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Choosing the seed and the terminal error budgets -/

@[expose] public section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule
open Chowla.Prefix.Scheduled (Ready ready_eventually cutoff cutoff_lower)
open scoped Topology

private theorem inverse_peak {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ Q : ℕ in atTop, 1 / (cutoff Q : ℝ) ≤ ξ := by
  filter_upwards [large, (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually_le_const hξ]
    with Q a he
  have hp := zero_lt_one.trans a.q1
  apply le_trans _ he
  apply one_div_le_one_div_of_le hp
  exact_mod_cast (show Q ≤ Q ^ 2 by rw [sq]; exact Nat.le_mul_self Q).trans (cutoff_lower a.ranges)

private theorem inverse_log {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ Q : ℕ in atTop, 1 / u Q ≤ ξ ^ 2 := by
  have hl : Tendsto (fun Q => 1 / u Q) atTop (𝓝 0) := tendsto_const_nhds.div_atTop u_atTop
  exact hl.eventually_le_const (pow_pos hξ 2)

theorem select (cut : Law.Cut) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Q : ℕ) (ξ δ τ : ℝ),
      Ready N Q ε ∧ 0 < ξ ∧ ξ ≤ 1 ∧ 1 / (cutoff Q : ℝ) ≤ ξ ∧ 1 / u Q ≤ ξ ^ 2 ∧
      480 * rho Q (h Q) * radius Q ≤ ξ ^ 3 ∧ 0 < δ ∧ δ ≤ ε ∧ Seed cut 128 δ Q ∧
      0 < τ ∧ 250000 * (128 * (4 * ((e Q δ (h Q)) ^ 2 + τ) + 12 * ξ)+
        128 * ((e Q δ (m Q)) ^ 2 + τ) + ξ) ≤ ε ^ 2 / 8192 := by
  obtain ⟨δ, hδp, hδ, hs⟩ := seeds cut 128
  let ξ := min 1 (ε ^ 2 / 10000000000000000)
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hp : ∀ᶠ Q in atTop, (e Q (δ Q) (h Q)) ^ 2 ≤ ξ := by
    apply ((e_prefix hδ).pow 2).eventually_le_const
    simpa using hξ
  have hm : ∀ᶠ Q in atTop, (e Q (δ Q) (m Q)) ^ 2 ≤ ξ := by
    apply ((e_end hδ).pow 2).eventually_le_const
    simpa using hξ
  have hgood : ∀ᶠ Q in atTop,
      Ready N Q ε ∧ 1 / (cutoff Q : ℝ) ≤ ξ ∧ 1 / u Q ≤ ξ ^ 2 ∧
      480 * rho Q (h Q) * radius Q ≤ ξ ^ 3 ∧ δ Q ≤ ε ∧ Seed cut 128 (δ Q) Q ∧
      (e Q (δ Q) (h Q)) ^ 2 ≤ ξ ∧ (e Q (δ Q) (m Q)) ^ 2 ≤ ξ :=
    (ready_eventually N hε).and ((inverse_peak hξ).and ((inverse_log hξ).and
      ((prefix_eventually hξ).and ((hδ.eventually_le_const hε).and (hs.and (hp.and hm))))))
  obtain ⟨Q, hr, hK, hu, hρ, hd, hseed, hp', hm'⟩ := hgood.exists
  refine ⟨Q, ξ, δ Q, ξ, hr, hξ, min_le_left _ _, hK, hu, hρ, hδp _, hd, hseed, hξ, ?_⟩
  have h₁ : ξ ≤ ε ^ 2 / 10000000000000000 := min_le_right _ _
  linarith only [h₁, hξ, hp', hm']

end Chowla.Sample.Schedule
