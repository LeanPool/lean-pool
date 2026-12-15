/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.PathMinimum
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CappedMinimumMomentsAuxBasic
public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Shape.Cylinder
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Deterministic and real-variable lemmas for `cappedMinimum_passage`

Source: Part V, Section 2 (proof of Proposition 2.3). If the passage time is below the capped
bounded minimum then
a simple raw path of more than `L` edges is cheaper than the bounded minimum (`exists_long_path`);
the bounded minimum is
measurable in the configuration; the passage time is at most the bounded minimum
(`passageTime_le_boundedMinimum`); the
raw cost of a walk is the real sum of the extended-valued clipped costs at level `⊤`; and the
polynomial prefactor
`R^{5/4}` is beaten by the two exponential tails (`tail_small`).
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.CappedMinimumPassage

/-- The passage time is at most the bounded minimum, for any length bound. -/
theorem passageTime_le_boundedMinimum (ω : Config) (x y : ℤ × ℤ) (L : ℕ) :
    (passageTime ω x y : ℝ≥0∞) ≤ boundedMinimum ω x y L :=
  le_iInf₂ fun γ _ => by exact_mod_cast AhlbergHoffman.Shape.passageTime_le_walkCost ω γ

/-- The capped bounded minimum is measurable in the configuration. -/
theorem measurable_boundedMinimum_cap (M : ℝ≥0) (x y : ℤ × ℤ) (L : ℕ) :
    Measurable fun ω : Config => boundedMinimum (fun e => min (ω e) M) x y L := by
  have : Countable (grid.Walk x y) := SimpleGraph.Walk.support_injective.countable
  have hcap : Measurable fun ω : Config => fun e => min (ω e) M :=
    measurable_pi_iff.2 fun e => (measurable_pi_apply e).min measurable_const
  unfold boundedMinimum
  refine Measurable.iInf fun γ => Measurable.iInf_Prop _ ?_
  exact ((AhlbergHoffman.Shape.measurable_walkCost γ).comp hcap).coe_nnreal_ennreal

/-- If the passage time is below `F`, some walk costs less than `F`. -/
theorem exists_walk_cost_lt {ω : Config} {z : ℤ × ℤ} {F : ℝ≥0∞}
    (h : (passageTime ω 0 z : ℝ≥0∞) < F) : ∃ p : grid.Walk 0 z, (walkCost ω p : ℝ≥0∞) < F := by
  obtain ⟨q, -⟩ := exists_walk_length_eq (0 : ℤ × ℤ) z
  have : Nonempty (grid.Walk 0 z) := ⟨q⟩
  by_cases hF : F = ⊤
  · exact ⟨q, by rw [hF]; exact ENNReal.coe_lt_top⟩
  · lift F to ℝ≥0 using hF
    have h' : passageTime ω 0 z < F := by exact_mod_cast h
    unfold passageTime at h'
    obtain ⟨p, hp⟩ := exists_lt_of_ciInf_lt h'
    exact ⟨p, by exact_mod_cast hp⟩

/-- If the passage time is below the bounded minimum of a smaller configuration, a simple path of
more than `L` edges
is cheaper than the bounded minimum. -/
theorem exists_long_path {ω ω' : Config} (hle : ∀ e, ω' e ≤ ω e) {z : ℤ × ℤ} {L : ℕ}
    (h : (passageTime ω 0 z : ℝ≥0∞) < boundedMinimum ω' 0 z L) :
    ∃ γ : grid.Walk 0 z, γ.IsPath ∧ L < γ.length ∧ (walkCost ω γ : ℝ≥0∞) < boundedMinimum ω' 0 z L
    := by
  classical
  obtain ⟨p, hp⟩ := exists_walk_cost_lt h
  have hlt : (walkCost ω p.bypass : ℝ≥0∞) < boundedMinimum ω' 0 z L :=
    lt_of_le_of_lt (by exact_mod_cast walkCost_bypass_le ω p) hp
  refine ⟨p.bypass, p.bypass_isPath, ?_, hlt⟩
  by_contra hnot
  rw [not_lt] at hnot
  have h1 : boundedMinimum ω' 0 z L ≤ (walkCost ω' p.bypass : ℝ≥0∞) :=
    boundedMinimum_le_walkCost ω' ⟨p.bypass_isPath, hnot⟩
  have h2 : (walkCost ω' p.bypass : ℝ≥0∞) ≤ (walkCost ω p.bypass : ℝ≥0∞) := by
    exact_mod_cast walkCost_mono hle p.bypass
  exact absurd (h1.trans h2) (not_le.2 hlt)

/-- The raw cost of a walk is the real sum of the clipped costs at level `⊤`. -/
theorem walkCost_eq_sum_min_top (ω : Config) {x y : ℤ × ℤ} (γ : grid.Walk x y) :
    (walkCost ω γ : ℝ) =
      (γ.darts.map fun d => (min (ω ⟨d.edge, d.edge_mem⟩ : ℝ≥0∞) ⊤).toReal).sum := by
  unfold walkCost
  rw [NNReal.coe_list_sum, List.map_map]
  congr 1

/-- The polynomial prefactor `R^{5/4}` is beaten by the two exponential tails of the proof. -/
theorem tail_small (k : ℕ) (hk : 1 ≤ k) (c₁ c₂ C : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (ε : ℝ) (hε : 0
< ε) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → 1 ≤ R →
      (R : ℝ) ^ (1 / 4 : ℝ) * R *
        (C * Real.exp (-c₁ * ((k * R + 1 : ℕ) : ℝ)) + 2 * Real.exp (-(c₂ * (R : ℝ) ^ (1 / 2 : ℝ))))
        ≤ ε := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hnat : Tendsto (fun R : ℕ => (R : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hA : Tendsto (fun R : ℕ => (R : ℝ) ^ (5 / 4 : ℝ) * Real.exp (-(c₁ * k) * R)) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (5 / 4) (c₁ * k) (by positivity)).comp hnat
  have hsq : Tendsto (fun R : ℕ => (R : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hnat
  have hB : Tendsto (fun R : ℕ => ((R : ℝ) ^ (1 / 2 : ℝ)) ^ (5 / 2 : ℝ) *
      Real.exp (-c₂ * (R : ℝ) ^ (1 / 2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (5 / 2) c₂ hc₂).comp hsq
  have hlim : Tendsto (fun R : ℕ => C * Real.exp (-c₁) * ((R : ℝ) ^ (5 / 4 : ℝ) * Real.exp (-(c₁ *
  k) * R)) +
      2 * (((R : ℝ) ^ (1 / 2 : ℝ)) ^ (5 / 2 : ℝ) * Real.exp (-c₂ * (R : ℝ) ^ (1 / 2 : ℝ)))) atTop (𝓝
      0) := by
    simpa using (hA.const_mul (C * Real.exp (-c₁))).add (hB.const_mul 2)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
  refine ⟨R₀, fun R hR hR1 => ?_⟩
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR1
  have h54 : (R : ℝ) ^ (1 / 4 : ℝ) * R = (R : ℝ) ^ (5 / 4 : ℝ) := by
    rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.rpow_add hR0, Real.rpow_one]
  have h54' : ((R : ℝ) ^ (1 / 2 : ℝ)) ^ (5 / 2 : ℝ) = (R : ℝ) ^ (5 / 4 : ℝ) := by
    rw [← Real.rpow_mul hR0.le]
    norm_num
  have hexp : Real.exp (-c₁ * ((k * R + 1 : ℕ) : ℝ)) = Real.exp (-c₁) * Real.exp (-(c₁ * k) * R) :=
  by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  have hlt := hR₀ R hR
  rw [h54', neg_mul c₂] at hlt
  rw [h54, hexp]
  refine le_of_lt (lt_of_eq_of_lt ?_ hlt)
  ring

end AhlbergHoffman.Strict.Improvement.CappedMinimumPassage
