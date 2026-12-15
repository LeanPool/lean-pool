/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Approximate calibration of the last Dulac multiplier

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 274–280;
the continuous-coefficient correction in `coord/PROOF_ROUTE.md`, Section 2, item 5.
DAG node: `G10_ApproximateCalibration`.

The explicit parameter makes the normalized last multiplier converge to one under continuity
of its coefficient at zero. The source's stronger exact-root assertion needs additional
regularity, which is not assumed here. The local `let` specifies the entire parameter function;
there is no unspecified choice of calibration. All limits approach zero through positive scales.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Hilbert16

/-- Explicit approximate calibration, including its algebraic identities and domain control.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 274–280;
authorized repair in `coord/PROOF_ROUTE.md`, Section 2, item 5;
DAG node `G10_ApproximateCalibration`.

Proof: Set `a = -Real.log (K 0) / γ`. By division algebra, `τ σ = a / Real.log σ`.
The limit `Real.tendsto_log_nhdsGT_zero` and
`Filter.Tendsto.const_div_atBot` give `τ σ → 0` as `σ → 0+`.
For `0 < σ < 1`, `Real.log σ < 0`; hence `γ * Real.log σ` is nonzero.
Continuity of the logarithm away from zero and of division with nonzero denominator proves
`ContinuousOn τ (Ioo 0 1)`.

Cancellation in the defining formula gives
`Real.log σ * (γ * τ σ) = -Real.log (K 0)` on that interval.
By `Real.rpow_def_of_pos`, `σ ^ (γ * τ σ) = exp (-log (K 0)) = (K 0)⁻¹`;
the last equality uses `K 0 > 0` and `exp_log`. Multiplying by `K (τ σ)` gives
the stated quotient identity, even when that numerator is not positive.
Continuity of `K` at zero gives `K (τ σ) → K 0`. Divide by the fixed nonzero
number `K 0` to obtain the quotient limit one. Since `0 < σ < 1` eventually
along `𝓝[>] 0`, the multiplier has the same limit.

The positive limit `K 0` also gives eventual positivity of `K (τ σ)`.
Composing with the logarithm, continuous at the nonzero number `K 0`, gives
`log (K (τ σ)) → log (K 0)`. The cancellation identity above yields the stated
residual identity on `Ioo 0 1`, so the residual tends to zero.

Finally, `τ σ → 0` implies eventual membership in every `U ∈ 𝓝 0`.
For each `ν > 0`, it also implies eventual membership in `Ioo (-ν / 2) (ν / 2)`.
There `ν + τ σ > ν / 2 > 0`. Intersect these two eventual conditions to obtain
the last clause. Its quantifier order allows the small-scale threshold to depend on `U` and `ν`.

Edge cases: `K 0 = 1` gives `τ = 0` and multiplier one. Constant positive `K`
gives exact calibration. If `K 0 > 1`, then `τ σ > 0` on `(0,1)`; if `0 < K 0 < 1`,
then `τ σ < 0`, so no sign condition on `τ` is imposed. Only eventual positivity of
`K (τ σ)` is claimed: continuity at zero does not control `K` far from zero.
The values at `σ = 0` and `σ = 1` supplied by total real division are excluded
from the algebraic assertions. No differentiability or uniqueness is asserted.
-/
theorem approximate_calibration (γ : ℝ) (K : ℝ → ℝ)
    (hγ : 0 < γ) (hK : ContinuousAt K 0) (hK0 : 0 < K 0) :
    let τ : ℝ → ℝ := fun σ ↦ -Real.log (K 0) / (γ * Real.log σ)
    Tendsto τ (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    ContinuousOn τ (Ioo 0 1) ∧
    (∀ σ ∈ Ioo (0 : ℝ) 1,
      K (τ σ) * σ ^ (γ * τ σ) = K (τ σ) / K 0) ∧
    Tendsto (fun σ ↦ K (τ σ) * σ ^ (γ * τ σ)) (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
    (∀ᶠ σ in 𝓝[>] (0 : ℝ), 0 < K (τ σ)) ∧
    (∀ σ ∈ Ioo (0 : ℝ) 1,
      Real.log (K (τ σ)) + γ * τ σ * Real.log σ =
        Real.log (K (τ σ)) - Real.log (K 0)) ∧
    Tendsto (fun σ ↦ Real.log (K (τ σ)) + γ * τ σ * Real.log σ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    (∀ U ∈ 𝓝 (0 : ℝ), ∀ ν : ℝ, 0 < ν →
      ∀ᶠ σ in 𝓝[>] (0 : ℝ), τ σ ∈ U ∧ 0 < ν + τ σ) := by
  let τ : ℝ → ℝ := fun σ ↦ -Real.log (K 0) / (γ * Real.log σ)
  change Tendsto τ (𝓝[>] (0 : ℝ)) (𝓝 0) ∧ _
  have hτ : Tendsto τ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [τ, div_div] using
      Real.tendsto_log_nhdsGT_zero.const_div_atBot (-Real.log (K 0) / γ)
  have hcont : ContinuousOn τ (Ioo 0 1) := by
    intro σ hσ
    exact (continuousAt_const.div
      (continuousAt_const.mul (Real.continuousAt_log hσ.1.ne'))
      (mul_ne_zero hγ.ne' (Real.log_neg hσ.1 hσ.2).ne)).continuousWithinAt
  have hcancel (σ : ℝ) (hσ : σ ∈ Ioo (0 : ℝ) 1) :
      γ * τ σ * Real.log σ = -Real.log (K 0) := by
    calc
      γ * τ σ * Real.log σ = τ σ * (γ * Real.log σ) := by ac_rfl
      _ = -Real.log (K 0) :=
        div_mul_cancel₀ _ (mul_ne_zero hγ.ne' (Real.log_neg hσ.1 hσ.2).ne)
  have hquot (σ : ℝ) (hσ : σ ∈ Ioo (0 : ℝ) 1) :
      K (τ σ) * σ ^ (γ * τ σ) = K (τ σ) / K 0 := by
    rw [Real.rpow_def_of_pos hσ.1, mul_comm (Real.log σ), hcancel σ hσ,
      Real.exp_neg, Real.exp_log hK0, div_eq_mul_inv]
  have hres (σ : ℝ) (hσ : σ ∈ Ioo (0 : ℝ) 1) :
      Real.log (K (τ σ)) + γ * τ σ * Real.log σ =
        Real.log (K (τ σ)) - Real.log (K 0) := by
    rw [hcancel σ hσ, sub_eq_add_neg]
  have hscale : ∀ᶠ σ in 𝓝[>] (0 : ℝ), σ ∈ Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT zero_lt_one
  have hKτ : Tendsto (fun σ ↦ K (τ σ)) (𝓝[>] (0 : ℝ)) (𝓝 (K 0)) :=
    hK.tendsto.comp hτ
  have hmult : Tendsto (fun σ ↦ K (τ σ) * σ ^ (γ * τ σ))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hlim : Tendsto (fun σ ↦ K (τ σ) / K 0) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa only [div_self hK0.ne'] using hKτ.div_const (K 0)
    apply hlim.congr'
    exact hscale.mono fun σ hσ ↦ (hquot σ hσ).symm
  have hlog : Tendsto (fun σ ↦ Real.log (K (τ σ)) + γ * τ σ * Real.log σ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hlim : Tendsto (fun σ ↦ Real.log (K (τ σ)) - Real.log (K 0))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [sub_self] using (hKτ.log hK0.ne').sub_const (Real.log (K 0))
    apply hlim.congr'
    exact hscale.mono fun σ hσ ↦ (hres σ hσ).symm
  refine ⟨hτ, hcont, hquot, hmult, hKτ.eventually_const_lt hK0, hres, hlog, ?_⟩
  intro U hU ν hν
  filter_upwards [hτ.eventually hU, hτ.eventually_const_lt (neg_neg_of_pos hν)] with σ hσ hνσ
  exact ⟨hσ, neg_lt_iff_pos_add'.mp hνσ⟩

end Hilbert16
