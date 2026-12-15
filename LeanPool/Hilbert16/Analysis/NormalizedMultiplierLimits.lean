/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Analysis.BoundaryScaleFactors

/-!
# Limits of the actual normalized passage coefficients

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–280;
`coord/PROOF_ROUTE.md`, Section 2, item 5. DAG node: `G11_NormalizedMultiplierLimits`.
The coefficients depend on both the solved gap parameter and the ratio parameter.
Continuity supplies their ratio limit; the closed final scale uses the separately
certified approximate calibration. No differentiability in either parameter path is used.
-/

@[expose] public section

namespace Hilbert16

open Filter Set
open scoped Topology

/-- The actual-to-reference passage coefficient ratio tends to one.

Source: source §2.4, lines 269–280, as clarified in the proof-route ledger. Both
`(q sigma,tau sigma)` and `(0,tau sigma)` tend to `(0,0)`. Continuity gives the same
nonzero limit for both coefficients. The quotient limit is therefore one.
-/
theorem parameter_coefficient_ratio_tendsto {E : Type*} [TopologicalSpace E] [Zero E]
    (κ : E × ℝ → ℝ) (q : ℝ → E) (tau : ℝ → ℝ)
    (hκ : ContinuousAt κ (0, 0)) (hκzero : κ (0, 0) ≠ 0)
    (hq : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 0))
    (htau : Tendsto tau (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun σ ↦ κ (q σ, tau σ) / κ (0, tau σ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hactual := hκ.tendsto.comp (hq.prodMk_nhds htau)
  have hreference := hκ.tendsto.comp (tendsto_const_nhds.prodMk_nhds htau)
  convert hactual.div hreference hκzero using 1 <;> first | rfl | simp [hκzero]

/-- Every positive nominal-power physical scale tends to zero.

Source: source §2.4, lines 269–280. The continuous boundary factor tends to its finite
value at zero, while the positive power of sigma tends to zero. Multiply the two limits.
The factor need not be positive for this limit statement.
-/
theorem physical_scale_tendsto (rho tau : ℝ → ℝ) (gamma : ℝ)
    (hrho : ContinuousAt rho 0) (hgamma : 0 < gamma)
    (htau : Tendsto tau (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun σ ↦ rho (tau σ) * σ ^ gamma) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hpower : Tendsto (fun σ : ℝ ↦ σ ^ gamma) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero hgamma
  convert (hrho.tendsto.comp htau).mul hpower using 1 <;> simp

/-- The nonfinal physical multiplier tends to the prescribed coefficient.

Source: source §2.4, lines 269–276. The incoming factor and the reference coefficient
are eventually positive by continuity. On positive sigma, the exact nonfinal multiplier
identity reduces the expression to `c` times the actual-to-reference ratio. Apply the
preceding quotient limit. No lower bound of one on the exponent is required.
-/
theorem normalized_nonfinal_multiplier_tendsto
    {E : Type*} [TopologicalSpace E] [Zero E]
    (κ : E × ℝ → ℝ) (q : ℝ → E) (rho tau : ℝ → ℝ) (c nu gamma : ℝ)
    (hκ : ContinuousAt κ (0, 0)) (hκzero : 0 < κ (0, 0))
    (hrho : ContinuousAt rho 0) (hrhozero : 0 < rho 0) (hc : 0 < c)
    (hq : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 0))
    (htau : Tendsto tau (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun σ ↦ κ (q σ, tau σ) * (rho (tau σ) * σ ^ gamma) ^ nu /
      ((κ (0, tau σ) * rho (tau σ) ^ nu / c) * σ ^ (nu * gamma)))
      (𝓝[>] (0 : ℝ)) (𝓝 c) := by
  have hratio := parameter_coefficient_ratio_tendsto κ q tau hκ hκzero.ne' hq htau
  have hlim : Tendsto (fun σ ↦ c * κ (q σ, tau σ) / κ (0, tau σ))
      (𝓝[>] (0 : ℝ)) (𝓝 c) := by
    simpa only [mul_one, mul_div_assoc] using tendsto_const_nhds.mul hratio
  have hreference := hκ.tendsto.comp (tendsto_const_nhds.prodMk_nhds htau)
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin,
    (hrho.tendsto.comp htau).eventually (Ioi_mem_nhds hrhozero),
    hreference.eventually (Ioi_mem_nhds hκzero)] with σ hσ hρ hκσ
  exact (normalized_nonfinal_multiplier σ (rho (tau σ)) (κ (0, tau σ))
    (κ (q σ, tau σ)) c nu gamma hσ hρ hκσ hc).symm

/-- The final actual multiplier converges with the final physical scale fixed to sigma.

Source: source §2.4, lines 274–280, with the allowed approximate-calibration repair.
The exact final multiplier identity factors this expression into `c`, the coefficient
ratio, and the calibrated residual. The latter two tend to one. Positivity needed by
the power identity holds eventually by continuity. The nominal closure `gamma*nu=1`
is used exactly; the final exponent is `nu+tau sigma` and the final scale remains sigma.
-/
theorem normalized_final_multiplier_tendsto
    {E : Type*} [TopologicalSpace E] [Zero E]
    (κ : E × ℝ → ℝ) (q : ℝ → E) (rho tau : ℝ → ℝ) (c nu gamma : ℝ)
    (hκ : ContinuousAt κ (0, 0)) (hκzero : 0 < κ (0, 0))
    (hrho : ContinuousAt rho 0) (hrhozero : 0 < rho 0) (hc : 0 < c)
    (hclose : gamma * nu = 1)
    (hq : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 0))
    (htau : Tendsto tau (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hcal : Tendsto (fun σ ↦
      (κ (0, tau σ) * rho (tau σ) ^ (nu + tau σ) / c) * σ ^ (gamma * tau σ))
      (𝓝[>] (0 : ℝ)) (𝓝 1)) :
    Tendsto (fun σ ↦ κ (q σ, tau σ) * (rho (tau σ) * σ ^ gamma) ^ (nu + tau σ) / σ)
      (𝓝[>] (0 : ℝ)) (𝓝 c) := by
  have hratio := parameter_coefficient_ratio_tendsto κ q tau hκ hκzero.ne' hq htau
  have hlim : Tendsto (fun σ ↦ (c * κ (q σ, tau σ) / κ (0, tau σ)) *
      (κ (0, tau σ) * rho (tau σ) ^ (nu + tau σ) / c) * σ ^ (gamma * tau σ))
      (𝓝[>] (0 : ℝ)) (𝓝 c) := by
    simpa only [mul_one, mul_div_assoc, mul_assoc] using
      (tendsto_const_nhds.mul hratio).mul hcal
  have hreference := hκ.tendsto.comp (tendsto_const_nhds.prodMk_nhds htau)
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin,
    (hrho.tendsto.comp htau).eventually (Ioi_mem_nhds hrhozero),
    hreference.eventually (Ioi_mem_nhds hκzero)] with σ hσ hρ hκσ
  exact (normalized_final_multiplier σ (rho (tau σ)) (κ (0, tau σ))
    (κ (q σ, tau σ)) c nu gamma (tau σ) hσ hρ hκσ hc hclose).symm

end Hilbert16
