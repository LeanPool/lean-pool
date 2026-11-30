/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.Order.LeftRightNhds

/-!
# C¹ convergence of real powers with a varying exponent

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–280;
`coord/PROOF_ROUTE.md`, Section 2, items 4–5. DAG node: `G11_VariablePowerC1`.

The final rescaled saddle passage has exponent `ν_S + τ(σ)` with `τ(σ) → 0`.
This module states the value and spatial-derivative limits for that power on a fixed
positive compact interval, including the common bounds needed for the rescaled segment.
The proof below expands the compact-uniform argument omitted in the source. It uses only
convergence of the exponent path and applies to any real limiting exponent.
-/

@[expose] public section

namespace Hilbert16

open Set Filter
open scoped Topology

/-- Converging real exponents give a C¹ limit on a positive compact interval.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–280,
and the six-step agent expansion in DAG node `G11_VariablePowerC1`. In the host proof,
take `v σ = ν_S + τ(σ)` after the authorized approximate calibration. Only `τ(σ) → 0`
is used; exact multiplier calibration, uniqueness and a second-order expansion are not
hypotheses of this analytic step.

`PParam`, `P`, `DParam` and `D` are local abbreviations for the explicit real functions.
The `HasDerivAt` clauses identify `DParam` and `D` with ordinary spatial derivatives,
so the two uniform limits express C¹ convergence. Regularity is asserted on the whole
open positive ray for every parameter, before restriction to `Icc m M`; this includes
the endpoints and the singleton case `m = M`. The exponent and its limit may be zero
or negative. No continuity or differentiability of `v` is assumed beyond its limit.

Natural-language proof:

1. Fix a real exponent r and x>0. Since x≠0, `Real.hasDerivAt_rpow_const`
   gives the ordinary derivative r*x^(r-1). `Real.contDiffAt_rpow_const_of_ne`
   at order 1 gives C¹ regularity at x. Restrict the pointwise regularity to `Ioi 0`.
   Apply these statements with r=v(σ) for every σ and with r=ν. All differentiation
   is in x, with σ fixed. These are the leaves C08_RealPowerDerivative and
   M_G11_RealPowerSmooth.

2. Put A=[ν-1,ν+1] and J=[m,M]. The assumed limit, with tolerance 1, gives ε₀>0
   such that 0<σ<ε₀ implies |v(σ)-ν|<1, hence v(σ)∈A. Also ν∈A and every
   x∈J satisfies x≥m>0. This uses only the definition of the right-hand limit;
   the behavior of v outside that parameter interval is irrelevant.

3. The rectangle K=A×J is compact by M_G01T_CompactRectangle. Define
   H₀(r,x)=x^r and H₁(r,x)=r*x^(r-1). At every point of K the base x is nonzero.
   Apply `ContinuousAt.rpow` (M_C09_ContinuousRpow) to the second and first
   projections for H₀, and to the second projection and first projection minus 1
   for the power factor of H₁. Multiplication by the first projection gives
   continuity of H₁. Restrict to K. The nonzero-base disjunct applies to all real
   r and r-1, so no positivity of these exponents is needed.

4. Heine-Cantor makes H₀ and H₁ uniformly continuous on K. For θ>0, the metric
   characterization supplies δ₀,δ₁>0; take δ=min(δ₀,δ₁)>0. In the product metric,
   dist((v(σ),x),(ν,x))=max(|v(σ)-ν|,0)=|v(σ)-ν|. Therefore v(σ)∈A and
   |v(σ)-ν|<δ imply both |H₀(v(σ),x)-H₀(ν,x)|<θ and
   |H₁(v(σ),x)-H₁(ν,x)|<θ for every x∈J. Use the general Mathlib declarations
   registered by M_G11_HeineCantor and M_G11_UniformContinuityMetric with domain
   ℝ×ℝ; their scalar prose specializations impose no restriction on these APIs.

5. The limit of v gives εδ>0 making |v(σ)-ν|<δ for 0<σ<εδ. For
   0<σ<min(ε₀,εδ), the two inequalities of step 4 hold simultaneously for all
   x∈J. These are eventual inequalities in `𝓝[>] (0 : ℝ)`. Apply
   `Metric.tendstoUniformlyOn_iff` (M_G12_UniformConvergence), rewriting real
   distances as absolute differences and using symmetry if necessary, to obtain
   the two uniform limits. Step 1 identifies the second limit with convergence
   of the actual ordinary derivatives on J.

6. Apply `IsCompact.exists_bound_of_continuousOn` (M_G10_CompactContinuousBound)
   to H₀ and H₁ on K. Obtain C₀,C₁ with |Hᵢ(r,x)|≤Cᵢ on K. Let
   B=1+|C₀|+|C₁|>0, which dominates both bounds. Since ν∈A, evaluation at (ν,x)
   bounds P and D on J. For 0<σ<ε₀, v(σ)∈A, so evaluation at (v(σ),x) bounds
   PParam and DParam by the same B. Take ε=ε₀. No step needs m<M or divides
   by an exponent; in particular the argument includes negative exponents and ν=0.
-/
theorem variable_power_c1 (m M ν : ℝ) (v : ℝ → ℝ)
    (hm : 0 < m) (hmM : m ≤ M)
    (hv : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 ν)) :
    let PParam : ℝ → ℝ → ℝ := fun σ x ↦ Real.rpow x (v σ)
    let P : ℝ → ℝ := fun x ↦ Real.rpow x ν
    let DParam : ℝ → ℝ → ℝ := fun σ x ↦ v σ * Real.rpow x (v σ - 1)
    let D : ℝ → ℝ := fun x ↦ ν * Real.rpow x (ν - 1)
    (∀ σ : ℝ, ContDiffOn ℝ 1 (PParam σ) (Ioi 0) ∧
      ∀ x ∈ Ioi 0, HasDerivAt (PParam σ) (DParam σ x) x) ∧
    (ContDiffOn ℝ 1 P (Ioi 0) ∧ ∀ x ∈ Ioi 0, HasDerivAt P (D x) x) ∧
    TendstoUniformlyOn PParam P (𝓝[>] (0 : ℝ)) (Icc m M) ∧
    TendstoUniformlyOn DParam D (𝓝[>] (0 : ℝ)) (Icc m M) ∧
    (∃ B : ℝ, 0 < B ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ σ ∈ Ioo 0 ε, ∀ x ∈ Icc m M,
        |PParam σ x| ≤ B ∧ |DParam σ x| ≤ B ∧ |P x| ≤ B ∧ |D x| ≤ B) := by
  dsimp only
  let A : Set ℝ := Icc (ν - 1) (ν + 1)
  let J : Set ℝ := Icc m M
  let K : Set (ℝ × ℝ) := A ×ˢ J
  let H₀ : ℝ × ℝ → ℝ := fun p ↦ Real.rpow p.2 p.1
  let H₁ : ℝ × ℝ → ℝ := fun p ↦ p.1 * Real.rpow p.2 (p.1 - 1)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hνA : ν ∈ A := by constructor <;> linarith
  have hvA : ∀ᶠ σ in 𝓝[>] (0 : ℝ), v σ ∈ A :=
    hv.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have hc₀ : ContinuousOn H₀ K := by
    intro p hp
    exact (continuousAt_snd.rpow continuousAt_fst
      (Or.inl (ne_of_gt (lt_of_lt_of_le hm hp.2.1)))).continuousWithinAt
  have hc₁ : ContinuousOn H₁ K := by
    intro p hp
    exact (continuousAt_fst.mul (continuousAt_snd.rpow
      (continuousAt_fst.sub continuousAt_const)
      (Or.inl (ne_of_gt (lt_of_lt_of_le hm hp.2.1))))).continuousWithinAt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro σ
    constructor
    · intro x hx
      exact (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hx)).contDiffWithinAt
    · intro x hx
      exact Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))
  · constructor
    · intro x hx
      exact (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hx)).contDiffWithinAt
    · intro x hx
      exact Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))
  · rw [Metric.tendstoUniformlyOn_iff]
    intro θ hθ
    obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
      (hK.uniformContinuousOn_of_continuous hc₀) θ hθ
    filter_upwards [hvA, Metric.tendsto_nhds.mp hv δ hδ] with σ hσA hσδ
    intro x hx
    apply hclose (ν, x) ⟨hνA, hx⟩ (v σ, x) ⟨hσA, hx⟩
    simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm] using hσδ
  · rw [Metric.tendstoUniformlyOn_iff]
    intro θ hθ
    obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
      (hK.uniformContinuousOn_of_continuous hc₁) θ hθ
    filter_upwards [hvA, Metric.tendsto_nhds.mp hv δ hδ] with σ hσA hσδ
    intro x hx
    apply hclose (ν, x) ⟨hνA, hx⟩ (v σ, x) ⟨hσA, hx⟩
    simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm] using hσδ
  · obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hc₀
    obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn hc₁
    have hbase : (ν, m) ∈ K := ⟨hνA, le_rfl, hmM⟩
    have hC₀pos : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ (ν, m) hbase)
    have hC₁pos : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ (ν, m) hbase)
    obtain ⟨ε, hε, hvε⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hvA
    refine ⟨1 + C₀ + C₁, by linarith, ε, hε, ?_⟩
    have hB₀ : C₀ ≤ 1 + C₀ + C₁ := by linarith
    have hB₁ : C₁ ≤ 1 + C₀ + C₁ := by linarith
    intro σ hσ x hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [H₀, Real.norm_eq_abs] using (hC₀ (v σ, x) ⟨hvε hσ, hx⟩).trans hB₀
    · simpa only [H₁, Real.norm_eq_abs] using (hC₁ (v σ, x) ⟨hvε hσ, hx⟩).trans hB₁
    · simpa only [H₀, Real.norm_eq_abs] using (hC₀ (ν, x) ⟨hνA, hx⟩).trans hB₀
    · simpa only [H₁, Real.norm_eq_abs] using (hC₁ (ν, x) ⟨hνA, hx⟩).trans hB₁

end Hilbert16
