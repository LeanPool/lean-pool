/-
Copyright (c) 2026 Alexis Akira Toda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexis Akira Toda
-/
module

public import LeanPool.BBLWealth.Markov
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-
Upstream: https://github.com/alexisakira/BBL-lean
Commit: f4f821850156143ea9b523378f3431f5a2ceb331
-/

/-!
# Theorem 1

* `Economy.Assumptions.tendsto_log_wealth_div` ((8)): `log a_n / n → ∑_z ϖ(z) log G(z)` almost
  surely, where `G(z) = R(z)^{T(z)}`.
* `Economy.Assumptions.rate_pos`: the limit is positive.
* `Economy.rate_eq_of_common_T`: with a common lifetime `T`, the limit is `T ∑_z ϖ(z) log R(z)`.
* `Economy.Assumptions.theorem_1`: Theorem 1 as stated in the paper (common lifetime `T`);
  `theorem_1_general` allows type-specific lifetimes.
-/

@[expose] public section

open MeasureTheory Filter Topology Finset Real Matrix
open scoped ENNReal

namespace BBL

namespace Economy

variable {Z : Type*} [Fintype Z] [MeasurableSpace Z] [DiscreteMeasurableSpace Z]
  [Nonempty Z] {E : Economy Z}
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
  {z : ℕ → Ω → Z} {a₀ : Ω → ℝ}

omit [MeasurableSpace Z] [DiscreteMeasurableSpace Z] [Nonempty Z] in
/-- With a common lifetime `T`, `∑ ϖ log G = T ∑ ϖ log R`, the form of (8) in the paper. -/
lemma rate_eq_of_common_T {T : ℕ} (hT : ∀ j, (E.L j).T = T) (ϖ : Z → ℝ) :
    ∑ j, ϖ j * log (E.G j) = T * ∑ j, ϖ j * log (E.L j).R := by
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [G, LifeCycle.G, hT j, Real.log_pow]
  ring

namespace Assumptions

variable (hE : E.Assumptions)
include hE

omit [MeasurableSpace Z] [DiscreteMeasurableSpace Z] [Nonempty Z] in
lemma isStochastic : IsStochastic E.P := ⟨hE.nonneg, hE.rowsum⟩

omit [MeasurableSpace Z] [DiscreteMeasurableSpace Z] in
/-- The growth rate is positive. -/
theorem rate_pos {ϖ : Z → ℝ} (hϖ : IsStationaryDist E.P ϖ) : 0 < ∑ j, ϖ j * log (E.G j) :=
  sum_pos (fun j _ => mul_pos (hϖ.pos hE.isStochastic hE.irreducible j)
    (Real.log_pos (hE.one_lt_G j))) univ_nonempty

omit [MeasurableSpace Z] [DiscreteMeasurableSpace Z] [Nonempty Z] in
/-- `log g(a, j) - log a → log G(j)` as `a → ∞`, uniformly in `j`. -/
lemma eventually_abs_log_sub {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in atTop, ∀ j, |log (E.g a j) - log a - log (E.G j)| < ε := by
  have h : ∀ᶠ a in atTop, ∀ j, |log (E.g a j / a) - log (E.G j)| < ε := by
    rw [eventually_all]
    intro j
    have ht := ((Real.continuousAt_log (hE.G_pos j).ne').tendsto.comp
      (LifeCycle.tendsto_bequest_div (hE.life j) (hE.bequest j)))
    have := (Metric.tendsto_nhds.1 ht) ε hε
    filter_upwards [this] with a ha
    rw [← Real.dist_eq]
    exact ha
  filter_upwards [h, eventually_gt_atTop 0] with a ha ha0 j
  rw [← Real.log_div (hE.g_pos ha0 j).ne' ha0.ne']
  exact ha j

/-- **Theorem 1**, (8): `log a_n / n → ∑_z ϖ(z) log G(z)` almost surely. -/
theorem tendsto_log_wealth_div [IsProbabilityMeasure μ] (hz : IsMarkovChain μ ℱ E.P z)
    (ha₀m : Measurable[ℱ 0] a₀) (ha₀ : ∀ ω, 0 < a₀ ω) {zs : Z} (hdiag : 0 < E.P zs zs)
    (hL : (E.L zs).Lc < (E.L zs).Y) {ϖ : Z → ℝ} (hϖ : IsStationaryDist E.P ϖ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => log (E.wealth a₀ z n ω) / n) atTop
      (𝓝 (∑ j, ϖ j * log (E.G j))) := by
  filter_upwards [hE.tendsto_wealth_ae hz ha₀m ha₀ hdiag hL,
    tendsto_birkhoff hz hE.isStochastic hE.irreducible hϖ (fun j => log (E.G j))]
    with ω hdiv hbirk
  set a : ℕ → ℝ := fun n => E.wealth a₀ z n ω with ha_def
  set e : ℕ → ℝ := fun k => log (a (k + 1)) - log (a k) - log (E.G (z (k + 1) ω)) with he_def
  have he : Tendsto e atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hdiv.eventually (hE.eventually_abs_log_sub hε))
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero]
    exact hN k hk (z (k + 1) ω)
  have hsum : ∀ n : ℕ, log (a n) = log (a 0) + ∑ k ∈ range n, e k +
      ∑ k ∈ range n, log (E.G (z (k + 1) ω)) := by
    intro n
    have := sum_range_sub (fun k => log (a k)) n
    simp only [he_def, sum_sub_distrib] at this ⊢
    linarith
  have hlim := ((tendsto_const_div_atTop_nhds_zero_nat (log (a 0))).add he.cesaro).add hbirk
  rw [zero_add, zero_add,
    show ϖ ⬝ᵥ (fun j => log (E.G j)) = ∑ j, ϖ j * log (E.G j) from rfl] at hlim
  refine hlim.congr fun n => ?_
  rw [hsum n]
  ring

/-- Theorem 1 with type-specific lifetimes: under (7) with `P(z*, z*) > 0`, (i) `a_n → ∞` almost
surely, (ii) there is no stationary distribution, and (iii) `log a_n / n → ∑_z ϖ(z) log G(z) > 0`
almost surely, where `G(z) = R(z)^{T(z)}`. -/
theorem theorem_1_general [IsProbabilityMeasure μ] (hz : IsMarkovChain μ ℱ E.P z)
    (ha₀m : Measurable[ℱ 0] a₀) (ha₀ : ∀ ω, 0 < a₀ ω) {zs : Z} (hdiag : 0 < E.P zs zs)
    (hL : (E.L zs).Lc < (E.L zs).Y) {ϖ : Z → ℝ} (hϖ : IsStationaryDist E.P ϖ) :
    (∀ᵐ ω ∂μ, Tendsto (fun n => E.wealth a₀ z n ω) atTop atTop) ∧
      (∀ ν : Measure (ℝ × Z), ¬ E.IsStationary ν) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => log (E.wealth a₀ z n ω) / n) atTop
        (𝓝 (∑ j, ϖ j * log (E.G j)))) ∧
      0 < ∑ j, ϖ j * log (E.G j) :=
  ⟨hE.tendsto_wealth_ae hz ha₀m ha₀ hdiag hL, hE.not_isStationary hdiag hL,
    hE.tendsto_log_wealth_div hz ha₀m ha₀ hdiag hL hϖ, hE.rate_pos hϖ⟩

/-- **Theorem 1.** Suppose all types have the same lifetime `T` and there is a type `z*` such that
`P(z*, z*) > 0` and `Y(z*) > L(z*)` (7). Then `a_n → ∞` almost surely from every initial
condition, and `(a_n, z_n)` has no stationary distribution. Moreover, letting `ϖ` be the
stationary distribution of `(z_n)`, `log a_n / n → T ∑_z ϖ(z) log R(z) > 0` almost surely (8). -/
theorem theorem_1 [IsProbabilityMeasure μ] {T : ℕ} (hT : ∀ z, (E.L z).T = T)
    (hz : IsMarkovChain μ ℱ E.P z) (ha₀m : Measurable[ℱ 0] a₀) (ha₀ : ∀ ω, 0 < a₀ ω) {zs : Z}
    (hdiag : 0 < E.P zs zs) (hL : (E.L zs).Lc < (E.L zs).Y) {ϖ : Z → ℝ}
    (hϖ : IsStationaryDist E.P ϖ) :
    (∀ᵐ ω ∂μ, Tendsto (fun n => E.wealth a₀ z n ω) atTop atTop) ∧
      (∀ ν : Measure (ℝ × Z), ¬ E.IsStationary ν) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => log (E.wealth a₀ z n ω) / n) atTop
        (𝓝 (T * ∑ j, ϖ j * log (E.L j).R))) ∧
      0 < T * ∑ j, ϖ j * log (E.L j).R := by
  rw [← rate_eq_of_common_T hT ϖ]
  exact hE.theorem_1_general hz ha₀m ha₀ hdiag hL hϖ

end Assumptions

end Economy

end BBL
