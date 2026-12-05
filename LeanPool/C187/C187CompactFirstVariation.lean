/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187ExpansionDifferenceQuotient
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The local uniform derivative represents the Hilbert-space first variation. -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace C187

/-- Matching representatives near zero identify the compact first coefficient with the
existing L² coefficient, by uniqueness of the limit on any pointwise convergent subsequence. -/
theorem ae_eq_compact_first_variation {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {φ : ℝ → Lp ℝ 2 μ} {u d : Lp ℝ 2 μ} {rep : ℝ → X → ℝ} {drep : X → ℝ}
    (hφ : HasQuadraticExpansion φ u d)
    (hRep : ∀ᶠ g in 𝓝 (0 : ℝ), rep g =ᵐ[μ] (φ g : X → ℝ))
    (hCompact : ∀ (K : Set X) (hK : IsCompact K),
      let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
      ∃ (repK : ℝ → C(K, ℝ)) (dK : C(K, ℝ)),
        (∀ g k, repK g k = rep g k.val) ∧ (∀ k, dK k = drep k.val) ∧
        HasQuadraticExpansion repK (repK 0) dK) : drep =ᵐ[μ] (d : X → ℝ) := by
  let γ (n : ℕ) := (1 : ℝ) / ((n : ℝ) + 1)
  let q (n : ℕ) : Lp ℝ 2 μ := (γ n)⁻¹ • (φ (γ n) - u)
  have hγ : Tendsto γ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hq : Tendsto q atTop (𝓝 d) := hφ.tendsto_difference_quotient_one_div_nat
  obtain ⟨s, hs, hsd⟩ := (tendstoInMeasure_of_tendsto_Lp hq).exists_seq_tendsto_ae
  have hZero : rep 0 =ᵐ[μ] (u : X → ℝ) := hφ.at_zero ▸ hRep.self_of_nhds
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hγ.eventually hRep)
  have hTail n : ∀ᵐ x ∂μ, n₀ ≤ n → q n x = (γ n)⁻¹ • (rep (γ n) x - rep 0 x) := by
    by_cases hn : n₀ ≤ n
    · filter_upwards [Lp.coeFn_smul (γ n)⁻¹ (φ (γ n) - u), Lp.coeFn_sub (φ (γ n)) u,
        hn₀ n hn, hZero] with x h₁ h₂ h₃ h₄ _
      change q n x = (γ n)⁻¹ • _ at h₁
      change (φ (γ n) - u) x = φ (γ n) x - u x at h₂
      rw [h₁, h₂, h₃, h₄]
    · exact ae_of_all μ fun _ h => (hn h).elim
  filter_upwards [hsd, ae_all_iff.2 hTail] with x hx hxt
  let K : Set X := {x}
  have hK : IsCompact K := isCompact_singleton
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨repK, dK, hrepK, hdK, hexp⟩ := hCompact K hK
  let k : K := ⟨x, rfl⟩
  have heval : Continuous (fun f : C(K, ℝ) => f k) := continuous_eval_const k
  have hLocal : Tendsto (fun n : ℕ => (γ n)⁻¹ • (rep (γ n) x - rep 0 x)) atTop (𝓝 (drep x)) := by
    simpa only [Function.comp_def, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
      hrepK, hdK, k, γ] using
      heval.continuousAt.tendsto.comp hexp.tendsto_difference_quotient_one_div_nat
  have hLocal' := hLocal.comp hs.tendsto_atTop
  have hEq : (fun n => q (s n) x) =ᶠ[atTop]
      fun n => (γ (s n))⁻¹ • (rep (γ (s n)) x - rep 0 x) := by
    filter_upwards [hs.tendsto_atTop.eventually (eventually_ge_atTop n₀)] with n hn
    exact hxt (s n) hn
  exact tendsto_nhds_unique (hLocal'.congr' hEq.symm) hx

end C187
