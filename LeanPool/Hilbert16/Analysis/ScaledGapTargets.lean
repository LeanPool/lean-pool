/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Analysis.ParameterGapInverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Asymptotics.Ring

/-!
# Simultaneously solving finitely many scaled gaps

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–280;
`coord/PROOF_ROUTE.md`, Section 2, item 5. DAG node: `G11_ScaledGapTargets`.

These lemmas implement the gap-size estimate and its substitution into the parameter
inverse theorem. The coefficients may have either sign. Only continuity at zero of the
section factors and convergence of the ratio parameter are required. In particular no
power-rate estimate on that parameter, and no differentiation in sigma, is used.
-/

@[expose] public section

namespace Hilbert16

open Filter Set Asymptotics
open scoped Topology

/-- Finite scaled targets have the rate of their smallest exponent.

Source: source §2.4, lines 269–280, and G11 step 7. Each factor `rho (tau sigma) k`
converges to `rho 0 k`, hence is bounded. On `0 < sigma < 1`, exponent comparison
gives `sigma ^ gamma k ≤ sigma ^ m`. Multiplication by the bounded factor and the
fixed, possibly negative translation preserves the bound. The finite Pi norm combines
these bounds, and `m > 0` makes the common upper bound tend to zero.
-/
theorem scaled_gap_targets {ι : Type*} [Fintype ι]
    (rho : ℝ → ι → ℝ) (tau : ℝ → ℝ) (gamma a : ι → ℝ) (m : ℝ)
    (hrho : ∀ k, ContinuousAt (fun t ↦ rho t k) 0)
    (htau : Tendsto tau (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hm : 0 < m) (hgamma : ∀ k, m ≤ gamma k) :
    let target := fun σ k ↦ rho (tau σ) k * σ ^ gamma k * a k
    target =O[𝓝[>] (0 : ℝ)] (fun σ : ℝ ↦ σ ^ m) ∧
      Tendsto target (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let target := fun σ k ↦ rho (tau σ) k * σ ^ gamma k * a k
  have hbound : target =O[𝓝[>] (0 : ℝ)] (fun σ : ℝ ↦ σ ^ m) := by
    apply isBigO_pi.mpr
    intro k
    have hpower : (fun σ : ℝ ↦ σ ^ gamma k) =O[𝓝[>] (0 : ℝ)]
        (fun σ : ℝ ↦ σ ^ m) := by
      apply IsBigO.of_bound'
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with σ hσ
      simpa only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hσ.1 _)] using
        Real.rpow_le_rpow_of_exponent_ge hσ.1 hσ.2.le (hgamma k)
    have hcoeff : Tendsto (fun σ ↦ rho (tau σ) k * a k)
        (𝓝[>] (0 : ℝ)) (𝓝 (rho 0 k * a k)) :=
      ((hrho k).tendsto.comp htau).mul_const _
    have hc : (fun σ ↦ rho (tau σ) k * a k) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
      hcoeff.isBigO_one ℝ
    simpa only [target, one_mul, mul_assoc, mul_comm (a k)] using hc.mul hpower
  exact ⟨hbound, hbound.trans_tendsto
    ((tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero hm)⟩

/-- The actual gap inverse solves all scaled targets and retains their pure power rate.

Source: source §2.4, lines 269–280, and G11 step 7. Apply `parameter_gap_inverse`
once to the given gap map. The preceding lemma makes the target vector tend to zero
and bounds it by `sigma ^ m`. Substitute this target and the supplied `tau` in the
same inverse `Q`. Its zero-slice identity gives a bound by the target alone. Its
eventual solution lies in the inverse's source neighborhood, so the original parameter
domain and every gap equation hold together on one sufficiently small positive interval.
Shrink its upper endpoint below one. All equations are simultaneous for one q; neither
positivity of translations nor a bound of tau by a power of sigma is required.
-/
theorem scaled_gap_inverse {ι : Type*} [Fintype ι]
    (Δ : (ι → ℝ) × ℝ → (ι → ℝ)) (Ω : Set ((ι → ℝ) × ℝ))
    (hΩ : IsOpen Ω) (hΩzero : (0, 0) ∈ Ω) (hΔ : ContDiffOn ℝ 1 Δ Ω)
    (hzero : ∀ᶠ t in 𝓝 (0 : ℝ), Δ (0, t) = 0)
    (A : (ι → ℝ) ≃L[ℝ] (ι → ℝ))
    (hA : HasFDerivAt (fun q : ι → ℝ ↦ Δ (q, 0)) (A : (ι → ℝ) →L[ℝ] (ι → ℝ)) 0)
    (rho : ℝ → ι → ℝ) (tau : ℝ → ℝ) (gamma a : ι → ℝ) (m : ℝ)
    (hrho : ∀ k, ContinuousAt (fun t ↦ rho t k) 0)
    (htau : Tendsto tau (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hm : 0 < m) (hgamma : ∀ k, m ≤ gamma k) :
    ∃ (q : ℝ → ι → ℝ) (ε : ℝ),
      0 < ε ∧ ε < 1 ∧ Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      q =O[𝓝[>] (0 : ℝ)] (fun σ : ℝ ↦ σ ^ m) ∧
      ∀ σ ∈ Ioo 0 ε, (q σ, tau σ) ∈ Ω ∧
        ∀ k, Δ (q σ, tau σ) k = rho (tau σ) k * σ ^ gamma k * a k := by
  obtain ⟨U, W, δ, C, Q, _, _, _, _, hδ, _, hsource, _, _, _, hsub⟩ :=
    parameter_gap_inverse Δ Ω hΩ hΩzero hΔ hzero A hA
  obtain ⟨hb, ht⟩ := scaled_gap_targets rho tau gamma a m hrho htau hm hgamma
  obtain ⟨hq, heq, hrate⟩ := hsub _ tau ht htau
  have hτmem := htau.eventually (Ioo_mem_nhds (neg_neg_of_pos hδ) hδ)
  have hall : ∀ᶠ σ in 𝓝[>] (0 : ℝ),
      (Q ((fun k ↦ rho (tau σ) k * σ ^ gamma k * a k), tau σ), tau σ) ∈ Ω ∧
      ∀ k, Δ (Q ((fun k ↦ rho (tau σ) k * σ ^ gamma k * a k), tau σ), tau σ) k =
        rho (tau σ) k * σ ^ gamma k * a k := by
    filter_upwards [heq, hτmem] with σ hs hτ
    exact ⟨hsource ⟨hs.1, hτ⟩, fun k ↦ congrFun hs.2 k⟩
  obtain ⟨ε, hε, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hall
  refine ⟨_, min ε (1 / 2), lt_min hε (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), hq, hrate m hm hb, ?_⟩
  intro σ hσ
  exact hsmall ⟨hσ.1, hσ.2.trans_le (min_le_left _ _)⟩

end Hilbert16
