/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.DomainEmbedding.ZeroTrace
public import LeanPool.SolaUnique.Paper.Prelim.Sobolev.ZeroMedian

/-! # Prelim: Sobolev -/

public section

open MeasureTheory

namespace PLaplace.Paper

/-- `eq:sobolev`: the critical Sobolev estimate on a bounded connected
Lipschitz domain for zero-trace and zero-median functions, with a common constant. -/
theorem eq_sobolev {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) (hp : 2 < p) (hpn : p < (n : ℝ)) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    let μ := volume.restrict (Ω : Set (Fin n → ℝ))
    let q := ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))
    ∃ c : ℝ, 0 < c ∧
      (∀ w ∈ zeroTraceSubspace Ω p, ∀ f : (Fin n → ℝ) → ℝ,
        f =ᵐ[μ] ⇑w.value →
        eLpNorm f q μ ≤ ENNReal.ofReal c * eLpNorm (⇑w.grad) (ENNReal.ofReal p) μ) ∧
      (∀ (w : SobolevSpace Ω p) (f : (Fin n → ℝ) → ℝ), f =ᵐ[μ] ⇑w.value →
        μ {x | 0 < f x} ≤ volume (Ω : Set (Fin n → ℝ)) / 2 →
        μ {x | f x < 0} ≤ volume (Ω : Set (Fin n → ℝ)) / 2 →
        eLpNorm f q μ ≤ ENNReal.ofReal c * eLpNorm (⇑w.grad) (ENNReal.ofReal p) μ) := by
  dsimp only
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  have hn : 2 ≤ n := by exact_mod_cast (hp.trans hpn).le
  obtain ⟨C₀, hC₀, hzero⟩ := sobolev_zero_boundary_domain hn Ω hΩb hΩL p hpn
  obtain ⟨Cₘ, _, hmedian⟩ := eq_sobolev.zero_median Ω hΩb hΩc hΩL p hp hpn
  refine ⟨max C₀ Cₘ, hC₀.trans_le (le_max_left _ _), ?_, ?_⟩
  · intro w hw f hf
    rw [eLpNorm_congr_ae hf]
    refine (hzero w hw).trans ?_
    gcongr
    exact le_max_left _ _
  · intro w f hf hpos hneg
    have hpos' := measure_congr (hf.preimage (Set.Ioi (0 : ℝ)))
    have hneg' := measure_congr (hf.preimage (Set.Iio (0 : ℝ)))
    have hw := (hmedian w (hpos'.ge.trans hpos) (hneg'.ge.trans hneg)).2
    rw [eLpNorm_congr_ae hf]
    refine hw.trans ?_
    gcongr
    exact le_max_right _ _

end PLaplace.Paper

end
