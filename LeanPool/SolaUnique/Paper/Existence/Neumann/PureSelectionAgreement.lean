/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Pure.Pureprop
public import LeanPool.SolaUnique.Paper.Loads.Loads.DiscreteSelection
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Neumann: Pure Selection Agreement -/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

/-- `prop:neumann#pure-selection-agreement`. The pure selection of
`pureprop` and the zero-load selection of `prop:loads` agree almost everywhere in `Ω`, as both
are limits of the same regularized zero-mean energy solutions. -/
theorem prop_neumann.pure_selection_agreement {n : ℕ}
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b)
    (μ : SignedMeasure ↥(Problem.neumann.carrier Ω)) (hμ : μ Set.univ = 0)
    (v : (Fin n → ℝ) → ℝ)
    (hv : ∀ (μs : ℕ → SignedMeasure ↥(Problem.neumann.carrier Ω))
      (U : ℕ → SobolevSpace Ω p),
      IsStrictEnergyApproximationNeumann Ω hΩb hΩL p b μ 0 μs 0 U →
        Selects Ω hΩb p hp hpn b U v)
    (u : (Fin n → ℝ) → ℝ)
    (hu : ∀ (μs : ℕ → SignedMeasure ↥(Problem.neumann.carrier Ω))
      (ℒs : ℕ → ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ) (U : ℕ → SobolevSpace Ω p),
      IsStrictEnergyApproximationNeumann Ω hΩb hΩL p b μ 0 μs ℒs U →
        Selects Ω hΩb p hp hpn b U u) :
    v =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u := by
  let h : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hh (j : ℕ) : 0 < h j := by dsimp [h]; positivity
  have hlim : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨_, _, happrox, _⟩ :=
    pureprop .neumann Ω hΩb hΩc hΩL p hp hpn b hb μ (fun _ => hμ) PUnit.unit
  obtain ⟨⟨U, hU⟩, hstrict⟩ := happrox h hh hlim
  obtain ⟨_, hvSobolev, _⟩ := hv _ U (hstrict U hU)
  have hbal : IsNeumannBalanced Ω hΩb p μ 0 := by
    simpa only [IsNeumannBalanced, zero_apply, add_zero] using hμ
  obtain ⟨_, huSobolev, _⟩ :=
    prop_loads.discrete_selection Ω hΩb hΩc hΩL p hp hpn .neumann b hb
      μ PUnit.unit 0 hbal u hu h hh hlim U hU
  have hn : (0 : ℝ) < n := by linarith only [hp, hpn]
  have hs : (1 : ℝ) < n * (p - 1) / ((n : ℝ) - 1) := by
    apply (lt_div_iff₀ (by linarith only [hp, hpn])).2
    calc
      1 * ((n : ℝ) - 1) < (n : ℝ) * 1 := by rw [one_mul, mul_one]; linarith
      _ ≤ n * (p - 1) := mul_le_mul_of_nonneg_left (by linarith only [hp]) hn.le
  have hne : ENNReal.ofReal (1 : ℝ) ≠ 0 := ENNReal.ofReal_pos.mpr one_pos |>.ne'
  exact tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_eLpNorm hne (hvSobolev 1 le_rfl hs).2.1)
    (tendstoInMeasure_of_tendsto_eLpNorm hne (huSobolev 1 le_rfl hs).2.1)

end PLaplace.Paper

end
