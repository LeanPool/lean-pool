/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import LeanPool.SolaUnique.Frozen.Solution.IsNeumannBalanced
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-!
# The limit Neumann data are balanced (`thm3.n#balance`)

The first conclusion of Theorem `thm3.n`: "Then `λ(closure Ω) + ℒ(1) = 0`";
its proof: "In the Neumann problem the balance condition `λ(closure Ω) + ℒ(1) = 0`
holds, since `λ_j → λ` weakly on `closure Ω` and `ℒ_j(1) → ℒ(1)`."

The clause is taken over from the frozen `selects_of_weak_neumann` (the first conjunct of its
conclusion), with only the hypotheses that it needs, in the same form: `λ_j → λ` weakly on
`closure Ω` (against `C(closure Ω)`), `ℒ_j → ℒ` in `(W^{1,p}(Ω))'`, and
`λ_j(closure Ω) + ℒ_j(1) = 0` (`IsNeumannBalanced`). The field, the energy-measure property of
`λ_j`, the bound on their total variations and the solutions `U_j` are not used. The standing
assumptions on `Ω` and `p` are kept as binders.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

private theorem integral_one_eq_mass {X : Type*} [MeasurableSpace X] (σ : SignedMeasure X) :
    (∫ᵛ _ : X, (1 : ℝ) ∂<•σ) = σ Set.univ := by
  have : IsFiniteMeasure σ.variation := by
    rw [← σ.totalVariation_eq_variation]
    infer_instance
  rw [VectorMeasure.integral_const]
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_one]

/-- `thm3.n#balance`: if `λ_j → λ` weakly on `closure Ω`,
`ℒ_j → ℒ` in `(W^{1,p}(Ω))'` and `λ_j(closure Ω) + ℒ_j(1) = 0`, then `λ(closure Ω) + ℒ(1) = 0`. -/
theorem thm3_n.balance {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (_hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (_hp : 2 < p) (_hpn : p < n)
    (μ : SignedMeasure ↥(Problem.neumann.carrier Ω))
    (ℒ : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (μs : ℕ → SignedMeasure ↥(Problem.neumann.carrier Ω))
    (ℒs : ℕ → ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (_hμconv : ∀ φ : C(↥(Problem.neumann.carrier Ω), ℝ),
      Tendsto (fun j => ∫ᵛ x, φ x ∂<•(μs j)) atTop (𝓝 (∫ᵛ x, φ x ∂<•μ)))
    (_hℒ : Tendsto ℒs atTop (𝓝 ℒ))
    (_hbal : ∀ j, IsNeumannBalanced Ω hΩb p (μs j) (ℒs j)) :
    IsNeumannBalanced Ω hΩb p μ ℒ := by
  let one : ↥(Problem.neumann.testSubmodule Ω p) :=
    ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩
  have hmass : Tendsto (fun j => μs j Set.univ) atTop (𝓝 (μ Set.univ)) := by
    simpa only [ContinuousMap.const_apply, integral_one_eq_mass] using
      _hμconv (ContinuousMap.const _ (1 : ℝ))
  have hload : Tendsto (fun j => ℒs j one) atTop (𝓝 (ℒ one)) :=
    ((continuous_eval_const one).tendsto ℒ).comp _hℒ
  exact tendsto_nhds_unique_of_forall (hmass.add hload) tendsto_const_nhds _hbal

end PLaplace.Paper

end
