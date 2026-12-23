/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.IsStrictEnergyApproximationDirichlet
public import LeanPool.SolaUnique.Frozen.Solution.IsStrictEnergyApproximationNeumann
public import LeanPool.SolaUnique.Frozen.Solution.IsNeumannBalanced
public import LeanPool.SolaUnique.Frozen.Solution.Selects
public import LeanPool.SolaUnique.Frozen.Solution.SatisfiesEnergyEquation
public import LeanPool.SolaUnique.Paper.Intro.Datasol.SignedData
public import LeanPool.SolaUnique.Paper.Prelim.Centered
public import LeanPool.SolaUnique.Paper.Pure.EqJh
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

import LeanPool.SolaUnique.Paper.Loads.Loads.DiscreteExists

/-!
# The discretized data select the selection (`prop:loads#discrete-selection`)

Clause (lo2) of Proposition `prop:loads`: "The
energy solutions `U_h` for the data `(J_h λ dx, ℒ)`, with trace `g` or zero mean, converge to `u` in
the sense of (eq:loads-conv) as `h → 0`." The proof: by Lemma `lem:Jh` the data are balanced and
converge strictly, the energy solutions exist by Lemma `energylem`, and along every sequence
`h → 0` they form a strict energy approximation, so that the assertion follows from (lo1).

The clause (lo2) of `prop_loads`, word for word, in the setting of `prop_loads` (`b = A + E`
centered with recession rate, `λ` finite signed on `𝓜`, `ℒ ∈ V'`, `g ∈ T_g`, and the balance
`λ(Ω̄) + ℒ(1) = 0` in the Neumann problem), for a function `u` that is the selection of (lo1): every
strict energy approximation of `(λ, ℒ)` for `b` selects `u` (`Selects`, (eq:loads-conv)). The local
definitions `Balanced`, `IsApprox` and `Prescribed` are those of `prop_loads`. The constant of (lo3)
and the normalization of `u` do not enter.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

/-- `prop:loads#discrete-selection` (clause (lo2) of `prop_loads`): along every
sequence `h_i → 0`, the energy solutions for the data `(J_{h_i} λ dx, ℒ)` with trace `g` or zero
mean
converge to the selection `u` in the sense of (eq:loads-conv). -/
theorem prop_loads.discrete_selection {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (P : Problem)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b)
    (lam : SignedMeasure ↥(P.carrier Ω)) (g : PrescribedTrace P Ω hΩb hΩL p)
    (ℒ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) :
    -- the balance `λ(Ω̄) + ℒ(1) = 0` in the Neumann problem
    let Balanced : (↥(P.testSubmodule Ω p) →L[ℝ] ℝ) → Prop :=
      match P, lam with
      | .dirichlet, _ => fun _ => True
      | .neumann, lam => fun ℒ => IsNeumannBalanced Ω hΩb p lam ℒ
    -- strict energy approximations `(λ_j, ℒ_j, U_j)` of `(λ, ℒ)` for `b`
    let IsApprox : (↥(P.testSubmodule Ω p) →L[ℝ] ℝ) → (ℕ → SignedMeasure ↥(P.carrier Ω)) →
        (ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) → (ℕ → SobolevSpace Ω p) → Prop :=
      match P, lam, g with
      | .dirichlet, lam, g => fun ℒ μs ℒs U => ∃ gs : ℕ → TraceSpace Ω hΩb hΩL p,
          IsStrictEnergyApproximationDirichlet Ω hΩb hΩL p b lam ℒ g μs ℒs gs U
      | .neumann, lam, _ => fun ℒ μs ℒs U =>
          IsStrictEnergyApproximationNeumann Ω hΩb hΩL p b lam ℒ μs ℒs U
    -- the trace of a lift `U ∈ W^{1,p}(Ω)` is `g`, respectively `∫_Ω U dx = 0`
    let Prescribed : SobolevSpace Ω p → Prop :=
      match P, g with
      | .dirichlet, g => fun U => Submodule.Quotient.mk U = g
      | .neumann, _ => fun U => ∫ x in (Ω : Set (Fin n → ℝ)), U.value x = 0
    Balanced ℒ →
    ∀ u : (Fin n → ℝ) → ℝ,
      -- `u` is the selection of (lo1)
      (∀ (μs : ℕ → SignedMeasure ↥(P.carrier Ω))
          (ℒs : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (U : ℕ → SobolevSpace Ω p),
          IsApprox ℒ μs ℒs U → Selects Ω hΩb p hp hpn b U u) →
      -- (lo2)
      ∀ (h : ℕ → ℝ) (hh : ∀ i, 0 < h i), Tendsto h atTop (𝓝 0) →
        ∀ U : ℕ → SobolevSpace Ω p,
          (∀ i, SatisfiesEnergyEquation P Ω hΩb hΩL p b
              ((volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
                (fun x => (smoothMeasureDiscretization Ω hΩb (h i) (hh i)).1 P lam
                  (x : Fin n → ℝ)))
              ℒ (U i) ∧ Prescribed (U i)) →
          Selects Ω hΩb p hp hpn b U u := by
  intro Balanced IsApprox Prescribed hbal u hu h hh hlim U hU
  let μs (i : ℕ) :=
    (volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
      (fun x => (smoothMeasureDiscretization Ω hΩb (h i) (hh i)).1 P lam (x : Fin n → ℝ))
  apply hu μs (fun _ => ℒ) U
  cases P with
  | dirichlet =>
    exact ⟨fun _ => g,
      (prop_loads.discrete_exists Ω hΩb hΩc hΩL p hp hpn .dirichlet b hb lam g ℒ hbal).2
        h hh hlim U hU⟩
  | neumann =>
    exact (prop_loads.discrete_exists Ω hΩb hΩc hΩL p hp hpn .neumann b hb lam g ℒ hbal).2
      h hh hlim U hU

end PLaplace.Paper

end
