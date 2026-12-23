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

import LeanPool.SolaUnique.Paper.Loads.Loads.Step3
import LeanPool.SolaUnique.Paper.Loads.Loads.DiscreteSelection
import LeanPool.SolaUnique.Paper.Loads.Loads.LoadStability

/-!
# Selection with a dual load (`prop:loads`)

Proposition `prop:loads`. Let `b = A + E` be a centered
field with recession rate in `Ω`, `λ` a finite signed measure on `𝓜`, `ℒ ∈ V'`, `g ∈ T_g` in the
Dirichlet problem, and `λ(Ω̄) + ℒ(1) = 0` in the Neumann problem (`IsNeumannBalanced`).

* (lo1) There is `u = u[b, λ, ℒ, g]` selected (`Selects`, (eq:loads-conv)) by every strict energy
  approximation `(λ_j, ℒ_j, U_j)` of `(λ, ℒ)` for `b` (frozen `IsStrictEnergyApproximationDirichlet`
  / `…Neumann`, the traces `g_j → g` being part of the approximation); `u` has trace `g`
  (Dirichlet) or zero mean (Neumann).
* (lo2) For every sequence `h_i > 0`, `h_i → 0`, the energy solutions `U_{h_i}` for the data
  `(J_{h_i}λ dx, ℒ)`, with trace `g` or zero mean, are selected: they converge to `u` in the sense
  of (eq:loads-conv).
* (lo3) For loads `ℒ₁, ℒ₂ ∈ V'` (balanced with the same `λ` in the Neumann problem) and their
  selections `u₁, u₂` (same `λ`, same `g`), `u₁ - u₂ ∈ V` and
  `‖u₁ - u₂‖_{W^{1,p}}^{p-1} ≤ c ‖ℒ₁ - ℒ₂‖_{V'}` with `c ≡ c(Ω, p, ν)`.

Readings. The constant `c` depends only on `Ω`, `p`, `ν`: it is chosen after `Ω`, `p` and the
coercivity constant `ν`, and before the problem, the field, the data and the loads. The field is
then any centered field with recession rate whose centered structure `(bstruc)` holds with this `ν`
(and some `Λ`); every centered field has such a `ν`, so no field is excluded. Clause (lo3) is about
`b`, `λ`, `g` and two loads, so it does not mention the fixed load `ℒ` of (lo1)–(lo2). "The
selection
`u_ι = u[b, λ, ℒ_ι, g]`" is characterized as in (lo1): every strict energy approximation of
`(λ, ℒ_ι)` (with traces to `g`) selects `u_ι`; by (lo2) such approximations exist, so this
determines `u_ι` a.e. "`u₁ - u₂ ∈ V`" is an element `w` of `V = P.testSubmodule Ω p` whose value is
`u₁ - u₂` a.e. in `Ω`, and the norm is that of `w`. The trace of `u ∈ W^{1,1}(Ω)` is read as in
`pureprop`: `u - G ∈ W^{1,1}_0(Ω)` for every lift `G` of `g`. The energy solutions of (lo2) are the
frozen equation with load `ℒ` and datum `J_hλ dx`, with the trace or the mean, as in `pureprop`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

private theorem selection_for_load {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν : ℝ) (hν : 0 < ν) (P : Problem)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b)
    (Λ : ℝ) (hbstruct : SatisfiesCenteredStructure Ω p hp hpn ν Λ b)
    (lam : SignedMeasure ↥(P.carrier Ω)) (g : PrescribedTrace P Ω hΩb hΩL p)
    (L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) :
    letI : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
    (match P, lam, L with
      | .dirichlet, _, _ => True
      | .neumann, lam, L => IsNeumannBalanced Ω hΩb p lam L) →
    ∃ u : (Fin n → ℝ) → ℝ,
      (∀ (μs : ℕ → SignedMeasure ↥(P.carrier Ω))
        (Ls : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (U : ℕ → SobolevSpace Ω p),
        (match P, lam, g, L, μs, Ls with
          | .dirichlet, lam, g, L, μs, Ls => ∃ gs : ℕ → TraceSpace Ω hΩb hΩL p,
              IsStrictEnergyApproximationDirichlet Ω hΩb hΩL p b lam L g μs Ls gs U
          | .neumann, lam, _, L, μs, Ls =>
              IsStrictEnergyApproximationNeumann Ω hΩb hΩL p b lam L μs Ls U) →
        Selects Ω hΩb p hp hpn b U u) ∧
      match P, g with
      | .dirichlet, g => ∀ G : SobolevSpace Ω p, Submodule.Quotient.mk G = g →
          ∃ w : ↥(zeroTraceSubspace Ω 1),
            (w : SobolevSpace Ω 1).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
              fun x => u x - G.value x
      | .neumann, _ => ∫ x in (Ω : Set (Fin n → ℝ)), u x = 0 := by
  intro hbal
  obtain ⟨_, _, hselection⟩ := prop_loads.step3 Ω hΩb hΩc hΩL p hp hpn ν hν
  have h := hselection P b hb Λ hbstruct lam g L (by cases P <;> exact hbal)
  have hu := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  refine ⟨hu.choose, ?_, ?_⟩
  · intro μs Ls U ha
    cases P <;> exact hu.choose_spec.2.2.2.2.1 μs Ls U ha
  · cases P <;> exact hu.choose_spec.2.2.2.2.2

/-- `prop:loads`: selection with a dual load, clauses (lo1)–(lo3), with
`c ≡ c(Ω, p, ν)`. -/
theorem prop_loads {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (ν : ℝ) :
    letI : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
    ∃ c : ℝ, 0 < c ∧
      ∀ (P : Problem) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)),
        IsCenteredFieldWithRecessionRate Ω p hp hpn b →
        ∀ Λ : ℝ, SatisfiesCenteredStructure Ω p hp hpn ν Λ b →
        ∀ (lam : SignedMeasure ↥(P.carrier Ω)) (g : PrescribedTrace P Ω hΩb hΩL p),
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
          -- `u` has trace `g` (in `W^{1,1}`), respectively zero mean
          let Normalized : ((Fin n → ℝ) → ℝ) → Prop :=
            match P, g with
            | .dirichlet, g => fun u => ∀ G : SobolevSpace Ω p, Submodule.Quotient.mk G = g →
                ∃ w : ↥(zeroTraceSubspace Ω 1),
                  (w : SobolevSpace Ω 1).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
                    fun x => u x - G.value x
            | .neumann, _ => fun u => ∫ x in (Ω : Set (Fin n → ℝ)), u x = 0
          (∀ ℒ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ, Balanced ℒ →
            ∃ u : (Fin n → ℝ) → ℝ,
              -- (lo1)
              ((∀ (μs : ℕ → SignedMeasure ↥(P.carrier Ω))
                  (ℒs : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (U : ℕ → SobolevSpace Ω p),
                  IsApprox ℒ μs ℒs U → Selects Ω hΩb p hp hpn b U u) ∧
                Normalized u) ∧
              -- (lo2)
              ∀ (h : ℕ → ℝ) (hh : ∀ i, 0 < h i), Tendsto h atTop (𝓝 0) →
                ∀ U : ℕ → SobolevSpace Ω p,
                  (∀ i, SatisfiesEnergyEquation P Ω hΩb hΩL p b
                      ((volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
                        (fun x => (smoothMeasureDiscretization Ω hΩb (h i) (hh i)).1 P lam
                          (x : Fin n → ℝ)))
                      ℒ (U i) ∧ Prescribed (U i)) →
                  Selects Ω hΩb p hp hpn b U u) ∧
          -- (lo3)
          ∀ ℒ₁ ℒ₂ : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ, Balanced ℒ₁ → Balanced ℒ₂ →
            ∀ u₁ u₂ : (Fin n → ℝ) → ℝ,
              (∀ (μs : ℕ → SignedMeasure ↥(P.carrier Ω))
                  (ℒs : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (U : ℕ → SobolevSpace Ω p),
                  IsApprox ℒ₁ μs ℒs U → Selects Ω hΩb p hp hpn b U u₁) →
              (∀ (μs : ℕ → SignedMeasure ↥(P.carrier Ω))
                  (ℒs : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (U : ℕ → SobolevSpace Ω p),
                  IsApprox ℒ₂ μs ℒs U → Selects Ω hΩb p hp hpn b U u₂) →
              ∃ w : ↥(P.testSubmodule Ω p),
                (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
                  (fun x => u₁ x - u₂ x) ∧
                ‖(w : SobolevSpace Ω p)‖ ^ (p - 1) ≤ c * ‖ℒ₁ - ℒ₂‖ := by
  by_cases hν : 0 < ν
  · obtain ⟨c, hc, hstability⟩ := prop_loads.load_stability Ω hΩb hΩc hΩL p hp hpn ν
    refine ⟨c, hc, ?_⟩
    intro P b hb Λ hbstruct lam g Balanced IsApprox Prescribed Normalized
    constructor
    · intro L hbal
      obtain ⟨u, hselect, hnorm⟩ :=
        selection_for_load Ω hΩb hΩc hΩL p hp hpn ν hν P b hb Λ hbstruct lam g L
          (by cases P <;> exact hbal)
      have hs (μs : ℕ → SignedMeasure ↥(P.carrier Ω))
          (Ls : ℕ → ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (U : ℕ → SobolevSpace Ω p)
          (ha : IsApprox L μs Ls U) : Selects Ω hΩb p hp hpn b U u := by
        cases P <;> exact hselect μs Ls U ha
      refine ⟨u, ⟨hs, ?_⟩, ?_⟩
      · cases P <;> exact hnorm
      · intro h hh ht U hU
        cases P <;> exact prop_loads.discrete_selection Ω hΩb hΩc hΩL p hp hpn _ b hb lam g L
          hbal u hs h hh ht U hU
    · intro L₁ L₂ h₁ h₂ u₁ u₂ hu₁ hu₂
      cases P <;> exact
        (hstability _ b hb Λ hbstruct lam g L₁ L₂ h₁ h₂ u₁ u₂ hu₁ hu₂).2
  · exact ⟨1, zero_lt_one, fun _ _ _ _ hb => (hν hb.2.1).elim⟩

end PLaplace.Paper

end
