/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.IsStrictEnergyApproximationDirichlet
public import LeanPool.SolaUnique.Frozen.Solution.IsStrictEnergyApproximationNeumann
public import LeanPool.SolaUnique.Frozen.Solution.Selects
public import LeanPool.SolaUnique.Frozen.Solution.SatisfiesEnergyEquation
public import LeanPool.SolaUnique.Frozen.Basic.Trunc
public import LeanPool.SolaUnique.Paper.Intro.Datasol.SignedData
public import LeanPool.SolaUnique.Paper.Prelim.Centered
public import LeanPool.SolaUnique.Paper.Pure.EqJh
public import LeanPool.SolaUnique.Paper.Pure.Pureprop.Step3
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-!
# Pure strict selection (`pureprop`)

Proposition `pureprop`. Let `b = A + E` be a centered
field with recession rate in `Ω`, `λ` a finite signed measure on `𝓜` with `λ(Ω̄) = 0` in the Neumann
problem, and `g ∈ T_g` in the Dirichlet problem.

* (pu1) There is `u`, depending only on `b`, `λ` and `g`, selected (`Selects`, display (select),
  i.e. (eq:pure-conv) for all `1 ≤ s < s*`, `1 ≤ q < n/(n-1)`) by every strict energy
  approximation of `λ` for `b` with `ℒ_j = ℒ = 0` (the frozen `IsStrictEnergyApproximationDirichlet`
  / `…Neumann` with zero loads; the traces `g_j → g` belong to the approximation).
* (pu2) For every sequence `h_i > 0`, `h_i → 0`, the energy solutions with data `J_{h_i}λ dx`
  (`smoothMeasureDiscretization`, `eq:Jh`), trace `g` or zero mean, exist, and every such
  sequence of solutions is a strict energy approximation of `λ` (with `g_j = g`).
* (pu3) `u` has zero mean (Neumann) or trace `g` (Dirichlet); for every compact `K ⊂ Ω` there is
  `C_K`, uniform in `k`, with `∫_K |DT_k u|^p ≤ C_K k` for all `k > 0`; in the Neumann problem
  `T_k u ∈ W^{1,p}(Ω)` and `ν ∫_Ω |DT_k u|^p ≤ k ‖λ‖`.

Readings. The selected `u` belongs to `W^{1,1}(Ω)` (by (pu1) and `Selects`), so the trace of `u`
is the `W^{1,1}` trace: "`Tr u = g`" is stated as `u - G ∈ W^{1,1}_0(Ω)` for every lift `G` of `g`
(`zeroTraceSubspace Ω 1`), which is the kernel of the trace on `W^{1,1}` of a Lipschitz domain;
the proof uses the continuity of the trace on `W^{1,1}(Ω)`. `DT_k u` is
`1_{|u| < k} Du` for any weak gradient `Du` of `u` (quantified), as in `lem_chain`; the integrals in
(pu3) are lower integrals, so no integrability is presupposed. `ν` is the coercivity constant of
`b`: the Neumann bound is stated for every `ν, Λ` for which `b` satisfies the centered structure
`(bstruc)`. `‖λ‖ = |λ|(𝓜)`. The datum `f dx` of a density `f` is
`(volume.comap Subtype.val).withDensityᵥ f` on `𝓜`, as in the frozen `selects_of_sola_dirichlet`.
The energy solutions of (pu2) are written out as the body of `IsPureEnergySolution` (the frozen
equation with load `0`, and the trace or the mean), since that predicate takes the energy-measure
property of the datum as an argument.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

/-- `pureprop`: pure strict selection, clauses (pu1)–(pu3). -/
theorem pureprop {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b)
    (lam : SignedMeasure ↥(P.carrier Ω)) (hbal : P = Problem.neumann → lam Set.univ = 0)
    (g : PrescribedTrace P Ω hΩb hΩL p) :
    letI : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
    -- the datum `f dx` on `𝓜`
    let datum : ((Fin n → ℝ) → ℝ) → SignedMeasure ↥(P.carrier Ω) := fun f =>
      (volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
        (fun x => f (x : Fin n → ℝ))
    -- strict energy approximations `(λ_j, U_j)` of `λ` for `b`, with `ℒ_j = ℒ = 0`
    let IsApprox : (ℕ → SignedMeasure ↥(P.carrier Ω)) → (ℕ → SobolevSpace Ω p) → Prop :=
      match P, lam, g with
      | .dirichlet, lam, g => fun μs U => ∃ gs : ℕ → TraceSpace Ω hΩb hΩL p,
          IsStrictEnergyApproximationDirichlet Ω hΩb hΩL p b lam 0 g μs 0 gs U
      | .neumann, lam, _ => fun μs U =>
          IsStrictEnergyApproximationNeumann Ω hΩb hΩL p b lam 0 μs 0 U
    -- the trace of a lift `U ∈ W^{1,p}(Ω)` is `g`, respectively `∫_Ω U dx = 0`
    let Prescribed : SobolevSpace Ω p → Prop :=
      match P, g with
      | .dirichlet, g => fun U => Submodule.Quotient.mk U = g
      | .neumann, _ => fun U => ∫ x in (Ω : Set (Fin n → ℝ)), U.value x = 0
    ∃ u : (Fin n → ℝ) → ℝ,
      -- (pu1)
      (∀ (μs : ℕ → SignedMeasure ↥(P.carrier Ω)) (U : ℕ → SobolevSpace Ω p),
        IsApprox μs U → Selects Ω hΩb p hp hpn b U u) ∧
      -- (pu2)
      (∀ (h : ℕ → ℝ) (hh : ∀ i, 0 < h i), Tendsto h atTop (𝓝 0) →
        let μs : ℕ → SignedMeasure ↥(P.carrier Ω) := fun i =>
          datum ((smoothMeasureDiscretization Ω hΩb (h i) (hh i)).1 P lam)
        (∃ U : ℕ → SobolevSpace Ω p, ∀ i,
          SatisfiesEnergyEquation P Ω hΩb hΩL p b (μs i) 0 (U i) ∧ Prescribed (U i)) ∧
        ∀ U : ℕ → SobolevSpace Ω p,
          (∀ i, SatisfiesEnergyEquation P Ω hΩb hΩL p b (μs i) 0 (U i) ∧ Prescribed (U i)) →
          IsApprox μs U) ∧
      -- (pu3)
      (match P, g with
        | .dirichlet, g => ∀ G : SobolevSpace Ω p, Submodule.Quotient.mk G = g →
            ∃ w : ↥(zeroTraceSubspace Ω 1),
              (w : SobolevSpace Ω 1).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
                fun x => u x - G.value x
        | .neumann, _ => ∫ x in (Ω : Set (Fin n → ℝ)), u x = 0) ∧
      ∀ Du : (Fin n → ℝ) → (Fin n → ℝ), MemSobolev Ω 1 le_rfl u Du →
        (∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ (Ω : Set (Fin n → ℝ)) →
          ∃ C : ℝ, ∀ (k : ℝ), 0 < k →
            ∫⁻ x in K, ENNReal.ofReal (len (if |u x| < k then Du x else 0) ^ p) ≤
              ENNReal.ofReal (C * k)) ∧
        (P = Problem.neumann → ∀ (k : ℝ) (hk : 0 < k),
          MemSobolev Ω p (by linarith) (fun x => trunc k hk (u x))
            (fun x => if |u x| < k then Du x else 0) ∧
          ∀ ν Λ : ℝ, SatisfiesCenteredStructure Ω p hp hpn ν Λ b →
            ENNReal.ofReal ν * ∫⁻ x in (Ω : Set (Fin n → ℝ)),
                ENNReal.ofReal (len (if |u x| < k then Du x else 0) ^ p) ≤
              ENNReal.ofReal k * lam.totalVariation Set.univ) := by
  obtain ⟨u, hSelects, hBoundary, hTruncation⟩ :=
    pureprop.step3 P Ω hΩb hΩc hΩL p hp hpn b hb lam hbal g
  refine ⟨u, ?_, ?_, ?_, hTruncation⟩
  · intro μs U hU
    apply hSelects μs U
    cases P <;> exact hU
  · intro h hh hlim
    obtain ⟨_, hSolve, hStrict⟩ := pureprop.step1 P Ω hΩb hΩc hΩL p hp hpn b hb lam hbal g
    constructor
    · choose U hU using fun i => hSolve (h i) (hh i)
      exact ⟨U, hU⟩
    · intro U hU
      have ha := hStrict h hh hlim U hU
      cases P with
      | dirichlet => exact ⟨fun _ => g, ha⟩
      | neumann => exact ha
  · cases P <;> exact hBoundary

end PLaplace.Paper

end
