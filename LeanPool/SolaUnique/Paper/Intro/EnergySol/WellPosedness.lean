/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.IsEnergyDirichletSolution
public import LeanPool.SolaUnique.Frozen.Solution.IsEnergyNeumannSolution
public import LeanPool.SolaUnique.Frozen.Solution.IsNeumannBalanced
public import LeanPool.SolaUnique.Frozen.Measure.IsEnergyMeasure
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesGrowth
import LeanPool.SolaUnique.Library.DMOP.ForwardLevels.Levels.RampTests
import LeanPool.SolaUnique.Paper.Intro.Ssol.ExtendPairing
import LeanPool.SolaUnique.Paper.Prelim.Energylem
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-!
# Well-posedness of energy solutions (`energy-sol#well-posedness`)

In the paper: for an energy measure `λ` and a load `ℒ ∈ V'`, an energy solution
satisfies (energy-sol), "with `Tr U = g` in the Dirichlet problem. In the Neumann problem this
requires the balance condition `λ(Ω̄) + ℒ(1) = 0`, and the energy solution is then unique up to
additive constants, while it is unique in the Dirichlet problem, see Lemma `energylem`." The proof
applies `energylem` to `F(φ) = ⟨λ, φ⟩ + ℒ(φ)`.

* The setting: `Ω` bounded, connected, with Lipschitz boundary, `2 < p < n`, and
  `a` Carathéodory with (growth) for `0 < ν < Λ`. `λ` is an energy measure on `𝓜`
  (`IsEnergyMeasure`), `ℒ ∈ V'`, and `g ∈ T_g` in the Dirichlet problem.
* Dirichlet: for every `g` there is exactly one energy solution with trace `g` (existence is
  "it is unique" together with `energylem` (e1), which the sentence cites).
* Neumann: a solution exists if and only if the balance condition holds ("this requires", and
  `energylem` (e2) for the converse); under it there is exactly one solution with zero mean, and any
  two solutions differ by a constant, written as in `energylem` (e2).
-/

public section

open MeasureTheory
open scoped ContDiff

namespace PLaplace.Paper

/-- The extension of a Neumann energy measure evaluated on one is its total signed mass. -/
private theorem energy_pairing_one {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))} {p : ℝ} [Fact (1 ≤ p)]
    {lam : SignedMeasure ↥(Problem.neumann.carrier Ω)}
    {L : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ}
    (hL : IsEnergyPairing Problem.neumann Ω hΩb hΩL p lam L) :
    L ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩ = lam Set.univ := by
  let : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hone : ⇑(oneSobolev Ω hΩb p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun _ => (1 : ℝ) :=
    (memLp_const (1 : ℝ)).coeFn_toLp
  have hsmooth : Problem.neumann.IsSmoothTest Ω (fun _ => (1 : ℝ)) := by
    change ContDiff ℝ ∞ (fun _ : Fin n → ℝ => (1 : ℝ))
    exact contDiff_const
  obtain ⟨w, hw, _, hval⟩ := hL _ hsmooth
  have hwone : w = ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩ :=
    Subtype.ext (DMOP.DL1_ext_of_value hΩb (hw.trans hone.symm))
  let : IsFiniteMeasure lam.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  rw [← hwone, hval, VectorMeasure.integral_const]
  simp

/-- `energy-sol#well-posedness`: unique Dirichlet energy solutions with
prescribed trace; Neumann energy solutions exist iff `λ(Ω̄) + ℒ(1) = 0`, and then exactly one has
zero mean and all are its translates. -/
theorem energy_sol.well_posedness {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) (hp : 2 < p) (hpn : p < (n : ℝ)) (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a) :
    letI : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
    -- Dirichlet
    (∀ (lam : SignedMeasure ↥(Problem.dirichlet.carrier Ω)),
      IsEnergyMeasure Problem.dirichlet Ω hΩb p lam →
      ∀ (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ) (g : TraceSpace Ω hΩb hΩL p),
        ∃! U : SobolevSpace Ω p, IsEnergyDirichletSolution Ω hΩb hΩL p a lam ℒ g U) ∧
    -- Neumann
    (∀ (lam : SignedMeasure ↥(Problem.neumann.carrier Ω)),
      IsEnergyMeasure Problem.neumann Ω hΩb p lam →
      ∀ ℒ : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ,
        ((∃ U : SobolevSpace Ω p, IsEnergyNeumannSolution Ω hΩb hΩL p a lam ℒ U) ↔
          IsNeumannBalanced Ω hΩb p lam ℒ) ∧
        (IsNeumannBalanced Ω hΩb p lam ℒ →
          (∃! U : SobolevSpace Ω p, (∫ x in (Ω : Set (Fin n → ℝ)), U.value x) = 0 ∧
            IsEnergyNeumannSolution Ω hΩb hΩL p a lam ℒ U) ∧
          ∀ U U' : SobolevSpace Ω p, IsEnergyNeumannSolution Ω hΩb hΩL p a lam ℒ U →
            IsEnergyNeumannSolution Ω hΩb hΩL p a lam ℒ U' →
            ∃ k : ℝ, U' = U + k • oneSobolev Ω hΩb p)) := by
  let : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
  obtain ⟨_, _, hEnergy⟩ := energylem Ω hΩb hΩc hΩL p hp hpn ν hν
  obtain ⟨_, _, hEnergy⟩ := hEnergy Λ hνΛ
  obtain ⟨hDirichlet, hNeumann, _⟩ := hEnergy a ha hgrowth
  have equation (P : Problem) (lam : SignedMeasure ↥(P.carrier Ω))
      (ℒ L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
      (hL : IsEnergyPairing P Ω hΩb hΩL p lam L)
      (hUnique : ∀ L', IsEnergyPairing P Ω hΩb hΩL p lam L' → L' = L)
      (U : SobolevSpace Ω p) :
      SatisfiesEnergyEquation P Ω hΩb hΩL p a lam ℒ U ↔
        ∀ φ : ↥(P.testSubmodule Ω p),
          Integrable (fun x => dot (a x (WithLp.ofLp (U.grad x)))
              (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)))
            (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
          ∫ x in (Ω : Set (Fin n → ℝ)),
            dot (a x (WithLp.ofLp (U.grad x))) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) =
              (L + ℒ) φ := by
    simp only [SatisfiesEnergyEquation, add_apply]
    constructor
    · rintro ⟨L', hL', hEquation⟩
      rwa [hUnique L' hL'] at hEquation
    · exact fun hEquation => ⟨L, hL, hEquation⟩
  constructor
  · intro lam hlam ℒ g
    obtain ⟨L, hL, hUnique⟩ :=
      ssol.extend_pairing .dirichlet Ω hΩb hΩc hΩL p hp hpn lam hlam
    refine (existsUnique_congr fun U => ?_).mp (hDirichlet (L + ℒ) g)
    exact and_comm.trans ((equation .dirichlet lam ℒ L hL hUnique U).symm.and Iff.rfl)
  · intro lam hlam ℒ
    obtain ⟨L, hL, hUnique⟩ :=
      ssol.extend_pairing .neumann Ω hΩb hΩc hΩL p hp hpn lam hlam
    have hEquation (U : SobolevSpace Ω p) := equation .neumann lam ℒ L hL hUnique U
    have hBalance :
        (L + ℒ) ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩ = 0 ↔
          IsNeumannBalanced Ω hΩb p lam ℒ := by
      rw [IsNeumannBalanced, add_apply, energy_pairing_one hL]
    obtain ⟨hBalanced, hUnbalanced⟩ := hNeumann (L + ℒ)
    have hSolved (hb : IsNeumannBalanced Ω hΩb p lam ℒ) :=
      hBalanced (hBalance.mpr hb)
    constructor
    · constructor
      · rintro ⟨U, hU⟩
        by_contra hb
        exact hUnbalanced (fun h => hb (hBalance.mp h)) U ((hEquation U).mp hU)
      · intro hb
        obtain ⟨U, hU, _⟩ := (hSolved hb).1
        exact ⟨U, (hEquation U).mpr hU.2⟩
    · intro hb
      obtain ⟨hNormalized, hTranslate⟩ := hSolved hb
      refine ⟨(existsUnique_congr fun U => Iff.rfl.and (hEquation U).symm).mp hNormalized, ?_⟩
      exact fun U U' hU hU' => hTranslate U U' ((hEquation U).mp hU) ((hEquation U').mp hU')

end PLaplace.Paper

end
