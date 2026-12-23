/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Sobolev.OneSobolev
public import LeanPool.SolaUnique.Frozen.Sobolev.ProblemTestSubmodule
public import LeanPool.SolaUnique.Frozen.Sobolev.TraceSpace
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceGrad
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceValue
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesGrowth
public import LeanPool.SolaUnique.Frozen.Basic.Dot
public import Mathlib.Analysis.Normed.Module.Dual
import LeanPool.SolaUnique.Paper.Prelim.Energylem.Dirichlet
import LeanPool.SolaUnique.Paper.Prelim.Energylem.Neumann
import LeanPool.SolaUnique.Paper.Prelim.Energylem.Stability
import LeanPool.SolaUnique.Paper.Prelim.Energylem.EnergyBound
import LeanPool.SolaUnique.Library.Common.Flux
import Mathlib.MeasureTheory.Function.Holder

/-!
# Existence, uniqueness and stability of energy solutions (`energylem`)

The standing assumptions
are explicit hypotheses: `Ω` bounded, connected, with Lipschitz boundary, and `2 < p < n`. The test
space `V` is `P.testSubmodule Ω p`, a load `F ∈ V'` is a continuous linear functional on it, and
`Tr U = g` is `Submodule.Quotient.mk U = g` in `TraceSpace`, as in the step files
`energylem.dirichlet`, `energylem.stability` and `energylem.energy_bound`. The equation states that
each integrand is integrable. The stability constant is chosen before `Λ` and `a`, so it depends
only on `Ω, p, ν`; the energy constant is chosen before `a`, so it depends only on `Ω, p, ν, Λ`.
-/

public section

open MeasureTheory

namespace PLaplace.Paper

/-- Growth and Hölder's inequality give the integrability required in the weak equation. -/
private theorem integrable_energy_pairing {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)]
    {hp : 2 < p} {hpn : p < (n : ℝ)} {ν Λ : ℝ} {hν : 0 < ν} {hνΛ : ν < Λ}
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (ha : IsCaratheodory Ω a) (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (U φ : SobolevSpace Ω p) :
    Integrable (fun x => dot (a x (WithLp.ofLp (U.grad x))) (WithLp.ofLp (φ.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hp₁ : 1 < p := one_lt_two.trans hp
  let : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) :=
    (Real.HolderConjugate.conjExponent hp₁).symm.ennrealOfReal
  have hflux := memLp_flux hp₁ ha.1 ha.2 (memLp_const (μ := μ) (1 : ℝ))
    (hg.mono fun _ hx z => (hx z z z).1) (Lp.memLp U.grad)
  let ip : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ
  have h := memLp_one_iff_integrable.1 (ip.memLp_of_bilin 1 hflux (Lp.memLp φ.grad))
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  change inner ℝ (WithLp.toLp 2 (a x (WithLp.ofLp (U.grad x)))) (φ.grad x) = _
  rw [PiLp.inner_apply]
  unfold dot
  exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

private theorem neumann_energy_solutions {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    {p : ℝ} [Fact (1 ≤ p)] {hp : 2 < p} {hpn : p < (n : ℝ)} {ν Λ : ℝ}
    {hν : 0 < ν} {hνΛ : ν < Λ}
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (ha : IsCaratheodory Ω a) (hg : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (F : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ) :
    let one : SobolevSpace Ω p := oneSobolev Ω hΩb p
    let solves (U : SobolevSpace Ω p) : Prop :=
      ∀ φ : ↥(Problem.neumann.testSubmodule Ω p),
        let f := fun x => dot (a x (WithLp.ofLp (U.grad x)))
          (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))
        Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
          ∫ x in (Ω : Set (Fin n → ℝ)), f x = F φ
    (F ⟨one, Submodule.mem_top⟩ = 0 →
      (∃! U : SobolevSpace Ω p,
        (∫ x in (Ω : Set (Fin n → ℝ)), U.value x) = 0 ∧ solves U) ∧
      ∀ U U' : SobolevSpace Ω p, solves U → solves U' → ∃ k : ℝ, U' = U + k • one) ∧
    (F ⟨one, Submodule.mem_top⟩ ≠ 0 → ∀ U : SobolevSpace Ω p, ¬ solves U) := by
  intro one solves
  let toTest : SobolevSpace Ω p →L[ℝ] ↥(Problem.neumann.testSubmodule Ω p) :=
    Submodule.topEquiv.symm.toLinearMap.mkContinuous 1 (fun _ => by rw [one_mul]; rfl)
  let F' : SobolevSpace Ω p →L[ℝ] ℝ := F.comp toTest
  have hSolves (U : SobolevSpace Ω p) : solves U ↔
      ∀ φ : SobolevSpace Ω p,
        (∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (U.grad x)))
            (WithLp.ofLp (φ.grad x))) = F' φ := by
    constructor
    · intro h φ
      exact (h (toTest φ)).2
    · intro h φ
      exact ⟨integrable_energy_pairing hΩb ha hg U φ, h φ⟩
  obtain ⟨hCompatible, hIncompatible⟩ :=
    energylem.neumann Ω p hΩb hΩc hΩL hp hpn ν Λ hν hνΛ a ha hg F'
  constructor
  · intro hF
    obtain ⟨⟨U₀, ⟨hMean, hEq⟩, hUnique⟩, hTranslate⟩ := hCompatible hF
    refine ⟨⟨U₀, ⟨hMean, (hSolves U₀).2 hEq⟩, ?_⟩, ?_⟩
    · intro U hU
      exact hUnique U ⟨hU.1, (hSolves U).1 hU.2⟩
    · intro U U' hU hU'
      obtain ⟨k, hk⟩ := hTranslate U₀ hMean hEq U ((hSolves U).1 hU)
      obtain ⟨k', hk'⟩ := hTranslate U₀ hMean hEq U' ((hSolves U').1 hU')
      change U - U₀ = k • one at hk
      change U' - U₀ = k' • one at hk'
      refine ⟨k' - k, ?_⟩
      calc
        U' = U₀ + k' • one := eq_add_of_sub_eq' hk'
        _ = (U₀ + k • one) + (k' - k) • one := by rw [sub_smul]; abel
        _ = U + (k' - k) • one := by rw [← eq_add_of_sub_eq' hk]
  · intro hF U hU
    exact hIncompatible hF ⟨U, (hSolves U).1 hU⟩

/-- `energylem`: (e1) unique Dirichlet energy solutions, (e2) Neumann
energy solutions, unique with zero mean, unique up to constants, and absent when `F(1) ≠ 0`,
(e3) dual-norm stability and the energy bound. -/
theorem energylem {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) (hp : 2 < p) (hpn : p < (n : ℝ)) (ν : ℝ) (hν : 0 < ν) :
    letI : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ (Λ : ℝ) (hνΛ : ν < Λ),
      ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)),
        IsCaratheodory Ω a → SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a →
        let solves (P : Problem) (F : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
            (U : SobolevSpace Ω p) : Prop :=
          ∀ φ : ↥(P.testSubmodule Ω p),
            Integrable (fun x => dot (a x (WithLp.ofLp (U.grad x)))
                (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)))
              (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
            ∫ x in (Ω : Set (Fin n → ℝ)),
              dot (a x (WithLp.ofLp (U.grad x)))
                (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) = F φ
        -- (e1) Dirichlet
        (∀ (F : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
            (g : TraceSpace Ω hΩb hΩL p),
          ∃! U : SobolevSpace Ω p, Submodule.Quotient.mk U = g ∧ solves .dirichlet F U) ∧
        -- (e2) Neumann
        (∀ F : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ,
          (F ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩ = 0 →
            (∃! U : SobolevSpace Ω p,
              (∫ x in (Ω : Set (Fin n → ℝ)), U.value x) = 0 ∧ solves .neumann F U) ∧
            ∀ U U' : SobolevSpace Ω p, solves .neumann F U → solves .neumann F U' →
              ∃ k : ℝ, U' = U + k • oneSobolev Ω hΩb p) ∧
          (F ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩ ≠ 0 →
            ∀ U : SobolevSpace Ω p, ¬ solves .neumann F U)) ∧
        -- (e3) stability
        (∀ (F₁ F₂ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
            (U₁ U₂ : SobolevSpace Ω p),
          solves .dirichlet F₁ U₁ → solves .dirichlet F₂ U₂ →
          (Submodule.Quotient.mk U₁ : TraceSpace Ω hΩb hΩL p) = Submodule.Quotient.mk U₂ →
          ‖U₁ - U₂‖ ^ (p - 1) ≤ c₁ * ‖F₁ - F₂‖) ∧
        (∀ (F₁ F₂ : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
            (U₁ U₂ : SobolevSpace Ω p),
          solves .neumann F₁ U₁ → solves .neumann F₂ U₂ →
          (∫ x in (Ω : Set (Fin n → ℝ)), U₁.value x) = 0 →
          (∫ x in (Ω : Set (Fin n → ℝ)), U₂.value x) = 0 →
          ‖U₁ - U₂‖ ^ (p - 1) ≤ c₁ * ‖F₁ - F₂‖) ∧
        -- (e3) energy bound
        (∀ (F : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
            (g : TraceSpace Ω hΩb hΩL p) (U : SobolevSpace Ω p),
          Submodule.Quotient.mk U = g → solves .dirichlet F U →
          ‖U.grad‖ ≤ c₂ * (1 + ‖F‖ ^ (1 / (p - 1)) + ‖g‖)) ∧
        (∀ F : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ,
          F ⟨oneSobolev Ω hΩb p, Submodule.mem_top⟩ = 0 →
          ∀ U : SobolevSpace Ω p, (∫ x in (Ω : Set (Fin n → ℝ)), U.value x) = 0 →
          solves .neumann F U →
          ‖U.grad‖ ≤ c₂ * (1 + ‖F‖ ^ (1 / (p - 1)))) := by
  let hpFact : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
  refine (energylem.stability Ω hΩb hΩc hΩL p hp hpn ν hν).elim fun c₁ hStability => ?_
  refine ⟨c₁, hStability.1, ?_⟩
  intro Λ hνΛ
  refine (@energylem.energy_bound n Ω hΩb hΩc hΩL p hpFact hp hpn ν Λ hν hνΛ).elim
    fun c₂ hEnergy => ?_
  refine ⟨c₂, hEnergy.1, ?_⟩
  intro a ha hg solves
  have hStable := hStability.2 Λ hνΛ a ha hg
  have hBound := hEnergy.2 a ha hg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F g
    exact (energylem.dirichlet Ω p hΩb hΩc hΩL hp hpn ν Λ hν hνΛ a ha hg F g).2
  · exact @neumann_energy_solutions n Ω hΩb hΩc hΩL p hpFact hp hpn ν Λ hν hνΛ a ha hg
  · intro F₁ F₂ U₁ U₂ h₁ h₂ hTrace
    exact hStable.1 F₁ F₂ U₁ U₂ (fun φ => (h₁ φ).2) (fun φ => (h₂ φ).2) hTrace
  · intro F₁ F₂ U₁ U₂ h₁ h₂ hMean₁ hMean₂
    exact hStable.2 F₁ F₂ U₁ U₂ (fun φ => (h₁ φ).2) (fun φ => (h₂ φ).2) hMean₁ hMean₂
  · intro F g U hTrace h
    exact hBound.1 F g U hTrace (fun φ => (h φ).2)
  · intro F hF U hMean h
    exact hBound.2 F hF U hMean (fun φ => (h φ).2)

end PLaplace.Paper

end
