/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.ItoLocal

/-! # Local Brownian integrals and stopping intervals

Predictable inputs of finite pathwise energy and their local continuous
integrals, as used in [BI-3.4a].
-/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

/-- The squared input is Lebesgue integrable up to the horizon on almost
every path. This is finite pathwise energy in [BI-3.4a], without an
expectation bound. The time measure is the factor of `timeProbabilityMeasure`.
-/
def HasFiniteEnergyOn
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (T : ℝ≥0) (P : Measure Ω) (H : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂P, Integrable (fun v : ℝ≥0 => (H v ω) ^ 2)
    (Measure.map Real.toNNReal (volume.restrict (Set.Icc (0 : ℝ) (T : ℝ))))

/-- A predictable input of finite pathwise energy has increasing bounded
localizing stopping times whose truncated inputs belong to the closed
elementary L² domain. The stops eventually equal the horizon on almost
every path. This is the energy localization in [BI-3.4a]. -/
theorem exists_localized_inputs_of_predictable_finite_energy
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {T : ℝ≥0} {P : Measure Ω} [IsProbabilityMeasure P]
    (H : ℝ≥0 → Ω → ℝ)
    (hHpredictable : IsStronglyPredictable ℱ H)
    (hHenergy : HasFiniteEnergyOn T P H) :
    ∃ ρ : ℕ → Ω → Set.Iic T,
      (∀ n, IsStoppingTime ℱ (fun ω => ((ρ n ω).val : WithTop ℝ≥0))) ∧
      (∀ ω, Monotone (fun n => ρ n ω)) ∧
      (∀ᵐ ω ∂P, ∀ᶠ n in atTop, ρ n ω = ⟨T, le_rfl⟩) ∧
      ∀ n, ∃ f : elementaryIntegralDomain ℱ T P,
        ∀ᵐ z ∂timeProbabilityMeasure T P,
          f.val z = if z.1 ≤ (ρ n z.2).val then H z.1 z.2 else 0 := by
  -- Finite pathwise energy gives the finite clock required for energy stopping.
  apply exists_localized_inputs_of_predictable_energy H hHpredictable
  filter_upwards [hHenergy] with ω hω
  rw [withDensity_apply _ measurableSet_Iic]
  exact ne_of_lt ((hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))).mp hω.restrict.hasFiniteIntegral)

/-- Every predictable real input with finite pathwise energy has an
adapted continuous local Brownian integral in the original filtration.
No continuity of the input or expectation bound on its energy is assumed;
this is the local construction in [BI-3.4a]. -/
theorem exists_localBrownianIntegral_of_predictable_finite_energy_provider
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P) (i : ι)
    (H : ℝ≥0 → Ω → ℝ)
    (hHpredictable : IsStronglyPredictable ℱ H)
    (hHenergy : HasFiniteEnergyOn T P H) :
    ∃ I : Set.Iic T → Ω → ℝ,
      IsLocalBrownianIntegral hB i (fun u ω => H u.val ω) I := by
  have : IsProbabilityMeasure P := hB.probability
  -- Stop the energy, then glue the consistent continuous L² integrals.
  obtain ⟨ρ, hρ, hmono, htop, hf⟩ :=
    exists_localized_inputs_of_predictable_finite_energy H hHpredictable hHenergy
  apply exists_localBrownianIntegral_of_localized_inputs hB i (fun u ω => H u.val ω)
    ρ hρ hmono htop
  intro n
  obtain ⟨f, hfn⟩ := hf n
  exact ⟨f, hfn.mono (fun _ hz _ => hz)⟩

/-- The input masked between bounded stopping times has an adapted
continuous local Brownian integral. On one event it is the difference of
the supplied integral at the clipped stops, simultaneously at every
endpoint. At the horizon this gives `J_T = I_τ - I_σ`, including equal
stops and the zero horizon. This is the local interval identity in
[BI-3.4a]. -/
theorem IsLocalBrownianIntegral.stopped_interval_provider
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    {hB : IsBrownianVectorOn ℱ a T B P} {i : ι}
    {H : ℝ≥0 → Ω → ℝ} {I : Set.Iic T → Ω → ℝ}
    (hI : IsLocalBrownianIntegral hB i (fun u ω => H u.val ω) I)
    (hHpredictable : IsStronglyPredictable ℱ H)
    (hHenergy : HasFiniteEnergyOn T P H)
    (σ τ : Ω → Set.Iic T)
    (hσ : IsStoppingTime ℱ (fun ω => ((σ ω).val : WithTop ℝ≥0)))
    (hτ : IsStoppingTime ℱ (fun ω => ((τ ω).val : WithTop ℝ≥0)))
    (hστ : ∀ ω, σ ω ≤ τ ω) :
    ∃ J : Set.Iic T → Ω → ℝ,
      IsLocalBrownianIntegral hB i
        (fun u ω => stoppedIntervalIntegrand H σ τ u.val ω) J ∧
      ∀ᵐ ω ∂P, ∀ u : Set.Iic T,
        J u ω = I (min u (τ ω)) ω - I (min u (σ ω)) ω := by
  classical
  have : IsProbabilityMeasure P := hB.probability
  -- Localize the original input by its energy and choose continuous L² versions.
  obtain ⟨ρ, hρ, hmono, htop, hinput⟩ :=
    exists_localized_inputs_of_predictable_finite_energy H hHpredictable hHenergy
  choose f hf using hinput
  choose U hU using (fun n => exists_continuousBrownianIntegral_provider hB i (f n))
  have hfH (n : ℕ) : ∀ᵐ z ∂timeProbabilityMeasure T P, ∀ _ : z.1 ≤ T,
      (f n).val z = if z.1 ≤ (ρ n z.2).val then H z.1 z.2 else 0 :=
    (hf n).mono (fun _ hz _ => hz)
  obtain ⟨K, hK, hUK⟩ := exists_localBrownianIntegral_of_localized_versions hB i
    (fun u ω => H u.val ω) ρ hρ hmono htop f U hfH hU
  -- Apply P14 to each localization, keeping the same input and interval stops.
  choose g V hg hV hinterval using
    (fun n => (hU n).stopped_interval_provider σ τ hσ hτ hστ)
  let Q := stoppedIntervalIntegrand H σ τ
  have hgQ (n : ℕ) : ∀ᵐ z ∂timeProbabilityMeasure T P, ∀ _ : z.1 ≤ T,
      (g n).val z = if z.1 ≤ (ρ n z.2).val then Q z.1 z.2 else 0 := by
    filter_upwards [hg n, hf n] with z hgz hfz
    intro _
    rw [hgz]
    dsimp only [stoppedIntervalIntegrand]
    rw [hfz]
    dsimp only [Q, stoppedIntervalIntegrand]
    by_cases hstop : z.1 ≤ (ρ n z.2).val <;>
      by_cases hmask : (σ z.2).val < z.1 ∧ z.1 ≤ (τ z.2).val <;>
      simp only [hstop, hmask, true_and, ite_true, ite_false]
  -- Glue these masked versions along the original energy-localizing sequence.
  obtain ⟨J, hJ, hVJ⟩ := exists_localBrownianIntegral_of_localized_versions hB i
    (fun u ω => Q u.val ω) ρ hρ hmono htop g V hgQ hV
  refine ⟨J, hJ, ?_⟩
  -- On a common event a localization reaches the horizon; identify the supplied I.
  filter_upwards [ae_all_iff.2 hUK, ae_all_iff.2 hVJ, ae_all_iff.2 hinterval,
    hK.indistinguishable_provider hI, htop] with ω hKω hJω hint hKI ht
  obtain ⟨n, hn⟩ := ht.exists
  have hUI (u : Set.Iic T) : U n u ω = I u ω := by
    have he := hKω n u
    rw [hn, min_eq_left (show u ≤ (⟨T, le_rfl⟩ : Set.Iic T) from u.property)] at he
    exact he.trans (hKI u)
  intro u
  have he := hJω n u
  rw [hn, min_eq_left (show u ≤ (⟨T, le_rfl⟩ : Set.Iic T) from u.property)] at he
  exact he.symm.trans ((hint n u).trans (congrArg₂ (· - ·) (hUI _) (hUI _)))

end PathLaws

end
