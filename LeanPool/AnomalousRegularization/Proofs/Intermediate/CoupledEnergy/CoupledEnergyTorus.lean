/-
Copyright (c) 2026 Scott Armstrong and Vlad Vicol. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Vlad Vicol
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.
module

import LeanPool.AnomalousRegularization.CoupledEnergy.Galerkin.PlainWeakSolutionExistence
public import LeanPool.AnomalousRegularization.Statements.Intermediate.CoupledEnergy.CoupledSolutionTorus
public import LeanPool.AnomalousRegularization.Statements.Intermediate.CoupledEnergy.DriftCoefficient
public import LeanPool.AnomalousRegularization.Statements.Intermediate.CoupledEnergy.MassGradNormSq
public import LeanPool.AnomalousRegularization.Statements.Intermediate.CoupledEnergy.MassNormSq
public import LeanPool.AnomalousRegularization.Statements.Intermediate.CoupledEnergy.SchurCondition
public import LeanPool.AnomalousRegularization.Statements.Intermediate.CoupledEnergy.SchurMatrix

/-! The coupled energy estimate on the torus, `coupled_energy_torus` (Proposition 7.6 of the paper):
finite coefficient ODE construction, closed-time strong traces, uniqueness, and the exact energy
bound. -/
@[expose] public noncomputable section
open MeasureTheory Homogenization AVRegularity.Sobolev
open AVRegularity.CoupledEnergy.Variational AVRegularity.CoupledEnergy.Galerkin
namespace AVRegularity.Providers

theorem coupled_energy_torus (t₀ t₁ : ℝ) (ht : t₀ ≤ t₁) (ρ : ℝ) (hρ : 0 < ρ)
    (ν : ℝ) (hν : 0 < ν) (v : ℝ → Vec 2 → Vec 2)
    (hv_bdd : ∃ C : ℝ, ∀ t ∈ Set.Icc t₀ t₁, ∀ x, ‖v t x‖ ≤ C)
    (hv_meas : Measurable fun p : Set.Icc t₀ t₁ × Vec 2 => v p.1 p.2)
    (hv_smooth : ∀ t ∈ Set.Icc t₀ t₁, ContDiff ℝ (⊤ : ℕ∞) (v t))
    (hv_div : ∀ t ∈ Set.Icc t₀ t₁, ∀ x, ∑ k : Fin 2, fderiv ℝ (v t) x (basisVec k) k = 0)
    (hv_per : ∀ t ∈ Set.Icc t₀ t₁, AVenhance.IsZ2Periodic (v t))
    (a B₀ lam : ℝ) (ha : 0 ≤ a) (hB₀ : 1 ≤ B₀) (hlam : 0 < lam) (Kmax : ℕ)
    (hjets : ∀ l : ℕ, 1 ≤ l → l ≤ Kmax → ∀ t ∈ Set.Icc t₀ t₁, ∀ x,
      ‖coefficientDerivativeArray (driftCoefficient (v t)) l x‖ ≤
        a * B₀ ^ l * (l.factorial : ℝ) * lam ^ ((1 : ℤ) - l))
    (hB : B₀ * ρ / lam ≤ 1 / 2) (hab : a * B₀ * ρ ^ 2 ≤ ν / 8)
    (D : ℕ) (_hD : 2 ≤ D)
    {ι : Type*} [Fintype ι] {h : ι → Type*}
    [∀ i, NormedAddCommGroup (h i)] [∀ i, InnerProductSpace ℝ (h i)]
    [∀ i, FiniteDimensional ℝ (h i)] [∀ i, MeasurableSpace (h i)] [∀ i, BorelSpace (h i)]
    [∀ i, CompleteSpace (h i)]
    (π : ι → ℝ) (hπ : ∀ i, 0 < π i) (K : ι → ℕ) (hK : ∀ i, K i ≤ Kmax)
    (A : ∀ (i i' : ι) (d : admissibleOrders K D i i'), ℝ → Vec 2 →
      (PiLp 2 (fun _ : DerivativeWord2 (d.val - 1) => h i')) →L[ℝ]
        (PiLp 2 (fun _ : Fin 2 => h i)))
    (hA_meas : ∀ i i' d, Measurable fun p : Set.Icc t₀ t₁ × Vec 2 => A i i' d p.1 p.2)
    (hA_smooth : ∀ i i' d, ∀ t ∈ Set.Icc t₀ t₁, ContDiff ℝ (K i : ℕ) (A i i' d t))
    (hA_per : ∀ i i' d, ∀ t ∈ Set.Icc t₀ t₁, AVenhance.IsZ2Periodic (A i i' d t))
    (hA_fin : ∀ i i' d, coefficientSeminorm ρ (K i) t₀ t₁ (A i i' d) ≠ ⊤)
    (hschur : SchurCondition (schurMatrix ν ρ π K D t₀ t₁ A))
    (f : ∀ i, TorusHk (K i) (h i))
    (F : ∀ i, ℝ → TorusHk (K i) (PiLp 2 (fun _ : Fin 2 => h i)))
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict (Set.Icc t₀ t₁)))
    (g : ∀ i, ℝ → TorusHk (K i) (h i))
    (hg : ∀ i, Integrable (g i) (volume.restrict (Set.Icc t₀ t₁))) :
    (∃ (u : ∀ i, ℝ → TorusHk (K i) (h i)) (w : ∀ i, ℝ → TorusHk (K i + 1) (h i)),
      IsCoupledWeakSolutionTorus ν t₀ t₁ v D K A f F g u w) ∧
    (∀ (u u' : ∀ i, ℝ → TorusHk (K i) (h i)) (w w' : ∀ i, ℝ → TorusHk (K i + 1) (h i)),
      IsCoupledWeakSolutionTorus ν t₀ t₁ v D K A f F g u w →
      IsCoupledWeakSolutionTorus ν t₀ t₁ v D K A f F g u' w' →
      ∀ i, ∀ t ∈ Set.Icc t₀ t₁, u i t = u' i t) ∧
    (∀ (u : ∀ i, ℝ → TorusHk (K i) (h i)) (w : ∀ i, ℝ → TorusHk (K i + 1) (h i)),
      IsCoupledWeakSolutionTorus ν t₀ t₁ v D K A f F g u w →
      ∀ t ∈ Set.Icc t₀ t₁,
        massNormSq (E := h) (K := K) ρ π (fun i => (u i t).val) +
          ν / 2 * ∫ s in Set.Icc t₀ t₁,
            massGradNormSq (E := h) (K := K) ρ π (fun i => (w i s).val)
        ≤ 2 * massNormSq (E := h) (K := K) ρ π (fun i => (f i).val)
          + 8 / ν * (∫ s in Set.Icc t₀ t₁,
              massNormSq (E := fun i => PiLp 2 (fun _ : Fin 2 => h i)) (K := K) ρ π
                (fun i => (F i s).val))
          + 10 * (∫ s in Set.Icc t₀ t₁,
              Real.sqrt (massNormSq (E := h) (K := K) ρ π (fun i => (g i s).val))) ^ 2)  := by
  classical
  have hc := fun t ht i i' d => hA_smooth i i' d t ht
  have hp := fun t ht i i' d => hA_per i i' d t ht
  have hj := fun t ht l hl hmax x => hjets l hl hmax t ht x
  obtain ⟨V₀, hb₀⟩ := hv_bdd
  let V := max V₀ 0
  have hV : 0 ≤ V := le_max_right _ _
  have hb : ∀ t ∈ Set.Icc t₀ t₁, ∀ x, ‖v t x‖ ≤ V :=
    fun t ht x => (hb₀ t ht x).trans (le_max_left _ _)
  let C := fun i => driftCarrierBudget (K i) V a B₀ lam
  have hC : ∀ t ∈ Set.Icc t₀ t₁, ∀ i l x,
      ‖coefficientDerivativeArray (driftCoefficient (v t)) l.val x‖ ≤ C i l := by
    intro t ht i
    exact driftCarrierBudget_bounds (K i) (v t) V a B₀ lam hV (hb t ht)
      (fun l hl hk x => hj t ht l hl (hk.trans (hK i)) x)
  refine ⟨?_, ?_, ?_⟩
  · exact plainCoupledFourier_exists_weakSolution D ν ρ hρ K t₀ t₁ v A hA_fin hv_smooth
      hv_per hc hp F g hν π hπ Kmax hK a B₀ lam ha hB₀ hlam hB hab hv_div hj hschur
      ht ⟨V, hb⟩ hv_meas hA_meas f hF hg
  · intro u u' w w' hsol hsol'
    exact plainWeakSolution_unique K D ν ρ hρ t₀ t₁ ht v hv_meas hv_smooth hv_per V hV hb C hC
      A hA_fin hA_meas hc hp F g w u f hF hg hsol hν π hπ Kmax hK a B₀ lam ha hB₀ hlam
      hB hab hv_div hj hschur u' w' hsol'
  · intro u w hsol
    exact plainWeakSolution_energy K D ν ρ hρ t₀ t₁ ht v hv_meas hv_smooth hv_per V hV hb C hC
      A hA_fin hA_meas hc hp F g w u f hF hg hsol hν π hπ Kmax hK a B₀ lam ha hB₀ hlam
      hB hab hv_div hj hschur

end AVRegularity.Providers
