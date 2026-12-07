/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.PhaseCrossover
import Mathlib.Tactic

/-! Use the shared transversal to read back the phase bound into masked hole excess. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory C182TriadOp U22V
open C182Joint (Config)
open scoped ENNReal

namespace C182FiniteTag

private theorem pi_tag_dependent :
    ¬ LinearIndependent ℂ (unitPhaseTag (-1)) := by
  classical
  intro hl
  let c : Fin 3 → ℂ := ![1, -1, 1]
  have he : nativeTriadEnergy (-1) c = 0 := by
    have h := (nativeTriad_phase_bottom (1 : ℂ) (by simp) (by norm_num)).2.2.2
    simpa [c] using h
  have hv : (∑ i, c i • unitPhaseTag (-1) i) = 0 := by
    ext s
    have hsum : ∑ i : Fin 3, ‖∑ j : Fin 3, unitPhaseTag (-1) j i * c j‖ ^ 2 = 0 := he
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) => sq_nonneg
        ‖∑ j : Fin 3, unitPhaseTag (-1) j i * c j‖)).mp hsum s (Finset.mem_univ s)
    have hh : ‖∑ j : Fin 3, unitPhaseTag (-1) j s * c j‖ = 0 := by
      rw [pow_two] at hz
      exact (mul_eq_zero.mp hz).elim id id
    have hs := norm_eq_zero.mp hh
    rw [Fin.sum_univ_three] at hs ⊢
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, mul_comm] using hs
  have bad := Fintype.linearIndependent_iff.mp hl c hv 0
  simp [c] at bad

theorem transversal_pi_dependent {D : ℕ} (Ω : Fin 3 → Set (Site (D + 2)))
    (x nu : Site (D + 2)) (hit : ∀ i, ∃ r : ℝ, x + r • nu ∈ Ω i) :
    ¬ LinearIndependent ℂ (fun i :
      actualLineVisible (Finset.univ : Finset (Fin 3)) Ω x nu =>
        unitPhaseTag (-1) i.val.val) := by
  classical
  intro hl
  let S : Finset (Fin 3) := Finset.univ
  let I := actualLineVisible S Ω x nu
  let e (i : Fin 3) : I :=
    ⟨⟨i, Finset.mem_univ i⟩, by
      simpa only [I, actualLineVisible, Finset.mem_filter, Finset.mem_univ, true_and] using hit i⟩
  have he : Function.Injective e := by
    intro i j h
    exact congrArg (fun k : I => k.val.val) h
  exact pi_tag_dependent (hl.comp e he)

/-- The common-transversal portion of the printed phase crossover,
on the actual round-aperture model and all unit phase factors. -/
theorem actual_round_phase_uniform_crossover
    {D : ℕ} (a : ℝ) (ha : 0 < a)
    (Ω : Fin 3 → Set (Site (D + 2))) (op : ∀ i, IsOpen (Ω i))
    (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (x nu : Site (D + 2)) (hnu : ‖nu‖ = 1)
    (hit : ∀ i, ∃ r : ℝ, x + r • nu ∈ Ω i) :
    let A : Set (Site (D+2)) := Metric.ball 0 a
    let S : Finset (Fin 3) := Finset.univ
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ R : ℝ in atTop,
      ∀ (z : ℂ), ‖z‖ = 1 → ∃ q : ℂ, ‖q‖ = 1 ∧ (1/2 : ℝ) ≤ q.re ∧ z = -(q^3) ∧
        ∃ P : Measure (Config (ProbePoint (D+2) S)), IsProbabilityMeasure P ∧
          (∀ U ⊆ S, 0 < commonMaskedHole P U ∧
            commonMaskedHole P U = ∑' n, (-1 : ℝ)^n * modeCoefficient (unitPhaseTag z) U Ω A R n) ∧
          c * R^(D+2) * nativePhaseEnvelope R (1-q.re) ≤ commonMaskedExcess P ∧
          commonMaskedExcess P ≤ C * R^(D+2) * nativePhaseEnvelope R (1-q.re) := by
  obtain ⟨c, C, hc, hC, hBounds⟩ := actual_round_phase_uniform_crossover_of_dependent_pi a ha Ω
    op bound sep x nu hnu (transversal_pi_dependent Ω x nu hit)
  refine ⟨c, C, hc, hC, ?_⟩
  filter_upwards [hBounds] with R hR
  intro z hz
  obtain ⟨q, hq, hqr, rfl⟩ := unitPhase_cubic_sector z hz
  exact ⟨q, hq, hqr, rfl, hR q hq hqr⟩

end C182FiniteTag
