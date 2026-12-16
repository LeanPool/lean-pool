/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegCancel.Average

/-! Removing the exceptional event from the history and its prefix telescope. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

private theorem regCancel_setIntegral_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} {S E : Set Ω}
    (hS : MeasurableSet S) (hE : MeasurableSet E) (hi : Integrable X P)
    (h₂ : Integrable (fun ω => X ω ^ 2) P) {M : ℝ} (hM : 0 ≤ M)
    (hm : (∫ ω, X ω ^ 2 ∂P) ≤ M ^ 2) :
    |∫ ω in S ∩ E, X ω ∂P| ≤ M * Real.sqrt (P.real E) := by
  refine (regCancel_abs_setIntegral_le (hS.inter hE) hi h₂).trans ?_
  have hsubset : S ∩ E ⊆ E := inter_subset_right
  have hp := ENNReal.toReal_mono (measure_ne_top P E) (measure_mono hsubset)
  exact mul_le_mul (by simpa only [Real.sqrt_sq hM] using Real.sqrt_le_sqrt hm)
    (Real.sqrt_le_sqrt hp) (Real.sqrt_nonneg _) hM

private theorem regCancel_integral_split {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {S E : Set Ω} (hE : MeasurableSet E) (hi : Integrable X P) :
    (∫ ω in S, X ω ∂P) = (∫ ω in S ∩ Eᶜ, X ω ∂P) + ∫ ω in S ∩ E, X ω ∂P := by
  have h := integral_add_compl hE (μ := P.restrict S) hi.integrableOn
  rw [Measure.restrict_restrict hE, Measure.restrict_restrict hE.compl] at h
  simpa only [inter_comm E S, inter_comm Eᶜ S, add_comm] using h.symm

/-- At one column, keep the telescope signed and bound only the bad-event errors
in absolute value. -/
theorem regCancel_restricted_row {Ω ι κ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Finset ι) (J : Finset κ)
    (S : ι → Set Ω) (hS : ∀ y, MeasurableSet (S y)) (E : Set Ω) (hE : MeasurableSet E)
    (H : ι → Ω → ℝ) (A : Ω → ℝ) (B : κ → Ω → ℝ) (q : κ → ℝ)
    {e M W : ℝ} (he : 0 ≤ e) (hM : 0 ≤ M) (hW : 0 ≤ W)
    (hq : ∀ j ∈ J, 0 < q j)
    (hH : ∀ y ∈ Y, Integrable (H y) P ∧ Integrable (fun ω => H y ω ^ 2) P ∧
      (∫ ω, H y ω ^ 2 ∂P) ≤ W ^ 2)
    (hA : Integrable A P ∧ Integrable (fun ω => A ω ^ 2) P ∧ (∫ ω, A ω ^ 2 ∂P) ≤ M ^ 2)
    (hB : ∀ j ∈ J, Integrable (B j) P ∧ Integrable (fun ω => B j ω ^ 2) P ∧
      (∫ ω, B j ω ^ 2 ∂P) ≤ M ^ 2)
    (hpoint : ∀ᵐ ω ∂P.restrict Eᶜ, ∃ y ∈ Y, (∀ z ∈ Y, ω ∈ S z ↔ z = y) ∧
      H y ω ≤ ∑ j ∈ J, ((A ω - B j ω) / q j + e)) :
    (∑ y ∈ Y, ∫ ω in S y, H y ω ∂P) ≤
      (∑ j ∈ J, (((∫ ω, A ω ∂P) - ∫ ω, B j ω ∂P) / q j + e +
        (2 * M * Real.sqrt (P.real E)) / q j)) + Y.card * (W * Real.sqrt (P.real E)) := by
  have hleft : (∑ y ∈ Y, ∫ ω in S y, H y ω ∂P) ≤
      (∑ y ∈ Y, ∫ ω in S y ∩ Eᶜ, H y ω ∂P) + Y.card * (W * Real.sqrt (P.real E)) := by
    calc
      _ = ∑ y ∈ Y, ((∫ ω in S y ∩ Eᶜ, H y ω ∂P) + ∫ ω in S y ∩ E, H y ω ∂P) :=
        Finset.sum_congr rfl fun y hy => regCancel_integral_split hE (hH y hy).1
      _ ≤ ∑ y ∈ Y, ((∫ ω in S y ∩ Eᶜ, H y ω ∂P) + W * Real.sqrt (P.real E)) := by
        apply Finset.sum_le_sum
        intro y hy
        exact add_le_add le_rfl ((le_abs_self _).trans (regCancel_setIntegral_bound (hS y) hE
          (hH y hy).1 (hH y hy).2.1 hW (hH y hy).2.2))
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  refine hleft.trans (add_le_add ?_ le_rfl)
  let f (y : ι) := (S y).indicator (H y)
  let g (j : κ) (ω : Ω) := (A ω - B j ω) / q j + e
  have hleftEq (y : ι) : (∫ ω in S y ∩ Eᶜ, H y ω ∂P) = ∫ ω in Eᶜ, f y ω ∂P := by
    dsimp only [f]
    rw [integral_indicator (hS y), Measure.restrict_restrict (hS y)]
  have hfi (y : ι) (hy : y ∈ Y) : IntegrableOn (f y) Eᶜ P :=
    ((hH y hy).1.indicator (hS y)).integrableOn
  have hgi (j : κ) (hj : j ∈ J) : IntegrableOn (g j) Eᶜ P :=
    ((((hA.1.sub (hB j hj).1).div_const _).add (integrable_const e)) : Integrable (g j)
    P).integrableOn
  simp_rw [hleftEq]
  rw [← integral_finsetSum Y hfi]
  calc
    _ ≤ ∫ ω in Eᶜ, ∑ j ∈ J, g j ω ∂P := by
      apply integral_mono_ae (integrable_finsetSum _ hfi) (integrable_finsetSum _ hgi)
      filter_upwards [hpoint] with ω ⟨y, hy, heq, hh⟩
      classical
      rw [Finset.sum_eq_single y]
      · rw [show f y ω = H y ω from indicator_of_mem ((heq y hy).mpr rfl) _]
        exact hh
      · intro z hz hne
        exact indicator_of_notMem (fun hz' => hne ((heq z hz).mp hz')) _
      · exact fun h => (h hy).elim
    _ = ∑ j ∈ J, ∫ ω in Eᶜ, g j ω ∂P := integral_finsetSum _ hgi
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      have hA' := integral_add_compl hE hA.1
      have hB' := integral_add_compl hE (hB j hj).1
      have hAE : |∫ ω in E, A ω ∂P| ≤ M * Real.sqrt (P.real E) := by
        simpa only [univ_inter] using regCancel_setIntegral_bound (S := univ) MeasurableSet.univ hE
          hA.1 hA.2.1 hM hA.2.2
      have hBE : |∫ ω in E, B j ω ∂P| ≤ M * Real.sqrt (P.real E) := by
        simpa only [univ_inter] using regCancel_setIntegral_bound (S := univ) MeasurableSet.univ hE
          (hB j hj).1 (hB j hj).2.1 hM (hB j hj).2.2
      have hd : (∫ ω in Eᶜ, A ω ∂P) - ∫ ω in Eᶜ, B j ω ∂P ≤
          ((∫ ω, A ω ∂P) - ∫ ω, B j ω ∂P) + 2 * M * Real.sqrt (P.real E) := by
        linarith only [hA', hB', neg_le_abs (∫ ω in E, A ω ∂P),
          le_abs_self (∫ ω in E, B j ω ∂P), hAE, hBE]
      have hprob : P.real Eᶜ ≤ 1 := by
        rw [measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal (by norm_num)
          (by simpa only [ENNReal.ofReal_one] using (prob_le_one : P Eᶜ ≤ 1))
      have hce : (∫ _ω in Eᶜ, e ∂P) ≤ e := by
        rw [setIntegral_const, smul_eq_mul]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hprob he
      simp only [g]
      have hi : IntegrableOn (fun ω => (A ω - B j ω) / q j) Eᶜ P :=
        ((hA.1.sub (hB j hj).1).div_const (q j)).integrableOn
      rw [integral_add hi (integrable_const e), integral_div,
        integral_sub hA.1.integrableOn (hB j hj).1.integrableOn]
      have hdiv := div_le_div_of_nonneg_right hd (hq j hj).le
      rw [add_div] at hdiv
      linarith only [hdiv, hce]

end FPPLattice
