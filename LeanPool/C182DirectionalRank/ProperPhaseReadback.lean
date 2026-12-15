/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.PhaseCoefficient
public import LeanPool.C182DirectionalRank.U22V.BandCoefficientBound
import Mathlib.Tactic

/-! # Proper Phase Readback -/

@[expose] public section
noncomputable section

open MeasureTheory C182TriadOp U22V
open scoped InnerProductSpace ComplexConjugate

namespace C182FiniteTag

/-- Every proper selection from the printed triad has the same physical
determinant coefficients at every unit phase. -/
theorem modeCoefficient_unitPhase_proper
    {d : ℕ} (S : Finset (Fin 3)) (hS : S ≠ Finset.univ)
    (z z' : ℂ) (hz : ‖z‖ = 1) (hz' : ‖z'‖ = 1)
    (Ω : Fin 3 → Set (Site d)) (A : Set (Site d)) (R : ℝ) (n : ℕ) :
    modeCoefficient (unitPhaseTag z) S Ω A R n =
      modeCoefficient (unitPhaseTag z') S Ω A R n := by
  classical
  by_cases mid : (1 : Fin 3) ∈ S
  · have exc : ¬ ((0 : Fin 3) ∈ S ∧ (2 : Fin 3) ∈ S) := by
      rintro ⟨left, right⟩
      apply hS
      apply Finset.eq_univ_of_forall
      intro i
      fin_cases i <;> assumption
    apply modeCoefficient_eq_of_gram_rephase _ _ S (fun _ => 1) (by simp) _ Ω A R n
    intro i hi j hj
    simp only [unitPhaseTag_inner hz, unitPhaseTag_inner hz', star_one, one_mul]
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact (exc ⟨hi, hj⟩).elim | exact (exc ⟨hj, hi⟩).elim
  · have z0 : z ≠ 0 := norm_ne_zero_iff.mp (by simpa only [hz] using one_ne_zero)
    have z'0 : z' ≠ 0 := norm_ne_zero_iff.mp (by simpa only [hz'] using one_ne_zero)
    let φ (i : Fin 3) : ℂ := if i = 2 then z' / z else 1
    have hφ (i : Fin 3) (hi : i ∈ S) : ‖φ i‖ = 1 := by
      simp [φ, apply_ite, hz, hz']
    apply modeCoefficient_eq_of_gram_rephase _ _ S φ hφ _ Ω A R n
    intro i hi j hj
    rw [unitPhaseTag_inner hz, unitPhaseTag_inner hz', Complex.star_def,
      ← Complex.inv_eq_conj (hφ i hi)]
    fin_cases i <;> fin_cases j <;>
      first
      | exact (mid hi).elim
      | exact (mid hj).elim
      | simp only [φ, phaseGram, triadPencil, Matrix.of_apply]; norm_num
    all_goals field_simp [z0, z'0]

end C182FiniteTag
