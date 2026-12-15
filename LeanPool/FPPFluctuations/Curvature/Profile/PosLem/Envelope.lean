/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanPool.FPPFluctuations.Curvature.Profile.PosLem.Exponential
import LeanPool.FPPFluctuations.Lattice.RegFlat.Moments
import Mathlib.Tactic.Linarith

/-! A measurable envelope from the first successful level of a family of tail tests. -/

public section

open MeasureTheory ProbabilityTheory Filter Set FPPLattice
open scoped ENNReal

namespace FPPCurvature

/-- Turn exponential tails of simultaneous tests into an integrable exponential envelope. -/
theorem posLem_exists_envelope {A c C : ℝ} (hA : 0 < A) (hc : 0 < c) (hC : 0 < C) :
    ∃ ρ D : ℝ, 0 < ρ ∧ 0 < D ∧ ∀ {Ω : Type} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (G : ℕ → Set Ω) (_hG : ∀ n, MeasurableSet (G n)),
      (∀ n : ℕ, P (G n)ᶜ ≤ ENNReal.ofReal (A * Real.exp (-(c * n)))) →
      ∃ V : Ω → ℝ, Measurable V ∧ (∀ ω, 0 ≤ V ω) ∧
        Integrable (fun ω => Real.exp (ρ * V ω)) P ∧
        (∫ ω, Real.exp (ρ * V ω) ∂P) ≤ D ∧
        ∀ᵐ ω ∂P, ∃ n : ℕ, ω ∈ G n ∧ V ω = C * ((n : ℝ) + 3) := by
  let ρ := (c / 2) / C
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨B, hB, hExp⟩ := posLem_integral_exp_of_tail hA hc
  refine ⟨ρ, Real.exp c * B, hρ, by positivity, ?_⟩
  intro Ω _ P _ G hG htail
  classical
  let U := ⋃ n, G n
  have hU : MeasurableSet U := MeasurableSet.iUnion hG
  let p (ω : Ω) (n : ℕ) := ω ∈ G n ∨ ω ∉ U
  have hex (ω : Ω) : ∃ n, p ω n := by
    by_cases hw : ω ∈ U
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hw
      exact ⟨n, Or.inl hn⟩
    · exact ⟨0, Or.inr hw⟩
  let N (ω : Ω) : ℕ := Nat.find (hex ω)
  have hN : Measurable N := measurable_find hex fun n => (hG n).union hU.compl
  let Z (ω : Ω) : ℝ := (N ω : ℝ) + 1
  have hZ : Measurable Z :=
    ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hN).add_const _
  have htailZ (j : ℕ) : P {ω | (j : ℝ) + 1 < Z ω} ≤ ENNReal.ofReal (A * Real.exp (-(c * j))) := by
    refine (measure_mono ?_).trans (htail j)
    intro ω hw hω
    have h := Nat.find_min' (hex ω) (show p ω j from Or.inl hω)
    have h' : (N ω : ℝ) ≤ j := by exact_mod_cast h
    exact not_lt_of_ge (add_le_add_left h' 1) hw
  obtain ⟨hI, hIb⟩ := hExp P hZ htailZ
  let V (ω : Ω) := C * (Z ω + 2)
  have hV : Measurable V := (hZ.add_const _).const_mul C
  have heq (ω : Ω) : Real.exp (ρ * V ω) = Real.exp c * Real.exp (c / 2 * Z ω) := by
    rw [← Real.exp_add]
    apply congrArg Real.exp
    dsimp [ρ, V]
    field_simp [hC.ne']
    ring
  refine ⟨V, hV, fun ω => by dsimp [V, Z]; positivity, ?_, ?_, ?_⟩
  · simpa only [heq] using hI.const_mul (Real.exp c)
  · simp_rw [heq]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hIb (Real.exp_nonneg _)
  · have hae : ∀ᵐ ω ∂P, ω ∈ U := by
      have ht n : P (G n)ᶜ ≤ ENNReal.ofReal (A * Real.exp (-c * n)) := by
        simpa only [neg_mul] using htail n
      filter_upwards [reg_ae_exists_notMem_of_exp_bound P hA.le hc ht] with ω ⟨n, hn⟩
      exact mem_iUnion.2 ⟨n, not_not.mp hn⟩
    filter_upwards [hae] with ω hω
    refine ⟨N ω, (Nat.find_spec (hex ω)).resolve_right (not_not_intro hω), ?_⟩
    dsimp [V, Z]
    ring

end FPPCurvature
