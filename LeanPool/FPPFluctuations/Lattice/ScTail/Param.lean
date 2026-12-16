/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.ScTail.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.ScTail.Basic
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Continuity
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-!
# Attainment of the admissible tail parameter

Admissible parameters approaching the infimum give increasing strict
superlevel sets. The amplitude estimate lets these sets exhaust the strict
superlevel set at the infimum (`scales.tex`, line 201).
-/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

private theorem scTailAt_sInf (P : Measure (Config 1)) (μ : PtNorm 1) {ρ : ℝ} (hρ : 0 < ρ)
    {s : ℕ} (hs : 1 ≤ s) (hne : {a : ℝ | 1 ≤ a ∧ ScTailAt P μ ρ s a}.Nonempty) :
    ScTailAt P μ ρ s (scTailParam P μ ρ s) := by
  let A := scTailParam P μ ρ s
  have hA : 1 ≤ A := le_csInf hne fun _ ha => ha.1
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  let a (k : ℕ) := A + 1 / ((k : ℝ) + 1)
  have hAa (k : ℕ) : A < a k := lt_add_of_pos_right _ (by positivity)
  have ha (k : ℕ) : ScTailAt P μ ρ s (a k) := by
    obtain ⟨b, hb, hba⟩ := exists_lt_of_csInf_lt hne (hAa k)
    exact scTailAt_mono P μ hρ hs (zero_lt_one.trans_le hb.1) hba.le hb.2
  have haLim : Tendsto a atTop (𝓝 A) := by
    simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have haAnti : Antitone a := by
    intro i j hij
    dsimp [a]
    gcongr
  intro y hy x hx
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  let q (b : ℝ) := envelopeB μ ρ (b * x) s ((y : ℝ) / s)
  let X (ω : Config 1) := |(passageTime ω 0 (vtx s y) : ℝ) - s * slopeCost μ ((y : ℝ) / s)|
  let bad (k : ℕ) := {ω | q (a k) < X ω}
  have hB (k : ℕ) : q (a k) ≤ (a k / A) ^ 2 * q A := by
    have hb : 1 ≤ a k / A := (le_div_iff₀ hA₀).2 (by simpa only [one_mul] using (hAa k).le)
    have h := (envelopeB_amplitude μ hρ (mul_pos hA₀ hx₀) hs' hb ((y : ℝ) / s)).2
    rw [← mul_assoc, div_mul_cancel₀ _ hA₀.ne'] at h
    exact h
  have hlim : Tendsto (fun k => (a k / A) ^ 2 * q A) atTop (𝓝 (q A)) := by
    simpa only [div_self hA₀.ne', one_pow, one_mul] using
      ((haLim.div_const A).pow 2).mul_const (q A)
  have hmono : Monotone bad := by
    intro i j hij ω hω
    have h := envelopeB_mono_amplitude μ hρ (mul_pos (hA₀.trans (hAa j)) hx₀)
      (mul_le_mul_of_nonneg_right (haAnti hij) hx₀.le) hs' ((y : ℝ) / s)
    exact h.trans_lt hω
  have hsub : {ω | q A < X ω} ⊆ ⋃ k, bad k := by
    intro ω hω
    have hω' : q A < X ω := hω
    obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hω')).exists
    exact mem_iUnion.mpr ⟨k, (hB k).trans_lt hk⟩
  change P {ω | q A < X ω} ≤ _
  refine (measure_mono hsub).trans ?_
  rw [hmono.measure_iUnion]
  exact iSup_le fun k => ha k y hy x hx

/-- The infimum is admissible and satisfies the classical upper bound. -/
theorem scTailParam_spec_of_atom_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℕ, 1 ≤ s →
      1 ≤ scTailParam P μ ρ s ∧ ScTailAt P μ ρ s (scTailParam P μ ρ s) ∧
        (∀ a : ℝ, 1 ≤ a → a < scTailParam P μ ρ s → ¬ ScTailAt P μ ρ s a) ∧
        scTailParam P μ ρ s ≤ C * (s : ℝ) ^ ((1 : ℝ) / 4 - ρ / 2) * Real.sqrt (Real.log (2 + s)) :=
          by
  obtain ⟨C, hC, htail⟩ := exists_scTailAt_of_atom_lt_half F hexp hzero P hP μ hμ ρ hρ hρ'
  refine ⟨C, hC, fun s hs => ?_⟩
  let b := C * (s : ℝ) ^ ((1 : ℝ) / 4 - ρ / 2) * Real.sqrt (Real.log (2 + s))
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hl : 1 ≤ Real.log (2 + s) := by
    have hratio : 1 ≤ 2 * (1 + (s : ℝ)) / (1 + (s : ℝ) + 2) :=
      (le_div_iff₀ (by linarith)).2 (by linarith)
    simpa only [show 1 + (1 + (s : ℝ)) = 2 + s by ring] using
      hratio.trans (Real.le_log_one_add_of_nonneg (show 0 ≤ 1 + (s : ℝ) by linarith))
  have hroot : 1 ≤ Real.sqrt (Real.log (2 + s)) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hl
  have hb : 1 ≤ b := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow hs' (by linarith))) hroot
  let S := {a : ℝ | 1 ≤ a ∧ ScTailAt P μ ρ s a}
  have hmem : b ∈ S := ⟨hb, htail s hs⟩
  have hne : S.Nonempty := ⟨b, hmem⟩
  have hbelow : BddBelow S := ⟨1, fun _ ha => ha.1⟩
  refine ⟨le_csInf hne fun _ ha => ha.1, scTailAt_sInf P μ hρ hs hne, ?_, csInf_le hbelow hmem⟩
  intro a ha halt htrial
  exact halt.not_ge (csInf_le hbelow (show a ∈ S from ⟨ha, htrial⟩))

end FPPLattice
