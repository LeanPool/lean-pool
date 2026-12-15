/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The analytic continuation and even/odd separation in C112 Appendix B.1. -/

@[expose] public section

open MeasureTheory Set

namespace C112

/-- The relation from the adjoint in (B.3) identifies both entire functions.
Almost-everywhere vanishing on a nondegenerate real interval suffices. -/
theorem band_entire_pair_zero {a b : ℝ} (hab : a < b) {F G : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F univ) (hG : AnalyticOnNhd ℂ G univ)
    (hzero : ∀ᵐ u : ℝ ∂volume.restrict (Ioo a b),
      F ((u : ℂ) ^ 2) + (u : ℂ) * G ((u : ℂ) ^ 2) = 0) :
    F = 0 ∧ G = 0 := by
  let H : ℂ → ℂ := fun z ↦ F (z ^ 2) + z * G (z ^ 2)
  have hH : AnalyticOnNhd ℂ H univ := by
    intro z _
    have hz : AnalyticAt ℂ (fun w : ℂ ↦ w ^ 2) z := analyticAt_id.pow 2
    exact ((hF _ trivial).comp hz).add (analyticAt_id.mul ((hG _ trivial).comp hz))
  have hHcont : Continuous H :=
    continuous_iff_continuousAt.mpr fun z ↦ (hH z trivial).continuousAt
  have hreal : EqOn (H ∘ Complex.ofReal) (fun _ ↦ 0) (Ioo a b) :=
    volume.eqOn_open_of_ae_eq hzero isOpen_Ioo
      (hHcont.comp Complex.continuous_ofReal).continuousOn continuousOn_const
  let c : ℝ := (a + b) / 2
  have hc : a < c ∧ c < b := by dsimp [c]; constructor <;> linarith
  have hccl : c ∈ closure (Ioo c b) := by
    rw [closure_Ioo hc.2.ne]
    exact ⟨le_rfl, hc.2.le⟩
  have hcl : (c : ℂ) ∈ closure ({z : ℂ | H z = 0} \ {(c : ℂ)}) := by
    have him : (c : ℂ) ∈ closure (Complex.ofReal '' Ioo c b) :=
      mem_closure_image Complex.continuous_ofReal.continuousAt hccl
    refine closure_mono (fun _ hz ↦ ?_) him
    obtain ⟨u, hu, rfl⟩ := hz
    exact ⟨hreal ⟨hc.1.trans hu.1, hu.2⟩,
      fun h ↦ hu.1.ne (Complex.ofReal_injective h).symm⟩
  have hall : ∀ z, H z = 0 := by
    intro z
    exact hH.eqOn_of_preconnected_of_mem_closure analyticOnNhd_const
      isPreconnected_univ (mem_univ (c : ℂ)) hcl (mem_univ z)
  have hsplit (z : ℂ) : F (z ^ 2) = 0 ∧ z * G (z ^ 2) = 0 := by
    have hp : F (z ^ 2) + z * G (z ^ 2) = 0 := hall z
    have hm : F ((-z) ^ 2) + (-z) * G ((-z) ^ 2) = 0 := hall (-z)
    rw [neg_sq, neg_mul] at hm
    constructor
    · linear_combination (hp + hm) / 2
    · linear_combination (hp - hm) / 2
  have hroot (z : ℂ) : ∃ w : ℂ, w ^ 2 = z :=
    ⟨z ^ (2⁻¹ : ℂ), Complex.cpow_nat_inv_pow z two_ne_zero⟩
  constructor
  · funext z
    obtain ⟨w, rfl⟩ := hroot z
    exact (hsplit w).1
  · have hGcont : Continuous G :=
      continuous_iff_continuousAt.mpr fun z ↦ (hG z trivial).continuousAt
    apply Continuous.ext_on (dense_compl_singleton (0 : ℂ)) hGcont continuous_const
    intro z hz
    obtain ⟨w, hw⟩ := hroot z
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact hz (by simpa using hw.symm)
    exact hw ▸ (mul_eq_zero.mp (hsplit w).2).resolve_left hw0

end C112

end
