/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicQuadrantPadicProfile
public import LeanPool.NoisyCubicShell.U1.CubicSelectedMagnetization

/-! # Cubic Quadrant Padic Risk -/

@[expose] public section

namespace U1.N5

open Finset Filter U1.Chi U1.OpenFace
open scoped Topology PadicInt
noncomputable section
attribute [local instance] Classical.propDecidable

variable (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) (δ : ℝ)

/-- The two empty submask targets give a constant positive first signed
target. The score sums to one on every original finite observation law. -/
theorem punctureDecision_zero_targets (S : Finset Site) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    punctureDecision S u hu hs δ 0 0 = 1 :=
  by
  apply le_antisymm (punctureDecision_mem_Icc S u hu hs δ hδ₀ hδ₁ 0 0).2
  let μ := punctureMass S u hu hs δ
  calc
    1 = ∑ z, μ z := (punctureMass_total S u hu hs δ).symm
    _ = ∑ d : ↥S → Bit, ∑ z with punctureData z = d, μ z :=
      (Finset.sum_fiberwise univ punctureData μ).symm
    _ ≤ punctureDecision S u hu hs δ 0 0 :=
      by
      unfold punctureDecision
      apply sum_le_sum
      intro d _
      have hA :
        punctureSignedAtom μ (punctureTargetA 0 0) d = ∑ z with punctureData z = d, μ z :=
        by
        unfold punctureSignedAtom
        apply sum_congr rfl
        intro z _
        simp [punctureTargetA, bitSign]
      rw [← hA]
      exact (le_abs_self _).trans (le_max_left _ _)

theorem quadrantPadicDecision_zero (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    quadrantPadicDecision u hu hs δ 0 = 1 :=
  by
  have hcut (s : ℕ) : quadrantPadicCutoff u hu hs δ s 0 = 1 :=
    by
    have hnat := quadrantPadicCutoff_natCast u hu hs δ s 0
    rw [Nat.cast_zero, mul_zero] at hnat
    rw [hnat]
    have hlabel : truncatedDiagonalLabel (2 ^ s) 0 = 0 := by
      simp [truncatedDiagonalLabel, truncatedSubmasks, eq_comm (a := (0 : ℕ))]
    simp only [quadrantCutoffLimit, quadrantCutoffDecision, hlabel,
      punctureDecision_zero_targets u hu hs δ _ hδ₀.le hδ₁, ciSup_const]
  exact
    tendsto_nhds_unique (quadrantPadicCutoff_tendsto u hu hs δ hδ₀ hδ₁ 0)
      (by
        simpa only [hcut] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)))

/-- The native magnetization is a mean of signs with total probability one. -/
theorem selectedMagnetization_le_one : selectedMagnetization u hu hs ≤ 1 :=
  by
  unfold selectedMagnetization fExpectation
  rw [← selectedThermalAtom_total u hu hs (fun _ : Unit => (0 : Site))]
  apply sum_le_sum
  intro z _
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_bitSign_eq_one (z ())).le)
      (selectedThermalAtom_nonneg u hu hs _ z)

/-- Continuous risk profile of the actual selected state. -/
def quadrantPadicRisk (a : ℤ_[2]) : ℝ :=
  (1 - selectedMagnetization u hu hs * quadrantPadicDecision u hu hs δ a) / 2

theorem quadrantPadicRisk_continuous (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    Continuous (quadrantPadicRisk u hu hs δ) :=
  (continuous_const.sub
        (continuous_const.mul (quadrantPadicDecision_continuous u hu hs δ hδ₀ hδ₁))).div_const
    _

theorem quadrantPadicRisk_mem_Icc (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (a : ℤ_[2]) :
    quadrantPadicRisk u hu hs δ a ∈
      Set.Icc ((1 - selectedMagnetization u hu hs) / 2) (1 / 2) :=
  by
  have hB := quadrantPadicDecision_mem_Icc u hu hs δ hδ₀ hδ₁ a
  have hm := (selectedMagnetization_pos u hu hs).le
  have hlo := mul_nonneg hm hB.1
  have hhi := mul_le_mul_of_nonneg_left hB.2 hm
  simp only [quadrantPadicRisk, Set.mem_Icc, mul_one] at *
  constructor <;> linarith

theorem quadrantPadicRisk_zero (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    quadrantPadicRisk u hu hs δ 0 = (1 - selectedMagnetization u hu hs) / 2 := by
  simp only [quadrantPadicRisk, quadrantPadicDecision_zero u hu hs δ hδ₀ hδ₁, mul_one]

theorem quadrantPadicRisk_oscillation (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (k : ℕ) :
    ∃ C : ℝ,
      0 < C ∧
        ∀ (s : ℕ) (a b : ℤ_[2]),
          PadicInt.toZModPow s a = PadicInt.toZModPow s b →
            |quadrantPadicRisk u hu hs δ a - quadrantPadicRisk u hu hs δ b| ≤
              C / ((2 : ℝ) ^ s) ^ (k + 1) :=
  by
  obtain ⟨C, hC, h⟩ := quadrantPadicDecision_oscillation u hu hs δ hδ₀ hδ₁ k
  refine ⟨C, hC, ?_⟩
  intro s a b hab
  have hm := (selectedMagnetization_pos u hu hs).le
  have hm₁ := selectedMagnetization_le_one u hu hs
  have hcoef : |-(selectedMagnetization u hu hs) / 2| ≤ 1 :=
    by
    rw [abs_div, abs_neg, abs_of_nonneg hm, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  rw [show
      quadrantPadicRisk u hu hs δ a - quadrantPadicRisk u hu hs δ b =
        (-(selectedMagnetization u hu hs) / 2) *
          (quadrantPadicDecision u hu hs δ a - quadrantPadicDecision u hu hs δ b)
      by
      unfold quadrantPadicRisk
      ring,
    abs_mul]
  exact
    (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)).trans
      (by
        rw [one_mul]
        exact h s a b hab)

end
end U1.N5
