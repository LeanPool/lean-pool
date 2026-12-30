/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowTree.Upper
public import LeanPool.FPPFluctuations.Lattice.PowPinCore
import LeanPool.FPPFluctuations.Lattice.PowTree.PinEnvelope
import LeanPool.FPPFluctuations.Lattice.PowTree.Continuation
import LeanPool.FPPFluctuations.Lattice.PowTree.FarTail
import LeanPool.FPPFluctuations.Lattice.PowTree.MiddleTail
import LeanPool.FPPFluctuations.Lattice.PowTree.Strip
import LeanPool.FPPFluctuations.Lattice.PowTree.Tangent
import LeanPool.FPPFluctuations.Lattice.RegDouble.Chart
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Real
import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges

/-! The binary-tree estimate and the uniform pinned-cost envelope of
`power.tex`, lines 486–536. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

/-- The uniform two-sided envelope for the pin costs in the inner terminal window. -/
theorem pow_pin_sup_of_atom_lt_half_of_inputs
    (h_measure_abs_passageTime_sub_gt_le_envelopeB_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F],
        (∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) →
        F {minWeight F} < 1 / 2 → ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
          IsIIDWeights P F → ∀ μ : PtNorm 1, IsTimeConstant P μ →
          ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 2 →
          ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n →
            ∀ x : ℝ, 1 ≤ x →
              P {ω | C * x ^ 2 * envelopeB μ ρ 1 n ((y : ℝ) / n) <
                  |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
                ENNReal.ofReal (Real.exp (-x)))
    (h_isC1HolderOnCircle_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F],
        (∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) →
        F {minWeight F} < 1 / 2 → ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
          IsIIDWeights P F → ∀ μ : PtNorm 1, IsTimeConstant P μ →
          ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → IsC1HolderOnCircle μ (1 / 2 - ε))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ c₀ : ℝ, 0 < c₀ → ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ n : ℕ, n₀ ≤ n → ∀ t w lam : ℝ, |t| ≤ 3 / 2 →
      (n : ℝ) ^ c₀ ≤ w → w ≤ n / 4 →
      |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - 4 * κ →
      (Real.log n) ^ (-4 : ℝ) ≤ lam → lam ≤ κ →
      powErrorScale μ n t w ≤ Real.sqrt w →
      ∀ k : ℤ, |(k : ℝ)| ≤ w / 8 →
      ∃ V : Config 1 → ℝ, Integrable V P ∧ (∀ᵐ ω ∂P, 0 ≤ V ω) ∧
        (∫ ω, V ω ∂P) ≤ C * powErrorScale μ n t w ∧
        (∀ᵐ ω ∂P, ∀ a : ℤ, |(a : ℝ) - n * t| ≤ w / 8 →
          |(powPinCost μ n t (deriv (slopeCost μ) t) lam k a ω).toReal| ≤ V ω) := by
  have hC1 : IsC1HolderOnCircle μ (1 / 4) := by
    simpa only [show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num] using
      h_isC1HolderOnCircle_of_atom_lt_half F hexp hatom P hP μ hμ (1 / 4) (by norm_num) (by
        norm_num)
  have hdiff := regDouble_chart_differentiable μ hC1
  obtain ⟨C, hC, htail⟩ :=
    h_measure_abs_passageTime_sub_gt_le_envelopeB_of_atom_lt_half
      F hexp hatom P hP μ hμ (1 / 10) (by norm_num) (by norm_num)
  obtain ⟨A, hA, N₁, hN₁, hupper⟩ := pow_binary_tree_of_atom_lt_half_of_inputs
    h_measure_abs_passageTime_sub_gt_le_envelopeB_of_atom_lt_half
      h_isC1HolderOnCircle_of_atom_lt_half
    F hexp hatom P hP μ hμ
  obtain ⟨D, hD, N₂, _hN₂, hfinish⟩ := powTree_pin_finish F hexp
    (zero_atom_lt_bondCriticalProb_of_minWeight hatom) P hP μ hμ κ hκ
  obtain ⟨N₃, _hN₃, hfar⟩ := powTree_exists_far_bad_event F hexp hatom P hP μ hμ
  obtain ⟨c, hc, hlow⟩ := powTree_error_scale_ge μ
  refine ⟨3 * A + D / c, by positivity, ?_⟩
  intro c₀ hc₀
  obtain ⟨N₄, _hN₄, hmid⟩ := powTree_exists_middle_bad_event F P hP μ hC htail c₀ hc₀
  obtain ⟨N₅, hN₅⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hc₀).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 3)
  let N := max (max N₁ N₂) (max (max N₃ N₄) N₅)
  have hN (n : ℕ) (hn : N ≤ n) : N₁ ≤ n ∧ N₂ ≤ n ∧ N₃ ≤ n ∧ N₄ ≤ n ∧ N₅ ≤ n := by
    dsimp [N] at hn
    simp only [max_le_iff] at hn
    exact ⟨hn.1.1, hn.1.2, hn.2.1.1, hn.2.1.2, hn.2.2⟩
  refine ⟨N, hN₁.trans ((le_max_left ..).trans (le_max_left ..)), ?_⟩
  intro n hn t w lam ht hw hwn hp hlam hlamκ hH k hk
  obtain ⟨hn₁, hn₂, hn₃, hn₄, hn₅⟩ := hN n hn
  have hn₂' : 2 ≤ n := hN₁.trans hn₁
  have hn₁' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ := zero_lt_one.trans_le hn₁'
  have hw₃ : 3 ≤ w := (hN₅ n hn₅).trans hw
  have hw₀ : 0 ≤ w := by linarith only [hw₃]
  have hlam₀ : 0 ≤ lam := (Real.rpow_nonneg (Real.log_nonneg hn₁') _).trans hlam
  obtain ⟨U, hU, hU₀, hUmean, hUnear⟩ :=
    powTree_abs_near_from_upper F hexp (zero_atom_lt_bondCriticalProb_of_minWeight hatom) P hP μ hμ
      n hn₂' t w hw₃ k (hdiff t) _
      (hupper n hn₁ t w ht (by linarith only [hw₃]) hwn)
  obtain ⟨B₁, hB₁, hB₁p, hB₁le⟩ := hfar n hn₃ t ht (hdiff t) k
  obtain ⟨B₂, hB₂, hB₂p, hB₂le⟩ :=
    hmid n hn₄ t w lam ht (hdiff t) hw hwn hlam hH k hk
  let B := B₁ ∪ B₂
  have hBp : P.real B ≤ (n : ℝ) ^ (-4 : ℝ) := by
    have hh := (measureReal_union_le B₁ B₂ (μ := P)).trans (add_le_add hB₁p hB₂p)
    refine hh.trans ?_
    have hnn : (2 : ℝ) ≤ n := by exact_mod_cast hn₂'
    calc
      _ = 2 * (n : ℝ) ^ (-5 : ℝ) := by ring
      _ ≤ (n : ℝ) * (n : ℝ) ^ (-5 : ℝ) := mul_le_mul_of_nonneg_right hnn (by positivity)
      _ = _ := by
        nth_rw 1 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn₀]
        norm_num
  have hBle : ∀ᵐ ω ∂P, ω ∉ B → ∀ a y : ℤ, |(a : ℝ) - n * t| ≤ w / 8 →
      w / 3 < |(y : ℝ) - k - n * t| →
      0 ≤ (stripTime 0 n ω (vtx 0 k) (vtx n y)).toReal -
        powTangent μ t (point (vtx n y) - point (vtx 0 k)) + lam * |(y : ℝ) - a| := by
    apply ae_of_all
    intro ω hω a y ha hy
    have hnb₁ : ω ∉ B₁ := fun h => hω (Or.inl h)
    have hnb₂ : ω ∉ B₂ := fun h => hω (Or.inr h)
    have hfin : stripTime 0 n ω (vtx 0 k) (vtx n y) ≠ ⊤ := by
      simpa only [zero_add] using powTree_strip_finite hn₂' 0 k y ω
    have hfree := ENNReal.toReal_mono hfin (passageTime_le_stripTime 0 n ω (vtx 0 k) (vtx n y))
    rw [ENNReal.coe_toReal] at hfree
    by_cases h : |(y : ℝ) - k - n * t| ≤ n / 4
    · linarith only [hfree, hB₂le ω hnb₂ a y ha hy h]
    · linarith only [hfree, hB₁le ω hnb₁ y (lt_of_not_ge h),
        mul_nonneg hlam₀ (abs_nonneg ((y : ℝ) - a))]
  obtain ⟨V, hV, hV₀, hVmean, hVle⟩ :=
    hfinish n hn₂ t w lam ht hw₀ hwn hp hlam₀ hlamκ k hk U hU hU₀ hUnear B (hB₁.union hB₂) hBp hBle
  have hHlow := hlow n (by omega) t w ht hw₀ hwn (hdiff t)
  have hcH : c ≤ powErrorScale μ n t w := by
    have hh := mul_le_mul_of_nonneg_left (Real.one_le_rpow hn₁' (show
      (0 : ℝ) ≤ 1 / 10 by norm_num)) hc.le
    rw [mul_one] at hh
    exact hh.trans hHlow
  have hdH : D ≤ D / c * powErrorScale μ n t w := by
    calc
      _ = D / c * c := (div_mul_cancel₀ _ hc.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hcH (by positivity)
  exact ⟨V, hV, hV₀, hVmean.trans (by nlinarith only [hUmean, hdH]), hVle⟩

end FPPLattice
