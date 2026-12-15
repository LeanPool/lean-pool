/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScLargeLower.Tests
import LeanPool.FPPFluctuations.Lattice.ScLargeLower.Estimates
import Mathlib.Tactic.Linarith

/-! Marginal estimates for the short pieces in the scaled chart (pl:974–975). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice MeasureTheory Filter Set
open scoped NNReal ENNReal

theorem upperLower_extended_slope {n t w C R Y H : ℝ} (hn : 0 < n)
    (hw : 0 ≤ w) (hC : 0 ≤ C) (hw' : w ≤ C * n) (ht : |t| ≤ 1) (hR : 0 < R)
    (hY : |Y| ≤ H * R) :
    |t + w / n * (Y / R)| ≤ 1 + C * H := by
  have hw'' := (div_le_iff₀ hn).2 hw'
  have hy : |Y| / R ≤ H := (div_le_iff₀ hR).2 hY
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_div Y R, abs_of_pos hR, abs_of_nonneg (div_nonneg hw hn.le)]
  exact add_le_add ht (mul_le_mul hw'' hy (div_nonneg (abs_nonneg _) hR.le) hC)

/-- Short witness events inherit the extension bound, with a separate reflected-tail bound in the
backward case.
-/
theorem upperLower_short_measure (μ : PtNorm 1) {P : Measure (Config 1)} {B : ℤ}
    (i j : ScLargeLowerCell B) {n t w Q b δ h loss C θ ρ x v s Cw : ℝ} {vBack : ℝ≥0∞} (cap : Bool)
    (hn : 0 < n) (hw : 0 < w) (hQ : 0 < Q) (hd : 0 < secondDiff μ t (w / n)) (hδ : 0 < δ) (hδ' : 2
      * δ ≤ 1)
    (hh : h = θ * (δ / 20)) (hh₀ : 0 ≤ h) (hh' : h ≤ δ / 200)
    (hC : 0 < C) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (ht : |t| ≤ 1) (hCw : 0 ≤ Cw) (hw' : w ≤ Cw * n)
    (hround : C / Q ≤ h) (hloss : (C + 1) * h ≤ loss)
    (hcaploss : (C + 1) * h ≤ δ / 20)
    (herr : 5 * C * δ ^ ρ * max (v / x) ((v / x) ^ 2) ≤ s)
    (hs : 0 ≤ s) :
    let a := δ / 20
    let r := (scLargeLowerCellCenter h j).1 - (scLargeLowerCellCenter h i).1
    let Y := (scLargeLowerCellCenter h j).2 - (scLargeLowerCellCenter h i).2
    let R := r + 2 * a
    (r < -a → P {ω | ∃ u ∈ scLargeLowerCell n t w h i,
        ∃ z ∈ scLargeLowerCell n t w h j,
        scLargeLowerStepOK n t w δ cap u z ∧ scCoordR n (z - u) ≤ -(δ / 40) ∧
        ((passageTime ω u z : ℝ) - scLinear μ t b (z - u)) / Q < 14 * δ} ≤ vBack) →
    vBack ≤ ENNReal.ofReal (max 1 C * Real.exp (-v)) →
    (a / 2 ≤ R → |t + w / n * (Y / R)| ≤ 1 + Cw * 80 →
      P (scLargeLowerBadPair μ t b Q
        (scLargeLowerCell n t w h i) (scLargeLowerCell n t w h j)
        (fun _ _ => scLargeLowerExtentLevel μ n t w Q ρ C θ a R Y x v cap)) ≤
      ENNReal.ofReal (C * Real.exp (-v))) →
    P (witnessEvent (scStepWitness (scLargeLowerCell n t w h i) (scLargeLowerCell n t w h j)
      (scLargeLowerStepThreshold μ n t w Q b δ loss cap s))) ≤ ENNReal.ofReal (max 1 C * Real.exp
        (-v)) := by
  classical
  intro a r Y R hback hvBack hext
  let S := scLargeLowerCell n t w h i
  let T := scLargeLowerCell n t w h j
  let β := scLargeLowerStepThreshold μ n t w Q b δ loss cap s
  refine (measure_mono (sc_witnessEvent_step_subset S T β)).trans ?_
  let E := {ω | ∃ u ∈ S, ∃ z ∈ T, (passageTime ω u z : ℝ) < β u z}
  change P E ≤ _
  have hpair {ω : Config 1} (hω : ω ∈ E) :
      ∃ u ∈ S, ∃ z ∈ T, scLargeLowerStepOK n t w δ cap u z ∧
        ((passageTime ω u z : ℝ) - scLinear μ t b (z - u)) / Q <
          scLargeLowerStepBase n δ loss cap u z - s := by
    obtain ⟨u, hu, z, hz, hc⟩ := hω
    have hc₀ : 0 ≤ (passageTime ω u z : ℝ) := NNReal.coe_nonneg _
    by_cases hok : scLargeLowerStepOK n t w δ cap u z
    · simp only [β, scLargeLowerStepThreshold, ite_eq_left hok] at hc
      exact ⟨u, hu, z, hz, hok, (div_lt_iff₀ hQ).2 (by linarith only [hc,
        show (scLargeLowerStepBase n δ loss cap u z - s) * Q =
          Q * (scLargeLowerStepBase n δ loss cap u z - s) from mul_comm _ _])⟩
    · simp only [β, scLargeLowerStepThreshold, ite_eq_right hok] at hc
      exact (hc.not_ge hc₀).elim
  have hbase_ge : 0 ≤ loss := (mul_nonneg (by positivity) hh₀).trans hloss
  have hRdef : R = r + δ / 10 := by dsimp [R, a]; ring
  by_cases hnR : r < -a
  · refine ((measure_mono ?_).trans (hback hnR)).trans hvBack
    intro ω hω
    obtain ⟨u, hu, z, hz, hok, hc⟩ := hpair hω
    obtain ⟨her, _⟩ := scLargeLower_center_error hu hz
    have hRneg : scCoordR n (z - u) ≤ -(δ / 40) := by
      dsimp only [a] at hnR
      linarith only [(abs_le.mp her).2, hnR, hh', hδ]
    have hD : scLargeLowerStepBase n δ loss cap u z ≤ 14 * δ := by
      have hRle := (le_max_left _ _).trans hok.1
      cases cap
      · change -loss ≤ _
        linarith only [hbase_ge, hδ]
      · change δ / 10 - 12 * scCoordR n (z - u) ≤ _
        linarith only [(abs_le.mp hRle).1, hδ]
    exact ⟨u, hu, z, hz, hok, hRneg, hc.trans_le (by linarith only [hD, hs])⟩
  · by_cases hE : E.Nonempty
    · obtain ⟨ω, hω⟩ := hE
      obtain ⟨u, hu, z, hz, hok, _⟩ := hpair hω
      obtain ⟨her, hey⟩ := scLargeLower_center_error hu hz
      have hRlo : a ≤ R := by dsimp only [R]; linarith only [le_of_not_gt hnR]
      have ha : 0 < a := by dsimp [a]; positivity
      have hRpos := ha.trans_le hRlo
      have hRhi : R ≤ 2 * δ := by
        have hm := (le_max_left _ _).trans hok.1
        rw [hRdef]
        linarith only [(abs_le.mp her).1, (abs_le.mp hm).2, hh', hδ]
      have hYhi : |Y| ≤ 2 * δ := by
        have hm := (le_max_right _ _).trans hok.1
        obtain ⟨h₁, h₂⟩ := abs_le.mp hey
        obtain ⟨h₃, h₄⟩ := abs_le.mp hm
        exact abs_le.mpr ⟨by linarith only [h₁, h₂, h₃, h₄, hh', hδ],
          by linarith only [h₁, h₂, h₃, h₄, hh', hδ]⟩
      have hYR : |Y| ≤ 80 * R := by dsimp only [a] at hRlo; linarith only [hYhi, hRlo, hδ]
      have hτ := upperLower_extended_slope hn hw.le hCw hw' ht hRpos hYR
      have hweight := scLargeLower_short_weight hρ hρ' hδ hδ' hRpos hRhi hYhi
      have herror : C * max (v / x) ((v / x) ^ 2) * (a ^ ρ + scPairWeight ρ R Y) ≤ s := by
        have hh' := mul_le_mul_of_nonneg_left hweight
          (show 0 ≤ C * max (v / x) ((v / x) ^ 2) from
            mul_nonneg hC.le ((sq_nonneg _).trans (le_max_right _ _)))
        exact hh'.trans (by convert herr using 1; ring)
      refine (measure_mono ?_).trans ((hext (by linarith only [hRlo, ha]) hτ).trans
        (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))))
      intro ω hω
      obtain ⟨u, hu, z, hz, hok, hc⟩ := hpair hω
      refine ⟨u, hu, z, hz, hc.trans_le ?_⟩
      obtain ⟨her, hey⟩ := scLargeLower_center_error hu hz
      rw [scLargeLowerExtentLevel]
      have hround' : C * θ * a + C / Q ≤ (C + 1) * h := by
        rw [mul_assoc, ← hh, add_mul, one_mul]
        exact add_le_add_right hround _
      cases cap
      · change -loss - s ≤ 0 - C * θ * a - _ - _
        linarith only [hloss, hround', herror]
      · change δ / 10 - 12 * scCoordR n (z - u) - s ≤
          R * reducedSlopeCost μ t (w / n) (Y / R) - C * θ * a - _ - _
        have hshape := scLargeLower_full_shape μ (div_pos hw hn) hd hδ hh' hRpos hRhi
          (show |scCoordR n (z - u) - (R - δ / 10)| ≤ 2 * h by
            rwa [hRdef, add_sub_cancel_right]) hey hRlo (hok.2 rfl)
        linarith only [hshape, hcaploss, hround', herror]
    · rw [Set.not_nonempty_iff_eq_empty.mp hE, measure_empty]
      exact zero_le

end FPPCurvature
