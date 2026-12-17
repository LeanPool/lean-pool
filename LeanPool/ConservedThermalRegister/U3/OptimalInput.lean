/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.U3.ReportCoordinates
public import Mathlib.Analysis.Convex.Jensen

/-! # U3 Optimal Input -/

@[expose] public section
namespace U3
open Finset
noncomputable section
variable {d k : ℕ}

/-- Fiberwise entropy maximum, valid for unnormalized or zero-mass fibers. -/
theorem fiber_entropy_haar (f : G d → ℝ) (hf : ∀ a, 0 ≤ f a) :
    Hfin f ≤ Hfin (fun _ : G d => haarMass d * (∑ a, f a)) := by
  have hw : 0 < haarMass d := by unfold haarMass; positivity
  have j := Real.concaveOn_negMulLog.le_map_sum (t := univ) (p := f)
      (w := fun _ : G d => haarMass d) (fun _ _ => hw.le) (haar_normalized d) (fun a _ => hf a)
  simp only [smul_eq_mul, ← mul_sum] at j
  have hc : ((Fintype.card (G d) : ℕ) : ℝ) * haarMass d = 1 := by simpa using haar_normalized d
  have h := mul_le_mul_of_nonneg_left j (show 0 ≤ (Fintype.card (G d) : ℝ) by positivity)
  rw [← mul_assoc, hc, one_mul] at h
  unfold Hfin bitTerm
  simp only [← sum_div, sum_const, card_univ, nsmul_eq_mul]
  exact div_le_div_of_nonneg_right h (Real.log_nonneg (by norm_num))

/-- Mutual information between a write address with the supplied prior and its `j` reports. -/
def lawMI (p prior : G d → ℝ) (j : ℕ) :=
  finiteMI (B := Fin j → G d) (fun g y => prior g * givenWrite p g y)

theorem mi_noise_representation (p prior : G d → ℝ) (hp : ∑ z, p z = 1) (hπ : ∑ g, prior g = 1)
    (k : ℕ) :
    lawMI p prior (k + 1) =
    (∑ s : Side d k, Hfin (outputMix p prior s)) - ∑ s : Side d k, Hfin (jointNoise p s) := by
  have he (g : G d) : Hfin (A := Fin (k + 1) → G d) (givenWrite p g) =
      ∑ s : Side d k, Hfin (jointNoise p s) := by
    unfold Hfin; rw [report_test_coords]; simp_rw [translated_conditional_kernel]
    exact sum_congr rfl fun s _ => sum_sub_right g (fun a => bitTerm (jointNoise p s a))
  have ho : Hfin (fun y : Fin (k + 1) → G d => ∑ g, prior g * givenWrite p g y) =
      ∑ s : Side d k, Hfin (outputMix p prior s) := by
    unfold Hfin; rw [report_test_coords]; simp only [translated_conditional_kernel, outputMix]
  have hj : pairH (B := Fin (k + 1) → G d) (fun g y => prior g * givenWrite p g y) =
      Hfin prior + ∑ s : Side d k, Hfin (jointNoise p s) := by
    change (∑ g, Hfin (fun y : Fin (k + 1) → G d => prior g * givenWrite p g y)) = _
    simp_rw [entropy_scale _ _ (givenWrite_sum p hp _ _), he]
    simp only [sum_add_distrib, ← sum_mul, hπ, one_mul, Hfin]
  unfold lawMI finiteMI
  simp only [← mul_sum, givenWrite_sum p hp, mul_one]
  rw [hj, ho]; ring

theorem haar_lawMI (p : G d → ℝ) (j : ℕ) :
    lawMI p (fun _ => haarMass d) j = payloadI p j := rfl

/-- The fair input actually maximizes MI among all command laws in the multi-report model. -/
theorem optimal_command_input (p prior : G d → ℝ)
    (h0 : ∀ z, 0 ≤ p z) (hp : ∑ z, p z = 1) (hπ0 : ∀ g, 0 ≤ prior g) (hπ : ∑ g, prior g = 1)
    (k : ℕ) : lawMI p prior (k + 1) ≤ payloadI p (k + 1) := by
  rw [← haar_lawMI, mi_noise_representation p prior hp hπ,
    mi_noise_representation p _ hp (haar_normalized d)]
  apply sub_le_sub_right
  apply sum_le_sum; intro s _
  simp_rw [show ∀ s : Side d k, outputMix p (fun _ => haarMass d) s = fun a => haarMass d *
    sideNoise p s from fun s => funext (outputMix_haar p s)]
  rw [← outputMix_side p prior hπ s]
  exact fiber_entropy_haar _ fun a => sum_nonneg fun g _ =>
    mul_nonneg (hπ0 g) (jointNoise_nonneg p h0 s (a - g))

/-- d minus the Shannon conditional entropy of first noise given all relative differences.
The subtracted difference of entropies is well-defined even if some side fibers have zero law. -/
theorem optimal_input_value (p : G d → ℝ) (hp : ∑ z, p z = 1) (k : ℕ) :
    payloadI p (k + 1) = (d : ℝ) -
      ((∑ s : Side d k, Hfin (jointNoise p s)) - Hfin (A := Side d k) (sideNoise p)) := by
  rw [← haar_lawMI, mi_noise_representation p _ hp (haar_normalized d)]
  simp_rw [show ∀ s : Side d k, outputMix p (fun _ => haarMass d) s = fun a => haarMass d *
    sideNoise p s from fun s => funext (outputMix_haar p s)]
  have hs (s : Side d k) : Hfin (fun _ : G d => haarMass d * sideNoise p s) =
      bitTerm (sideNoise p s) + sideNoise p s * (d : ℝ) := by
    simp_rw [mul_comm (haarMass d)]
    rw [entropy_scale _ _ (haar_normalized d), haar_bits]
  simp_rw [hs]
  rw [sum_add_distrib, ← sum_mul, sideNoise_normalized p hp, one_mul]; unfold Hfin; ring
end
end U3
