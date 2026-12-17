/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.U3.BinaryConcavity
public import LeanPool.ConservedThermalRegister.U3.IndependentThinning

/-! # U3 Shift Chain -/

@[expose] public section
namespace U3
open Finset
noncomputable section
variable {d : ℕ}

/-- The equal mixture of a charge mass function and its translate by the shift `w`. -/
def shiftFair (w : G d) (p : G d → ℝ) (g : G d) := (p g + p (g - w)) / 2

theorem shiftFair_normalized (p : G d → ℝ) (w : G d) (hn : ∑ g, p g = 1) :
    (∑ g, shiftFair w p g) = 1 := by
  simp only [shiftFair, ← sum_div, sum_add_distrib, sum_sub_right, hn]; norm_num

theorem shiftFair_nonneg (p : G d → ℝ) (w : G d) (hp : ∀ g, 0 ≤ p g) :
    ∀ g, 0 ≤ shiftFair w p g := fun g => div_nonneg (add_nonneg (hp g) (hp _)) (by norm_num)

theorem shiftFair_commute (a b : G d) (p : G d → ℝ) :
    shiftFair a (shiftFair b p) = shiftFair b (shiftFair a p) := by
  funext g; unfold shiftFair
  rw [show g - a - b = g - b - a by abel]; ring

/-- Entropy gain in bits from adding an independent fair switch between zero and the displacement
`w`. -/
def addInfo (p : G d → ℝ) (w : G d) := Hfin (shiftFair w p) - Hfin p

/-- The binary-input entropy gain is expressed by the conditional entropy of the new bit
given its perturbed group address. -/
theorem addInfo_fiber (p : G d → ℝ) (w : G d) (hn : ∑ g, p g = 1) :
    addInfo p w = 1 - (∑ g, binaryFiber (p g) (p (g - w))) / 2 := by
  have fact : ∀ g, p g + p (g - w) = 2 * shiftFair w p g := by intro g; unfold shiftFair; ring
  have two : bitTerm 2 = -2 := by
    unfold bitTerm Real.negMulLog
    field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  unfold binaryFiber
  simp only [sum_sub_distrib, sum_add_distrib]
  rw [show (∑ g, bitTerm (p (g - w))) = (∑ g, bitTerm (p g)) from sum_sub_right w (fun a =>
    bitTerm (p a))]
  simp_rw [fact, bitTerm_mul, two]
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, shiftFair_normalized p w hn, one_mul]
  unfold addInfo Hfin; ring

theorem binaryFiber_after_shift (p : G d → ℝ) (w v : G d) (hp : ∀ g, 0 ≤ p g) (g : G d) :
    (binaryFiber (p g) (p (g - w)) + binaryFiber (p (g - v)) (p (g - v - w))) / 2 ≤
    binaryFiber (shiftFair v p g) (shiftFair v p (g - w)) := by
  have eq : g - w - v = g - v - w := by abel
  have hb := binaryFiber_superadditive (p g) (p (g - w)) (p (g - v)) (p (g - v - w)) (hp _) (hp _)
    (hp _) (hp _)
  unfold shiftFair
  rw [eq]
  simp only [div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹, binaryFiber_scale]
  exact mul_le_mul_of_nonneg_left hb (by norm_num)

/-- Diminishing marginal information: a second independent hidden fair address shift
can only reduce how much one learns about the first bit. This is conditional entropy concavity,
not a premise that the output coordinates are independent. -/
theorem addInfo_diminishes (p : G d → ℝ) (hp : ∀ g, 0 ≤ p g) (hn : ∑ g, p g = 1) (w v : G d) :
    addInfo (shiftFair v p) w ≤ addInfo p w := by
  rw [addInfo_fiber _ _ (shiftFair_normalized p v hn), addInfo_fiber p w hn]
  have hb := sum_le_sum (s := univ) (fun g _ => binaryFiber_after_shift p w v hp g)
  rw [← sum_div, sum_add_distrib,
    sum_sub_right v (fun h => binaryFiber (p h) (p (h - w)))] at hb
  linarith

/-- Apply a fair shift at each selected mask position and leave the law unchanged at unselected
positions. -/
def maskedNoise : {m : ℕ} → (Fin m → G d) → (Fin m → Bool) → (G d → ℝ) → (G d → ℝ)
  | 0, _, _, p => p
  | _m + 1, w, e, p =>
    if e 0 then shiftFair (w 0) (maskedNoise (w ∘ Fin.succ) (e ∘ Fin.succ) p)
    else maskedNoise (w ∘ Fin.succ) (e ∘ Fin.succ) p

/-- The mass function after applying all listed fair shifts. -/
def allNoise {m : ℕ} (w : Fin m → G d) (p : G d → ℝ) :=
  maskedNoise w (fun _ => true) p

theorem maskedNoise_nonneg {m : ℕ} (w : Fin m → G d) (e : Fin m → Bool)
    (p : G d → ℝ) (hp : ∀ g, 0 ≤ p g) : ∀ g, 0 ≤ maskedNoise w e p g := by
  induction m with
  | zero => exact hp
  | succ m ih =>
    unfold maskedNoise; split
    · exact shiftFair_nonneg _ _ (ih _ _)
    · exact ih _ _

theorem maskedNoise_normalized {m : ℕ} (w : Fin m → G d) (e : Fin m → Bool)
    (p : G d → ℝ) (hn : ∑ g, p g = 1) : (∑ g, maskedNoise w e p g) = 1 := by
  induction m with
  | zero => exact hn
  | succ m ih =>
    unfold maskedNoise; split
    · exact shiftFair_normalized _ _ (ih _ _)
    · exact ih _ _

theorem maskedNoise_commute {m : ℕ} (w : Fin m → G d) (e : Fin m → Bool) (p : G d → ℝ) (v : G d) :
    maskedNoise w e (shiftFair v p) = shiftFair v (maskedNoise w e p) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold maskedNoise; split
    · rw [ih, shiftFair_commute]
    · exact ih _ _

end
end U3
