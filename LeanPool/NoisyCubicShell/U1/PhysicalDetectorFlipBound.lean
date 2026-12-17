/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicSelectedFaceDecoder
public import LeanPool.NoisyCubicShell.U1.PhysicalProductDetector
public import LeanPool.NoisyCubicShell.U1.ThermalIndependentProduct

/-! # Physical Detector Flip Bound -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace

noncomputable section
attribute [local instance] Classical.propDecidable

/-- Recode a noise realization when the clean word changes by the fixed bit word e. -/
def detectorFlipEquiv {W : Type*} (e : W → Bit) : (W → Bool) ≃ (W → Bool) :=
  (show Function.Involutive (fun y : W → Bool => fun w => Bool.xor (decide (e w ≠ 0)) (y w))
        by
        intro y
        funext w
        cases h : decide (e w ≠ 0) <;> cases hy : y w <;> simp [h, hy]).toPerm
    _

@[simp]
theorem detectorFlipEquiv_apply {W : Type*} (e : W → Bit) (y : W → Bool) (w : W) :
    detectorFlipEquiv e y w = Bool.xor (decide (e w ≠ 0)) (y w) :=
  rfl

theorem detectorBit_flip {W : Type*} (e : W → Bit) (y : W → Bool) (w : W) :
    detectorBit (detectorFlipEquiv e y w) = e w + detectorBit (y w) := by
  rcases bit_cases (e w) with h | h <;> cases hy : y w <;>
    simp [h, hy, detectorBit, show (1 : Bit) + 1 = 0 by decide]

private theorem bsc_nonneg (δ : ℝ) (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1) (y : Bool) : 0 ≤ bsc δ y :=
  physicalNoiseAtom_nonneg δ h₀ h₁ y

private theorem detector_atom_affinity_sq (δ : ℝ) (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1) (b : Bool) :
    (∑ y : Bool, Real.sqrt (bsc δ y * bsc δ (Bool.xor b y))) ^ 2 =
      if b then 1 - δ ^ 2 else 1 :=
  by
  cases b
  · simp only [Bool.false_xor, Real.sqrt_mul_self (bsc_nonneg δ h₀ h₁ _), detector_sum,
      one_pow, Bool.false_eq_true, ite_false]
  · rw [Fintype.sum_bool]
    change
      (Real.sqrt (bsc δ true * bsc δ false) + Real.sqrt (bsc δ false * bsc δ true)) ^ 2 =
        1 - δ ^ 2
    rw [mul_comm (bsc δ false) (bsc δ true), ← two_mul, mul_pow,
      Real.sq_sqrt (mul_nonneg (bsc_nonneg δ h₀ h₁ _) (bsc_nonneg δ h₀ h₁ _))]
    simp only [bsc, sign, Bool.false_eq_true, ite_false, ite_true]
    ring

/-- Squared affinity between the independent detector law and its fixed recoding. -/
theorem physicalDetector_affinity_sq {W : Type*} [Fintype W] [DecidableEq W] (δ : ℝ)
    (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1) (e : W → Bit) :
    (∑ y : W → Bool,
          Real.sqrt
            (physicalDetectorMass δ y * physicalDetectorMass δ (detectorFlipEquiv e y))) ^
        2 =
      (1 - δ ^ 2) ^ (univ.filter fun w => e w ≠ 0).card :=
  by
  have hprod (y : W → Bool) :
    Real.sqrt (physicalDetectorMass δ y * physicalDetectorMass δ (detectorFlipEquiv e y)) =
      ∏ w, Real.sqrt (bsc δ (y w) * bsc δ (Bool.xor (decide (e w ≠ 0)) (y w))) :=
    by
    unfold physicalDetectorMass
    rw [← prod_mul_distrib, Real.sqrt_prod]
    · simp only [detectorFlipEquiv_apply]
    · intro w _
      exact mul_nonneg (bsc_nonneg δ h₀ h₁ _) (bsc_nonneg δ h₀ h₁ _)
  simp_rw [hprod]
  have hsum :=
    Fintype.prod_sum
      (fun (w : W) (y : Bool) => Real.sqrt (bsc δ y * bsc δ (Bool.xor (decide (e w ≠ 0)) y)))
  rw [← hsum, ← prod_pow]
  simp_rw [detector_atom_affinity_sq δ h₀ h₁, decide_eq_true_eq]
  rw [← prod_filter, prod_const]

private theorem bit_ne_add_one (a : Bit) : a ≠ a + 1 := by
  rcases bit_cases a with h | h <;> rw [h] <;> decide

private theorem bit_cases_from (a b : Bit) : b = a ∨ b = a + 1 := by
  rcases bit_cases a with ha | ha <;> rcases bit_cases b with hb | hb <;> rw [ha, hb] <;>
    decide

/-- Exact equal-prior Bayes risk for the two detector branches. -/
theorem detector_two_branch_min {Y : Type*} [Fintype Y] (p q : Y → ℝ) (a : Bit) :
    IsLeast
      (Set.range fun d : Y → Bit =>
        (finiteEventMass p (fun y => d y ≠ a) + finiteEventMass q (fun y => d y ≠ a + 1)) / 2)
      ((∑ y, min (p y) (q y)) / 2) :=
  by
  have ha := bit_ne_add_one a
  constructor
  · let d (y : Y) : Bit := if p y ≤ q y then a + 1 else a
    refine ⟨d, ?_⟩
    unfold finiteEventMass
    dsimp only
    rw [← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro y _
    by_cases h : p y ≤ q y
    · simp [d, h, Ne.symm ha]
    · simp [d, h, min_eq_right (le_of_not_ge h), ha]
  · rintro _ ⟨d, rfl⟩
    apply div_le_div_of_nonneg_right _ (by norm_num)
    unfold finiteEventMass
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro y _
    rcases bit_cases_from a (d y) with h | h
    · simp [h, ha]
    · simp [h, Ne.symm ha]

/-- Every two-branch decision on the actual raw noise word incurs the
affinity-squared lower bound. The two branches have opposite target bits. -/
theorem physicalDetector_two_branch_error {W : Type*} [Fintype W] [DecidableEq W] (δ : ℝ)
    (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1) (e : W → Bit) (a : Bit) (d : (W → Bool) → Bit) :
    (1 - δ ^ 2) ^ (univ.filter fun w => e w ≠ 0).card / 4 ≤
      (finiteEventMass (physicalDetectorMass δ) (fun y => d y ≠ a) +
          finiteEventMass (physicalDetectorMass δ ∘ detectorFlipEquiv e)
            (fun y => d y ≠ a + 1)) /
        2 :=
  by
  let p := physicalDetectorMass (W := W) δ
  let q := p ∘ detectorFlipEquiv e
  have hp (y : W → Bool) : 0 ≤ p y := physicalDetectorMass_nonneg δ h₀ h₁ _
  have hq (y : W → Bool) : 0 ≤ q y := physicalDetectorMass_nonneg δ h₀ h₁ _
  have hpN : ∑ y, p y = 1 := physicalDetectorMass_total δ
  have hqN : ∑ y, q y = 1 := ((detectorFlipEquiv e).sum_comp p).trans hpN
  have hmin (y : W → Bool) : 0 ≤ min (p y) (q y) := le_min (hp y) (hq y)
  have hmax (y : W → Bool) : 0 ≤ max (p y) (q y) := (hp y).trans (le_max_left _ _)
  have hC :
    (∑ y, Real.sqrt (p y * q y)) ^ 2 ≤ (∑ y, min (p y) (q y)) * ∑ y, max (p y) (q y) :=
    by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun y _ => hmin y) (fun y _ => hmax y)
    intro y _
    rw [Real.sq_sqrt (mul_nonneg (hp y) (hq y))]
    rcases le_total (p y) (q y) with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, mul_comm]
  have hmaxN : (∑ y, max (p y) (q y)) ≤ 2 := by
    calc
      _ ≤ ∑ y, (p y + q y) :=
        sum_le_sum fun y _ =>
          max_le (le_add_of_nonneg_right (hq y)) (le_add_of_nonneg_left (hp y))
      _ = 2 := by rw [sum_add_distrib, hpN, hqN]; norm_num
  have h := hC.trans (mul_le_mul_of_nonneg_left hmaxN (sum_nonneg fun y _ => hmin y))
  have heq := physicalDetector_affinity_sq δ h₀ h₁ e
  change (∑ y, Real.sqrt (p y * q y)) ^ 2 = _ at heq
  rw [heq] at h
  refine
    (show (1 - δ ^ 2) ^ (univ.filter fun w => e w ≠ 0).card / 4 ≤ (∑ y, min (p y) (q y)) / 2
          by linarith only [h]).trans
      ?_
  exact (detector_two_branch_min p q a).2 ⟨d, rfl⟩

end
end U1.Chi
