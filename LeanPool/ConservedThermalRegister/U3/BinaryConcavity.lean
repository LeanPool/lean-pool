/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.U3.OptimalInput

/-! # U3 Binary Concavity -/

@[expose] public section
namespace U3
open Finset
noncomputable section

/-- The entropy in bits of a binary law with masses `x` and `1 - x`. -/
def binaryEntropy (x : ℝ) := bitTerm x + bitTerm (1 - x)

theorem binaryEntropy_two_point (u v a b : ℝ)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b = 1) :
    a * binaryEntropy u + b * binaryEntropy v ≤ binaryEntropy (a * u + b * v) := by
  have first := Real.concaveOn_negMulLog.2 (show u∈Set.Ici 0 from hu)
    (show v∈Set.Ici 0 from hv) ha hb hs
  have second := Real.concaveOn_negMulLog.2 (show (1 - u)∈Set.Ici 0 from sub_nonneg.mpr hu')
    (show (1 - v)∈Set.Ici 0 from sub_nonneg.mpr hv') ha hb hs
  simp only [smul_eq_mul] at first second
  rw [show a * (1 - u) + b * (1 - v) = 1 - (a * u + b * v) by linarith] at second
  unfold binaryEntropy bitTerm
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have comb := add_le_add first second
  convert div_le_div_of_nonneg_right comb hl.le using 1 <;> ring

/-- The mass-weighted entropy of a binary fiber with masses `x` and `y`, expressed without
dividing by their sum. -/
def binaryFiber (x y : ℝ) := bitTerm x + bitTerm y - bitTerm (x + y)

theorem binaryFiber_perspective (x y : ℝ) (h : x + y ≠ 0) :
    binaryFiber x y = (x + y) * binaryEntropy (x / (x + y)) := by
  have h₁ : (x + y) * (x / (x + y)) = x := by field_simp
  have h₂ : (x + y) * (1 - x / (x + y)) = y := by field_simp; ring
  unfold binaryFiber binaryEntropy
  calc _ = bitTerm ((x + y) * (x / (x + y))) + bitTerm ((x + y) * (1 - x / (x + y))) - bitTerm (x
    + y) := by rw [h₁, h₂]
       _ = _ := by simp only [bitTerm_mul]; ring

theorem binaryFiber_scale (a x y : ℝ) : binaryFiber (a * x) (a * y) = a * binaryFiber x y := by
  unfold binaryFiber
  rw [← mul_add]; simp only [bitTerm_mul]; ring

theorem binaryFiber_superadditive (x y z w : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    binaryFiber x y + binaryFiber z w ≤ binaryFiber (x + z) (y + w) := by
  by_cases h : x + y = 0
  · have : x = 0 := by linarith
    have : y = 0 := by linarith
    simp_all [binaryFiber, bitTerm]
  by_cases g : z + w = 0
  · have : z = 0 := by linarith
    have : w = 0 := by linarith
    simp_all [binaryFiber, bitTerm]
  have ha : 0 < x + y := lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm h)
  have hb : 0 < z + w := lt_of_le_of_ne (add_nonneg hz hw) (Ne.symm g)
  have ht : 0 < (x + y) + (z + w) := add_pos ha hb
  let T := (x + y) + (z + w)
  have hT : 0 < T := ht
  have hx1 : x / (x + y) ≤ 1 := (div_le_iff₀ ha).mpr (by linarith)
  have hz1 : z / (z + w) ≤ 1 := (div_le_iff₀ hb).mpr (by linarith)
  have mix := binaryEntropy_two_point (x / (x + y)) (z / (z + w)) ((x + y) / T) ((z + w) / T)
    (div_nonneg hx ha.le) hx1 (div_nonneg hz hb.le) hz1
    (div_nonneg ha.le ht.le) (div_nonneg hb.le ht.le)
    (by rw [← add_div]; exact div_self ht.ne')
  have hxT : (x + y) / T * (x / (x + y)) = x / T := by field_simp
  have hzT : (z + w) / T * (z / (z + w)) = z / T := by field_simp
  have htx : T * ((x + y) / T) = x + y := by field_simp
  have htz : T * ((z + w) / T) = z + w := by field_simp
  rw [hxT, hzT, ← add_div] at mix
  have m := mul_le_mul_of_nonneg_left mix ht.le
  change T * (_ + _) ≤ _ at m
  simp only [mul_add, ← mul_assoc, htx, htz] at m
  have hTeq : (x + z) + (y + w) = T := by dsimp [T]; ring
  rw [binaryFiber_perspective _ _ h, binaryFiber_perspective _ _ g,
    binaryFiber_perspective _ _ (by rw [hTeq]; exact hT.ne'), hTeq]
  exact m

end
end U3
