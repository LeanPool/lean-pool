/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.IrregularRegular.ThresholdConvolution
public import LeanPool.IrregularRegular.Rectangle
import Mathlib.Tactic

/-! Applying the uniform convolution estimate to the threshold rectangle. -/

public section
open Real
namespace IrregularRegular

/-- Lemma 3.2(2) for the parameters needed in the edge-atom proof. -/
theorem threshold_convolution_bound : ∃ C : ℝ, 0 < C ∧
    ∀ s a b t c : ℕ, 1 ≤ s → a ≤ b → b ≤ s → (a + b = s - 1 ∨ a + b = s) →
    t ≤ s → c ≤ a → c ≤ t → |(c : ℝ) - (a : ℝ) * t / s| ≤ 1 →
    ∀ x y : ℝ, (3 / 16 : ℝ) / (s : ℝ) ≤ x → (3 / 16 : ℝ) / (s : ℝ) ≤ y - x →
      (3 / 16 : ℝ) / (s : ℝ) ≤ 1 - y → |(s : ℝ) * x - a|+|(s : ℝ) * y - b| ≤ 2 →
    C / sqrt ((s + 1 : ℕ) : ℝ) ≤ convolutionMass (t - c) (s - t) (b - c) ((y - x) / (1 - x)) y := by
  obtain ⟨C, hC, h⟩ := threshold_convolution_normalized (3 / 16) 5 (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro s a b t c hs hab hb hsum ht hca hct hc x y hx hxy hy hdist
  let p := (y - x) / (1 - x)
  have hs0 : (0 : ℝ) < s := by positivity
  have hm : 0 < (3 / 16 : ℝ) / (s : ℝ) := by positivity
  have hx0 := hm.trans_le hx
  have hxy0 := hm.trans_le hxy
  have hy1 : y < 1 := by linarith only [hm, hy]
  have hx1 : x < 1 := by linarith only [hxy0, hy1]
  have hden : 0 < 1 - x := sub_pos.mpr hx1
  have hpeq : p * (1 - x) = y - x := (div_mul_cancel₀ _ hden.ne')
  have hp0 : 0 < p := div_pos hxy0 hden
  have hy0 : 0 < y := by linarith only [hx0, hxy0]
  have hpy : p ≤ y := by
    change (y - x) / (1 - x) ≤ y
    apply (div_le_iff₀ hden).2
    nlinarith only [mul_nonneg hx0.le (sub_nonneg.mpr hy1.le)]
  have hpδ : (3 / 16 : ℝ) / (s : ℝ) ≤ p := by
    change _ ≤ (y - x) / (1 - x)
    apply (le_div_iff₀ hden).2
    nlinarith only [hxy, mul_nonneg hx0.le hm.le]
  have hp1 : p < 1 := hpy.trans_lt hy1
  have hsum' : a + b = s ∨ a + b + 1 = s := by omega
  have hN : s - 1 ≤ a + b := by omega
  have hAB : (s : ℝ) ≤ (a : ℝ) + (b : ℝ) + 1 := by
    exact_mod_cast (show s ≤ a + b + 1 by omega)
  have hAB' : (a : ℝ) + (b : ℝ) ≤ s := by exact_mod_cast (show a + b ≤ s by omega)
  have haB : (a : ℝ) ≤ b := by exact_mod_cast hab
  have htS : (t : ℝ) ≤ s := by exact_mod_cast ht
  have htS0 : 0 ≤ (t : ℝ) / (s : ℝ) := by positivity
  have htS1 : (t : ℝ) / (s : ℝ) ≤ 1 := (div_le_one hs0).2 htS
  have hratio := mul_le_mul_of_nonneg_right (show 1 - p ≤ 1 by linarith only [hp0]) htS0
  have hcoeff0 : 0 ≤ (1 - p) * ((t : ℝ) / (s : ℝ)) := by positivity
  have hcoeff1 : (1 - p) * ((t : ℝ) / (s : ℝ)) ≤ 1 := by linarith only [hratio, htS1]
  have hid : (t : ℝ) * p + (1 - p) * (a : ℝ) * t / s + ((s : ℝ) - t) * y - (s : ℝ) * y =
      ((1 - p) * ((t : ℝ) / s)) * ((a : ℝ) - (s : ℝ) * x) := by
    field_simp [hs0.ne']
    linear_combination ((t : ℝ) * (s : ℝ)) * hpeq
  have heq : (b : ℝ) - c - ((t : ℝ) - c) * p - ((s : ℝ) - t) * y =
      ((b : ℝ) - (s : ℝ) * y) - (1 - p) * ((c : ℝ) - (a : ℝ) * t / s) -
        ((1 - p) * ((t : ℝ) / s)) * ((a : ℝ) - (s : ℝ) * x) := by
    linear_combination -hid
  have he : |((b - c : ℕ) : ℝ) - ((t - c : ℕ) : ℝ) * p - ((s - t : ℕ) : ℝ) * y| ≤ 5 := by
    rw [Nat.cast_sub (hca.trans hab), Nat.cast_sub hct, Nat.cast_sub ht, heq]
    refine (abs_sub _ _).trans ?_
    refine (add_le_add (abs_sub ((b : ℝ) - (s : ℝ) * y) ((1 - p) * ((c : ℝ) - (a : ℝ) * t / s)))
      le_rfl).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hp1.le), abs_of_nonneg hcoeff0,
      abs_sub_comm (b : ℝ), abs_sub_comm (a : ℝ)]
    have hxBound : |(s : ℝ) * x - a| ≤ 2 := by
      linarith only [hdist, abs_nonneg ((s : ℝ) * y - b)]
    have h1 := mul_le_mul hcoeff1 hxBound (abs_nonneg _) zero_le_one
    have h2 := mul_le_mul (show 1 - p ≤ 1 by linarith only [hp0]) hc (abs_nonneg _) zero_le_one
    have h3 : |(s : ℝ) * y - b| ≤ 2 := by linarith only [hdist, abs_nonneg ((s : ℝ) * x - a)]
    linarith only [h1, h2, h3]
  have hy4 (hs16 : (16 : ℝ) ≤ s) : 1 / 4 ≤ y := by
    have hyBound : |(s : ℝ) * y - b| ≤ 2 := by
      linarith only [hdist, abs_nonneg ((s : ℝ) * x - a)]
    have hh := (abs_le.mp hyBound).1
    refine le_of_mul_le_mul_right (a := (s : ℝ)) ?_ hs0
    nlinarith only [hAB, haB, hh, hs16]
  have hp2 (hs16 : (16 : ℝ) ≤ s) (hy7 : 7 / 8 ≤ y) : 1 / 2 ≤ p := by
    have hdiff : (s : ℝ) * (x + y) ≤ (s : ℝ) + 2 := by
      linarith only [le_abs_self ((s : ℝ) * x - a), le_abs_self ((s : ℝ) * y - b), hdist, hAB']
    have hxyb : x + y ≤ 9 / 8 := by
      refine le_of_mul_le_mul_right (a := (s : ℝ)) ?_ hs0
      nlinarith only [hdiff, hs16]
    change 1 / 2 ≤ (y - x) / (1 - x)
    apply (le_div_iff₀ hden).2
    linarith only [hy7, hxyb]
  apply h s (t - c) (s - t) (b - c) hs (by omega) (by omega) (by omega) p y hpδ hpy hy he hy4 hp2

end IrregularRegular
