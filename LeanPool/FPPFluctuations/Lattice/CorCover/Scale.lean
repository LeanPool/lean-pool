/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorCover.Dyadic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LeanPool.FPPFluctuations.Lattice.CorCover.ChordBounds
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic.Linarith

/-! Selection of a dyadic scale in the prescribed power window. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

private theorem scale_window {n : ℝ} (hn : 0 < n) (j : ℕ)
    (hj₀ : (4 / 5) * (Real.log n / Real.log 2) ≤ (j : ℝ))
    (hj₁ : (j : ℝ) ≤ (9 / 10) * (Real.log n / Real.log 2)) :
    n ^ (1 / 10 : ℝ) ≤ corDyadicScale n j ∧ corDyadicScale n j ≤ n ^ (1 / 5 : ℝ) := by
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have he : Real.log (corDyadicScale n j) = Real.log n - j * Real.log 2 := by
    rw [corDyadicScale, Real.log_div hn.ne' (by positivity), Real.log_pow]
  have h₀ := (div_le_iff₀ hlog2).mp (show (4 / 5 * Real.log n) / Real.log 2 ≤ j by
    rwa [mul_div_assoc])
  have h₁ := (le_div_iff₀ hlog2).mp (show (j : ℝ) ≤ (9 / 10 * Real.log n) / Real.log 2 by
    rwa [mul_div_assoc])
  have hs := corDyadicScale_pos hn j
  rw [← Real.exp_log hs, Real.rpow_def_of_pos hn, Real.rpow_def_of_pos hn,
    Real.exp_le_exp, Real.exp_le_exp, he]
  exact ⟨by linarith only [h₁], by linarith only [h₀]⟩

theorem cor_cover_mesh_one_le {n η C s : ℝ} (hn : 0 < n) (hη : 0 < η) (hη₁ : η < 1)
    (hC : 10 ≤ C) (hlog : C * η ^ (-(2 : ℝ)) ≤ Real.log n)
    (hs : n ^ (1 / 10 : ℝ) ≤ s) : 1 ≤ η * s := by
  have hi : 1 ≤ η⁻¹ := (one_le_inv₀ hη).mpr hη₁.le
  have hηneg : η ^ (-(2 : ℝ)) = η⁻¹ ^ 2 := by
    rw [Real.rpow_neg hη.le]
    norm_num [inv_pow]
  have hlog' := Real.log_le_sub_one_of_pos (inv_pos.mpr hη)
  have hb : Real.log η⁻¹ ≤ Real.log n * (1 / 10) := by
    rw [hηneg] at hlog
    nlinarith only [hlog', hi, hC, hlog, sq_nonneg η⁻¹, mul_nonneg (sub_nonneg.mpr hC)
      (sq_nonneg η⁻¹), mul_nonneg (sub_nonneg.mpr hi) (inv_nonneg.mpr hη.le)]
  have he := Real.exp_le_exp.mpr hb
  rw [Real.exp_log (inv_pos.mpr hη), ← Real.rpow_def_of_pos hn] at he
  exact (inv_le_iff_one_le_mul₀' hη).mp (he.trans hs)

theorem cor_exists_dyadic_scale {f g : ℝ → ℝ} {n L η C : ℝ} (hn : 0 < n) (hL : 0 ≤ L)
    (hf : ∀ x y, |f y - f x| ≤ L * |y - x|)
    (hg : ∀ x y, |g y - g x| ≤ L * |y - x|)
    (hη : 0 < η) (hη₁ : η < 1) (hC : 300 * (L ^ 2 + 1) ≤ C)
    (hlog : C * η ^ (-(2 : ℝ)) ≤ Real.log n) :
    ∃ j, let s := corDyadicScale n j
      n ^ (1 / 10 : ℝ) ≤ s ∧ s ≤ n ^ (1 / 5 : ℝ) ∧
        corDyadicAverage j (fun i => corScalarError f (i * s) s +
          corScalarError g (i * s) s) ≤ η := by
  let R := Real.log n / Real.log 2
  let a := ⌈(4 / 5 : ℝ) * R⌉₊
  let m := ⌈24 * L ^ 2 / η ^ 2⌉₊ + 1
  let J := a + m
  have hC0 : 0 ≤ C := by nlinarith only [hC, sq_nonneg L]
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog2' : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hlog' : C / η ^ 2 ≤ Real.log n := by
    rw [Real.rpow_neg hη.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, ← div_eq_mul_inv] at hlog
    exact hlog
  have hlog0 : 0 ≤ Real.log n := (div_nonneg hC0 (sq_nonneg _)).trans hlog'
  have hR : Real.log n ≤ R := le_div_iff₀ hlog2 |>.mpr
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog2' hlog0)
  have ha₀ : (4 / 5 : ℝ) * R ≤ a := Nat.le_ceil _
  have ha₁ : (a : ℝ) < (4 / 5 : ℝ) * R + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (by norm_num) (hlog0.trans hR))
  have hm₀ : 24 * L ^ 2 / η ^ 2 ≤ (m : ℝ) := by
    dsimp only [m]
    rw [Nat.cast_add, Nat.cast_one]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  have hm₁ : (m : ℝ) < 24 * L ^ 2 / η ^ 2 + 2 := by
    dsimp only [m]
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ 24 * L ^ 2 / η ^ 2 by positivity)]
  have hηsq : η ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hη.le hη₁.le 2
  have hR' : 24 * L ^ 2 / η ^ 2 + 3 ≤ R / 10 := by
    have hc : 10 * (24 * L ^ 2 + 3 * η ^ 2) ≤ C := by
      linarith only [hC, hηsq, sq_nonneg L]
    have h := div_le_div_of_nonneg_right hc (sq_nonneg η)
    rw [mul_div_assoc, add_div, mul_div_cancel_right₀ _ (pow_ne_zero _ hη.ne')] at h
    linarith only [h, hlog', hR]
  have hJ : (J : ℝ) ≤ (9 / 10 : ℝ) * R := by
    dsimp only [J]
    rw [Nat.cast_add]
    linarith only [ha₁, hm₁, hR']
  let E (j i : ℕ) :=
    corScalarError f (i * corDyadicScale n j) (corDyadicScale n j) +
    corScalarError g (i * corDyadicScale n j) (corDyadicScale n j)
  let A (j : ℕ) := corDyadicAverage j (fun i => E j i ^ 2)
  have hsum : ∑ j ∈ Finset.range J, A j ≤ 24 * L ^ 2 := by
    let B (f : ℝ → ℝ) (j : ℕ) := corDyadicAverage j
      (fun i => corScalarError f (i * corDyadicScale n j) (corDyadicScale n j) ^ 2)
    have hAB (j : ℕ) : A j ≤ 2 * B f j + 2 * B g j := by
      dsimp only [A, B]
      rw [← corDyadicAverage_mul, ← corDyadicAverage_mul, ← corDyadicAverage_add]
      apply corDyadicAverage_le
      intro i _
      dsimp only [E]
      nlinarith only [sq_nonneg (corScalarError f (i * corDyadicScale n j) (corDyadicScale n j) -
        corScalarError g (i * corDyadicScale n j) (corDyadicScale n j))]
    have hfb : ∑ j ∈ Finset.range J, B f j ≤ 6 * L ^ 2 := cor_dyadic_error_sum_le hn hL hf J
    have hgb : ∑ j ∈ Finset.range J, B g j ≤ 6 * L ^ 2 := cor_dyadic_error_sum_le hn hL hg J
    calc
      _ ≤ ∑ j ∈ Finset.range J, (2 * B f j + 2 * B g j) :=
        Finset.sum_le_sum fun j _ => hAB j
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        linarith only [hfb, hgb]
  have hwin : ∃ j ∈ Finset.Ico a J, A j ≤ η ^ 2 := by
    by_contra! h
    have hne : (Finset.Ico a J).Nonempty := Finset.nonempty_Ico.mpr
      (Nat.lt_add_of_pos_right (Nat.succ_pos _))
    have hlt : ∑ _j ∈ Finset.Ico a J, η ^ 2 < ∑ j ∈ Finset.Ico a J, A j :=
      Finset.sum_lt_sum_of_nonempty hne h
    have hsub : Finset.Ico a J ⊆ Finset.range J :=
      fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
    have hle := (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ => by
        dsimp only [A]
        rw [← corDyadicAverage_const j (0 : ℝ)]
        exact corDyadicAverage_le j fun _ _ => sq_nonneg _)).trans hsum
    have hcard : (Finset.Ico a J).card = m := by simp [J, Nat.card_Ico]
    have hmη := (div_le_iff₀ (pow_pos hη 2)).mp hm₀
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at hlt
    linarith only [hmη, hlt, hle]
  obtain ⟨j, hj, hjA⟩ := hwin
  have hja : (a : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Ico.mp hj).1
  have hjJ : (j : ℝ) ≤ J := by exact_mod_cast (Finset.mem_Ico.mp hj).2.le
  refine ⟨j, (scale_window hn j (ha₀.trans hja) (hjJ.trans hJ)).1,
    (scale_window hn j (ha₀.trans hja) (hjJ.trans hJ)).2, ?_⟩
  have hav := corDyadicAverage_le j (f := fun i => (2 * η) * E j i)
    (g := fun i => η ^ 2 + E j i ^ 2) fun i _ => by nlinarith only [sq_nonneg (η - E j i)]
  have hh : corDyadicAverage j (fun i => η ^ 2 + E j i ^ 2) = η ^ 2 + A j := by
    rw [corDyadicAverage_add, corDyadicAverage_const]
  rw [hh, corDyadicAverage_mul] at hav
  change corDyadicAverage j (E j) ≤ η
  by_contra! h
  have hprod := mul_lt_mul_of_pos_left h (show 0 < 2 * η by positivity)
  linarith only [hav, hjA, hprod]

end FPPLattice
