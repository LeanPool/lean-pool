/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.Simultaneous
public import LeanPool.OrdinaryChowla.PrimeTwist.Displacement

/-!
# Separated frequencies for a thin strip

Distinct pairs of multipliers give separated slopes. If their integer
vectors coincide, a large scalar coefficient supplies separation. If
they differ, horizontal irrationality supplies it.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {α : Type*} [Fintype α] {B : ℕ} {L : Finset ℕ}
  {h : ℕ → ℝ} {k : ℕ → α → ℤ} {W ℓ : α → ℝ} {a R H Y Z : ℝ}

/-- A nondegenerate normal to the strip. The last condition follows from
either the Euclidean or the supremum norm normalization. -/
structure StripNormal (a : ℝ) (ℓ : α → ℝ) : Prop where
  scalar : |a| ≤ 1
  coord : ∀ t, |ℓ t| ≤ 1
  large : 1 / 2 ≤ |a| ∨ ∃ t, 1 ≤ ((Fintype.card α : ℝ) + 1) * |ℓ t|

/-- A finite family of integer linear forms stays away from zero. -/
def HorizontalGap (W : α → ℝ) (R : ℝ) : Prop :=
  ∀ m : α → ℤ, m ≠ 0 → (∀ t, |(m t : ℝ)| ≤ 2 * R + 2) →
    2 * R + 1 ≤ |∑ t, (m t : ℝ) * W t|

/-- Slope formed from the scalar and horizontal frequencies. -/
def stripSlope (a : ℝ) (W : α → ℝ) (h : ℕ → ℝ) (k : ℕ → α → ℤ) (i : ℕ) : ℝ :=
  h i * a + ∑ t, (k i t : ℝ) * W t

/-- Mellin frequency corresponding to the slope of a strip. -/
def stripTime (Y a : ℝ) (W : α → ℝ) (h : ℕ → ℝ) (k : ℕ → α → ℤ) (i : ℕ) : ℝ :=
  -(2 * Real.pi * Y) * stripSlope a W h k i

theorem Approximations.slope_bound (A : Approximations L h k ℓ B R)
    (hB : 0 < B) (hn : StripNormal a ℓ) (hW : ∀ t, |W t| ≤ H)
    {i : ℕ} (hi : i ∈ L) :
    |stripSlope a W h k i| ≤ R + Fintype.card α * ((R + 1) * H) := by
  unfold stripSlope
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hn.scalar).trans (A.height _ hi)
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun t _ => ?_
    rw [abs_mul]
    exact mul_le_mul (A.coord hB hn.coord hi t) (hW t) (abs_nonneg _)
      ((abs_nonneg _).trans (A.coord hB hn.coord hi t))

theorem Approximations.slope_sep (A : Approximations L h k ℓ B R)
    (hB : 3 * ((Fintype.card α : ℝ) + 1) ≤ B) (hn : StripNormal a ℓ)
    (hg : HorizontalGap W R) {i j : ℕ} (hi : i ∈ L) (hj : j ∈ L) (hij : i ≠ j) :
    1 / 2 ≤ |stripSlope a W h k i - stripSlope a W h k j| := by
  have hB₀ : 0 < B := by
    have hh : (0 : ℝ) < B := by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card α)]
    exact_mod_cast hh
  by_cases he : k i = k j
  · have hlarge : 1 / 2 ≤ |a| := by
      rcases hn.large with ha | ⟨t, ht⟩
      · exact ha
      · linarith [mul_le_mul_of_nonneg_right hB (abs_nonneg (ℓ t)), A.same_coord hi hj hij he t]
    rw [stripSlope, stripSlope, he, add_sub_add_right_eq_sub, ← sub_mul, abs_mul]
    exact hlarge.trans (le_mul_of_one_le_left (abs_nonneg _) (A.sep _ hi _ hj hij))
  · have hm : (k i - k j) ≠ 0 := sub_ne_zero.mpr he
    have hmk : ∀ t, |((k i - k j) t : ℝ)| ≤ 2 * R + 2 := by
      intro t
      rw [Pi.sub_apply, Int.cast_sub]
      exact (abs_sub _ _).trans (by linarith [A.coord hB₀ hn.coord hi t, A.coord hB₀ hn.coord hj t])
    have hdiff := hg _ hm hmk
    simp only [Pi.sub_apply, Int.cast_sub, sub_mul, sum_sub_distrib] at hdiff
    have hs : |h i * a - h j * a| ≤ 2 * R := by
      rw [← sub_mul, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hn.scalar).trans
        ((abs_sub _ _).trans (by linarith [A.height _ hi, A.height _ hj]))
    have hid :
        (∑ t, (k i t : ℝ) * W t) - ∑ t, (k j t : ℝ) * W t =
          stripSlope a W h k i - stripSlope a W h k j - (h i * a - h j * a) := by
      unfold stripSlope
      ring
    rw [hid] at hdiff
    linarith [hdiff.trans (abs_sub _ _)]

theorem central_grid_time (hY : 1 ≤ Y) {z : ℕ × ℕ} (hz : z ∈ grid ⌈Y⌉₊) :
    |time z| ≤ Y := by
  obtain ⟨hk, hl⟩ := mem_product.mp hz
  have hk' : (z.1 : ℝ) < Y := Nat.lt_ceil.mp (mem_range.mp hk)
  have hl' : (z.2 : ℝ) < Y := Nat.lt_ceil.mp (mem_range.mp hl)
  rw [time, abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) z.1, Nat.cast_nonneg (α := ℝ) z.2]

theorem Approximations.control (A : Approximations L h k ℓ B R)
    (hB : 3 * ((Fintype.card α : ℝ) + 1) ≤ B) (hn : StripNormal a ℓ)
    (hg : HorizontalGap W R) (hW : ∀ t, |W t| ≤ H) (hY : 1 ≤ Y)
    (hZ : Y + 16 * Y * (R + Fintype.card α * ((R + 1) * H)) ≤ Z) :
    FrequencyControl ⌈Y⌉₊ L (stripTime Y a W h k) Y Z := by
  have hB₀ : 0 < B := by
    have hh : (0 : ℝ) < B := by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card α)]
    exact_mod_cast hh
  have hY₀ : 0 < Y := by linarith
  have ht : ∀ i ∈ L,
      |stripTime Y a W h k i| ≤ 8 * Y * (R + Fintype.card α * ((R + 1) * H)) := by
    intro i hi
    rw [stripTime, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi * Y)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) hY₀.le)
      (A.slope_bound hB₀ hn hW hi) (abs_nonneg _) (by positivity)
  refine ⟨?_, ?_⟩
  · intro i hi j hj z hz
    unfold diffTime
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith [central_grid_time hY hz, ht i hi, ht j hj]
  · intro i hi j hj hij z hz
    have hsep : 2 * Y ≤ |stripTime Y a W h k i - stripTime Y a W h k j| := by
      rw [stripTime, stripTime, ← mul_sub, abs_mul, abs_neg,
        abs_of_pos (by positivity : 0 < 2 * Real.pi * Y)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (A.slope_sep hB hn hg hi hj hij)
        (by positivity))
      nlinarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le hY₀.le]
    rw [show stripTime Y a W h k i - stripTime Y a W h k j =
      diffTime (stripTime Y a W h k) i j z - time z by unfold diffTime; ring] at hsep
    linarith [hsep.trans (abs_sub _ _), central_grid_time hY hz]

end Chowla.PrimeTwist.Spectrum
