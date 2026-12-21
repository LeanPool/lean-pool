/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.StripLayer

/-!
# Summing strip estimates over additive bins

Each edge starts in exactly one bin. Its endpoint lies in an enlarged
bin, with overlap at most five in the sum over all centers.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {α ι : Type*} [Fintype α] {J : ℕ} {X U A : ι → ℝ}
  {V : Finset ι} {E : Edges ι} {W L : α → ℝ} {a b R K Y Q D : ℝ}

/-- Integer index of the strip of width `D` containing `a`. -/
def binIndex (D a : ℝ) : ℤ := ⌊a / D⌋

theorem bin_center (hD : 0 < D) (a : ℝ) :
    |a - (binIndex D a : ℝ) * D| ≤ D := by
  have h₁ := (le_div_iff₀ hD).mp (Int.floor_le (a / D))
  have h₂ := (div_lt_iff₀ hD).mp (Int.lt_floor_add_one (a / D))
  rw [binIndex, abs_le]
  constructor <;> linarith

theorem bin_neighbors (hD : 0 < D) (hne : |a - b| ≤ D) :
    binIndex D a ∈ Icc (binIndex D b - 2) (binIndex D b + 2) := by
  have hab : |a / D - b / D| ≤ 1 := by
    rw [← sub_div, abs_div, abs_of_pos hD]
    exact (div_le_one hD).mpr hne
  rw [abs_le] at hab
  have h₁ := Int.floor_le (a / D)
  have h₂ := Int.floor_le (b / D)
  have h₃ := Int.lt_floor_add_one (a / D)
  have h₄ := Int.lt_floor_add_one (b / D)
  unfold binIndex
  refine mem_Icc.mpr ⟨?_, ?_⟩
  · exact_mod_cast (show (⌊b / D⌋ : ℝ) - 2 ≤ (⌊a / D⌋ : ℝ) by linarith)
  · exact_mod_cast (show (⌊a / D⌋ : ℝ) ≤ (⌊b / D⌋ : ℝ) + 2 by linarith)

/-- The enlarged bins have overlap at most five, uniformly in the
range of the function being binned. -/
theorem neighbor_sum (V : Finset ι) (f : ι → ℤ) (L : Finset ℤ) :
    ∑ n ∈ L, ((V.filter fun i => n ∈ Icc (f i - 2) (f i + 2)).card : ℝ) ≤
      5 * (V.card : ℝ) := by
  simp only [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_filter, Nat.cast_ite, Nat.cast_zero]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, mul_one]
  have hs : (L.filter fun n => n ∈ Icc (f i - 2) (f i + 2)) ⊆
      Icc (f i - 2) (f i + 2) := fun _ hn => (mem_filter.mp hn).2
  have hcard : (Icc (f i - 2) (f i + 2)).card = 5 := by rw [Int.card_Icc]; omega
  exact_mod_cast (card_le_card hs).trans hcard.le

theorem StripBudget.layer_sum (h : StripBudget W Y Q K R J)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hD : 0 < D)
    (he : ∀ i ∈ V, ∀ j ∈ V, ∀ ⦃p q⦄, (p, q) ∈ E i j →
      LayerTest W L K R D (delta Y X i j p q) (U i - U j) (A i) (A j)) :
    ((∑ i ∈ V, ∑ j ∈ V, (E i j).card : ℕ) : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      6 * stripCost Q J * (V.card : ℝ) := by
  let f := fun i => binIndex D (A i)
  let I := V.image f
  let S := fun n => V.filter fun i => f i = n
  let T := fun n => V.filter fun i => n ∈ Icc (f i - 2) (f i + 2)
  have hI : ∀ i ∈ V, f i ∈ I := fun i hi => mem_image_of_mem _ hi
  have hsum : ∑ i ∈ V, ∑ j ∈ V, (E i j).card =
      ∑ n ∈ I, ∑ i ∈ S n, ∑ j ∈ T n, (E i j).card := by
    rw [← sum_fiberwise_of_maps_to hI]
    refine sum_congr rfl fun n _ => sum_congr rfl fun i hi => ?_
    obtain ⟨hi', hni⟩ := mem_filter.mp hi
    symm
    refine sum_subset (filter_subset _ _) fun j hj hj' => card_eq_zero.mpr ?_
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨⟨p, q⟩, hpq⟩
    apply hj'
    refine mem_filter.mpr ⟨hj, ?_⟩
    rw [← hni]
    exact bin_neighbors hD (he i hi' j hj hpq).move
  have hS : ∑ n ∈ I, ((S n).card : ℝ) = V.card := by
    simp only [S, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    exact sum_fiberwise_of_maps_to hI _
  have hT : ∑ n ∈ I, ((T n).card : ℝ) ≤ 5 * V.card := neighbor_sum V f I
  rw [hsum, Nat.cast_sum, sum_div]
  calc
    _ ≤ ∑ n ∈ I, stripCost Q J * (((S n).card : ℝ) + (T n).card) := by
      refine sum_le_sum fun n _ => h.layer_bin (a := (n : ℝ) * D) (U := U) (A := A)
        (L := L) hp hD ?_ ?_
      · intro i hi
        rw [← (mem_filter.mp hi).2]
        exact bin_center hD _
      · exact fun i hi j hj _ _ hpq => he i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hpq
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, hS]
      exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hT) (stripCost_nonneg _ _)).trans
        (le_of_eq (by ring))

end Chowla.PrimeTwist.Spectrum
