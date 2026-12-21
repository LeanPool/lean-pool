/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Mellin.Basic
public import LeanPool.OrdinaryChowla.PrimeTwist.MeanSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Disjoint intervals as one test with few boundary points -/

@[expose] public noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace Chowla.Mellin

variable {ι : Type*} {A : Finset ι} {B : ι → Finset ℕ} {X Q : ℝ}

/-- Integral block from one quarter of the scale to `C` times the scale. -/
def block (X C : ℝ) : Finset ℕ := Icc ⌈X / 4⌉₊ ⌊C * X⌋₊

theorem mem_block {n : ℕ} {C : ℝ} (h : 0 ≤ C * X) :
    n ∈ block X C ↔ X / 4 ≤ (n : ℝ) ∧ (n : ℝ) ≤ C * X := by
  rw [block, mem_Icc, Nat.ceil_le, Nat.le_floor_iff h]

theorem block_pos {n : ℕ} {C : ℝ} (hX : 0 < X) (hn : n ∈ block X C) :
    0 < n := by
  have h : X / 4 ≤ (n : ℝ) := Nat.ceil_le.mp (mem_Icc.mp hn).1
  exact_mod_cast (show (0 : ℝ) < n by linarith)

theorem block_size (hX : 0 < X) (C : ℝ) (hC : 0 ≤ C) :
    ((block X C).card : ℝ) ≤ C * X := by
  have h : 0 < ⌈X / 4⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have he : (block X C).card ≤ ⌊C * X⌋₊ := by
    rw [block, Nat.card_Icc]; omega
  exact (Nat.cast_le.mpr he).trans (Nat.floor_le (by positivity))

theorem Windows.subset (h : Windows A B X) (hX : 0 < X) {i} (hi : i ∈ A) :
    B i ⊆ block X 8 := by
  intro n hn
  obtain ⟨hl, hu⟩ := h.bounds i hi n hn
  exact (mem_block (by positivity)).mpr ⟨by linarith, by linarith⟩

/-- A single signed sum representing all the absolute interval sums. -/
def test (A : Finset ι) (B : ι → Finset ℕ) (c : ι → ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ A, if n ∈ B i then c i else 0

theorem Windows.norm_test (h : Windows A B X) {c : ι → ℂ} (hc : ∀ i, ‖c i‖ ≤ 1)
    (n : ℕ) : ‖test A B c n‖ ≤ 1 := by
  classical
  unfold test
  by_cases hn : ∃ i ∈ A, n ∈ B i
  · obtain ⟨i, hi, hn⟩ := hn
    rw [sum_eq_single_of_mem i hi, ite_eq_left hn]
    · exact hc i
    intro j hj hne
    exact ite_eq_right fun hjn => disjoint_left.mp (h.disjoint j hj i hi hne) hjn hn
  rw [sum_eq_zero (fun i hi => ite_eq_right (show n ∉ B i from fun h' => hn ⟨i, hi, h'⟩))]
  simp

theorem Windows.choose_test (h : Windows A B X) (hX : 0 < X) (a : ℕ → ℂ) :
    ∃ c : ι → ℂ, (∀ i, ‖c i‖ ≤ 1) ∧
      ‖∑ n ∈ block X 8, a n * test A B c n‖ = ∑ i ∈ A, ‖∑ n ∈ B i, a n‖ := by
  let z := fun i => ∑ n ∈ B i, a n
  let c := fun i => conj (z i) / (‖z i‖:ℂ)
  refine ⟨c, fun i => ?_, ?_⟩
  · by_cases hz : z i = 0
    · simp [c, hz]
    simp [c, div_self (norm_ne_zero_iff.mpr hz)]
  have hc (i : ι) : z i * c i = (‖z i‖:ℂ) := by
    by_cases hz : z i = 0
    · simp [hz]
    dsimp only [c]
    rw [← mul_div_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hz)]
  have he (i : ι) (hi : i ∈ A) :
      (∑ n ∈ block X 8, a n * (if n ∈ B i then c i else 0)) = (‖z i‖:ℂ) := by
    simp only [mul_ite, mul_zero, ← sum_filter, ← sum_mul]
    rw [show (block X 8).filter (fun n => n ∈ B i) = B i by
      ext n; simpa using and_iff_right_of_imp (show n ∈ B i → n ∈ block X 8 from
        fun hn => h.subset hX hi hn)]
    exact hc i
  simp only [test, mul_sum]
  rw [sum_comm, sum_congr rfl he, ← Complex.ofReal_sum, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- Neighborhoods of the smallest and largest elements, empty for the empty set. -/
def edge (F : Finset ℕ) (d : ℕ) : Finset ℕ :=
  if h : F.Nonempty then
    Icc (F.min' h - d) (F.min' h + d) ∪ Icc (F.max' h - d) (F.max' h + d)
  else ∅

theorem card_edge (F : Finset ℕ) (d : ℕ) : (edge F d).card ≤ 4 * d + 2 := by
  rw [edge]; split
  · refine (card_union_le _ _).trans ?_
    rw [Nat.card_Icc, Nat.card_Icc]
    omega
  simp

theorem edge_stable {F : Finset ℕ} {d n y : ℕ} (h : (F : Set ℕ).OrdConnected)
    (hn : n ∉ edge F d) (hny : n ≤ y + d) (hyn : y ≤ n + d) :
    n ∈ F ↔ y ∈ F := by
  by_cases hf : F.Nonempty
  · rw [edge, dite_eq_left hf] at hn
    have H (k : ℕ) : k ∈ F ↔ F.min' hf ≤ k ∧ k ≤ F.max' hf :=
      ⟨fun hk => ⟨min'_le _ _ hk, le_max' _ _ hk⟩,
       fun hk => h.out (min'_mem _ _) (max'_mem _ _) hk⟩
    rw [H n, H y]
    simp only [mem_union, mem_Icc] at hn
    omega
  simp [Finset.not_nonempty_iff_eq_empty.mp hf]

/-- Union of the endpoint neighborhoods of the selected blocks. -/
def edges (A : Finset ι) (B : ι → Finset ℕ) (Q : ℝ) : Finset ℕ :=
  A.biUnion (fun i => edge (B i) ⌊16 * Q ^ 2⌋₊)

theorem edges_size (hQ : 1 ≤ Q) (hs : A.card * Q ^ 5 ≤ X) :
    ((edges A B Q).card : ℝ) ≤ 66 * X / Q ^ 3 := by
  have hq : 0 < Q := by linarith
  have hc : (edges A B Q).card ≤ A.card * (4 * ⌊16 * Q ^ 2⌋₊ + 2) :=
    card_biUnion_le_card_mul _ _ _ (fun i _ => card_edge _ _)
  refine (Nat.cast_le.mpr hc).trans ?_
  push_cast
  have hd : 4 * (⌊16 * Q ^ 2⌋₊:ℝ) + 2 ≤ 66 * Q ^ 2 := by
    nlinarith [Nat.floor_le (show 0 ≤ 16 * Q ^ 2 by positivity)]
  refine (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg A.card)).trans ?_
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem Windows.stable (h : Windows A B X) (c : ι → ℂ) {n y : ℕ}
    (hn : n ∉ edges A B Q) (hny : |(n : ℝ) - y| ≤ 16 * Q ^ 2) :
    test A B c n = test A B c y := by
  have h1 : n ≤ y + ⌊16 * Q ^ 2⌋₊ := by
    rw [← Nat.sub_le_iff_le_add']
    by_cases hl : y ≤ n
    · apply Nat.le_floor
      rw [Nat.cast_sub hl]; exact (le_abs_self _).trans hny
    omega
  have h2 : y ≤ n + ⌊16 * Q ^ 2⌋₊ := by
    rw [← Nat.sub_le_iff_le_add']
    by_cases hl : n ≤ y
    · apply Nat.le_floor
      rw [Nat.cast_sub hl, ← neg_sub]; exact (neg_le_abs _).trans hny
    omega
  refine sum_congr rfl fun i hi => ?_
  have he : n ∉ edge (B i) ⌊16 * Q ^ 2⌋₊ := fun he => hn (mem_biUnion.mpr ⟨i, hi, he⟩)
  simp only [edge_stable (h.convex i hi) he h1 h2]

end Chowla.Mellin
