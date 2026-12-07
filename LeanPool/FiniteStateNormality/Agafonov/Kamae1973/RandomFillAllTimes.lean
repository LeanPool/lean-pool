/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.RandomFillSquareTimes
public import Mathlib.Data.Nat.Sqrt

/-!
# Interpolation from square times

The centered random-fill averages converge first at square cutoffs.  The
bounded increment of one additional start controls every cutoff between
successive squares.  This is the all-times interpolation in Kamae (1973),
statement (4.9), pp. 142–147.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Filter Topology
open scoped BigOperators

noncomputable section

/-- Natural square roots tend to infinity, so lower-square cutoffs remain
cofinal.  This is the cutoff reindexing used in Kamae (1973), statement
(4.9), pp. 142–147. -/
private theorem sqrt_tendsto_atTop :
    Tendsto Nat.sqrt atTop atTop := by
  refine tendsto_atTop.2 fun K => ?_
  exact (eventually_ge_atTop (K ^ 2)).mono fun N hN =>
    (Nat.le_sqrt').2 hN

/-- Subtracting one from the square-root index still gives a cofinal sequence.
This selects the largest packet square not exceeding a positive cutoff in
Kamae (1973), statement (4.9), pp. 142–147. -/
private theorem sqrt_sub_one_tendsto_atTop :
    Tendsto (fun N : ℕ => Nat.sqrt N - 1) atTop atTop := by
  refine tendsto_atTop.2 fun K => ?_
  exact (eventually_ge_atTop ((K + 1) ^ 2)).mono fun N hN => by
    have hsqrt : K + 1 ≤ Nat.sqrt N :=
      (Nat.le_sqrt').2 hN
    omega

/-- At a positive cutoff, the packet square indexed by `sqrt N - 1` is the
largest square `sqrt N ^ 2` below the cutoff.  This is the square-index
identity in Kamae (1973), statement (4.9), pp. 142–147. -/
private theorem squareTime_sqrt_sub_one
    {N : ℕ} (hN : 0 < N) :
    squareTime (Nat.sqrt N - 1) = (Nat.sqrt N) ^ 2 := by
  have hsqrt : 1 ≤ Nat.sqrt N :=
    (Nat.sqrt_pos).2 hN
  unfold squareTime
  rw [Nat.sub_add_cancel hsqrt]

/-- If every summand has absolute value at most one, extending a partial sum
from `M` to `N` changes it by at most `N - M`.  This is the bounded-increment
estimate used in Kamae (1973), statement (4.9), pp. 142–147. -/
private theorem abs_sum_range_sub_le
    (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1)
    {M N : ℕ} (hMN : M ≤ N) :
    |(∑ i ∈ Finset.range N, f i) -
        ∑ i ∈ Finset.range M, f i| ≤
      ((N - M : ℕ) : ℝ) := by
  induction N, hMN using Nat.le_induction with
  | base =>
      simp
  | succ N hMN ih =>
      rw [Finset.sum_range_succ]
      have hrearrange :
          ((∑ i ∈ Finset.range N, f i) + f N) -
              ∑ i ∈ Finset.range M, f i =
            ((∑ i ∈ Finset.range N, f i) -
              ∑ i ∈ Finset.range M, f i) + f N := by
        simp only [sub_eq_add_neg]
        ac_rfl
      rw [hrearrange]
      calc
        |((∑ i ∈ Finset.range N, f i) -
              ∑ i ∈ Finset.range M, f i) + f N| ≤
            |(∑ i ∈ Finset.range N, f i) -
              ∑ i ∈ Finset.range M, f i| + |f N| :=
          abs_add_le _ _
        _ ≤ ((N - M : ℕ) : ℝ) + 1 :=
          add_le_add ih (hf N)
        _ = ((N + 1 - M : ℕ) : ℝ) := by
          have hsub : N + 1 - M = (N - M) + 1 := by
            omega
          rw [hsub, Nat.cast_add, Nat.cast_one]

/-- A normalized bounded partial sum is controlled by its value at the lower
square cutoff plus an error of order `1 / sqrt N`.  This is the deterministic
interpolation estimate in Kamae (1973), statement (4.9), pp. 142–147. -/
private theorem abs_average_le_lowerSquare
    (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1)
    (N : ℕ) (hN : 0 < N) :
    |(∑ i ∈ Finset.range N, f i) / (N : ℝ)| ≤
      |(∑ i ∈ Finset.range ((Nat.sqrt N) ^ 2), f i) /
          (((Nat.sqrt N) ^ 2 : ℕ) : ℝ)| +
        (2 : ℝ) / (Nat.sqrt N : ℝ) := by
  let s : ℕ := Nat.sqrt N
  let M : ℕ := s ^ 2
  change |(∑ i ∈ Finset.range N, f i) / (N : ℝ)| ≤
    |(∑ i ∈ Finset.range M, f i) / (M : ℝ)| +
      (2 : ℝ) / (s : ℝ)
  have hspos : 0 < s := by
    dsimp [s]
    exact (Nat.sqrt_pos).2 hN
  have hMpos : 0 < M := by
    dsimp [M]
    rw [pow_two]
    exact Nat.mul_pos hspos hspos
  have hMN : M ≤ N := by
    dsimp [M, s]
    exact Nat.sqrt_le' N
  have hgapNat : N - M ≤ 2 * s := by
    dsimp [M, s]
    rw [pow_two]
    have hbound := Nat.sqrt_le_add N
    omega
  have hNreal : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr hN
  have hsreal : (0 : ℝ) < (s : ℝ) :=
    Nat.cast_pos.mpr hspos
  have hMreal : (0 : ℝ) < (M : ℝ) :=
    Nat.cast_pos.mpr hMpos
  have hMNreal : (M : ℝ) ≤ (N : ℝ) :=
    Nat.cast_le.mpr hMN
  have hfirst :
      |∑ i ∈ Finset.range M, f i| / (N : ℝ) ≤
        |∑ i ∈ Finset.range M, f i| / (M : ℝ) := by
    exact (div_le_div_iff₀ hNreal hMreal).2
      (mul_le_mul_of_nonneg_left hMNreal (abs_nonneg _))
  have htail :=
    abs_sum_range_sub_le f hf hMN
  have htailDiv :
      |(∑ i ∈ Finset.range N, f i) -
          ∑ i ∈ Finset.range M, f i| / (N : ℝ) ≤
        ((N - M : ℕ) : ℝ) / (N : ℝ) := by
    exact (div_le_div_iff₀ hNreal hNreal).2
      (mul_le_mul_of_nonneg_right htail hNreal.le)
  have hgapReal :
      ((N - M : ℕ) : ℝ) ≤ 2 * (s : ℝ) := by
    have hcast :
        ((N - M : ℕ) : ℝ) ≤ ((2 * s : ℕ) : ℝ) :=
      Nat.cast_le.mpr hgapNat
    simpa using hcast
  have hsquareNat : s * s ≤ N := by
    simpa [M, pow_two] using hMN
  have hsquareReal :
      (s : ℝ) * (s : ℝ) ≤ (N : ℝ) := by
    have hcast : ((s * s : ℕ) : ℝ) ≤ (N : ℝ) :=
      Nat.cast_le.mpr hsquareNat
    simpa using hcast
  have hgapMul :
      ((N - M : ℕ) : ℝ) * (s : ℝ) ≤
        2 * (N : ℝ) := by
    calc
      ((N - M : ℕ) : ℝ) * (s : ℝ) ≤
          (2 * (s : ℝ)) * (s : ℝ) :=
        mul_le_mul_of_nonneg_right hgapReal (Nat.cast_nonneg s)
      _ = 2 * ((s : ℝ) * (s : ℝ)) := by
        rw [mul_assoc]
      _ ≤ 2 * (N : ℝ) :=
        mul_le_mul_of_nonneg_left hsquareReal zero_le_two
  have hratio :
      ((N - M : ℕ) : ℝ) / (N : ℝ) ≤
        (2 : ℝ) / (s : ℝ) := by
    exact (div_le_div_iff₀ hNreal hsreal).2 hgapMul
  have hdecomp :
      (∑ i ∈ Finset.range N, f i) =
        (∑ i ∈ Finset.range M, f i) +
          ((∑ i ∈ Finset.range N, f i) -
            ∑ i ∈ Finset.range M, f i) := by
    calc
      (∑ i ∈ Finset.range N, f i) =
          ((∑ i ∈ Finset.range N, f i) -
            ∑ i ∈ Finset.range M, f i) +
              ∑ i ∈ Finset.range M, f i :=
        (sub_add_cancel _ _).symm
      _ = (∑ i ∈ Finset.range M, f i) +
          ((∑ i ∈ Finset.range N, f i) -
            ∑ i ∈ Finset.range M, f i) :=
        add_comm _ _
  calc
    |(∑ i ∈ Finset.range N, f i) / (N : ℝ)| =
        |(∑ i ∈ Finset.range M, f i) / (N : ℝ) +
          ((∑ i ∈ Finset.range N, f i) -
            ∑ i ∈ Finset.range M, f i) / (N : ℝ)| := by
      congr 1
      ring
    _ ≤ |(∑ i ∈ Finset.range M, f i) / (N : ℝ)| +
          |((∑ i ∈ Finset.range N, f i) -
            ∑ i ∈ Finset.range M, f i) / (N : ℝ)| :=
      abs_add_le _ _
    _ = |∑ i ∈ Finset.range M, f i| / (N : ℝ) +
          |(∑ i ∈ Finset.range N, f i) -
            ∑ i ∈ Finset.range M, f i| / (N : ℝ) := by
      rw [abs_div, abs_div, abs_of_pos hNreal]
    _ ≤ |∑ i ∈ Finset.range M, f i| / (M : ℝ) +
          ((N - M : ℕ) : ℝ) / (N : ℝ) :=
      add_le_add hfirst htailDiv
    _ = |(∑ i ∈ Finset.range M, f i) / (M : ℝ)| +
          ((N - M : ℕ) : ℝ) / (N : ℝ) := by
      rw [abs_div, abs_of_pos hMreal]
    _ ≤ |(∑ i ∈ Finset.range M, f i) / (M : ℝ)| +
          (2 : ℝ) / (s : ℝ) :=
      add_le_add_right hratio _

/-- The centered fill average at an arbitrary positive cutoff is bounded by
its lower-square average and the square-root interpolation error.  This is the
random-fill specialization of the interpolation estimate in Kamae (1973),
statement (4.9), pp. 142–147. -/
private theorem abs_centeredFillAverage_le_lowerSquare
    {b q : ℕ} (P : LetterDistribution b)
    (τ : ℕ → ℕ) (y z : ℕ → Fin b)
    (w : Fin q → Fin b) (N : ℕ) (hN : 0 < N) :
    |centeredFillSum P τ y N w z / (N : ℝ)| ≤
      |centeredFillSum P τ y
          (squareTime (Nat.sqrt N - 1)) w z /
          (squareTime (Nat.sqrt N - 1) : ℝ)| +
        (2 : ℝ) / (Nat.sqrt N : ℝ) := by
  have hbound :=
    abs_average_le_lowerSquare
      (fun i => centeredFillHit P τ y i w z)
      (fun i => abs_centeredFillHit_le_one P τ y i w z)
      N hN
  simpa [centeredFillSum,
    squareTime_sqrt_sub_one (N := N) hN] using hbound

/-- The interpolation error `2 / sqrt N` tends to zero.  This is the vanishing
between-square error in Kamae (1973), statement (4.9), pp. 142–147. -/
private theorem two_div_sqrt_tendsto_zero :
    Tendsto (fun N : ℕ => (2 : ℝ) / (Nat.sqrt N : ℝ))
      atTop (𝓝 0) := by
  have hinv :
      Tendsto
        (fun N : ℕ => (1 : ℝ) / (Nat.sqrt N : ℝ))
        atTop (𝓝 0) := by
    exact tendsto_one_div_atTop_nhds_zero_nat.comp sqrt_tendsto_atTop
  have hmul :
      Tendsto
        (fun N : ℕ =>
          (2 : ℝ) * ((1 : ℝ) / (Nat.sqrt N : ℝ)))
        atTop (𝓝 ((2 : ℝ) * 0)) :=
    tendsto_const_nhds.mul hinv
  simpa [div_eq_mul_inv] using hmul

/-- For almost every independent fill, the centered word-count averages
converge at every cutoff.  This interpolates the square-time convergence in
Kamae (1973), statement (4.9), pp. 142–147. -/
theorem ae_centeredFillAverage_tendsto
    {b q : ℕ} (P : LetterDistribution b)
    (τ : ℕ → ℕ) (y : ℕ → Fin b)
    (hq : 0 < q) (w : Fin q → Fin b) :
    ∀ᵐ z ∂(randomFillMeasure P),
      Filter.Tendsto
        (fun N => centeredFillSum P τ y N w z / (N : ℝ))
        Filter.atTop (𝓝 0) := by
  refine
    (ae_centeredFillAverage_square_tendsto P τ y hq w).mono ?_
  intro z hsquare
  have hlower :
      Tendsto
        (fun N : ℕ =>
          centeredFillSum P τ y
              (squareTime (Nat.sqrt N - 1)) w z /
            (squareTime (Nat.sqrt N - 1) : ℝ))
        atTop (𝓝 0) := by
    exact hsquare.comp sqrt_sub_one_tendsto_atTop
  have habsLower :
      Tendsto
        (fun N : ℕ =>
          |centeredFillSum P τ y
              (squareTime (Nat.sqrt N - 1)) w z /
            (squareTime (Nat.sqrt N - 1) : ℝ)|)
        atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).1 hlower
  have hupper :
      Tendsto
        (fun N : ℕ =>
          |centeredFillSum P τ y
              (squareTime (Nat.sqrt N - 1)) w z /
            (squareTime (Nat.sqrt N - 1) : ℝ)| +
          (2 : ℝ) / (Nat.sqrt N : ℝ))
        atTop (𝓝 0) := by
    simpa using habsLower.add two_div_sqrt_tendsto_zero
  have habsAll :
      Tendsto
        (fun N : ℕ =>
          |centeredFillSum P τ y N w z / (N : ℝ)|)
        atTop (𝓝 0) := by
    exact squeeze_zero
      (fun _ => abs_nonneg _)
      (fun N => by
        by_cases hNzero : N = 0
        · subst N
          simp [centeredFillSum, squareTime]
        · exact
            abs_centeredFillAverage_le_lowerSquare
              P τ y z w N (Nat.pos_of_ne_zero hNzero))
      hupper
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 habsAll

end

end Agafonov.Kamae1973
