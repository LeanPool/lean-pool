/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.RandomFillExpectation
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.Basic

/-!
# Finite-range dependence of random-fill windows

A centered word indicator depends only on the fill coordinates in its finite
window. Disjoint windows are therefore independent under the Bernoulli
product measure. Expanding the square of a partial sum leaves at most
`2 * q - 1` potentially nonzero covariance terms for each starting position.
This is the dependence estimate in Kamae (1973), statement (4.9), pp. 142–147.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

/-- Centered indicators on separated windows are independent because they
factor through disjoint finite coordinate blocks. This is the finite-range
dependence assertion in Kamae (1973), statement (4.9), pp. 142–147. -/
private theorem indepFun_centeredFillHit_of_separated {b q : ℕ}
    (P : LetterDistribution b) (τ : ℕ → ℕ) (y : ℕ → Fin b)
    (w : Fin q → Fin b) {i j : ℕ}
    (hsep : i + q ≤ j ∨ j + q ≤ i) :
    IndepFun (centeredFillHit P τ y i w)
      (centeredFillHit P τ y j w) (randomFillMeasure P) := by
  classical
  let blockIndex :
      (s : ℕ) → Fin q → ↥(Finset.Ico s (s + q)) :=
    fun s r =>
      ⟨s + r.val, by
        simp only [Finset.mem_Ico]
        omega⟩
  let blockHit :
      (s : ℕ) → ((k : ↥(Finset.Ico s (s + q))) → Fin b) → ℝ :=
    fun s u =>
      (if ∀ r : Fin q,
          @dite _ (s + r.val ∈ Set.range τ) (Classical.propDecidable _)
            (fun h => y (Classical.choose h))
            (fun _ => u (blockIndex s r)) = w r
        then (1 : ℝ) else 0) - fillWindowExpectation P τ y s w
  have hfactor (s : ℕ) :
      blockHit s ∘
          (fun z : ℕ → Fin b =>
            fun k : ↥(Finset.Ico s (s + q)) => z k) =
        centeredFillHit P τ y s w := by
    funext z
    rfl
  have hblockMeasurable (s : ℕ) : Measurable (blockHit s) := by
    exact measurable_of_finite _
  have hdisjoint :
      Disjoint (Finset.Ico i (i + q)) (Finset.Ico j (j + q)) := by
    refine Finset.disjoint_left.2 ?_
    intro k hki hkj
    simp only [Finset.mem_Ico] at hki hkj
    rcases hsep with hsep | hsep <;> omega
  have hcoordinates :
      iIndepFun (fun k : ℕ => fun z : ℕ → Fin b => z k)
        (randomFillMeasure P) := by
    simpa using
      (iIndepFun_infinitePi
        (P := fun _ : ℕ => letterMeasure P)
        (X := fun _ : ℕ => fun a : Fin b => a)
        (fun _ => measurable_id))
  have htuples :
      IndepFun
        (fun z : ℕ → Fin b =>
          fun k : ↥(Finset.Ico i (i + q)) => z k)
        (fun z : ℕ → Fin b =>
          fun k : ↥(Finset.Ico j (j + q)) => z k)
        (randomFillMeasure P) :=
    hcoordinates.indepFun_finset
      (Finset.Ico i (i + q)) (Finset.Ico j (j + q)) hdisjoint
      (fun k => measurable_pi_apply k)
  have hcomposed := htuples.comp
    (hblockMeasurable i) (hblockMeasurable j)
  rw [hfactor i, hfactor j] at hcomposed
  exact hcomposed

/-- Centered random-fill indicators attached to separated windows have zero
mixed moment. This is the disjoint-window covariance assertion in Kamae
(1973), statement (4.9), pp. 142–147. -/
theorem centeredFillHit_mul_integral_eq_zero
    {b q : ℕ} (P : LetterDistribution b)
    (τ : ℕ → ℕ) (y : ℕ → Fin b)
    (w : Fin q → Fin b) {i j : ℕ}
    (hsep : i + q ≤ j ∨ j + q ≤ i) :
    ∫ z,
      centeredFillHit P τ y i w z * centeredFillHit P τ y j w z
      ∂(randomFillMeasure P) = 0 := by
  have hindep :=
    indepFun_centeredFillHit_of_separated P τ y w hsep
  have hleft :
      AEStronglyMeasurable (centeredFillHit P τ y i w)
        (randomFillMeasure P) := by
    unfold centeredFillHit
    exact ((measurable_randomFillHit τ y i w).sub measurable_const).aestronglyMeasurable
  have hright :
      AEStronglyMeasurable (centeredFillHit P τ y j w)
        (randomFillMeasure P) := by
    unfold centeredFillHit
    exact ((measurable_randomFillHit τ y j w).sub measurable_const).aestronglyMeasurable
  calc
    ∫ z,
        centeredFillHit P τ y i w z * centeredFillHit P τ y j w z
        ∂(randomFillMeasure P) =
      (∫ z, centeredFillHit P τ y i w z ∂(randomFillMeasure P)) *
        ∫ z, centeredFillHit P τ y j w z ∂(randomFillMeasure P) := by
          simpa using hindep.integral_fun_mul_eq_mul_integral hleft hright
    _ = 0 := by
      rw [centeredFillHit_integral P τ y i w,
        centeredFillHit_integral P τ y j w, zero_mul]

/-- The product of two centered window indicators is integrable, since each
factor has absolute value at most one. This is the boundedness input in Kamae
(1973), statement (4.9), pp. 142–147. -/
private theorem integrable_centeredFillHit_mul {b q : ℕ}
    (P : LetterDistribution b) (τ : ℕ → ℕ) (y : ℕ → Fin b)
    (w : Fin q → Fin b) (i j : ℕ) :
    Integrable
      (fun z =>
        centeredFillHit P τ y i w z * centeredFillHit P τ y j w z)
      (randomFillMeasure P) := by
  have hmeas :
      Measurable (fun z =>
        centeredFillHit P τ y i w z * centeredFillHit P τ y j w z) := by
    unfold centeredFillHit
    exact ((measurable_randomFillHit τ y i w).sub measurable_const).mul
      ((measurable_randomFillHit τ y j w).sub measurable_const)
  refine Integrable.mono'
    (μ := randomFillMeasure P) (integrable_const (1 : ℝ))
    hmeas.aestronglyMeasurable ?_
  exact ae_of_all _ fun z => by
    simpa [Real.norm_eq_abs, abs_mul] using
      (mul_le_mul
        (abs_centeredFillHit_le_one P τ y i w z)
        (abs_centeredFillHit_le_one P τ y j w z)
        (abs_nonneg (centeredFillHit P τ y j w z)) zero_le_one)

/-- Every mixed moment of two centered window indicators is at most one. This
is the pointwise domination used in the second-moment count of Kamae (1973),
statement (4.9), pp. 142–147. -/
private theorem centeredFillHit_mul_integral_le_one {b q : ℕ}
    (P : LetterDistribution b) (τ : ℕ → ℕ) (y : ℕ → Fin b)
    (w : Fin q → Fin b) (i j : ℕ) :
    ∫ z,
      centeredFillHit P τ y i w z * centeredFillHit P τ y j w z
      ∂(randomFillMeasure P) ≤ 1 := by
  calc
    ∫ z,
        centeredFillHit P τ y i w z * centeredFillHit P τ y j w z
        ∂(randomFillMeasure P) ≤
      ∫ _z : ℕ → Fin b, (1 : ℝ) ∂(randomFillMeasure P) := by
        apply integral_mono
          (integrable_centeredFillHit_mul P τ y w i j)
          (integrable_const (1 : ℝ))
        intro z
        calc
          centeredFillHit P τ y i w z * centeredFillHit P τ y j w z ≤
              |centeredFillHit P τ y i w z * centeredFillHit P τ y j w z| :=
            le_abs_self _
          _ = |centeredFillHit P τ y i w z| *
              |centeredFillHit P τ y j w z| := abs_mul _ _
          _ ≤ (1 : ℝ) * 1 :=
            mul_le_mul
              (abs_centeredFillHit_le_one P τ y i w z)
              (abs_centeredFillHit_le_one P τ y j w z)
              (abs_nonneg (centeredFillHit P τ y j w z)) zero_le_one
          _ = 1 := by simp
    _ = 1 := by simp

/-- Expanding the square of the finite centered sum gives the ordered double
sum of pair products. This is the algebraic expansion in Kamae (1973),
statement (4.9), pp. 142–147. -/
private theorem centeredFillSum_sq_eq_doubleSum {b q : ℕ}
    (P : LetterDistribution b) (τ : ℕ → ℕ) (y : ℕ → Fin b)
    (N : ℕ) (w : Fin q → Fin b) (z : ℕ → Fin b) :
    (centeredFillSum P τ y N w z) ^ 2 =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        centeredFillHit P τ y i w z * centeredFillHit P τ y j w z := by
  unfold centeredFillSum
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

/-- A length-`q` window has at most `2 * q - 1` potentially overlapping start
positions. This is the overlap count in Kamae (1973), statement (4.9),
pp. 142–147. -/
private theorem dependentStarts_card_le
    (q N i : ℕ) (hq : 0 < q) :
    ((Finset.range N).filter fun j =>
      ¬ (i + q ≤ j ∨ j + q ≤ i)).card ≤ 2 * q - 1 := by
  have hsubset :
      ((Finset.range N).filter fun j =>
        ¬ (i + q ≤ j ∨ j + q ≤ i)) ⊆
        Finset.Ico (i + 1 - q) (i + q) := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨_, hnear⟩
    have hleft : ¬ i + q ≤ j := fun h => hnear (Or.inl h)
    have hright : ¬ j + q ≤ i := fun h => hnear (Or.inr h)
    simp only [Finset.mem_Ico]
    omega
  calc
    ((Finset.range N).filter fun j =>
      ¬ (i + q ≤ j ∨ j + q ≤ i)).card ≤
        (Finset.Ico (i + 1 - q) (i + q)).card :=
      Finset.card_le_card hsubset
    _ = i + q - (i + 1 - q) := by simp
    _ ≤ 2 * q - 1 := by omega

/-- Terms outside the finite dependence neighborhood vanish, so the complete
row sum equals the overlapping row sum. This is the covariance truncation in
Kamae (1973), statement (4.9), pp. 142–147. -/
private theorem sum_pair_integrals_eq_dependent {b q : ℕ}
    (P : LetterDistribution b) (τ : ℕ → ℕ) (y : ℕ → Fin b)
    (N i : ℕ) (w : Fin q → Fin b) :
    (∑ j ∈ Finset.range N,
      ∫ z,
        centeredFillHit P τ y i w z * centeredFillHit P τ y j w z
        ∂(randomFillMeasure P)) =
      ∑ j ∈ (Finset.range N).filter fun j =>
          ¬ (i + q ≤ j ∨ j + q ≤ i),
        ∫ z,
          centeredFillHit P τ y i w z * centeredFillHit P τ y j w z
          ∂(randomFillMeasure P) := by
  classical
  symm
  apply Finset.sum_subset
  · intro j hj
    exact (Finset.mem_filter.mp hj).1
  · intro j hjRange hjNotDependent
    have hsep : i + q ≤ j ∨ j + q ≤ i := by
      by_contra hnotSep
      apply hjNotDependent
      exact Finset.mem_filter.mpr ⟨hjRange, hnotSep⟩
    exact centeredFillHit_mul_integral_eq_zero P τ y w hsep

/-- Summing one covariance row contributes at most `2 * q - 1`. This is the
one-row estimate in Kamae (1973), statement (4.9), pp. 142–147. -/
private theorem sum_pair_integrals_le {b q : ℕ}
    (P : LetterDistribution b) (τ : ℕ → ℕ) (y : ℕ → Fin b)
    (hq : 0 < q) (N i : ℕ) (w : Fin q → Fin b) :
    (∑ j ∈ Finset.range N,
      ∫ z,
        centeredFillHit P τ y i w z * centeredFillHit P τ y j w z
        ∂(randomFillMeasure P)) ≤ ((2 * q - 1 : ℕ) : ℝ) := by
  rw [sum_pair_integrals_eq_dependent P τ y N i w]
  calc
    (∑ j ∈ (Finset.range N).filter fun j =>
        ¬ (i + q ≤ j ∨ j + q ≤ i),
      ∫ z,
        centeredFillHit P τ y i w z * centeredFillHit P τ y j w z
        ∂(randomFillMeasure P)) ≤
      ∑ _j ∈ (Finset.range N).filter fun j =>
          ¬ (i + q ≤ j ∨ j + q ≤ i),
        (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro j _
          exact centeredFillHit_mul_integral_le_one P τ y w i j
    _ = (((Finset.range N).filter fun j =>
        ¬ (i + q ≤ j ∨ j + q ≤ i)).card : ℝ) := by simp
    _ ≤ ((2 * q - 1 : ℕ) : ℝ) := by
      exact Nat.cast_le.2 (dependentStarts_card_le q N i hq)

/-- The second moment of a centered random-fill partial sum is at most the
number of possibly overlapping ordered window pairs. This is the
`(2q - 1)N` estimate in Kamae (1973), statement (4.9), pp. 142–147. -/
theorem centeredFillSum_sq_integral_le
    {b q : ℕ} (P : LetterDistribution b)
    (τ : ℕ → ℕ) (y : ℕ → Fin b)
    (hq : 0 < q) (N : ℕ) (w : Fin q → Fin b) :
    ∫ z, (centeredFillSum P τ y N w z) ^ 2 ∂(randomFillMeasure P) ≤
      (((2 * q - 1) * N : ℕ) : ℝ) := by
  classical
  calc
    ∫ z, (centeredFillSum P τ y N w z) ^ 2
        ∂(randomFillMeasure P) =
      ∫ z,
        (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          centeredFillHit P τ y i w z * centeredFillHit P τ y j w z)
        ∂(randomFillMeasure P) := by
          apply integral_congr_ae
          exact ae_of_all _ fun z =>
            centeredFillSum_sq_eq_doubleSum P τ y N w z
    _ = ∑ i ∈ Finset.range N,
        ∫ z,
          (∑ j ∈ Finset.range N,
            centeredFillHit P τ y i w z * centeredFillHit P τ y j w z)
          ∂(randomFillMeasure P) := by
            exact integral_finsetSum (Finset.range N) fun i _ =>
              integrable_finsetSum (Finset.range N) fun j _ =>
                integrable_centeredFillHit_mul P τ y w i j
    _ = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        ∫ z,
          centeredFillHit P τ y i w z * centeredFillHit P τ y j w z
          ∂(randomFillMeasure P) := by
            apply Finset.sum_congr rfl
            intro i _
            exact integral_finsetSum (Finset.range N) fun j _ =>
              integrable_centeredFillHit_mul P τ y w i j
    _ ≤ ∑ _i ∈ Finset.range N, ((2 * q - 1 : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      exact sum_pair_integrals_le P τ y hq N i w
    _ = (N : ℝ) * ((2 * q - 1 : ℕ) : ℝ) := by simp
    _ = ((2 * q - 1 : ℕ) : ℝ) * (N : ℝ) := by rw [mul_comm]
    _ = (((2 * q - 1) * N : ℕ) : ℝ) := by rw [Nat.cast_mul]

end

end Agafonov.Kamae1973
