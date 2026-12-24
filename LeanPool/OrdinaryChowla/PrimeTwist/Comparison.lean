/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.PrimeKernel
public import LeanPool.OrdinaryChowla.Paths.Comparison

/-!
# Spectral domination for the four-step path argument

The error matrix is the real part of a nonnegative combination of
rank-one matrices. Its quadratic form is bounded for arbitrary signed
inputs via the same grid estimate as in the expansion argument.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Paths
variable {ι : Type*} [Fintype ι] {P : Finset ℕ} {m : ℕ} {Y M Q : ℝ}
  {x : ι → ℝ} {E : ι → ι → Finset (ℕ × ℕ)}

/-- The kernel of the residual prime multiplier. -/
def errorMatrix (Y : ℝ) (P : Finset ℕ) (m : ℕ) (x : ι → ℝ) (i j : ι) : ℝ :=
  (4 * Y / ((m : ℝ) ^ 2 * (P.card : ℝ) ^ 2)) * gramKernel m x (residual P) i j

theorem errorMatrix_form (Y : ℝ) (P : Finset ℕ) (m : ℕ) (x f : ι → ℝ) :
    form (1 / Y) (errorMatrix Y P m x) univ univ f f =
      ((1 / Y) ^ 2 * (4 * Y / ((m : ℝ) ^ 2 * (P.card : ℝ) ^ 2))) *
        ∑ z ∈ grid m, residual P z * energy univ x f z := by
  rw [← gram_identity, form]
  simp only [avg, errorMatrix, mul_assoc, ← mul_sum]
  ring

theorem errorMatrix_small (hY : 0 < Y) (hm : Y ≤ (m : ℝ))
    (hx : Configuration univ x Y M) (hN : 0 < (P.card : ℝ))
    (h : PrimeBound 1 m P (576000 * (P.card : ℝ) ^ ((2 : ℝ) / 3))) :
    SmallForm (1 / Y) (discrepancyConst * M * (P.card : ℝ) ^ (-(2 : ℝ) / 3))
      (errorMatrix Y P m x) := by
  intro f
  have hm₀ : 0 < (m : ℝ) := hY.trans_le hm
  have hn : 0 ≤ ∑ z ∈ grid m, residual P z * energy univ x f z :=
    sum_nonneg fun z _ => mul_nonneg (residual_nonneg _ _) (energy_nonneg _ _ _ _)
  have hgrid : ∑ z ∈ grid m, residual P z * energy univ x f z ≤
      (2 * (576000 * (P.card : ℝ) ^ ((2 : ℝ) / 3)) ^ 2) *
        (((5121 * (m : ℝ)) ^ 2 * (4 * M)) * ∑ i, f i ^ 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_energy_le hY hm hx f) (by positivity))
    rw [mul_sum]
    exact sum_le_sum fun z hz =>
      mul_le_mul_of_nonneg_right (residual_le h hz) (energy_nonneg _ _ _ _)
  rw [errorMatrix_form, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hgrid (by positivity)).trans ?_
  rw [dot_sq, avg, square_prime_error hN]
  unfold discrepancyConst
  apply le_of_eq
  field_simp
  ring

theorem entrywise_comparison (hY : 0 < Y) (hQ : 0 < Q) (hm : Y ≤ (m : ℝ))
    (hm₂ : (m : ℝ) ≤ 2 * Y) (hx : Configuration univ x Y M)
    (hN : 0 < ((dyadicPrimes Q).card : ℝ)) (hE : Located univ univ E x x Q 1)
    (i j : ι) :
    ((E i j).card : ℝ) * Y / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      arithmeticConst + errorMatrix Y (dyadicPrimes Q) m x i j := by
  have hm₀ : 0 < (m : ℝ) := hY.trans_le hm
  have hloc : ∀ ⦃p q : ℕ⦄, (p, q) ∈ E i j →
      p ∈ dyadicPrimes Q ∧ q ∈ dyadicPrimes Q ∧ |(p : ℝ) * x i - q * x j| ≤ Q := by
    intro p q hpq
    simpa only [one_mul] using hE i (mem_univ _) j (mem_univ _) hpq
  have h := prime_edge_split hQ hY hm₂ (hx.scale i (mem_univ _)).1
    (hx.scale j (mem_univ _)).1 (E i j) hloc
  let F := fun t : ℝ => t * Y / ((m : ℝ) ^ 2 * ((dyadicPrimes Q).card : ℝ) ^ 2)
  have hmono : Monotone F := fun _ _ hst =>
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hst hY.le) (by positivity)
  have hh := hmono h
  have hl : F (((E i j).card : ℝ) * (m : ℝ) ^ 2) =
      ((E i j).card : ℝ) * Y / ((dyadicPrimes Q).card : ℝ) ^ 2 := by
    unfold F
    field_simp
  rw [hl] at hh
  refine hh.trans ?_
  calc
    _ = arithmeticConst * (Y / m) + errorMatrix Y (dyadicPrimes Q) m x i j := by
      unfold F arithmeticConst errorMatrix gramKernel
      field_simp
      ring
    _ ≤ _ := add_le_add
      (mul_le_of_le_one_right arithmeticConst_pos.le ((div_le_one hm₀).mpr hm)) le_rfl

/-- The precise majorant used in the weighted path lemma. -/
theorem majorant_of_prime_bound (hY : 0 < Y) (hQ : 0 < Q) (hm : Y ≤ (m : ℝ))
    (hm₂ : (m : ℝ) ≤ 2 * Y) (hx : Configuration univ x Y M)
    (hN : 0 < ((dyadicPrimes Q).card : ℝ)) (hE : Located univ univ E x x Q 1)
    (h : PrimeBound 1 m (dyadicPrimes Q)
      (576000 * ((dyadicPrimes Q).card : ℝ) ^ ((2 : ℝ) / 3))) :
    Majorant (1 / Y) arithmeticConst
      (discrepancyConst * M * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3))
      (fun i j => ((E i j).card : ℝ) * Y / ((dyadicPrimes Q).card : ℝ) ^ 2) := by
  have hM := hx.density.nonneg
  have hC := discrepancyConst_pos
  exact ⟨by unfold arithmeticConst; norm_num, by positivity,
    errorMatrix Y (dyadicPrimes Q) m x, entrywise_comparison hY hQ hm hm₂ hx hN hE,
    errorMatrix_small hY hm hx hN h⟩

end Chowla.PrimeTwist.Spectrum
