/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzkCurrentExperiment

/-! Supports the binary-movie formalization, beginning with `jumpMark`. -/

@[expose] public section

noncomputable section

namespace A62U12.Ideal
open A62U12.Accuracy MeasureTheory Set
open scoped ENNReal NNReal
variable {X : Type*} [Fintype X] (C : Rival X)
/-- Probability of each destination conditional on a jump out of `i`. -/
def jumpMark (i j : X) := C.rate i j/exits C i
/-- Exit-rate slope normalized by the unperturbed escape rate of the state. -/
def meanScore (i : X) := exitSlope C i/exits C i
/-- Perturbed joint density of the next destination and its normalized holding time. -/
def raceDensity (θ : ℝ) (i j : X) (z : ℝ) :=
  jumpMark C i j*(1+θ*currentScore C i j)*Real.exp (-(1+θ*meanScore C i)*z)
theorem race_physical (θ : ℝ) (i j : X) (t : ℝ) :
    exits C i*raceDensity C θ i j (exits C i*t)=
    perturbed C θ i j*Real.exp (-(∑ l,perturbed C θ i l)*t) := by
  have h : exits C i≠0 := (C.live i).ne'
  rw [raceDensity,perturbed_exit]
  have eq : -(1+θ*meanScore C i)*(exits C i*t)=-(exits C i+θ*exitSlope C i)*t := by
    unfold meanScore;field_simp
  rw [eq];unfold jumpMark perturbed;field_simp
theorem jumpMark_sum (i : X) : ∑ j,jumpMark C i j=1 := by
  simp [jumpMark,←Finset.sum_div,exits,(C.live i).ne']
theorem mark_mean (i : X) : ∑ j,jumpMark C i j*currentScore C i j=meanScore C i := by
  unfold jumpMark meanScore exitSlope;rw [Finset.sum_div];apply Finset.sum_congr rfl;intro j _;ring
theorem tiltClock_positive (θ : ℝ) (ht : |θ| < 1) (i : X) : 0<1+θ*meanScore C i := by
  have ex : ∃ j,0<C.rate i j := by
    by_contra! h;have := Finset.sum_nonpos (s:=Finset.univ) (fun j _ => h j);linarith [C.live i]
  obtain ⟨j,hj⟩ := ex
  have rate := Finset.sum_pos' (s:=Finset.univ) (fun j _ => (perturbed_support C θ ht i j).1)
    ⟨j,Finset.mem_univ _,(perturbed_support C θ ht i j).2.mpr hj⟩
  rw [perturbed_exit] at rate
  have e : 1+θ*meanScore C i=(exits C i+θ*exitSlope C
    i)/exits C i := by unfold meanScore;field_simp [show exits C i≠0 from (C.live i).ne']
  rw [e];exact div_pos rate (C.live i)
theorem race_normalized (θ : ℝ) (ht : |θ| < 1) (i : X) :
    (∀ j z, 0 ≤ raceDensity C θ i j z) ∧ (∑ j, ∫ z in Ioi 0, raceDensity C θ i j z) = 1 := by
  have he := tiltClock_positive C θ ht i
  have hz := integral_exp_mul_Ioi (neg_neg_of_pos he) 0
  constructor
  · intro j z; rw [raceDensity]; apply mul_nonneg _ (Real.exp_pos _).le
    change 0 ≤ (C.rate i j / exits C i) * (1 + θ * currentScore C i j)
    have h := div_nonneg (perturbed_support C θ ht i j).1 (C.live i).le
    convert h using 1; unfold perturbed exits; ring
  · simp only [raceDensity, integral_const_mul, hz, mul_zero, Real.exp_zero, neg_div_neg_eq,
      ← Finset.sum_mul]
    simp only [mul_add, mul_one, Finset.sum_add_distrib, jumpMark_sum]
    have hh : (∑ j, jumpMark C i j * (θ * currentScore C i j)) = θ * meanScore C i := by
      rw [← mark_mean, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    rw [hh]; field_simp [he.ne']
theorem race_score (i j : X) (z : ℝ) :
    HasDerivAt (fun θ => raceDensity C θ i j z)
      (raceDensity C 0 i j z*(currentScore C i j-meanScore C i*z)) 0 := by
  have h1 := (((hasDerivAt_id (0:ℝ)).mul_const
    (currentScore C i j)).const_add 1).const_mul (jumpMark C i j)
  have h2 := (((((hasDerivAt_id (0:ℝ)).mul_const (meanScore C i)).const_add 1).neg).mul_const z).exp
  convert h1.mul h2 using 1
  · rfl
  · simp [raceDensity];ring
end A62U12.Ideal
