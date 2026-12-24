/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzlRaceDensity

/-! Supports the binary-movie formalization, beginning with `exponential_score_moment`. -/

@[expose] public section

noncomputable section

namespace A62U12.Ideal
open A62U12.Accuracy MeasureTheory Set
open scoped ENNReal NNReal
variable {X : Type*} [Fintype X] (C : Rival X)
theorem exponential_score_moment (a m : ℝ) :
    (∫ z : ℝ in Ioi 0,Real.exp (-z)*(a-m*z)^2)=a^2-2*a*m+2*m^2 := by
  let f (n : ℕ) := fun z : ℝ => z^n*Real.exp (-z)
  have intg (n) : IntegrableOn (f n) (Ioi 0) := by
    by_contra q
    have g := gamma_age n
    change (∫ z in Ioi 0,f n z)=_ at g
    rw [integral_undef q] at g;have h : 0<(n.factorial:ℝ) := by positivity
    linarith
  have eq (z : ℝ) : Real.exp (-z)*(a-m*z)^2=a^2*f 0 z + (-2*a*m)*f 1 z + m^2*f 2 z := by
    simp [f];ring
  simp_rw [eq]
  rw [integral_add (f:=fun z => a^2*f 0 z+(-2*a*m)*f 1 z) (g:=fun z => m^2*f 2 z) (((intg
    0).const_mul _).add ((intg 1).const_mul _)) ((intg 2).const_mul _),
    integral_add (f:=fun z => a^2*f 0 z) (g:=fun z =>
      (-2*a*m)*f 1 z) ((intg 0).const_mul _) ((intg 1).const_mul _)]
  simp only [integral_const_mul,f,gamma_age];norm_num;ring
/-- Fisher information of the normalized first-exit experiment started at i,
with the baseline change of time coordinate z = (exit rate at i) times t. -/
def raceFisher (i : X) := ∑ j,∫ z in Ioi 0,
  (deriv (fun θ => raceDensity C θ i j z) 0)^2 / raceDensity C 0 i j z
theorem first_jump_fisher (i : X) :
    raceFisher C i = ∑ j, jumpMark C i j * (currentScore C i j) ^ 2 := by
  have each (j : X) :
    (∫ z in Ioi 0, (deriv (fun θ => raceDensity C θ i j z) 0) ^ 2 / raceDensity C 0 i j z) =
      jumpMark C i j *
        ((currentScore C i j) ^ 2 - 2 * (currentScore C i j) * meanScore C i +
          2 * (meanScore C i) ^ 2) := by
    have eq (z : ℝ) :
      (deriv (fun θ => raceDensity C θ i j z) 0) ^ 2 / raceDensity C 0 i j z =
        jumpMark C i j * (Real.exp (-z) * (currentScore C i j - meanScore C i * z) ^ 2) := by
      rw [(race_score C i j z).deriv]
      have base : raceDensity C 0 i j z = jumpMark C i j * Real.exp (-z) := by
        simp [raceDensity]
      rw [base]
      by_cases q : jumpMark C i j = 0
      · simp [q]
      · field_simp [q, (Real.exp_pos (-z)).ne']
    simp_rw [eq]; rw [integral_const_mul, exponential_score_moment]
  simp only [raceFisher, each]
  let m := meanScore C i
  have expand (j : X) :
    jumpMark C i j * ((currentScore C i j) ^ 2 - 2 * currentScore C i j * m + 2 * m ^ 2) =
      jumpMark C i j * (currentScore C i j) ^ 2 -
          (2 * m) * (jumpMark C i j * currentScore C i j) +
        (2 * m ^ 2) * jumpMark C i j :=
    by ring
  change
    (∑ j,
        jumpMark C i j *
          ((currentScore C i j) ^ 2 - 2 * currentScore C i j * m + 2 * m ^ 2)) =
      _
  simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    jumpMark_sum, mark_mean, m];
  ring
theorem competitor_race_entropy :
    2*(∑ i,C.π i*exits C i*raceFisher C i)≤dissipation C := by
  have eq (i) : C.π i*exits C i*raceFisher C i=∑ j,flux C i j*(currentScore C i j)^2 := by
    rw [first_jump_fisher,Finset.mul_sum];apply Finset.sum_congr rfl;intro j _
    unfold flux jumpMark
    field_simp [show exits C i≠0 from (C.live i).ne']
  simpa only [eq] using current_information_cost C
end A62U12.Ideal
