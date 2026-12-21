/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzmRaceFisher

/-! Supports the binary-movie formalization, beginning with `recordDensity`. -/

@[expose] public section

noncomputable section

namespace A62U12.Ideal
open A62U12.Accuracy MeasureTheory Set
open scoped ENNReal NNReal
variable {X : Type*} [Fintype X] (C : Rival X)
/-- Product likelihood along a finite sequence of jump destinations and holding times. -/
def recordDensity (θ : ℝ) (i : X) : List (X×ℝ)→ℝ
  | [] => 1
  | (j,z)::l => raceDensity C θ i j z*recordDensity θ j l
/-- Additive score of a jump record, including the compensating holding-time contributions. -/
def recordScore (i : X) : List (X×ℝ)→ℝ
  | [] => 0
  | (j,z)::l => currentScore C i j-meanScore C i*z+recordScore j l
theorem record_derivative (i : X) (l : List (X × ℝ)) :
    HasDerivAt (fun θ => recordDensity C θ i l) (recordDensity C 0 i l*recordScore C i l) 0 := by
  induction l generalizing i with
  | nil => simpa [recordDensity,recordScore] using hasDerivAt_const (0:ℝ) (1:ℝ)
  | cons p l ih =>
    obtain ⟨j,z⟩ := p
    convert (race_score C i j z).mul (ih j) using 1
    · rfl
    · simp only [recordDensity,recordScore];ring
/-- Integral of a test of a record of n successors with their actual holding times;
z at each step is a fixed (at the baseline) positive rescaling of physical time. -/
def recordTest (θ : ℝ) : ℕ→X→(List (X×ℝ)→ℝ)→ℝ
  | 0,_,F => F []
  | n+1,i,F => ∑ j,∫ z in Ioi 0,raceDensity C θ i j z*recordTest θ n j (fun l => F ((j,z)::l))
theorem record_probability (θ : ℝ) (ht : |θ| < 1) (n : ℕ) (i : X) :
    recordTest C θ n i (fun _ => 1)=1 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [recordTest,ih,mul_one];exact (race_normalized C θ ht i).2
/-- Expected cumulative Fisher cost for the next `n` jumps, starting at `i`. -/
def pathCost : ℕ→X→ℝ
  | 0,_ => 0
  | n+1,i => raceFisher C i + ∑ j,jumpMark C i j*pathCost n j
theorem single_offset (i : X) (u : ℝ) (g : X → ℝ) :
    (∑ j,
        ∫ z in Ioi 0,
          raceDensity C 0 i j z * ((u + currentScore C i j - meanScore C i * z) ^ 2 + g j)) =
      u ^ 2 + raceFisher C i + ∑ j, jumpMark C i j * g j := by
  let m := meanScore C i
  let p := jumpMark C i
  let a := currentScore C i
  have ee (v : ℝ) : IntegrableOn (fun z => Real.exp (-z) * (v - m * z) ^ 2) (Ioi 0) := by
    by_cases e : v = 0 ∧ m = 0
    · simp [e.1, e.2]
    · by_contra nh
      have h := exponential_score_moment v m
      rw [integral_undef nh] at h
      have z1 : m ^ 2 = 0 := by nlinarith [sq_nonneg (v - m), sq_nonneg m]
      have z2 : m = 0 := sq_eq_zero_iff.mp z1
      rw [z2] at h; apply e; exact ⟨by nlinarith [sq_nonneg v], z2⟩
  have val (j : X) :
    (∫ z in Ioi 0, raceDensity C 0 i j z * ((u + a j - m * z) ^ 2 + g j)) =
      p j * ((u + a j) ^ 2 - 2 * (u + a j) * m + 2 * m ^ 2 + g j) := by
    have eq (z : ℝ) :
      raceDensity C 0 i j z * ((u + a j - m * z) ^ 2 + g j) =
        p j * (Real.exp (-z) * (u + a j - m * z) ^ 2 + Real.exp (-z) * g j) :=
      by simp [p, raceDensity]; ring
    simp_rw [eq];
    rw [integral_const_mul, integral_add (ee _) ((integrableOn_exp_neg_Ioi _).mul_const _),
      integral_mul_const, integral_exp_neg_Ioi_zero, one_mul, exponential_score_moment]
  change (∑ j, ∫ z in Ioi 0, raceDensity C 0 i j z * ((u + a j - m * z) ^ 2 + g j)) = _
  simp_rw [val]
  have eq (j : X) :
    p j * ((u + a j) ^ 2 - 2 * (u + a j) * m + 2 * m ^ 2 + g j) =
      (u ^ 2 - 2 * u * m + 2 * m ^ 2) * p j + (2 * u - 2 * m) * (p j * a j) +
          p j * (a j) ^ 2 +
        p j * g j :=
    by ring
  simp only [eq, Finset.sum_add_distrib, ← Finset.mul_sum, p, a, jumpMark_sum, mark_mean,
    first_jump_fisher, m];
  ring
theorem record_second_moment (n : ℕ) (i : X) (u : ℝ) :
    recordTest C 0 n i (fun l => (u+recordScore C i l)^2)=u^2+pathCost C n i := by
  induction n generalizing i u with
  | zero => simp [recordTest,recordScore,pathCost]
  | succ n ih =>
    unfold recordTest; simp only [recordScore,←add_assoc,ih]
    convert single_offset C i u (pathCost C n) using 1 <;>
      first | (congr 1;ext j;congr 1;ext z;ring) | (simp [pathCost];ring)
end A62U12.Ideal
