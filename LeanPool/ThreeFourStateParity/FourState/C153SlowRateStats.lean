/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153SlowIndependent
/-! # Transfer of physical Poisson moments to the path law and to each parity class -/

@[expose] public section

noncomputable section
open scoped BigOperators lp NNReal

namespace C153.SlowParity

open IntegerSmoothing

private theorem poisson_quadratic_summable (r : ℝ≥0) :
    Summable (fun n : ℕ ↦ poissonNat r n * (1 + (n : ℝ) ^ 2)) := by
  have hdom : Summable (fun n : ℕ ↦ poissonNat r n *
      (1 + 2 * ((n : ℝ) - (r : ℝ)) ^ 2 + 2 * (r : ℝ) ^ 2)) := by
    apply (((poissonNat_hasSum r).mul_right (1 + 2 * (r : ℝ) ^ 2)).add
      ((poissonNat_centered_variance r).mul_right 2)).summable.congr
    intro n
    ring
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (poissonNat_nonneg _ _)
    (by positivity)) ?_ hdom
  intro n
  apply mul_le_mul_of_nonneg_left _ (poissonNat_nonneg _ _)
  nlinarith only [sq_nonneg ((n : ℝ) - 2 * (r : ℝ))]

private theorem displacement_le (b : Bool) (n : ℕ) : displacement b n ≤ n := by
  rw [displacement_eq]
  cases b <;> simp <;> omega

/-- For tests of at most quadratic growth, Poisson averaging the two physical
initial bits agrees with expectation over the entire path law. -/
theorem poisson_path_moment {r : ℝ≥0} {F : ℕ → ℝ} {u C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ x : ℕ, ‖F x‖ ≤ C * (1 + (x : ℝ) ^ 2))
    (hm : HasSum (poissonTest r F) u) : (PathLaw.poisson r).Moment F u := by
  let P := PathLaw.poisson r
  let G (j : ℕ × Bool) := P.weight j * F (P.value j)
  have hf : Summable (fun n : ℕ ↦ poissonNat r n * (1 + (n : ℝ) ^ 2) * C) :=
    (poisson_quadratic_summable r).mul_right C
  have hG : Summable (fun j : ℕ × Bool ↦ ‖G j‖) := by
    have hS : Summable (fun _ : Bool ↦ (1 : ℝ)) :=
      (hasSum_fintype (fun _ : Bool ↦ (1 : ℝ))).summable
    have hd := hf.mul_of_nonneg hS (fun n ↦
      mul_nonneg (mul_nonneg (poissonNat_nonneg _ _) (by positivity)) hC) (fun _ ↦ by norm_num)
    apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) _ hd
    intro j
    simp only [G, norm_mul, Real.norm_eq_abs (P.weight j), abs_of_nonneg (P.nonneg _), mul_one]
    have hz : (P.value j : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast displacement_le j.2 j.1
    have hw : P.weight j ≤ poissonNat r j.1 := by
      change poissonNat r j.1 / 2 ≤ _
      linarith only [poissonNat_nonneg r j.1]
    have hqn := poissonNat_nonneg r j.1
    calc
      _ ≤ P.weight j * (C * (1 + (P.value j : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (hF _) (P.nonneg _)
      _ ≤ poissonNat r j.1 * (C * (1 + (j.1 : ℝ) ^ 2)) := by gcongr
      _ = _ := by ring
  have hj (n : ℕ) : HasSum (fun b : Bool ↦ G (n, b)) (poissonTest r F n) := by
    convert hasSum_fintype (fun b : Bool ↦ G (n, b)) using 1
    simp [G, P, PathLaw.poisson, displacement_eq, poissonTest, testAtCount]
    ring
  have eq := (HasSum.prod_fiberwise hG.of_norm.hasSum hj).unique hm
  exact eq ▸ hG.of_norm.hasSum

private theorem signed_abs (n : ℕ) : ‖paritySign n‖ = 1 := by
  rw [paritySign, norm_pow]
  norm_num

private theorem growth_nat (x : ℕ) : ‖(x : ℝ)‖ ≤ 1 * (1 + (x : ℝ) ^ 2) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  nlinarith only [sq_nonneg ((x : ℝ) - 1 / 2)]

private theorem growth_square (m : ℝ) (x : ℕ) :
    ‖((x : ℝ) - m) ^ 2‖ ≤ (2 + 2 * m ^ 2) * (1 + (x : ℝ) ^ 2) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith only [sq_nonneg ((x : ℝ) + m), mul_nonneg (sq_nonneg m) (sq_nonneg (x : ℝ))]

/-- All four exact physical slow-path moments at integer times of the
printed (π)-rate generator. -/
theorem integer_time_statistics (n : ℕ) :
    let r : ℝ≥0 := (n : ℝ≥0) * slowRate
    (PathLaw.poisson r).Statistics (Real.pi * n / 2)
      (Real.pi * n / 4 + (1 - Real.exp (-2 * (Real.pi * n))) / 8)
      ((-Real.exp (-Real.pi)) ^ n) 0 := by
  obtain ⟨_, hmean, hsign, hfirst, hvar⟩ := integer_time_poisson_moments n
  exact ⟨poisson_path_moment (by norm_num) growth_nat hmean,
    poisson_path_moment (by positivity) (growth_square _) hvar,
    poisson_path_moment (C := 1) (by norm_num) (fun x ↦ by
      rw [signed_abs, one_mul]
      exact le_add_of_nonneg_right (sq_nonneg _)) hsign,
    poisson_path_moment (C := 1) (by norm_num) (fun x ↦ by
      rw [norm_mul, signed_abs, mul_one]
      exact growth_nat x) hfirst⟩

/-- The actual time-(n) path. These are one-time laws, not iid increments of the
same slow CTMC. -/
def timePath (n : ℕ) : PathLaw (ℕ × Bool) := PathLaw.poisson ((n : ℝ≥0) * slowRate)

/-- The genuinely independent (n)-fold product of the physical time-one law. -/
def repeatedPath (n : ℕ) : PathLaw (PathLaw.PowIndex (ℕ × Bool) n) :=
  (PathLaw.poisson slowRate).power n

theorem repeated_statistics (n : ℕ) :
    (repeatedPath n).Statistics (Real.pi * n / 2)
      ((n : ℝ) * (Real.pi / 4 + (1 - Real.exp (-2 * Real.pi)) / 8))
      ((-Real.exp (-Real.pi)) ^ n) 0 := by
  have h : (PathLaw.poisson slowRate).Statistics (Real.pi / 2)
      (Real.pi / 4 + (1 - Real.exp (-2 * Real.pi)) / 8) (-Real.exp (-Real.pi)) 0 := by
    have hh := integer_time_statistics 1
    dsimp only at hh
    have hr : ((1 : ℕ) : ℝ≥0) * slowRate = slowRate := by rw [Nat.cast_one, one_mul]
    rw [hr] at hh
    simpa using hh
  have h' := PathLaw.power_stats h n
  have hm : (n : ℝ) * (Real.pi / 2) = Real.pi * n / 2 := by ring
  rw [← hm]
  exact h'

/-- Either endpoint parity test as the corresponding half-sum or half-difference
of one and the sign character. -/
theorem parityIndicator_eq (x : ℕ) (evenClass : Bool) :
    (if x % 2 = (if evenClass then 0 else 1) then (1 : ℝ) else 0) =
      (1 + (if evenClass then 1 else -1) * paritySign x) / 2 := by
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hx with h | h
  · have hm : x = 2 * (x / 2) := by omega
    have hσ : paritySign x = 1 := by
      conv_lhs => rw [hm]
      simp [paritySign, pow_mul]
    cases evenClass <;> norm_num [h, hσ]
  · have hm : x = 2 * (x / 2) + 1 := by omega
    have hσ : paritySign x = -1 := by
      conv_lhs => rw [hm]
      simp [paritySign, pow_succ, pow_mul]
    cases evenClass <;> norm_num [h, hσ]

/-- Ordinary probability isolated on one of the two parity classes. -/
def classMassTest (b : Bool) (x : ℕ) : ℝ :=
  if x % 2 = (if b then 0 else 1) then 1 else 0

/-- Spatial first moment isolated on a fixed parity class. -/
def classFirstTest (b : Bool) (x : ℕ) : ℝ := (x : ℝ) * classMassTest b x

namespace PathLaw

theorem Statistics.class_mass {ι : Type*} {P : PathLaw ι}
    {m v q d : ℝ} (h : P.Statistics m v q d) (b : Bool) :
    P.Moment (classMassTest b) ((1 + (if b then 1 else -1) * q) / 2) := by
  convert ((P.total.add (h.signed_mass_sum.mul_left (if b then 1 else -1))).div_const 2) using 1
  funext i
  simp only [classMassTest, parityIndicator_eq]
  ring

theorem Statistics.class_first {ι : Type*} {P : PathLaw ι}
    {m v q d : ℝ} (h : P.Statistics m v q d) (b : Bool) :
    P.Moment (classFirstTest b) ((m + (if b then 1 else -1) * d) / 2) := by
  convert ((h.mean_sum.add (h.signed_first_sum.mul_left (if b then 1 else -1))).div_const 2) using 1
  funext i
  simp only [classFirstTest, classMassTest, parityIndicator_eq]
  ring

end PathLaw

/-- The same mass and first moment separately on each parity class, comparing
the actual time-(n) slow process with independent time-one repeats. -/
theorem D2_class_cancellation (n : ℕ) (b : Bool) :
    let q := (-Real.exp (-Real.pi)) ^ n
    let mass := (1 + (if b then 1 else -1) * q) / 2
    let first := Real.pi * n / 4
    (timePath n).Moment (classMassTest b) mass ∧
    (repeatedPath n).Moment (classMassTest b) mass ∧
    (timePath n).Moment (classFirstTest b) first ∧
    (repeatedPath n).Moment (classFirstTest b) first := by
  have h := integer_time_statistics n
  have h' := repeated_statistics n
  have h₀ := h.class_first b
  have h₁ := h'.class_first b
  have hdiv : Real.pi * (n : ℝ) / 2 / 2 = Real.pi * n / 4 := by ring
  simp only [mul_zero, add_zero, hdiv] at h₀ h₁
  exact ⟨h.class_mass b, h'.class_mass b, h₀, h₁⟩

end C153.SlowParity
