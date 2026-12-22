/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153SlowPhysical
/-! # Exact ordinary and signed parity moments of the slow Poisson path -/

@[expose] public section

noncomputable section
open scoped BigOperators lp NNReal

namespace C153.SlowParity

open IntegerSmoothing

/-- Discrete parity character on nonnegative endpoints. -/
def paritySign (x : ℕ) : ℝ := (-1) ^ x

/-- The actual law's mixture weights integrated against a test at the physical
displacement: one genuine Poisson count and the uniform preparation bit. -/
def poissonTest (r : ℝ≥0) (F : ℕ → ℝ) : ℕ → ℝ :=
  fun n ↦ poissonNat r n * testAtCount F n

private theorem hasSum_from_even_odd {F : ℕ → ℝ} {a b : ℝ}
    (he : HasSum (fun n : ℕ ↦ F (2 * n)) a) (ho : HasSum (fun n : ℕ ↦ F (2 * n + 1)) b) :
    HasSum F (a + b) := by
  let e := Equiv.natSumNatEquivNat
  let g := F ∘ e
  have hl : HasSum (g ∘ Sum.inl) a := by
    change HasSum (fun n : ℕ ↦ F (2 * n)) a
    exact he
  have hr : HasSum (g ∘ Sum.inr) b := by
    change HasSum (fun n : ℕ ↦ F (2 * n + 1)) b
    exact ho
  exact e.hasSum_iff.mp (hl.sum hr)

private theorem poisson_recurrence (r : ℝ≥0) (k : ℕ) :
    ((k : ℝ) + 1) * poissonNat r (k + 1) = (r : ℝ) * poissonNat r k := by
  rw [poissonNat, poissonNat, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hn : (k : ℝ) + 1 ≠ 0 := by positivity
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

private theorem poisson_first (r : ℝ≥0) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * poissonNat r k) (r : ℝ) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  convert (poissonNat_hasSum r).mul_left (r : ℝ) using 1
  · funext k
    rw [Nat.cast_add, Nat.cast_one, poisson_recurrence]
  · simp

private theorem signed_even_poisson (r : ℝ≥0) :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * poissonNat r (2 * m))
      (Real.exp (-(r : ℝ)) * Real.cos r) := by
  convert (Real.hasSum_cos (r : ℝ)).mul_left (Real.exp (-(r : ℝ))) using 1
  funext m
  unfold poissonNat
  ring

private theorem signed_odd_poisson (r : ℝ≥0) :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * poissonNat r (2 * m + 1))
      (Real.exp (-(r : ℝ)) * Real.sin r) := by
  convert (Real.hasSum_sin (r : ℝ)).mul_left (Real.exp (-(r : ℝ))) using 1
  funext m
  unfold poissonNat
  ring

private theorem signed_even_first (r : ℝ≥0) :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * (m : ℝ) * poissonNat r (2 * m))
      (-(r : ℝ) / 2 * (Real.exp (-(r : ℝ)) * Real.sin r)) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, mul_zero, sub_zero]
  convert (signed_odd_poisson r).mul_left (-(r : ℝ) / 2) using 1
  funext m
  rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Nat.cast_add, Nat.cast_one, pow_succ]
  have h := poisson_recurrence r (2 * m + 1)
  push_cast at h
  calc
    _ = (-1 : ℝ) ^ m * (-1 / 2) *
        (((2 * (m : ℝ) + 1) + 1) * poissonNat r (2 * m + 1 + 1)) := by ring
    _ = _ := by rw [h]; ring

/-- Normalization at every time. -/
theorem slowPoisson_total (r : ℝ≥0) : HasSum (poissonTest r (fun _ ↦ 1)) 1 := by
  convert poissonNat_hasSum r using 1
  funext n
  unfold poissonTest testAtCount
  ring

/-- Mean of the actual slow displacement is half the Poisson rate. -/
theorem slowPoisson_mean (r : ℝ≥0) :
    HasSum (poissonTest r (fun x ↦ (x : ℝ))) ((r : ℝ) / 2) := by
  convert (poisson_first r).div_const 2 using 1
  funext n
  have h : ((n / 2 : ℕ) : ℝ) + (((n + 1) / 2 : ℕ) : ℝ) = (n : ℝ) :=
    by exact_mod_cast (show n / 2 + (n + 1) / 2 = n by omega)
  simp only [poissonTest, testAtCount]
  rw [h]
  ring

private theorem expected_parity_even (m : ℕ) :
    testAtCount paritySign (2 * m) = (-1 : ℝ) ^ m := by
  simp only [testAtCount, paritySign, show (2 * m) / 2 = m by omega,
    show (2 * m + 1) / 2 = m by omega]
  ring

private theorem expected_parity_odd (m : ℕ) :
    testAtCount paritySign (2 * m + 1) = 0 := by
  simp only [testAtCount, paritySign, show (2 * m + 1) / 2 = m by omega,
    show (2 * m + 1 + 1) / 2 = m + 1 by omega, pow_succ]
  ring

/-- Signed even-minus-odd mass of the actual slow displacement. -/
theorem slowPoisson_signed_mass (r : ℝ≥0) :
    HasSum (poissonTest r paritySign) (Real.exp (-(r : ℝ)) * Real.cos r) := by
  rw [← add_zero (Real.exp (-(r : ℝ)) * Real.cos r)]
  apply hasSum_from_even_odd
  · simp only [poissonTest, expected_parity_even, mul_comm (poissonNat r _)]
    exact signed_even_poisson r
  · simp only [poissonTest, expected_parity_odd, mul_zero]
    exact hasSum_zero

private theorem expected_signed_first_even (m : ℕ) :
    testAtCount (fun x ↦ (x : ℝ) * paritySign x) (2 * m) = (m : ℝ) * (-1 : ℝ) ^ m := by
  simp only [testAtCount, paritySign, show (2 * m) / 2 = m by omega,
    show (2 * m + 1) / 2 = m by omega]
  ring

private theorem expected_signed_first_odd (m : ℕ) :
    testAtCount (fun x ↦ (x : ℝ) * paritySign x) (2 * m + 1) = -(-1 : ℝ) ^ m / 2 := by
  simp only [testAtCount, paritySign, show (2 * m + 1) / 2 = m by omega,
    show (2 * m + 1 + 1) / 2 = m + 1 by omega, Nat.cast_succ, pow_succ]
  ring

/-- Signed first moment of the actual slow displacement. In particular, the
first-moment difference of its two endpoint parity classes is zero at every
integer time for the printed rate `π`. -/
theorem slowPoisson_signed_first (r : ℝ≥0) :
    HasSum (poissonTest r (fun x ↦ (x : ℝ) * paritySign x))
      (-((r : ℝ) + 1) / 2 * (Real.exp (-(r : ℝ)) * Real.sin r)) := by
  convert hasSum_from_even_odd (F := poissonTest r (fun x ↦ (x : ℝ) * paritySign x))
    (a := -(r : ℝ) / 2 * (Real.exp (-(r : ℝ)) * Real.sin r))
    (b := -(Real.exp (-(r : ℝ)) * Real.sin r) / 2) ?_ ?_ using 1
  · ring
  · convert signed_even_first r using 1
    funext m
    simp only [poissonTest, expected_signed_first_even]
    ring
  · convert ((signed_odd_poisson r).neg.div_const 2) using 1
    funext m
    simp only [poissonTest, expected_signed_first_odd]
    ring

private theorem poisson_odd_mass (r : ℝ≥0) :
    HasSum (fun n : ℕ ↦ if n % 2 = 1 then poissonNat r n else 0)
      ((1 - Real.exp (-2 * (r : ℝ))) / 2) := by
  have hodd := (Real.hasSum_sinh (r : ℝ)).mul_left (Real.exp (-(r : ℝ)))
  have heven : HasSum (fun n : ℕ ↦ if (2 * n) % 2 = 1 then poissonNat r (2 * n) else 0) 0 := by
    have h (n : ℕ) : (2 * n) % 2 ≠ 1 := by omega
    simp only [h, ite_false]
    exact hasSum_zero
  have hod : HasSum (fun n : ℕ ↦ if (2 * n + 1) % 2 = 1 then poissonNat r (2 * n + 1) else 0)
      (Real.exp (-(r : ℝ)) * Real.sinh r) := by
    convert hodd using 1
    funext n
    rw [ite_eq_left (by omega)]
    unfold poissonNat
    ring
  have hh := hasSum_from_even_odd (F := fun n ↦ if n % 2 = 1 then poissonNat r n else 0) heven hod
  rw [zero_add, Real.sinh_eq, mul_div, mul_sub, ← Real.exp_add, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, show -(r : ℝ) + -(r : ℝ) = -2 * (r : ℝ) by ring] at hh
  exact hh

private theorem squared_conditional (n : ℕ) (r : ℝ) :
    testAtCount (fun x ↦ ((x : ℝ) - r / 2) ^ 2) n =
      ((n : ℝ) - r) ^ 2 / 4 + if n % 2 = 1 then 1 / 4 else 0 := by
  let a := n / 2
  have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h with h | h
  · have hn : (n : ℝ) = 2 * (a : ℝ) := by exact_mod_cast (show n = 2 * a by dsimp [a]; omega)
    have hc : (n + 1) / 2 = a := by dsimp [a]; omega
    simp only [testAtCount, hc, h, Nat.zero_ne_one, ite_false, add_zero]
    rw [hn]
    change (((a : ℝ) - r / 2) ^ 2 + ((a : ℝ) - r / 2) ^ 2) / 2 = _
    ring
  · have hn : (n : ℝ) = 2 * (a : ℝ) + 1 := by
      exact_mod_cast (show n = 2 * a + 1 by dsimp [a]; omega)
    have hc : (n + 1) / 2 = a + 1 := by dsimp [a]; omega
    simp only [testAtCount, hc, h, ite_true, Nat.cast_succ]
    rw [hn]
    change (((a : ℝ) - r / 2) ^ 2 + ((a : ℝ) + 1 - r / 2) ^ 2) / 2 = _
    ring

/-- The actual slow variance, with its exact finite-time correction. -/
theorem slowPoisson_variance (r : ℝ≥0) :
    HasSum (poissonTest r (fun x ↦ ((x : ℝ) - (r : ℝ) / 2) ^ 2))
      ((r : ℝ) / 4 + (1 - Real.exp (-2 * (r : ℝ))) / 8) := by
  convert (poissonNat_centered_variance r).div_const 4
    |>.add ((poisson_odd_mass r).div_const 4) using 1
  · funext n
    rw [poissonTest, squared_conditional]
    split_ifs <;> ring
  · ring

/-- At the integer observation times in (D.2), the time-`n` slow law's
four exact moments. These use no independent-increment assumption. -/
theorem integer_time_poisson_moments (n : ℕ) :
    let r : ℝ≥0 := (n : ℝ≥0) * slowRate
    HasSum (poissonTest r (fun _ ↦ 1)) 1 ∧
    HasSum (poissonTest r (fun x ↦ (x : ℝ))) (Real.pi * n / 2) ∧
    HasSum (poissonTest r paritySign) ((-Real.exp (-Real.pi)) ^ n) ∧
    HasSum (poissonTest r (fun x ↦ (x : ℝ) * paritySign x)) 0 ∧
    HasSum (poissonTest r (fun x ↦ ((x : ℝ) - Real.pi * n / 2) ^ 2))
      (Real.pi * n / 4 + (1 - Real.exp (-2 * (Real.pi * n))) / 8) := by
  dsimp only
  let r : ℝ≥0 := (n : ℝ≥0) * slowRate
  have hr : (r : ℝ) = (n : ℝ) * Real.pi := rfl
  have hr' : (r : ℝ) = Real.pi * n := hr.trans (mul_comm _ _)
  have hpar : Real.exp (-(r : ℝ)) * Real.cos r = (-Real.exp (-Real.pi)) ^ n := by
    rw [hr, Real.cos_nat_mul_pi, show -((n : ℝ) * Real.pi) = (n : ℝ) * (-Real.pi) by ring,
      Real.exp_nat_mul]
    rw [← mul_pow]
    congr 1
    ring
  have hfirst : -((r : ℝ) + 1) / 2 * (Real.exp (-(r : ℝ)) * Real.sin r) = 0 := by
    rw [hr, Real.sin_nat_mul_pi]
    ring
  have hp := slowPoisson_signed_mass r
  rw [hpar] at hp
  have hf := slowPoisson_signed_first r
  rw [hfirst] at hf
  refine ⟨slowPoisson_total r, ?_, hp, hf, ?_⟩
  · rw [← hr']
    exact slowPoisson_mean r
  · rw [← hr']
    exact slowPoisson_variance r

end C153.SlowParity
