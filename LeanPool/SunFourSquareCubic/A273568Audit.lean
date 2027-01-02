/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568EvenLift

/-! # Audit -/

@[expose] public section

namespace Sun273568
open Rotation273568 D

/-- This family includes unbounded even inputs. -/
theorem even_two_classes (n : ℕ) (h64 : ¬64 ∣ n) (ho : n % 2 = 0) (h3 : n % 3 ≠ 1) :
    ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) ∧
      0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2 * y - 4 * z = 2 * (m : ℤ) ^ 3 := by
  change Good n
  by_cases h : n ≤ 36000000 ∨ Extra n
  · exact direct_good (direct_coverage n h64 h)
  obtain ⟨m,N,he,hl,hf⟩ := Geo.lift n (by omega) ho h64 (fun e => h (.inr e)) h3
  obtain ⟨x,y,z,hxyz⟩ := OMAmo302507R1H1Legendre.legendre_three_squares N hl
  exact fits_good he (hf x y z hxyz)

theorem even_scaled (n k : ℕ) (h64 : ¬64 ∣ n) (ho : n % 2 = 0) (h3 : n % 3 ≠ 1) :
    Good (64 ^ k * n) := by
  induction k with
  | zero =>
    rw [pow_zero,one_mul]
    exact even_two_classes n h64 ho h3
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact Rotation273568.scale _ ih

theorem odd_without_choice (n : ℕ) (ho : n % 2 = 1) (he : ¬ Eligible n) : Good n := by
  by_cases hs : n ≤ 100000000
  · exact direct_good (odd_to_100M n ho hs)
  by_cases hb : n ≤ 100000000000
  · exact direct_good (Batch.residual_proved n (by omega) hb ho he)
  exact (he (above_cutoff n (by omega))).elim

/-- The even one condition used in the audit argument. -/
def EvenOne : Prop :=
  ∀ n : ℕ, 36000000 < n → n % 6 = 4 → ¬64 ∣ n → ¬Extra n → n ∉ records.map wn → Good n

/-- Two remaining obligations. No extra hypotheses on the residual computation. -/
theorem remaining (even : EvenOne) (graph : LocalGraph) :
    ∀ n : ℕ, ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) ∧
      0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2 * y - 4 * z = 2 * (m : ℤ) ^ 3 := by
  classical
  have odd (n : ℕ) (ho : n % 2 = 1) : Good n := by
    by_cases hs : n ≤ 100000000
    · exact direct_good (odd_to_100M n ho hs)
    by_cases he : Eligible n
    · exact eligible_good graph n (by omega) ho he
    exact odd_without_choice n ho he
  apply assemble _ (fun n _ ho => odd n ho) (fun n _ ho => odd n ho)
  intro n hd ho
  by_cases hs : n ≤ 36000000 ∨ Extra n
  · exact direct_good (direct_coverage n hd hs)
  by_cases hw : n ∈ records.map wn
  · exact provided_witness n hw
  by_cases h3 : n % 3 = 1
  · exact even n (by omega) (by omega) hd (fun e => hs (.inr e)) hw
  exact even_two_classes n hd ho h3

end Sun273568
