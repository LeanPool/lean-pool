/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.FixedTargetFourierLimits.C153IntegerSmoothing

public import LeanPool.FixedTargetFourierLimits.TVSecondDifference

public import LeanPool.ThreeFourStateParity.FourState.C153ParityStretch
/-! # The conditional binomial law in the integer mass space -/

@[expose] public section

noncomputable section

open scoped BigOperators lp NNReal

namespace C153.FastSmoothing

open CXS61Lean3.TV IntegerSmoothing

/-- Extend a nonnegative-lattice sequence by zero at negative coordinates. -/
def onInteger (f : ℕ → ℝ) : ℤ → ℝ
  | .ofNat k => f k
  | .negSucc _ => 0

/-- The initial segment of nonnegative integer indices. -/
def intRange (n : ℕ) : Finset ℤ :=
  (Finset.range (n + 1)).map ⟨Int.ofNat, Int.ofNat_injective⟩

theorem onInteger_eq_zero_off {f : ℕ → ℝ} {n : ℕ} (hf : ∀ k, n < k → f k = 0)
    (z : ℤ) (hz : z ∉ intRange n) : onInteger f z = 0 := by
  cases z with
  | negSucc _ => rfl
  | ofNat k =>
    apply hf
    simp only [intRange, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk] at hz
    exact Nat.lt_of_not_ge fun hk ↦ hz ⟨k, Nat.lt_succ_of_le hk, rfl⟩

/-- The zero-extended conditional binomial mass, as an element of integer ℓ¹. -/
def integerBinomial (n : ℕ) (p : ℝ) : Mass := by
  refine ⟨onInteger (binMass n p),
    (memℓp_gen_iff (by simp : 0 < (1 : ENNReal).toReal)).2 ?_⟩
  apply summable_of_ne_finset_zero (s := intRange n)
  intro z hz
  rw [onInteger_eq_zero_off (fun k hk ↦ by simp [binMass, Nat.choose_eq_zero_of_lt hk]) z hz,
    norm_zero]
  simp

theorem onInteger_shift (f : ℕ → ℝ) (z : ℤ) :
    onInteger f (z - 1) = onInteger (backShift f) z := by
  cases z with
  | negSucc k =>
    rw [show Int.negSucc k - 1 = Int.negSucc (k + 1) by omega]
    rfl
  | ofNat k =>
    cases k with
    | zero => rfl
    | succ k =>
      have h : Int.ofNat (k + 1) - 1 = Int.ofNat k := by
        change ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ)
        simp
      rw [h]
      rfl

private theorem integer_second_difference_apply (n : ℕ) (p : ℝ) (z : ℤ) :
    diff (diff (integerBinomial n p)) z = onInteger (secondDiff n p) z := by
  simp only [diff, FunLike.coe_sub, Pi.sub_apply, shift_apply]
  change (onInteger (binMass n p) (z - 1 - 1) - onInteger (binMass n p) (z - 1)) -
    (onInteger (binMass n p) (z - 1) - onInteger (binMass n p) z) = _
  rw [onInteger_shift, onInteger_shift, onInteger_shift]
  cases z <;> simp only [onInteger, secondDiff] <;> ring

/-- The existing binomial bound controls exactly the integer ℓ¹ norm used
by the conditional-law mixture in (D1), including the two extra end sites. -/
theorem integer_binomial_second_diff_norm (n : ℕ) (p : ℝ) :
    ‖diff (diff (integerBinomial n p))‖ = secondDiffL1 n p := by
  let d := diff (diff (integerBinomial n p))
  have hd : HasSum (fun z ↦ ‖d z‖) ‖d‖ := by
    simpa using lp.hasSum_norm (by simp : 0 < (1 : ENNReal).toReal) d
  rw [← hd.tsum_eq]
  rw [tsum_eq_sum (s := intRange (n + 2)) (fun z hz ↦ by
    change ‖diff (diff (integerBinomial n p)) z‖ = 0
    rw [integer_second_difference_apply, onInteger_eq_zero_off
      (fun j hj ↦ secondDiff_eq_zero_above n j p hj) z hz, norm_zero])]
  simp only [intRange, Finset.sum_map, Function.Embedding.coeFn_mk, d,
    integer_second_difference_apply, onInteger, Real.norm_eq_abs, secondDiffL1]

/-- The conditional law `C + 2 Bin(K,p)` has exactly the inherited binomial
second-difference norm, under the printed integer shift. -/
theorem conditional_binomial_second_diff_norm (c : ℤ) (n : ℕ) (p : ℝ) :
    ‖diffTwo (diffTwo (stretch c (integerBinomial n p)))‖ = secondDiffL1 n p := by
  rw [second_difference_conditional_norm, integer_binomial_second_diff_norm]

end C153.FastSmoothing
