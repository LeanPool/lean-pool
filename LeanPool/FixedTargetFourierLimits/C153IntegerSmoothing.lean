/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/

module

public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Integer translation and second differences

The ℓ¹ second-order remainder in Eq. (14) of C153 v0.11 and its
consequence for a random independent integer translation.
-/

@[expose] public section

noncomputable section
open scoped lp

namespace C153.IntegerSmoothing

/-- Absolutely summable real masses on the integers. -/
abbrev Mass := ℓ¹(ℤ, ℝ)

private theorem norm_eq_sum (f : Mass) : ‖f‖ = ∑' x, ‖f x‖ := by
  rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]
  simp

private def subEquiv (a : ℤ) : ℤ ≃ ℤ where
  toFun x := x - a
  invFun x := x + a
  left_inv x := sub_add_cancel x a
  right_inv x := add_sub_cancel_right x a

/-- Translating the mass by the integer `a` sends coordinate `x` to `f (x - a)`. -/
def shift (a : ℤ) (f : Mass) : Mass :=
  ⟨fun x ↦ f (x - a), by
    change Memℓp (fun x : ℤ ↦ f (x - a)) 1
    rw [memℓp_gen_iff (by simp : 0 < (1 : ENNReal).toReal)]
    exact (subEquiv a).summable_iff.mpr
      ((lp.memℓp f).summable (by simp : 0 < (1 : ENNReal).toReal))⟩

@[simp] theorem shift_apply (a : ℤ) (f : Mass) (x : ℤ) :
    shift a f x = f (x - a) := rfl

@[simp] theorem shift_zero (f : Mass) : shift 0 f = f := by
  ext x
  simp

@[simp] theorem norm_shift (a : ℤ) (f : Mass) : ‖shift a f‖ = ‖f‖ := by
  rw [norm_eq_sum, norm_eq_sum]
  exact (subEquiv a).tsum_eq (fun x ↦ ‖f x‖)

/-- The first forward difference, taking `shift 1` as the forward translation. -/
def diff (f : Mass) : Mass := shift 1 f - f

private def diffChange (a : ℤ) (f : Mass) : Mass :=
  shift a (diff f) - diff f

private def remainder (a : ℤ) (f : Mass) : Mass :=
  shift a f - f - (a : ℝ) • diff f

private theorem diffChange_step (a : ℤ) (f : Mass) :
    diffChange (a + 1) f = diffChange a f + shift a (diff (diff f)) := by
  ext x
  change f (x - (a + 1) - 1) - f (x - (a + 1)) - (f (x - 1) - f x) =
    f (x - a - 1) - f (x - a) - (f (x - 1) - f x) +
      (f (x - a - 1 - 1) - f (x - a - 1) - (f (x - a - 1) - f (x - a)))
  rw [show x - (a + 1) = x - a - 1 by omega]
  ring

private theorem remainder_step (a : ℤ) (f : Mass) :
    remainder (a + 1) f = remainder a f + diffChange a f := by
  ext x
  change f (x - (a + 1)) - f x - ((a + 1 : ℤ) : ℝ) * (f (x - 1) - f x) =
    f (x - a) - f x - (a : ℝ) * (f (x - 1) - f x) +
      (f (x - a - 1) - f (x - a) - (f (x - 1) - f x))
  rw [show x - (a + 1) = x - a - 1 by omega, Int.cast_add, Int.cast_one]
  ring

private theorem diffChange_back (a : ℤ) (f : Mass) :
    diffChange (a - 1) f = diffChange a f - shift (a - 1) (diff (diff f)) := by
  have h := diffChange_step (a - 1) f
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

private theorem remainder_back (a : ℤ) (f : Mass) :
    remainder (a - 1) f = remainder a f - diffChange (a - 1) f := by
  have h := remainder_step (a - 1) f
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

private theorem forward_bounds (f : Mass) (n : ℕ) :
    ‖diffChange (n : ℤ) f‖ ≤ (n : ℝ) * ‖diff (diff f)‖ ∧
      ‖remainder (n : ℤ) f‖ ≤ ((n : ℝ) ^ 2) * ‖diff (diff f)‖ := by
  induction n with
  | zero => simp [diffChange, remainder]
  | succ n ih =>
      push_cast
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hnn := mul_nonneg hn (norm_nonneg (diff (diff f)))
      constructor
      · rw [diffChange_step]
        calc
          _ ≤ ‖diffChange (n : ℤ) f‖ + ‖shift n (diff (diff f))‖ := norm_add_le _ _
          _ ≤ ((n : ℝ) + 1) * ‖diff (diff f)‖ := by
            rw [norm_shift, add_mul, one_mul]
            exact add_le_add ih.1 (le_refl _)
      · rw [remainder_step]
        calc
          _ ≤ ‖remainder (n : ℤ) f‖ + ‖diffChange (n : ℤ) f‖ := norm_add_le _ _
          _ ≤ ((n : ℝ) ^ 2) * ‖diff (diff f)‖ + (n : ℝ) * ‖diff (diff f)‖ :=
            add_le_add ih.2 ih.1
          _ ≤ _ := by nlinarith only [hnn, norm_nonneg (diff (diff f))]

private theorem backward_bounds (f : Mass) (n : ℕ) :
    ‖diffChange (-(n : ℤ)) f‖ ≤ (n : ℝ) * ‖diff (diff f)‖ ∧
      ‖remainder (-(n : ℤ)) f‖ ≤ ((n : ℝ) ^ 2) * ‖diff (diff f)‖ := by
  induction n with
  | zero => simp [diffChange, remainder]
  | succ n ih =>
      push_cast
      rw [show -((n : ℤ) + 1) = -(n : ℤ) - 1 by omega]
      have hDiff :
          ‖diffChange (-(n : ℤ) - 1) f‖ ≤ ((n : ℝ) + 1) * ‖diff (diff f)‖ := by
        rw [diffChange_back]
        calc
          _ ≤ ‖diffChange (-(n : ℤ)) f‖ + ‖shift (-(n : ℤ) - 1) (diff (diff f))‖ :=
            norm_sub_le _ _
          _ ≤ _ := by
            rw [norm_shift, add_mul, one_mul]
            exact add_le_add ih.1 (le_refl _)
      refine ⟨hDiff, ?_⟩
      rw [remainder_back]
      have hnn := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (norm_nonneg (diff (diff f)))
      calc
        _ ≤ ‖remainder (-(n : ℤ)) f‖ + ‖diffChange (-(n : ℤ) - 1) f‖ := norm_sub_le _ _
        _ ≤ ((n : ℝ) ^ 2) * ‖diff (diff f)‖ + ((n : ℝ) + 1) * ‖diff (diff f)‖ :=
          add_le_add ih.2 hDiff
        _ ≤ _ := by nlinarith only [hnn]

/-- Eq. (14): the ℓ¹ remainder after the linear displacement term, for either sign. -/
theorem integer_translation_remainder (a : ℤ) (f : Mass) :
    ‖shift a f - f - (a : ℝ) • diff f‖ ≤ (a : ℝ) ^ 2 * ‖diff (diff f)‖ := by
  cases a with
  | ofNat n => exact (forward_bounds f n).2
  | negSucc n =>
    change ‖remainder (-((n + 1 : ℕ) : ℤ)) f‖ ≤
      ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) ^ 2 * ‖diff (diff f)‖
    rw [Int.cast_neg, neg_sq]
    exact (backward_bounds f (n + 1)).2

/-- The mass obtained by convolving a real weight sequence with an integer mass. -/
def mix (μ : ℤ → ℝ) (f : Mass) : Mass :=
  ∑' a, μ a • shift a f

private theorem summable_weighted_shift (μ : ℤ → ℝ) (f : Mass)
    (hμ : Summable fun a ↦ ‖μ a‖) :
    Summable fun a ↦ μ a • shift a f := by
  apply (hμ.mul_right ‖f‖).of_norm_bounded
  intro a
  rw [norm_smul, norm_shift]

private def evalCLM (x : ℤ) : Mass →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun f ↦ by
      change ‖f x‖ ≤ 1 * ‖f‖
      rw [one_mul]
      exact lp.norm_apply_le_norm (by simp : (1 : ENNReal) ≠ 0) f x)

/-- The mixture has the usual pointwise discrete convolution formula. -/
theorem mix_apply (μ : ℤ → ℝ) (f : Mass) (x : ℤ)
    (hμ : Summable fun a ↦ ‖μ a‖) :
    mix μ f x = ∑' a, μ a * f (x - a) :=
  (evalCLM x).map_tsum (summable_weighted_shift μ f hμ)

/-- Half the ℓ¹ distance, equal to total variation for probability masses. -/
def tv (f g : Mass) : ℝ := ‖f - g‖ / 2

private theorem weighted_first_moment_summable (μ : ℤ → ℝ)
    (hμ : HasSum μ 1) (hμ₀ : ∀ a, 0 ≤ μ a)
    (h₂ : Summable fun a ↦ μ a * (a : ℝ) ^ 2) :
    Summable fun a ↦ μ a * (a : ℝ) := by
  apply (hμ.summable.add h₂).of_norm_bounded
  intro a
  have ha : |(a : ℝ)| ≤ 1 + (a : ℝ) ^ 2 := by
    rw [← sq_abs]
    nlinarith [sq_nonneg (|(a : ℝ)| - 1)]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hμ₀ a)]
  simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left ha (hμ₀ a)

/-- Averaging Eq. (14) over a displacement with finite second moment. -/
theorem tv_mix_le_moments (μ : ℤ → ℝ) (f : Mass)
    (hμ : HasSum μ 1) (hμ₀ : ∀ a, 0 ≤ μ a)
    (h₂ : Summable fun a ↦ μ a * (a : ℝ) ^ 2) :
    tv (mix μ f) f ≤
      |∑' a, μ a * (a : ℝ)| * ‖diff f‖ / 2 +
        (∑' a, μ a * (a : ℝ) ^ 2) * ‖diff (diff f)‖ / 2 := by
  let m : ℝ := ∑' a, μ a * (a : ℝ)
  let r : ℤ → Mass := fun a ↦ μ a • remainder a f
  have h₁ := weighted_first_moment_summable μ hμ hμ₀ h₂
  have hr (a : ℤ) : ‖r a‖ ≤ (μ a * (a : ℝ) ^ 2) * ‖diff (diff f)‖ := by
    simp only [r, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hμ₀ a), mul_assoc]
    exact mul_le_mul_of_nonneg_left (integer_translation_remainder a f) (hμ₀ a)
  have hrsum := (h₂.mul_right ‖diff (diff f)‖).hasSum
  have hr_le : ‖∑' a, r a‖ ≤ (∑' a, μ a * (a : ℝ) ^ 2) * ‖diff (diff f)‖ := by
    simpa only [h₂.tsum_mul_right] using tsum_of_norm_bounded hrsum hr
  have hsplit (a : ℤ) : μ a • shift a f =
      μ a • f + (μ a * (a : ℝ)) • diff f + r a := by
    ext x
    change μ a * f (x - a) = μ a * f x + μ a * (a : ℝ) * diff f x +
      μ a * (f (x - a) - f x - (a : ℝ) * diff f x)
    ring
  have hleft := hμ.summable.smul_const f
  have hmid := h₁.smul_const (diff f)
  have hright := hrsum.summable.of_norm_bounded hr
  have hdecomp : mix μ f - f = m • diff f + ∑' a, r a := by
    unfold mix
    simp_rw [hsplit]
    rw [Summable.tsum_add (hleft.add hmid) hright, Summable.tsum_add hleft hmid,
      hμ.summable.tsum_smul_const, h₁.tsum_smul_const, hμ.tsum_eq, one_smul]
    abel
  rw [tv, hdecomp]
  calc
    _ ≤ (‖m • diff f‖ + ‖∑' a, r a‖) / 2 :=
      div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
    _ ≤ _ := by
      rw [norm_smul, Real.norm_eq_abs, add_div]
      exact add_le_add (le_refl _) (div_le_div_of_nonneg_right hr_le (by norm_num))

/-- The exact endpoint bound from §4.2 once the two kernel estimates are known. -/
theorem tv_mix_le_inverse_sqrt (μ : ℤ → ℝ) (f : Mass) (t : ℝ)
    (hμ : HasSum μ 1) (hμ₀ : ∀ a, 0 ≤ μ a)
    (h₂ : Summable fun a ↦ μ a * (a : ℝ) ^ 2)
    (hDiff : ‖diff f‖ ≤ (Real.sqrt t)⁻¹) (hDiff₂ : ‖diff (diff f)‖ ≤ t⁻¹) :
    tv (mix μ f) f ≤ |∑' a, μ a * (a : ℝ)| / (2 * Real.sqrt t) +
        (∑' a, μ a * (a : ℝ) ^ 2) / (2 * t) := by
  have h₂nonneg : 0 ≤ ∑' a, μ a * (a : ℝ) ^ 2 :=
    tsum_nonneg fun a ↦ mul_nonneg (hμ₀ a) (sq_nonneg _)
  refine (tv_mix_le_moments μ f hμ hμ₀ h₂).trans ?_
  have h₁mul := mul_le_mul_of_nonneg_left hDiff (abs_nonneg (∑' a, μ a * (a : ℝ)))
  have h₂mul := mul_le_mul_of_nonneg_left hDiff₂ h₂nonneg
  simp only [div_eq_mul_inv] at h₁mul h₂mul ⊢
  have hhalf : 0 ≤ (2 : ℝ)⁻¹ := by positivity
  calc
    _ ≤ |∑' a, μ a * (a : ℝ)| * (Real.sqrt t)⁻¹ * (2 : ℝ)⁻¹ +
        (∑' a, μ a * (a : ℝ) ^ 2) * t⁻¹ * (2 : ℝ)⁻¹ :=
      add_le_add (mul_le_mul_of_nonneg_right h₁mul hhalf)
        (mul_le_mul_of_nonneg_right h₂mul hhalf)
    _ = _ := by ring

end C153.IntegerSmoothing
