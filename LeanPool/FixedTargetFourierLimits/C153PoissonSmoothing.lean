/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/

module

public import LeanPool.FixedTargetFourierLimits.C153IntegerSmoothing
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Poisson-difference smoothing

Finite differences of a centered Skellam kernel, and the resulting §4.2
total-variation bound for random integer displacements.
-/

@[expose] public section

noncomputable section

open scoped lp NNReal

namespace C153.IntegerSmoothing

/-- The ℓ¹ norm is the sum of the coordinate norms. -/
theorem hasSum_norm_mass (f : Mass) : HasSum (fun x ↦ ‖f x‖) ‖f‖ := by
  simpa using lp.hasSum_norm (by simp : 0 < (1 : ENNReal).toReal) f

/-- The variation formula written as an ordinary real series. -/
theorem tv_eq_tsum_abs (f g : Mass) :
    tv f g = (∑' x, |f x - g x|) / 2 := by
  rw [tv, ← (hasSum_norm_mass (f - g)).tsum_eq]
  simp only [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs]

/-- Integer translation as a continuous linear map on ℓ¹ masses. -/
def shiftCLM (a : ℤ) : Mass →L[ℝ] Mass :=
  LinearMap.mkContinuous
    { toFun := shift a
      map_add' f g := by ext x; rfl
      map_smul' c f := by ext x; rfl }
    1 (fun f ↦ by change ‖shift a f‖ ≤ 1 * ‖f‖; rw [norm_shift, one_mul])

@[simp] theorem shiftCLM_apply (a : ℤ) (f : Mass) : shiftCLM a f = shift a f := rfl

/-- The unit forward difference as a continuous linear map on ℓ¹ masses. -/
def diffCLM : Mass →L[ℝ] Mass := shiftCLM 1 - ContinuousLinearMap.id ℝ Mass

@[simp] theorem diffCLM_apply (f : Mass) : diffCLM f = diff f := rfl

private theorem diff_shift (a : ℤ) (f : Mass) :
    diff (shift a f) = shift a (diff f) := by
  ext x
  change f (x - 1 - a) - f (x - a) = f (x - a - 1) - f (x - a)
  rw [show x - 1 - a = x - a - 1 by omega]

/-- Reflect the mass through the origin. -/
def reflect (f : Mass) : Mass :=
  ⟨fun x ↦ f (-x), by
    change Memℓp (fun x : ℤ ↦ f (-x)) 1
    rw [memℓp_gen_iff (by simp : 0 < (1 : ENNReal).toReal)]
    exact (Equiv.neg ℤ).summable_iff.mpr
      ((lp.memℓp f).summable (by simp : 0 < (1 : ENNReal).toReal))⟩

@[simp] theorem reflect_apply (f : Mass) (x : ℤ) : reflect f x = f (-x) := rfl

@[simp] theorem norm_reflect (f : Mass) : ‖reflect f‖ = ‖f‖ := by
  rw [← (hasSum_norm_mass (reflect f)).tsum_eq, ← (hasSum_norm_mass f).tsum_eq]
  exact (Equiv.neg ℤ).tsum_eq (fun x ↦ ‖f x‖)

private theorem diff_reflect (f : Mass) : diff (reflect f) = -shift 1 (reflect (diff f)) := by
  ext x
  change f (-(x - 1)) - f (-x) = -(f (-(x - 1) - 1) - f (-(x - 1)))
  rw [show -(x - 1) - 1 = -x by omega]
  ring

@[simp] theorem norm_diff_reflect (f : Mass) : ‖diff (reflect f)‖ = ‖diff f‖ := by
  rw [diff_reflect, norm_neg, norm_shift, norm_reflect]

/-- Discrete convolution in ℓ¹. -/
def conv (f g : Mass) : Mass := mix f g

theorem conv_apply (f g : Mass) (x : ℤ) : conv f g x = ∑' a, f a * g (x - a) :=
  mix_apply _ _ _ (hasSum_norm_mass f).summable

private def flipAbout (x : ℤ) : ℤ ≃ ℤ where
  toFun a := x - a
  invFun a := x - a
  left_inv a := by
    change x - (x - a) = a
    omega
  right_inv a := by
    change x - (x - a) = a
    omega

theorem conv_comm (f g : Mass) : conv f g = conv g f := by
  ext x
  rw [conv_apply, conv_apply]
  rw [← (flipAbout x).tsum_eq (fun a ↦ g a * f (x - a))]
  congr 1
  funext a
  change f a * g (x - a) = g (x - a) * f (x - (x - a))
  rw [show x - (x - a) = a by omega, mul_comm]

/-- ℓ¹ convolution contracts when one factor has unit norm. -/
theorem norm_conv_le (f g : Mass) : ‖conv f g‖ ≤ ‖f‖ * ‖g‖ := by
  apply tsum_of_norm_bounded ((hasSum_norm_mass f).mul_right ‖g‖)
  intro a
  rw [norm_smul, norm_shift]

theorem diff_conv_right (f g : Mass) : diff (conv f g) = conv f (diff g) := by
  have hs : Summable fun a ↦ f a • shift a g := by
    apply ((hasSum_norm_mass f).mul_right ‖g‖).summable.of_norm_bounded
    intro a
    rw [norm_smul, norm_shift]
  change diffCLM (∑' a, f a • shift a g) = ∑' a, f a • shift a (diff g)
  rw [diffCLM.map_tsum hs]
  congr 1
  funext a
  rw [map_smul]
  exact congrArg (fun h : Mass ↦ f a • h) (diff_shift a g)

theorem diff_conv_left (f g : Mass) : diff (conv f g) = conv (diff f) g := by
  rw [conv_comm f g, diff_conv_right, conv_comm g]

/-- The reflected second factor contributes a first difference of equal norm. -/
theorem norm_diff_conv_reflect (f : Mass) :
    ‖diff (conv f (reflect f))‖ ≤ ‖f‖ * ‖diff f‖ := by
  rw [diff_conv_right]
  exact (norm_conv_le _ _).trans_eq (by rw [norm_diff_reflect])

/-- One difference acts on each factor in the Poisson difference law. -/
theorem norm_diff₂_conv_reflect (f : Mass) :
    ‖diff (diff (conv f (reflect f)))‖ ≤ ‖diff f‖ ^ 2 := by
  rw [diff_conv_left f, diff_conv_right]
  exact (norm_conv_le _ _).trans_eq (by rw [norm_diff_reflect, pow_two])

/-- The exact Poisson mass at a nonnegative integer. -/
def poissonNat (t : ℝ≥0) (n : ℕ) : ℝ := Real.exp (-(t : ℝ)) * (t : ℝ) ^ n / n.factorial

theorem poissonNat_nonneg (t : ℝ≥0) (n : ℕ) : 0 ≤ poissonNat t n := by
  unfold poissonNat
  positivity

theorem poissonNat_hasSum (t : ℝ≥0) : HasSum (poissonNat t) 1 :=
  ProbabilityTheory.hasSum_one_poissonMeasure t

/-- The recurrence for the Poisson mass at successive nonnegative integers. -/
theorem poissonNat_succ (t : ℝ≥0) (n : ℕ) :
    ((n : ℝ) + 1) * poissonNat t (n + 1) = (t : ℝ) * poissonNat t n := by
  rw [poissonNat, poissonNat, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- The mean of the Poisson law equals its rate. -/
theorem poissonNat_first (t : ℝ≥0) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * poissonNat t n) (t : ℝ) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  convert (poissonNat_hasSum t).mul_left (t : ℝ) using 1
  · funext n
    rw [Nat.cast_add, Nat.cast_one, poissonNat_succ]
  · simp

private theorem poissonNat_factorial_two (t : ℝ≥0) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) - 1) * poissonNat t n) ((t : ℝ) ^ 2) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  convert (poissonNat_first t).mul_left (t : ℝ) using 1
  · funext n
    change ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) * poissonNat t (n + 1) =
      (t : ℝ) * ((n : ℝ) * poissonNat t n)
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    calc
      _ = (n : ℝ) * (((n : ℝ) + 1) * poissonNat t (n + 1)) := by ring
      _ = _ := by rw [poissonNat_succ]; ring
  · ring

theorem poissonNat_centered_variance (t : ℝ≥0) :
    HasSum (fun n : ℕ ↦ poissonNat t n * ((n : ℝ) - (t : ℝ)) ^ 2) (t : ℝ) := by
  convert ((poissonNat_factorial_two t).add
    ((poissonNat_first t).mul_left (1 - 2 * (t : ℝ)))).add
      ((poissonNat_hasSum t).mul_left ((t : ℝ) ^ 2)) using 1
  · funext n
    ring
  · ring

private theorem hasSum_int_from_nat {f : ℤ → ℝ} {s : ℝ}
    (hn : HasSum (fun n : ℕ ↦ f (n : ℤ)) s)
    (hz : ∀ n, f (Int.negSucc n) = 0) : HasSum f s := by
  let e := Equiv.intEquivNatSumNat.symm
  let g : ℕ ⊕ ℕ → ℝ := f ∘ e
  have hl : HasSum (g ∘ Sum.inl) s := hn
  have hr : HasSum (g ∘ Sum.inr) 0 := by
    have heq : g ∘ Sum.inr = fun _ : ℕ ↦ 0 := funext hz
    rw [heq]
    exact hasSum_zero
  exact e.hasSum_iff.mp (by simpa only [add_zero] using hl.sum hr)

/-- The real Poisson mass on integer coordinates. -/
def poissonZ (t : ℝ≥0) : ℤ → ℝ
  | .ofNat n => poissonNat t n
  | .negSucc _ => 0

private theorem poissonZ_hasSum (t : ℝ≥0) : HasSum (poissonZ t) 1 :=
  hasSum_int_from_nat (poissonNat_hasSum t) (fun _ ↦ rfl)

private theorem poissonZ_nonneg (t : ℝ≥0) (x : ℤ) : 0 ≤ poissonZ t x := by
  cases x with
  | ofNat n => exact poissonNat_nonneg t n
  | negSucc _ => exact le_rfl

/-- The usual Poisson law, supported on nonnegative integers. -/
def poisson (t : ℝ≥0) : Mass :=
  ⟨poissonZ t, by
    change Memℓp (poissonZ t) 1
    rw [memℓp_gen_iff (by simp : 0 < (1 : ENNReal).toReal)]
    simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg (poissonZ_nonneg t _)] using (poissonZ_hasSum t).summable⟩

@[simp] theorem poisson_apply_natCast (t : ℝ≥0) (n : ℕ) :
    poisson t (n : ℤ) = poissonNat t n := rfl

@[simp] theorem poisson_apply_negSucc (t : ℝ≥0) (n : ℕ) :
    poisson t (Int.negSucc n) = 0 := rfl

theorem poisson_nonneg (t : ℝ≥0) (x : ℤ) : 0 ≤ poisson t x := poissonZ_nonneg t x

theorem poisson_hasSum (t : ℝ≥0) : HasSum (fun x ↦ poisson t x) 1 := poissonZ_hasSum t

@[simp] theorem norm_poisson (t : ℝ≥0) : ‖poisson t‖ = 1 := by
  apply (hasSum_norm_mass (poisson t)).unique
  simpa only [Real.norm_eq_abs, abs_of_nonneg (poisson_nonneg t _)] using poisson_hasSum t

theorem poisson_centered_variance (t : ℝ≥0) :
    HasSum (fun x : ℤ ↦ poisson t x * ((x : ℝ) - (t : ℝ)) ^ 2) (t : ℝ) := by
  apply hasSum_int_from_nat
  · simpa only [poisson_apply_natCast, Int.cast_natCast] using poissonNat_centered_variance t
  · intro n
    rw [poisson_apply_negSucc, zero_mul]

/-- The discrete Poisson score identity used in §4.2. -/
theorem diff_poisson_apply (t : ℝ≥0) (ht : 0 < (t : ℝ)) (x : ℤ) :
    diff (poisson t) x = (((x : ℝ) - (t : ℝ)) / (t : ℝ)) * poisson t x := by
  change poisson t (x - 1) - poisson t x = _
  cases x with
  | negSucc n =>
    rw [show Int.negSucc n - 1 = Int.negSucc (n + 1) by omega,
      poisson_apply_negSucc, poisson_apply_negSucc, sub_self, mul_zero]
  | ofNat n =>
    cases n with
    | zero =>
      rw [show Int.ofNat 0 - 1 = Int.negSucc 0 by decide, poisson_apply_negSucc]
      simp [ht.ne']
    | succ n =>
      change poisson t ((Int.ofNat (n + 1)) - 1) - poisson t (n + 1 : ℕ) =
        (((n + 1 : ℕ) : ℝ) - (t : ℝ)) / (t : ℝ) * poisson t (n + 1 : ℕ)
      have hindex : Int.ofNat (n + 1) - 1 = (n : ℤ) := by
        change ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ)
        omega
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_succ n
      rw [hindex, poisson_apply_natCast, poisson_apply_natCast, hcast]
      field_simp [ht.ne']
      nlinarith only [poissonNat_succ t n]

/-- The Poisson first-difference estimate from its variance. -/
theorem norm_diff_poisson_le (t : ℝ≥0) (ht : 0 < (t : ℝ)) :
    ‖diff (poisson t)‖ ≤ (Real.sqrt (t : ℝ))⁻¹ := by
  let T : ℝ := t
  let S := Real.sqrt T
  have hS : 0 < S := Real.sqrt_pos.2 ht
  have hs : S ^ 2 = T := Real.sq_sqrt ht.le
  have hden : 0 < 2 * T * S := by positivity
  have hsum : HasSum
      (fun x : ℤ ↦ (poisson t x * ((x : ℝ) - T) ^ 2 + poisson t x * T) / (2 * T * S))
      S⁻¹ := by
    convert ((poisson_centered_variance t).add ((poisson_hasSum t).mul_right T)).div_const
      (2 * T * S) using 1
    dsimp only [T, S] at *
    field_simp
    ring
  apply hasSum_le _ (hasSum_norm_mass (diff (poisson t))) hsum
  intro x
  rw [diff_poisson_apply t ht, Real.norm_eq_abs, abs_mul, abs_of_nonneg (poisson_nonneg t x),
    abs_div, abs_of_pos ht]
  change |(x : ℝ) - T| / T * poisson t x ≤ _
  have hpoint : 2 * S * |(x : ℝ) - T| ≤ ((x : ℝ) - T) ^ 2 + T := by
    rw [← sq_abs ((x : ℝ) - T)]
    nlinarith only [sq_nonneg (|(x : ℝ) - T| - S), hs]
  calc
    _ = poisson t x * (2 * S * |(x : ℝ) - T|) / (2 * T * S) := by
      field_simp
    _ ≤ poisson t x * (((x : ℝ) - T) ^ 2 + T) / (2 * T * S) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpoint (poisson_nonneg t x)) hden.le
    _ = _ := by rw [mul_add]

/-- The law of the difference of two independent Poisson counts of the same rate. -/
def skellam (t : ℝ≥0) : Mass := conv (poisson t) (reflect (poisson t))

theorem norm_diff_skellam_le (t : ℝ≥0) (ht : 0 < (t : ℝ)) :
    ‖diff (skellam t)‖ ≤ (Real.sqrt (t : ℝ))⁻¹ := by
  unfold skellam
  exact ((norm_diff_conv_reflect (poisson t)).trans_eq (by rw [norm_poisson, one_mul])).trans
    (norm_diff_poisson_le t ht)

theorem norm_diff₂_skellam_le (t : ℝ≥0) (ht : 0 < (t : ℝ)) :
    ‖diff (diff (skellam t))‖ ≤ (t : ℝ)⁻¹ := by
  unfold skellam
  apply (norm_diff₂_conv_reflect (poisson t)).trans
  rw [← Real.sq_sqrt ht.le, ← inv_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_diff_poisson_le t ht) 2

/-- The §4.2 endpoint inequality for an independent integer displacement. -/
theorem tv_mix_skellam (μ : ℤ → ℝ) (t : ℝ≥0) (ht : 0 < (t : ℝ))
    (hμ : HasSum μ 1) (hμ₀ : ∀ a, 0 ≤ μ a)
    (h₂ : Summable fun a ↦ μ a * (a : ℝ) ^ 2) :
    tv (mix μ (skellam t)) (skellam t) ≤ |∑' a, μ a * (a : ℝ)| / (2 * Real.sqrt t) +
        (∑' a, μ a * (a : ℝ) ^ 2) / (2 * t) :=
  tv_mix_le_inverse_sqrt μ (skellam t) t hμ hμ₀ h₂
    (norm_diff_skellam_le t ht) (norm_diff₂_skellam_le t ht)

/-- The shifted Skellam mass written as a product sum on the two Poisson factors. -/
theorem shift_skellam_apply (t : ℝ≥0) (b x : ℤ) :
    shift b (skellam t) x = ∑' a : ℤ, poisson t a * poisson t (b + a - x) := by
  rw [shift_apply, skellam, conv_apply]
  congr 1
  funext a
  rw [reflect_apply, show -(x - b - a) = b + a - x by omega]

/-- The same endpoint inequality for a translated target. -/
theorem tv_mix_shift_skellam (μ : ℤ → ℝ) (t : ℝ≥0) (ht : 0 < (t : ℝ)) (b : ℤ)
    (hμ : HasSum μ 1) (hμ₀ : ∀ a, 0 ≤ μ a)
    (h₂ : Summable fun a ↦ μ a * (a : ℝ) ^ 2) :
    tv (mix μ (shift b (skellam t))) (shift b (skellam t)) ≤
      |∑' a, μ a * (a : ℝ)| / (2 * Real.sqrt t) + (∑' a, μ a * (a : ℝ) ^ 2) / (2 * t) := by
  have h₁diff : ‖diff (shift b (skellam t))‖ ≤ (Real.sqrt (t : ℝ))⁻¹ := by
    rw [diff_shift, norm_shift]
    exact norm_diff_skellam_le t ht
  have h₂diff : ‖diff (diff (shift b (skellam t)))‖ ≤ (t : ℝ)⁻¹ := by
    rw [diff_shift, diff_shift, norm_shift]
    exact norm_diff₂_skellam_le t ht
  exact tv_mix_le_inverse_sqrt μ (shift b (skellam t)) t hμ hμ₀ h₂ h₁diff h₂diff

end C153.IntegerSmoothing
