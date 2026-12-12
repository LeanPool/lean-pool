/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringMeasuredBridge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Joint Bridge Gaussian -/

public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace C173.SpringBridge

/-- The actual three-date probe as a continuous linear row. This form
lets one keep both probes and any additional original observation dates
in a single finite Gaussian family. -/
@[expose] def brightBridgeLinear {J : Type*} (α : ℝ) (t : J → ℝ) (a b c : J) :
    (J → ℝ) →L[ℝ] ℝ :=
  let p := brightOUDecay α (t a) (t b)
  let q := brightOUDecay α (t b) (t c)
  (1-q ^ 2) • (ContinuousLinearMap.proj b-p • ContinuousLinearMap.proj a)-
    (q * (1-p ^ 2)) • (ContinuousLinearMap.proj c-q • ContinuousLinearMap.proj b)

theorem brightBridgeLinear_apply {Ω J : Type*} (α : ℝ) (t : J → ℝ)
    (Y : J → Ω → ℝ) (a b c : J) (w : Ω) :
    brightBridgeLinear α t a b c (Y · w) = measuredBrightBridge α t Y a b c w := rfl

/-- The two actual bridge probes and every retained observation form
one Gaussian vector on the original experiment; no additional law is
inserted. -/
theorem actual_bright_bridge_augmented_gaussian {Ω J : Type*} [MeasurableSpace Ω]
    [Finite J] {P : Measure Ω} (α : ℝ) (t : J → ℝ) (Y : J → Ω → ℝ)
    (a b c p q r : J) (hG : HasGaussianLaw (fun w j => Y j w) P) :
    HasGaussianLaw (fun w (j : (Fin 2) ⊕ J) =>
      Sum.elim (fun i : Fin 2 => if i = 0 then measuredBrightBridge α t Y a b c w
        else measuredBrightBridge α t Y p q r w) (fun j => Y j w) j) P := by
  let : Fintype J := Fintype.ofFinite J
  let L : (J → ℝ) →L[ℝ] ((Fin 2 ⊕ J) → ℝ) :=
    ContinuousLinearMap.pi (Sum.elim
      (fun i : Fin 2 => if i = 0 then brightBridgeLinear α t a b c
        else brightBridgeLinear α t p q r) ContinuousLinearMap.proj)
  have h := hG.map_fun L
  apply h.congr
  filter_upwards with w
  ext j
  rcases j with i|k
  · by_cases hi : i = 0
    · simp only [L, ContinuousLinearMap.pi_apply, Sum.elim_inl, hi, ite_true,
        brightBridgeLinear_apply]
    · simp only [L, ContinuousLinearMap.pi_apply, Sum.elim_inl, hi, ite_false,
        brightBridgeLinear_apply]
  · rfl

/-- Positive exact variance of a genuine three-date bridge innovation. -/
theorem measured_bright_bridge_variance_pos {Ω J : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α T : ℝ} (hα : 0 < α) (hT : 0 < T)
    (t : J → ℝ) (Y : J → Ω → ℝ) (a b c : J) (hY : ∀ j, MemLp (Y j) 2 P)
    (hC : ∀ p q, cov[Y p, Y q; P] = brightOUCovariance α T (t p) (t q))
    (hab : t a < t b) (hbc : t b < t c) :
    0 < Var[measuredBrightBridge α t Y a b c; P] := by
  let U := measuredBrightBridge α t Y a b c
  let p := brightOUDecay α (t a) (t b)
  let q := brightOUDecay α (t b) (t c)
  let Z := Y b-p • Y a
  let W := Y c-q • Y b
  have hU : MemLp U 2 P := measured_bright_bridge_memLp_two α t Y a b c hY
  have hZ : MemLp Z 2 P := (hY b).sub ((hY a).const_smul _)
  have hW : MemLp W 2 P := (hY c).sub ((hY b).const_smul _)
  have hA : cov[U, Y a; P] = 0 :=
    (measured_bright_bridge_covariance α T t Y a b c a hY hC).trans
      (bright_bridge_covariance_before α T hab.le hbc.le le_rfl)
  have hC' : cov[U, Y c; P] = 0 :=
    (measured_bright_bridge_covariance α T t Y a b c c hY hC).trans
      (bright_bridge_covariance_after α T hab.le hbc.le le_rfl)
  have hB : 0 < cov[U, Y b; P] := by
    change 0 < cov[measuredBrightBridge α t Y a b c, Y b; P]
    rw [measured_bright_bridge_covariance α T t Y a b c b hY hC]
    exact bright_bridge_covariance_middle_pos hα hT hab hbc
  have square_gap {x y : ℝ} (hxy : x < y) : 0 < 1-brightOUDecay α x y ^ 2 := by
    unfold brightOUDecay
    have q' : Real.exp (-α * (y-x)) < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hα) (sub_pos.mpr hxy))
    exact sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr (by
      rw [abs_of_pos (Real.exp_pos _)]
      exact q'))
  rw [← covariance_self hU.aemeasurable]
  change 0 < cov[U, (1-q ^ 2) • Z-(q * (1-p ^ 2)) • W; P]
  rw [covariance_sub_right hU (hZ.const_smul _) (hW.const_smul _)]
  simp only [covariance_smul_right]
  unfold Z W
  rw [covariance_sub_right hU (hY b) ((hY a).const_smul _),
    covariance_sub_right hU (hY c) ((hY b).const_smul _)]
  simp only [covariance_smul_right, hA, hC', mul_zero, sub_zero, zero_sub]
  have hp : 0 < 1-p ^ 2 := square_gap hab
  have hq : 0 < 1-q ^ 2 := square_gap hbc
  have hq' : 0 < q := Real.exp_pos _
  have rel : (1-q ^ 2) * cov[U, Y b; P]-q * (1-p ^ 2) * (-(q * cov[U, Y b; P])) =
      (1-q ^ 2) * cov[U, Y b; P] + (q * (1-p ^ 2)) * (q * cov[U, Y b; P]) := by ring
  rw [rel]
  exact add_pos (mul_pos hq hB) (mul_pos (mul_pos hq' hp) (mul_pos hq' hB))

/-- Exact orthogonality of the two real measured bridge probes implies
their independence in the original native joint Gaussian window. -/
theorem actual_bright_bridges_independent {Ω J : Type*} [MeasurableSpace Ω]
    [Finite J] {P : Measure Ω} [IsProbabilityMeasure P] (α T : ℝ)
    (t : J → ℝ) (Y : J → Ω → ℝ) (a b c p q r : J)
    (hG : HasGaussianLaw (fun w j => Y j w) P)
    (hC : ∀ p q, cov[Y p, Y q; P] = brightOUCovariance α T (t p) (t q))
    (hab : t a ≤ t b) (hbc : t b ≤ t c) (hsep : t c ≤ t p)
    (hpq : t p ≤ t q) (hqr : t q ≤ t r) :
    IndepFun (measuredBrightBridge α t Y a b c) (measuredBrightBridge α t Y p q r) P := by
  let : Fintype J := Fintype.ofFinite J
  have h := actual_bright_bridge_augmented_gaussian α t Y a b c p q r hG
  have hPair := h.prodMk (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2))
  have hp' : HasGaussianLaw (fun w => (measuredBrightBridge α t Y a b c w,
      measuredBrightBridge α t Y p q r w)) P := by
    simpa only [Sum.elim_inl, show (1 : Fin 2) ≠ 0 from by decide, ite_false, ite_true] using hPair
  exact hp'.indepFun_of_covariance_eq_zero
    (measured_bright_bridge_pair_orthogonal α T t Y a b c p q r
      (fun j => (hG.eval j).memLp_two) hC hab hbc hsep hpq hqr)

end C173.SpringBridge
