/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringMeasuredWick
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Native Pair Readback -/

public section
noncomputable section
open Set Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

namespace C173.SpringBridge

/-- Centered expectation of the actual measured three-date bridge row.
No independent Gaussian random variable has been inserted. -/
theorem measured_bright_bridge_mean_zero
    {Ω J : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (α : ℝ) (t : J → ℝ) (Y : J → Ω → ℝ) (a b c : J)
    (hLp : ∀ j, Integrable (Y j) P) (h0 : ∀ j, (∫ w, Y j w ∂P) = 0) :
    (∫ w, measuredBrightBridge α t Y a b c w ∂P) = 0 := by
  let p := brightOUDecay α (t a) (t b)
  let q := brightOUDecay α (t b) (t c)
  let U := Y b-p • Y a
  let V := Y c-q • Y b
  have hU : Integrable U P := (hLp b).sub ((hLp a).const_mul _)
  have hV : Integrable V P := (hLp c).sub ((hLp b).const_mul _)
  have eU : (∫ w, U w ∂P) = 0 := by
    change (∫ w, (Y b-p • Y a) w ∂P) = _
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_sub (hLp b) ((hLp a).const_mul p), integral_const_mul]
    rw [h0, h0, mul_zero, sub_zero]
  have eV : (∫ w, V w ∂P) = 0 := by
    change (∫ w, (Y c-q • Y b) w ∂P) = _
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_sub (hLp c) ((hLp b).const_mul q), integral_const_mul]
    rw [h0, h0, mul_zero, sub_zero]
  change (∫ w, ((1-q ^ 2) • U-(q * (1-p ^ 2)) • V) w ∂P) = _
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [integral_sub (hU.const_mul _) (hV.const_mul _), integral_const_mul, integral_const_mul,
    eU, eV, mul_zero, mul_zero, sub_zero]

/-- Two genuinely measured OU bridge probes and two original physical
observations have exactly the centered Wick contraction used by (E6),
with the two allocations kept distinct. Covariance and centering are
the accepted native finite observation readbacks. -/
theorem actual_physical_bright_bridge_pair_readback {Ω J : Type*} [MeasurableSpace Ω]
    [Finite J] {P : Measure Ω} [IsProbabilityMeasure P]
    (α T : ℝ) (t : J → ℝ) (Y : J → Ω → ℝ)
    (a b c p q r s v : J)
    (hG : HasGaussianLaw (fun w j => Y j w) P)
    (hC : ∀ i j, cov[Y i, Y j; P] = brightOUCovariance α T (t i) (t j))
    (h0 : ∀ j, (∫ w, Y j w ∂P) = 0)
    (hab : t a ≤ t b) (hbc : t b ≤ t c) (hsep : t c ≤ t p)
    (hpq : t p ≤ t q) (hqr : t q ≤ t r) :
    let U := measuredBrightBridge α t Y a b c
    let V := measuredBrightBridge α t Y p q r
    let B₁ := brightBridgeCovariance α T (t a) (t b) (t c)
    let B₂ := brightBridgeCovariance α T (t p) (t q) (t r)
    (∫ w, (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P]) * (Y s w) ^ 2 * (Y v w) ^ 2 ∂P) =
      4 * ((B₁ (t s)) ^ 2 * (B₂ (t v)) ^ 2 + (B₁ (t v)) ^ 2 * (B₂ (t s)) ^ 2) := by
  let : Fintype J := Fintype.ofFinite J
  let U := measuredBrightBridge α t Y a b c
  let V := measuredBrightBridge α t Y p q r
  let B₁ := brightBridgeCovariance α T (t a) (t b) (t c)
  let B₂ := brightBridgeCovariance α T (t p) (t q) (t r)
  let D (w : Ω) : SpringWickLabel → ℝ
    | .u => U w
    | .v => V w
    | .s => Y s w
    | .t => Y v w
  let X (w : Ω) := WithLp.toLp 2 (D w)
  let L : ((Fin 2 ⊕ J) → ℝ) →L[ℝ] (SpringWickLabel → ℝ) :=
    ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj (match j with
      | .u => Sum.inl 0 | .v => Sum.inl 1 | .s => Sum.inr s | .t => Sum.inr v))
  have hY₂ (j : J) : MemLp (Y j) 2 P := (hG.eval j).memLp_two
  have hYi (j : J) : Integrable (Y j) P := (hG.eval j).integrable
  have hD : HasGaussianLaw D P := by
    have H := (actual_bright_bridge_augmented_gaussian α t Y a b c p q r hG).map_fun L
    apply H.congr
    filter_upwards with w
    ext j
    cases j <;> simp [D, L, ContinuousLinearMap.pi_apply, U, V]
  have hX : HasGaussianLaw X P :=
    hD.map_equiv_fun (PiLp.continuousLinearEquiv 2 ℝ (fun _ : SpringWickLabel => ℝ)).symm
  have mean : ∀ j, (∫ w, X w j ∂P) = 0 := by
    intro j
    change (∫ w, D w j ∂P) = 0
    cases j
    · exact measured_bright_bridge_mean_zero α t Y a b c hYi h0
    · exact measured_bright_bridge_mean_zero α t Y p q r hYi h0
    · exact h0 s
    · exact h0 v
  obtain ⟨hPSD, hLaw⟩ := actual_centered_gaussian_covariance_seat X hX mean
  have hU (j : J) : cov[U, Y j; P] = B₁ (t j) :=
    measured_bright_bridge_covariance α T t Y a b c j hY₂ hC
  have hV (j : J) : cov[V, Y j; P] = B₂ (t j) :=
    measured_bright_bridge_covariance α T t Y p q r j hY₂ hC
  have hUV : cov[U, V; P] = 0 :=
    measured_bright_bridge_pair_orthogonal α T t Y a b c p q r hY₂ hC hab hbc hsep hpq hqr
  have hUU : cov[U, U; P] = Var[U;P] :=
    covariance_self (measured_bright_bridge_memLp_two α t Y a b c hY₂).aemeasurable
  have hVV : cov[V, V; P] = Var[V;P] :=
    covariance_self (measured_bright_bridge_memLp_two α t Y p q r hY₂).aemeasurable
  have Eq : (Matrix.of (fun i j : SpringWickLabel => cov[fun w => X w i, fun w => X w j; P])) =
      Matrix.of (springPairCovariance (Var[U;P]) (Var[V;P]) (cov[Y s, Y s;P])
        (cov[Y s, Y v;P]) (cov[Y v, Y v;P]) (B₁ (t s)) (B₁ (t v)) (B₂ (t s)) (B₂ (t v))) := by
    ext i j
    cases i <;> cases j <;> simp only [Matrix.of_apply, springPairCovariance, X, D]
    all_goals first
      | exact hUU
      | exact hVV
      | exact hUV
      | exact hU _
      | exact hV _
      | exact (covariance_comm _ _).trans hUV
      | exact (covariance_comm _ _).trans (hU _)
      | exact (covariance_comm _ _).trans (hV _)
      | exact covariance_comm _ _
  rw [Eq] at hPSD hLaw
  have hD₀ : B₁ (t s) * B₂ (t s) = 0 :=
    bright_bridge_covariance_disjoint α T hab hbc hsep hpq hqr (t s)
  exact actual_spring_two_bridge_square_pair _ _ _ _ _ _ _ _ _ hPSD hLaw hD₀

end C173.SpringBridge
