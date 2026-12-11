/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringActualGaussianWindow
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Measured Bridge -/

public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace C173.SpringBridge

/-- A physical OU bridge probe as an actual linear combination of three
observations in the same experiment. No independent replacement random
variable is constructed. -/
@[expose] def measuredBrightBridge {Ω J : Type*} (α : ℝ)
    (t : J → ℝ) (Y : J → Ω → ℝ) (a b c : J) : Ω → ℝ :=
  let p := brightOUDecay α (t a) (t b)
  let q := brightOUDecay α (t b) (t c)
  (1-q ^ 2) • (Y b-p • Y a)-(q * (1-p ^ 2)) • (Y c-q • Y b)

theorem measured_bright_bridge_memLp_two {Ω J : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (α : ℝ) (t : J → ℝ) (Y : J → Ω → ℝ) (a b c : J)
    (hY : ∀ j, MemLp (Y j) 2 P) :
    MemLp (measuredBrightBridge α t Y a b c) 2 P := by
  unfold measuredBrightBridge
  exact (((hY b).sub ((hY a).const_smul _)).const_smul _).sub
    (((hY c).sub ((hY b).const_smul _)).const_smul _)

/-- Exact measured cross-covariance of the true native three-point
probe. Only the authentic finite covariance readback is required. -/
theorem measured_bright_bridge_covariance {Ω J : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (α T : ℝ) (t : J → ℝ)
    (Y : J → Ω → ℝ) (a b c j : J) (hY : ∀ j, MemLp (Y j) 2 P)
    (hC : ∀ p q, cov[Y p, Y q; P] = brightOUCovariance α T (t p) (t q)) :
    cov[measuredBrightBridge α t Y a b c, Y j; P] =
      brightBridgeCovariance α T (t a) (t b) (t c) (t j) := by
  let p := brightOUDecay α (t a) (t b)
  let q := brightOUDecay α (t b) (t c)
  let U := Y b-p • Y a
  let V := Y c-q • Y b
  have hU : MemLp U 2 P := (hY b).sub ((hY a).const_smul _)
  have hV : MemLp V 2 P := (hY c).sub ((hY b).const_smul _)
  change cov[(1-q ^ 2) • U-(q * (1-p ^ 2)) • V, Y j; P] = _
  rw [covariance_sub_left (hU.const_smul _) (hV.const_smul _) (hY j)]
  simp only [covariance_smul_left]
  unfold U V
  rw [covariance_sub_left (hY b) ((hY a).const_smul _) (hY j),
    covariance_sub_left (hY c) ((hY b).const_smul _) (hY j)]
  simp only [covariance_smul_left, hC]
  rfl

/-- Two measured bridge probes with separated triples are uncorrelated.
All six dates remain original physical observations; no mesh
independence or inverse covariance assumption is used. -/
theorem measured_bright_bridge_pair_orthogonal {Ω J : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (α T : ℝ) (t : J → ℝ)
    (Y : J → Ω → ℝ) (a b c p q r : J) (hY : ∀ j, MemLp (Y j) 2 P)
    (hC : ∀ p q, cov[Y p, Y q; P] = brightOUCovariance α T (t p) (t q))
    (hab : t a ≤ t b) (hbc : t b ≤ t c) (hsep : t c ≤ t p)
    (hpq : t p ≤ t q) (hqr : t q ≤ t r) :
    cov[measuredBrightBridge α t Y a b c, measuredBrightBridge α t Y p q r; P] = 0 := by
  let U := measuredBrightBridge α t Y a b c
  let f := brightOUDecay α (t p) (t q)
  let g := brightOUDecay α (t q) (t r)
  let V := Y q-f • Y p
  let Z := Y r-g • Y q
  have hU : MemLp U 2 P := measured_bright_bridge_memLp_two α t Y a b c hY
  have hV : MemLp V 2 P := (hY q).sub ((hY p).const_smul _)
  have hZ : MemLp Z 2 P := (hY r).sub ((hY q).const_smul _)
  have hz (j : J) (hj : t c ≤ t j) : cov[U, Y j; P] = 0 :=
    (measured_bright_bridge_covariance α T t Y a b c j hY hC).trans
      (bright_bridge_covariance_after α T hab hbc hj)
  change cov[U, (1-g ^ 2) • V-(g * (1-f ^ 2)) • Z; P] = 0
  rw [covariance_sub_right hU (hV.const_smul _) (hZ.const_smul _)]
  simp only [covariance_smul_right]
  unfold V Z
  rw [covariance_sub_right hU (hY q) ((hY p).const_smul _),
    covariance_sub_right hU (hY r) ((hY q).const_smul _)]
  simp only [covariance_smul_right, hz p hsep, hz q (hsep.trans hpq),
    hz r ((hsep.trans hpq).trans hqr), mul_zero, sub_zero]

end C173.SpringBridge
