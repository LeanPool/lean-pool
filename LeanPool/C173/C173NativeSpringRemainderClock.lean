/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringTwoSlotRemainder
public import LeanPool.C173.C173NativeSpringActualFubiniMoments
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Remainder Clock -/

public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace C173.SpringBridge

open C173.Pathwise C173.RootDensity

/-- The actual centered bridge witness annihilates the integrated
two-clock remainder when it has bidegree (1,1), or when the first
clock is seated outside both bridge supports (e.g. either original
endpoint Dirac). The arbitrary bounded scalar kernel retains its actual
original weights, and the pairing's absolute integrability is checked. -/
theorem actual_original_spring_remainder_clock_zero
    {Ω ι S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (a b c p q r : Horizon (H : ℝ))
    (hab : (a : ℝ) ≤ b) (hbc : (b : ℝ) ≤ c) (hsep : (c : ℝ) ≤ p)
    (hpq : (p : ℝ) ≤ q) (hqr : (q : ℝ) ≤ r)
    {ν : Measure S} [IsFiniteMeasure ν] (t₁ t₂ : S → Horizon (H : ℝ))
    (ht₁ : Measurable t₁) (ht₂ : Measurable t₂) (m n : ℕ)
    (K : S → ℝ) (hK : Measurable K) (M : ℝ) (hM : ∀ᵐ s ∂ν, ‖K s‖ ≤ M)
    (hZ : ∀ᵐ s ∂ν, (m = 1 ∧ n = 1) ∨
      (brightBridgeCovariance α T a b c (t₁ s) = 0 ∧
        brightBridgeCovariance α T p q r (t₁ s) = 0)) :
    let Y (t : Horizon (H : ℝ)) (w : Ω) := Call34.observe (path.stateSegment H w) t
    let U := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) Y a b c
    let V := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) Y p q r
    let W (w : Ω) := (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P])
    let F (w : Ω) := W w*∫ s, Y (t₁ s) w ^ m * Y (t₂ s) w ^ n * K s ∂ν
    Integrable F P ∧ (∫ w, F w ∂P) = 0 := by
  let Y (t : Horizon (H : ℝ)) (w : Ω) := Call34.observe (path.stateSegment H w) t
  let U := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) Y a b c
  let V := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) Y p q r
  let W (w : Ω) := (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P])
  let F (w : Ω) := W w*∫ s, Y (t₁ s) w ^ m * Y (t₂ s) w ^ n * K s ∂ν
  let D (z : Ω × S) := (W z.1 * (Y (t₁ z.2) z.1 ^ m * Y (t₂ z.2) z.1 ^ n)) * K z.2
  have raw := actual_bright_bridge_joint_monomial_integrable G h16 hα hκ hT path hind hH
    a b c p q r (ν := ν) t₁ t₂ ht₁ ht₂ m n
  have hD : Integrable D (P.prod ν) :=
    raw.mul_bdd (hK.comp measurable_snd).aestronglyMeasurable
      ((Measure.quasiMeasurePreserving_snd (μ := P)).ae hM)
  have hEq (w : Ω) : F w = ∫ s, D (w, s) ∂ν := by
    dsimp only [F]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with s
    exact (mul_assoc _ _ _).symm
  have hI : Integrable (fun w => ∫ s, D (w, s) ∂ν) P := hD.integral_prod_left
  change Integrable F P ∧ (∫ w, F w ∂P) = 0
  refine ⟨hI.congr (Filter.Eventually.of_forall fun w => (hEq w).symm), ?_⟩
  calc
    _ = ∫ w, ∫ s, D (w, s) ∂ν ∂P := integral_congr_ae (Filter.Eventually.of_forall hEq)
    _ = ∫ s, ∫ w, D (w, s) ∂P ∂ν := integral_integral_swap hD
    _ = 0 := by
      have E : (fun s => ∫ w, D (w, s) ∂P) =ᵐ[ν] fun _ => 0 := by
        filter_upwards [hZ] with s hs
        have e := actual_original_harmonic_bridge_two_time_remainders G h16 hα hκ hT
          path hind hH a b c p q r (t₁ s) (t₂ s) hab hbc hsep hpq hqr
        dsimp only [D]
        rw [integral_mul_const]
        rcases hs with ⟨hm, hn⟩|⟨h₁, h₂⟩
        · rw [hm, hn]
          simp only [pow_one]
          rw [show (∫ w, W w * (Y (t₁ s) w * Y (t₂ s) w) ∂P) = 0 from e.1, zero_mul]
        · rw [show (∫ w, W w * (Y (t₁ s) w ^ m * Y (t₂ s) w ^ n) ∂P) = 0 from e.2 h₁ h₂ m n,
            zero_mul]
      exact (integral_congr_ae E).trans (integral_zero _ _)

end C173.SpringBridge
