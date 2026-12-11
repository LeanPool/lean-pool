/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringBridgeKernelSign
public import LeanPool.C173.C173NativeSpringNativePairReadback
public import LeanPool.C173.C173NativeProfileE1LiteralShear
public import LeanPool.C173.C173SpringLocalization
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # C173 Native Spring F6 F7 Interface -/

public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory NNReal

namespace C173.SpringBridge

open C173.Call47 C173.Pathwise C173.RootDensity

/-- The actual Brownian/OU bridge-probe measurement on the original
unweighted observed path, defined by three true evaluations. -/
@[expose] def brightBridgeOnObserved {H : ℝ≥0} (α : ℝ)
    (a b c : Horizon (H : ℝ)) : Call34.BrightPath H → ℝ :=
  measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t y => y t) a b c

/-- The genuine centered-square product on the original observed path.
Its variances are evaluated under the actual supplied observation law. -/
@[expose] def springBridgeWitnessOnObserved {H : ℝ≥0}
    (Q : Measure (Call34.BrightPath H)) (α : ℝ) (a b c p q r : Horizon (H : ℝ)) :
    Call34.BrightPath H → ℝ :=
  let U := brightBridgeOnObserved α a b c
  let V := brightBridgeOnObserved α p q r
  fun y => (U y ^ 2-Var[U;Q]) * (V y ^ 2-Var[V;Q])

/-- Exact F6 nonspan readback from the original-literal E6 identities.
The remaining input is the full physical spring-score binding (and
regular one-slot integrations); finite Gaussian and E6 strict sign
are independent verified ingredients. -/
theorem actual_E6_binding_excludes_native_regular_span {H : ℝ≥0}
    (Q : Measure (Call34.BrightPath H)) {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (a b c p q r : Horizon (H : ℝ))
    (ha : 0 < (a : ℝ)) (hab : (a : ℝ) < b) (hbc : (b : ℝ) < c) (hsep : (c : ℝ) ≤ p)
    (hpq : (p : ℝ) < q) (hqr : (q : ℝ) < r) (hr : (r : ℝ) < H)
    (K : Call34.BrightPath H → ℝ)
    (letW : let W := springBridgeWitnessOnObserved Q α a b c p q r
      Integrable (fun y => W y * nativeProfileTrapScoreOnPath α T y) Q ∧
      Integrable (fun y => W y * nativeProfileE1Score α κ T y) Q)
    (hReg : let W := springBridgeWitnessOnObserved Q α a b c p q r
      (∫ y, W y * nativeProfileTrapScoreOnPath α T y ∂Q) = 0 ∧
      (∫ y, W y * nativeProfileE1Score α κ T y ∂Q) = 0)
    (hE6 : let W := springBridgeWitnessOnObserved Q α a b c p q r
      let h₁ := brightBridgeCovariance α T a b c
      let h₂ := brightBridgeCovariance α T p q r
      let ν := (volume : Measure (ℝ × ℝ)).restrict (Icc 0 (H : ℝ) ×ˢ Icc 0 (H : ℝ))
      (∫ y, W y * K y ∂Q) =
        (18 / (16 : ℝ) ^ 4) * (∫ z : ℝ × ℝ, h₁ z.1 ^ 2 * h₂ z.2 ^ 2 *
          deriv (C173.SpringProfile.twoTimeKernel α |z.1 - z.2|) κ ∂ν)) :
    ¬∃ s t : ℝ, K =ᵐ[Q] fun y =>
      s * nativeProfileTrapScoreOnPath α T y + t * nativeProfileE1Score α κ T y := by
  let W := springBridgeWitnessOnObserved Q α a b c p q r
  have hNeg : (∫ y, W y * K y ∂Q) < 0 := hE6.trans_lt
    (actual_bright_bridge_spring_integral_neg hα hT hκ ha hab hbc hsep hpq hqr hr)
  rintro ⟨s, t, h⟩
  have he : (∫ y, W y * K y ∂Q) =
      ∫ y, s * (W y * nativeProfileTrapScoreOnPath α T y) + t * (W y * nativeProfileE1Score
        α κ T y) ∂Q := by
    apply integral_congr_ae
    filter_upwards [h] with y hy
    rw [hy]
    ring
  have hSum : (∫ y, s * (W y * nativeProfileTrapScoreOnPath α T y)+
      t * (W y * nativeProfileE1Score α κ T y) ∂Q) =
        (∫ y, s * (W y * nativeProfileTrapScoreOnPath α T y) ∂Q)+
        ∫ y, t * (W y * nativeProfileE1Score α κ T y) ∂Q :=
    integral_add (letW.1.const_mul s) (letW.2.const_mul t)
  rw [he, hSum, integral_const_mul, integral_const_mul, hReg.1, hReg.2, mul_zero, mul_zero,
    add_zero] at hNeg
  exact (lt_irrefl _) hNeg

/-- The exact half-coefficient modulo the original two-dimensional
regular span gives a strictly positive scalar spring anchor when tested
against the *negative* physical bridge witness. This is projection-free. -/
theorem actual_F6_half_coefficient_probe_positive {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (W K Sα Sg D : Ω → ℝ)
    (hK : Integrable (fun y => W y * K y) Q)
    (ha : Integrable (fun y => W y * Sα y) Q) (hg : Integrable (fun y => W y * Sg y) Q)
    (hpair : (∫ y, W y * K y ∂Q) < 0)
    (hA : (∫ y, W y * Sα y ∂Q) = 0) (hG : (∫ y, W y * Sg y ∂Q) = 0)
    (hHalf : ∃ a g : ℝ, (fun y => 2 * D y) =ᵐ[Q] fun y => K y + a * Sα y + g * Sg y) :
    0 < ∫ y, -W y * D y ∂Q := by
  obtain ⟨a, g, he⟩ := hHalf
  have e : (∫ y, 2 * (W y * D y) ∂Q) =
      ∫ y, (W y * K y) + a * (W y * Sα y) + g * (W y * Sg y) ∂Q := by
    apply integral_congr_ae
    filter_upwards [he] with y hy
    calc
      2 * (W y * D y) = W y * (2 * D y) := by ring
      _ = _ := by rw [hy]; ring
  have hSum : (∫ y, (W y * K y) + a * (W y * Sα y) + g * (W y * Sg y) ∂Q) =
      (∫ y, (W y * K y) + a * (W y * Sα y) ∂Q)+∫ y, g * (W y * Sg y) ∂Q :=
    integral_add (hK.add (ha.const_mul a)) (hg.const_mul g)
  have hSum' : (∫ y, (W y * K y) + a * (W y * Sα y) ∂Q) =
      (∫ y, W y * K y ∂Q)+∫ y, a * (W y * Sα y) ∂Q :=
    integral_add hK (ha.const_mul a)
  rw [integral_const_mul, hSum, hSum', integral_const_mul, integral_const_mul,
    hA, hG, mul_zero, mul_zero, add_zero, add_zero] at e
  simp_rw [neg_mul, integral_neg]
  linarith only [e, hpair]

/-- The original absolute F7 secant on a fixed box follows for the
actual scalar pairing from a positive anchor of the continuous scaled
spring derivative. The true quadratic factor and coefficient are
separate physical inputs, not inferred from continuity. -/
theorem actual_F7_probe_secant_from_scaled_anchor
    (F D : ℝ → ℝ → ℝ) {κ : ℝ}
    (hcont : ContinuousAt (fun p : ℝ × ℝ => D p.1 p.2) (0, κ))
    (hPos : 0 < D 0 κ)
    (hJet : ∀ g k : ℝ, 0 ≤ g → HasDerivAt (F g) (g ^ 2 * D g k) k) :
    ∃ ε > 0, ∃ c > 0, ∀ g ∈ Icc 0 ε, ∀ k ∈ Icc (κ-ε) (κ + ε),
      c * g ^ 2*|k-κ| ≤ |F g k-F g κ| := by
  let c := D 0 κ / 2
  have hc : 0 < c := half_pos hPos
  have hE : ∀ᶠ p in 𝓝 ((0 : ℝ), κ), c < D p.1 p.2 :=
    hcont.eventually (Ioi_mem_nhds (half_lt_self hPos))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff_ball.mp hE
  let ε := δ/2
  have hε : 0 < ε := half_pos hδ
  refine ⟨ε, hε, c, hc, ?_⟩
  intro g hg k hk
  have hG₁ : ContinuousOn (F g) (Icc (κ-ε) (κ + ε)) :=
    fun x _ => (hJet g x hg.1).continuousAt.continuousWithinAt
  have hG₂ : DifferentiableOn ℝ (F g) (Ioo (κ-ε) (κ + ε)) :=
    fun x _ => (hJet g x hg.1).differentiableAt.differentiableWithinAt
  have hSlope : ∀ x ∈ Ioo (κ-ε) (κ + ε), c * g ^ 2 ≤ deriv (F g) x := by
    intro x hx
    have hball : (g, x) ∈ Metric.ball ((0 : ℝ), κ) δ := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hg.1]
      apply max_lt
      · exact hg.2.trans_lt (half_lt_self hδ)
      · apply (abs_lt.mpr _)
        constructor <;> linarith [hx.1, hx.2, show ε = δ/2 from rfl]
    rw [(hJet g x hg.1).deriv, mul_comm c]
    exact mul_le_mul_of_nonneg_left (hδ' _ hball).le (sq_nonneg _)
  exact C173.SpringProfile.probe_secant hG₁ hG₂ hSlope
    ⟨sub_le_self _ hε.le, le_add_of_nonneg_right hε.le⟩ hk

end C173.SpringBridge
