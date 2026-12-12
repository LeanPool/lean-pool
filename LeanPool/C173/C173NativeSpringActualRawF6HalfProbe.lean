/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringPairedB6WordIntegrable
public import LeanPool.C173.C173NativeSpringActualPairedMixedRoot
public import LeanPool.C173.C173NativeSpringPairedFixedKQuarticSecond
public import LeanPool.C173.C173NativeSpringScalarHalfWord
public import LeanPool.C173.C173NativeSpringF6F7Interface
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Actual Raw F6 Half Probe -/

public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology ProbabilityTheory
namespace C173.SpringBridge
open C173.Pathwise C173.RootDensity C173.Call38 C173.Call47
open C173.StaticEq30 (pairSimpleGraph)
open C173.Call45 (stiffnessShiftSize)

/-- The fixed two-bump probe of the exact native raw F6 half word.
The right side is half the physically signed E6 integral, and is strictly
negative for two nondegenerate disjoint ordered actual bridge windows.
No reduced-coordinate corrections or F7 claim is included. -/
theorem native_spring_actual_raw_F6_half_probe
    {Ω Ω' Ω'' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {P : Measure Ω} {P' : Measure Ω'} {P'' : Measure Ω''}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] [IsProbabilityMeasure P'']
    (G : PairGraph) {α κ T amin U ρ klo khi : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hT : 0 < T)
    (hmin : 0 < amin) (hU : 0 < U) (hρ : 0 ≤ ρ) (hρsmall : ρ < α / 4)
    {H : ℝ≥0} (hH : 0 < H) {s : Set NativeGraphParams}
    (hsk : IsCompact s) (hsn : s.Nonempty)
    (hBox : ∀ θ ∈ s, amin ≤ θ.1 ∧ 0 ≤ θ.2.1 ∧ 0 ≤ θ.2.2 ∧ θ.2.2 ≤ U)
    (hNear : ∀ θ ∈ s, stiffnessShiftSize (harmonicGraphMatrix (pairSimpleGraph G) α κ)
      (harmonicGraphMatrix (pairSimpleGraph G) θ.1 θ.2.1) ≤ ρ)
    (hMoment : 2 * (((ρ + 2 * absEntries (harmonicGraphMatrix (pairSimpleGraph G) α κ) * ρ +
      ρ ^ 2) / (4 * T)) *
      ((H : ℝ) + 2)) < α / (2 * T))
    (hkl : klo < κ) (hkh : κ < khi)
    (hSegment : ∀ k ∈ Icc klo khi, (α, k, 0) ∈ s)
    (path : GibbsQuarticPath P (harmonicGraphMatrix (pairSimpleGraph G) α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent)
    (harmonic : ∀ (k : ℝ), 0 ≤ k →
      GibbsQuarticPath P' (harmonicGraphMatrix (pairSimpleGraph G) α k) 0 0 T)
    (hHarmonic : ∀ (k : ℝ) (hk : 0 ≤ k), (harmonic k hk).InitialNoiseIndependent)
    (quartic : ∀ (k u : ℝ), 0 ≤ k → 0 ≤ u →
      GibbsQuarticPath P'' (harmonicGraphMatrix (pairSimpleGraph G) α k) (fun _ ↦ u) 0 T)
    (a b c p q r : Horizon (H : ℝ))
    (ha : 0 < (a : ℝ)) (hab : (a : ℝ) < b) (hbc : (b : ℝ) < c) (hsep : (c : ℝ) ≤ p)
    (hpq : (p : ℝ) < q) (hqr : (q : ℝ) < r) (hr : (r : ℝ) < H) :
    let Γ := pairSimpleGraph G
    let K := harmonicGraphMatrix Γ α κ
    let μ := P.map (path.stateSegment H)
    let Y (w : Ω) := Call34.observe (path.stateSegment H w)
    let Up := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) a b c
    let Vp := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) p q r
    let W (w : Ω) := (Up w ^ 2-Var[Up;P]) * (Vp w ^ 2-Var[Vp;P])
    let F word := nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T word (α, κ, 0)
    let A (y : Call34.BrightPath H) :=
      F [(0, 1, 0), (0, 0, 1), (0, 0, 1)] y/2-
        (3 * nativeProfileDarkSpringSlope α κ T) * F [(1, 0, 0), (0, 0, 1)] y
    Integrable (fun w => W w * A (Y w)) P ∧
      (∫ w, W w * A (Y w) ∂P) =
        (1/2 : ℝ) * ((18/(16 : ℝ) ^ 4) * (∫ z : ℝ × ℝ,
          (brightBridgeCovariance α T a b c z.1) ^ 2 * (brightBridgeCovariance α T p q r z.2) ^ 2*
          deriv (C173.SpringProfile.twoTimeKernel α |z.1-z.2|) κ ∂physicalSpringTimeSquare H)) ∧
      (∫ w, W w * A (Y w) ∂P) < 0 := by
  let Γ := pairSimpleGraph G
  let K := harmonicGraphMatrix Γ α κ
  let μ := P.map (path.stateSegment H)
  let Y (w : Ω) := Call34.observe (path.stateSegment H w)
  let Up := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) a b c
  let Vp := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) p q r
  let W (w : Ω) := (Up w ^ 2-Var[Up;P]) * (Vp w ^ 2-Var[Vp;P])
  let F word k := nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T word (α, k, 0)
  let da : NativeGraphParams := (1, 0, 0)
  let dk : NativeGraphParams := (0, 1, 0)
  let du : NativeGraphParams := (0, 0, 1)
  let δ := 3 * nativeProfileDarkSpringSlope α κ T
  let S (w : Ω) := nativeProfileE1Score α κ T (Y w)
  let B (w : Ω) := nativeProfileTrapScoreOnPath α T (Y w)
  let A (y : Call34.BrightPath H) := F [dk, du, du] κ y/2-δ * F [da, du] κ y
  let x (k : ℝ) := ∫ w, W w * F [du, du] k (Y w) ∂P
  let x₀ := ∫ w, W w * F [dk, du, du] κ (Y w) ∂P
  let x₁ := ∫ w, W w * F [da, du] κ (Y w) ∂P
  let u₀ := ∫ w, W w * (S w * S w) ∂P
  let u₁ := ∫ w, W w * (S w * B w) ∂P
  let u₂ := ∫ w, W w * (B w * B w) ∂P
  let I (k : ℝ) := (18/(16 : ℝ) ^ 4) * (∫ z : ℝ × ℝ,
      (brightBridgeCovariance α T a b c z.1) ^ 2 * (brightBridgeCovariance α T p q r z.2) ^ 2*
      C173.SpringProfile.twoTimeKernel α |z.1-z.2| k ∂physicalSpringTimeSquare H)
  let J := (18/(16 : ℝ) ^ 4) * (∫ z : ℝ × ℝ,
      (brightBridgeCovariance α T a b c z.1) ^ 2 * (brightBridgeCovariance α T p q r z.2) ^ 2*
      deriv (C173.SpringProfile.twoTimeKernel α |z.1-z.2|) κ ∂physicalSpringTimeSquare H)
  let ε (k : ℝ) := 3 * (nativeProfileDarkVariance α k T-nativeProfileDarkVariance α κ T)
  have h16 : Fintype.card Site = 16 := by norm_num [Site]
  have dx : HasDerivAt x x₀ κ :=
    native_spring_actual_paired_quartic_second_word_derivative Γ h16 hα hκ.le hT hmin hU.le hρ
      hH hsk hsn hBox hNear hMoment hkl hkh hSegment path hind a b c p q r
  have mix := native_spring_actual_paired_trap_quartic_root_word G hα hκ.le hT path hind hH
    a b c p q r hab.le hbc.le hsep hpq.le hqr.le
  have hm : x₁ = u₁/4 := mix.2
  have hEq : x =ᶠ[𝓝 κ] (fun k => I k + (u₀ + 2 * ε k * u₁ + (ε k) ^ 2 * u₂)/4) := by
    filter_upwards [Icc_mem_nhds hkl hkh] with k hk
    have hs := hSegment k hk
    have hk₀ : 0 ≤ k := (hBox (α, k, 0) hs).2.1
    exact (native_spring_actual_paired_fixed_k_quartic_second_word G hα hκ.le hk₀ hT hU hρ hρsmall
      (hNear (α, k, 0) hs) hH hMoment path (harmonic k hk₀) hind (hHarmonic k hk₀)
      (fun u hu => quartic k u hk₀ hu) a b c p q r hab.le hbc.le hsep hpq.le hqr.le).2
  have exactScalar : x₀/2-δ * x₁ = (1/2 : ℝ) * J :=
    native_spring_two_bump_scalar_half_word hα hκ x x₀ x₁ u₀ u₁ u₂ dx hm hEq
  let R (w : Ω) := W w * F [dk, du, du] κ (Y w)
  let M (w : Ω) := W w * F [da, du] κ (Y w)
  have iR : Integrable R P := native_spring_actual_paired_B6_word_integrable
    Γ h16 hα hκ.le hT hmin hU.le hρ hH hsk hsn hBox hNear hMoment path hind
    a b c p q r [dk, du, du] (α, κ, 0) (hSegment κ ⟨hkl.le, hkh.le⟩)
  have iM : Integrable M P := mix.1
  have i₁ : Integrable (fun w => R w/2) P := iR.div_const 2
  have i₂ : Integrable (fun w => δ * M w) P := iM.const_mul δ
  have i₃ : Integrable (fun w => R w/2-δ * M w) P := i₁.sub i₂
  have pe (w : Ω) : W w * A (Y w) = R w/2-δ * M w := by dsimp only [A, R, M]; ring
  have read : (∫ w, W w * A (Y w) ∂P) = (1/2 : ℝ) * J := by
    rw [integral_congr_ae (Eventually.of_forall pe), integral_sub i₁ i₂, integral_div,
      integral_const_mul]
    exact exactScalar
  have signJ : J < 0 := actual_bright_bridge_spring_integral_neg hα hT hκ.le
    ha hab hbc hsep hpq hqr hr
  refine ⟨i₃.congr (Eventually.of_forall fun w => (pe w).symm), read, ?_⟩
  rw [read]
  exact mul_neg_of_pos_of_neg (by norm_num) signJ

end C173.SpringBridge
