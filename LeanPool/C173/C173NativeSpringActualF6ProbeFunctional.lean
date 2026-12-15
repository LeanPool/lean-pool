/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringActualRawF6HalfProbe
public import LeanPool.C173.C173NativeProfileFourProbeHilbert
public import LeanPool.C173.C173NativeSpringObservedPair
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Actual F6 Probe Functional -/

public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology ProbabilityTheory
namespace C173.SpringBridge
open C173.Pathwise C173.RootDensity C173.Call38 C173.Call47
open C173.StaticEq30 (pairSimpleGraph)
open C173.Call45 (stiffnessShiftSize)

/-- The true observed original negative two-bump witness functional is
strictly positive on the actual raw F6 half word and annihilates both
actual B6 regular root columns. In particular the raw word is not in their
span. This result introduces no nuisance or inverse-chart assumptions. -/
theorem native_spring_actual_raw_F6_probe_functional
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
    let obs : StatePath Site H → Call34.BrightPath H := Call34.observe
    let ν := μ.map obs
    let D := springBridgeWitnessOnObserved ν α a b c p q r
    let F word := nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T word (α, κ, 0)
    ∃ hD : MemLp D 2 ν, ∃ hB : ∀ word, MemLp (F word) 2 ν,
      let L : Lp ℝ 2 ν →L[ℝ] ℝ := -nativeProfileWitnessFunctional hD
      let B word := (hB word).toLp (F word)
      let raw := (1/2 : ℝ) • B [(0, 1, 0), (0, 0, 1), (0, 0, 1)]-
        (3 * nativeProfileDarkSpringSlope α κ T) • B [(1, 0, 0), (0, 0, 1)]
      0 < L raw ∧ L (B [(1, 0, 0)]) = 0 ∧ L (B [(0, 0, 1)]) = 0 ∧
      ¬∃ t u : ℝ, raw = t • B [(1, 0, 0)] + u • B [(0, 0, 1)] := by
  classical
  let Γ := pairSimpleGraph G
  let K := harmonicGraphMatrix Γ α κ
  let μ := P.map (path.stateSegment H)
  let Obs : StatePath Site H → Call34.BrightPath H := Call34.observe
  let ν := μ.map Obs
  let Y (w : Ω) := Obs (path.stateSegment H w)
  let D := springBridgeWitnessOnObserved ν α a b c p q r
  let F₀ := nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T
  let F word := F₀ word (α, κ, 0)
  let A (word : List NativeGraphParams) (θ : NativeGraphParams) (y : Call34.BrightPath H) :=
    if θ ∈ s then F₀ word θ y else 0
  let da : NativeGraphParams := (1, 0, 0)
  let dk : NativeGraphParams := (0, 1, 0)
  let du : NativeGraphParams := (0, 0, 1)
  let δ := 3 * nativeProfileDarkSpringSlope α κ T
  let hκbox := hSegment κ ⟨hkl.le, hkh.le⟩
  have h16 : Fintype.card Site = 16 := by norm_num [Site]
  have hObs : Measurable Obs := (ContinuousMap.continuous_postcomp unweightedReadout).measurable
  have hX := path.stateSegment_aemeasurable (NNReal.coe_pos.mpr hH)
  have hY : AEMeasurable Y P := hObs.comp_aemeasurable hX
  have qeq : ν = P.map Y := hObs.aemeasurable.map_map_of_aemeasurable hX
  have hD : MemLp D 2 ν := by
    dsimp only [D]
    rw [qeq]
    exact actual_original_two_bridge_witness_memLp Γ h16 hα hκ.le hT path hind hH a b c p q r
  have strong := nativeGraphConditionalMixedRootJet_strong_joint Γ hα hκ.le hT hmin hU.le hρ
    hH hsk hsn hBox hNear hMoment path hind
  change ∃ hQ : ∀ word θ, MemLp (A word θ) 2 ν,
    (∀ word, ContinuousOn (fun θ => (hQ word θ).toLp (A word θ)) s) ∧
    (∀ (word : List NativeGraphParams) (e d : NativeGraphParams) (q₀ : Set ℝ),
      Convex ℝ q₀ → (∀ t ∈ q₀, e + t • d ∈ s) → ∀ t ∈ q₀,
      HasDerivWithinAt (fun z : ℝ => (hQ word (e + z • d)).toLp (A word (e + z • d)))
        ((hQ (d::word) (e + t • d)).toLp (A (d::word) (e + t • d))) q₀ t) at strong
  obtain ⟨hQ, _⟩ := strong
  have hB (word : List NativeGraphParams) : MemLp (F word) 2 ν := by
    simpa only [A, F, ite_eq_left hκbox] using hQ word (α, κ, 0)
  let B (word : List NativeGraphParams) := (hB word).toLp (F word)
  let L : Lp ℝ 2 ν →L[ℝ] ℝ := -nativeProfileWitnessFunctional hD
  let raw := (1/2 : ℝ) • B [dk, du, du]-δ • B [da, du]
  let A₀ (y : Call34.BrightPath H) := F [dk, du, du] y/2-δ * F [da, du] y
  have hF (word : List NativeGraphParams) : Measurable (F word) :=
    measurable_nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T word (α, κ, 0)
  have hA₀ : Measurable A₀ := ((hF [dk, du, du]).div_const 2).sub ((hF [da, du]).const_mul δ)
  have readA₀ : (⇑raw) =ᵐ[ν] A₀ := by
    filter_upwards [Lp.coeFn_sub ((1/2 : ℝ) • B [dk, du, du]) (δ • B [da, du]),
      Lp.coeFn_smul (1/2 : ℝ) (B [dk, du, du]), Lp.coeFn_smul δ (B [da, du]),
      (hB [dk, du, du]).coeFn_toLp, (hB [da, du]).coeFn_toLp] with y hy h₁ h₂ h₃ h₄
    change ((1/2 : ℝ) • B [dk, du, du]-δ • B [da, du]) y = A₀ y
    rw [hy]
    change (((1/2 : ℝ) • B [dk, du, du]) : Lp ℝ 2 ν) y - (δ • B [da, du] : Lp ℝ 2 ν) y = _
    rw [h₁, h₂]
    change (1/2 : ℝ) * B [dk, du, du] y-δ * B [da, du] y = _
    change B [dk, du, du] y = F [dk, du, du] y at h₃
    change B [da, du] y = F [da, du] y at h₄
    rw [h₃, h₄]
    dsimp only [A₀]
    ring
  have phys := native_spring_actual_raw_F6_half_probe G hα hκ hT hmin hU hρ hρsmall hH hsk hsn
    hBox hNear hMoment hkl hkh hSegment path hind harmonic hHarmonic quartic
    a b c p q r ha hab hbc hsep hpq hqr hr
  have negI : (∫ y, D y * A₀ y ∂ν) < 0 := by
    dsimp only [D]
    rw [qeq, (actual_spring_bridge_pair_pushforward Y hY α a b c p q r A₀ hA₀).2]
    exact phys.2.2
  have pa : nativeProfileWitnessFunctional hD raw = ∫ y, D y * A₀ y ∂ν := by
    rw [nativeProfile_witness_functional_integral]
    apply integral_congr_ae
    filter_upwards [readA₀] with y e
    rw [e]
  have pos : 0 < L raw := by
    change 0 < -(nativeProfileWitnessFunctional hD raw)
    rw [pa]
    exact neg_pos.mpr negI
  have hReg := actual_observed_bridge_regular_scores_zero Γ h16 hα hκ.le hT path hind hH
    a b c p q r hab.le hbc.le hsep hpq.le hqr.le
  have hReg₁ : (∫ y, D y * nativeProfileTrapScoreOnPath α T y ∂ν) = 0 := by
    dsimp only [D]
    rw [qeq]
    exact hReg.1.2
  have hReg₂ : (∫ y, D y * nativeProfileE1Score α κ T y ∂ν) = 0 := by
    dsimp only [D]
    rw [qeq]
    exact hReg.2.2
  have pairZero (word : List NativeGraphParams) (g : Call34.BrightPath H → ℝ)
      (hg : F word =ᵐ[ν] fun y => (1/2 : ℝ) * g y)
      (hzero : (∫ y, D y * g y ∂ν) = 0) : L (B word) = 0 := by
    change -(nativeProfileWitnessFunctional hD (B word)) = 0
    rw [nativeProfile_witness_functional_integral]
    have e : (∫ y, D y * (B word) y ∂ν) = ∫ y, (1/2 : ℝ) * (D y * g y) ∂ν := by
      apply integral_congr_ae
      filter_upwards [(hB word).coeFn_toLp, hg] with y e₁ e₂
      change B word y = F word y at e₁
      rw [e₁, e₂]
      ring
    rw [e, integral_const_mul, hzero, mul_zero, neg_zero]
  have ha₀ : L (B [da]) = 0 := pairZero [da] _ (nativeProfile_E2_trap_root_word G hα hκ.le
    hT hH path hind) hReg₁
  have hu₀ : L (B [du]) = 0 := pairZero [du] _ (nativeProfile_E1_quartic_root_word G hα
    hκ.le hT hH path hind) hReg₂
  have nonspan : ¬∃ t u : ℝ, raw = t • B [da] + u • B [du] := by
    rintro ⟨t, u, e⟩
    rw [e, map_add, map_smul, map_smul, ha₀, hu₀, smul_zero, smul_zero, add_zero] at pos
    exact (lt_irrefl _) pos
  exact ⟨hD, hB, pos, ha₀, hu₀, nonspan⟩

end C173.SpringBridge
