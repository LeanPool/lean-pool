/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileFourQ4Nonzero
public import LeanPool.C173.C173NativeProfileFourKQuarticSecondZero
public import LeanPool.C173.C173NativeProfileFourMixedRootZero
public import LeanPool.C173.C173NativeSpringWordOrder
public import LeanPool.C173.C173NativeCoordinateRectangle
public import LeanPool.C173.C173NativeProfileDarkSpringTaylor
import LeanPool.C173.C173StaticEq30ScalarKernel
import Mathlib.Tactic.NormNum

/-! # Exact original Appendix F10 four-probe nonspan -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
namespace C173.Call47
open Pathwise RootDensity Hierarchy RookPath C173.SpringBridge
open Call38 (Site pairStiffness)
open C173.StaticEq30 (pairSimpleGraph pairStiffness_eq_harmonicGraphMatrix)
open Call45 (stiffnessShiftSize)

private theorem f10_pair_stiffness_graph
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hT : 0 < T)
    {H : ℝ≥0} (hH : 0 < H) :
    ∀ (R : GibbsQuarticPath P (harmonicGraphMatrix (pairSimpleGraph .rook) α κ) 0 0 T)
      (S : GibbsQuarticPath Q (harmonicGraphMatrix (pairSimpleGraph .shrikhande) α κ) 0 0 T),
      R.InitialNoiseIndependent → S.InitialNoiseIndependent →
      let ν := homogeneousObservedLaw (H := H) R
      ∃ (a b c : Fin 4 → Horizon (H : ℝ)),
        (∀ i, 0 < (a i : ℝ) ∧ (a i : ℝ) < b i ∧ (b i : ℝ) < c i ∧ (c i : ℝ) < H) ∧
        (∀ i j, i < j → (c i : ℝ) < a j) ∧
        let W := nativeProfileFourBridgeProbe α a b c
        MemLp W 2 ν ∧ (∫ y, W y ∂ν) = 0 ∧ (∫ y, W y * nativePathFourth (H := H) R S y ∂ν) ≠ 0 := by
  rw [← pairStiffness_eq_harmonicGraphMatrix .rook α κ, ←
    pairStiffness_eq_harmonicGraphMatrix .shrikhande α κ]
  exact fun R S hR hS ↦ nativeProfile_actual_q4_four_probe_nonzero hα hκ hT R S hR hS hH

/-- On the original common observed law the same four physical probes
simultaneously kill both regular columns and the printed sheared K,
while detecting the original q4. The strong B6 L² versions can be any
representatives of the exact original chart words. -/
theorem nativeProfile_actual_F10_nonspan
    {ΩR ΩS Ωh Ωu : Type}
    [MeasurableSpace ΩR] [MeasurableSpace ΩS] [MeasurableSpace Ωh] [MeasurableSpace Ωu]
    {P : Measure ΩR} {Q : Measure ΩS} {L : Measure Ωh} {Q' : Measure Ωu}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure L]
      [IsProbabilityMeasure Q']
    {α κ T amin U ρ : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hT : 0 < T) (hmin : 0 < amin)
    (hU : 0 < U) (hρ : 0 ≤ ρ) (hρsmall : ρ < α / 4)
    {H : ℝ≥0} (hH : 0 < H) {alo ahi klo khi : ℝ}
    (hal : alo < α) (hah : α < ahi) (hkl : klo < κ) (hkh : κ < khi)
    (hBox : ∀ θ ∈ nativeGraphRectangle (alo, klo, 0) (ahi, khi, U),
      amin ≤ θ.1 ∧ 0 ≤ θ.2.1 ∧ 0 ≤ θ.2.2 ∧ θ.2.2 ≤ U)
    (hNear : ∀ θ ∈ nativeGraphRectangle (alo, klo, 0) (ahi, khi, U),
      stiffnessShiftSize (harmonicGraphMatrix (pairSimpleGraph .shrikhande) α κ)
        (harmonicGraphMatrix (pairSimpleGraph .shrikhande) θ.1 θ.2.1) ≤ ρ)
    (hMoment : 2 * (((ρ + 2 * absEntries (harmonicGraphMatrix (pairSimpleGraph .shrikhande)
      α κ) * ρ + ρ ^ 2) / (4 * T)) *
      ((H : ℝ) + 2)) < α / (2 * T))
    (R : GibbsQuarticPath P (harmonicGraphMatrix (pairSimpleGraph .rook) α κ) 0 0 T)
    (S : GibbsQuarticPath Q (harmonicGraphMatrix (pairSimpleGraph .shrikhande) α κ) 0 0 T)
    (hR : R.InitialNoiseIndependent) (hS : S.InitialNoiseIndependent)
    (harmonic : ∀ k : ℝ, 0 ≤ k →
      GibbsQuarticPath L (harmonicGraphMatrix (pairSimpleGraph .shrikhande) α k) 0 0 T)
    (hh : ∀ k hk, (harmonic k hk).InitialNoiseIndependent)
    (quartic : ∀ k u : ℝ, 0 ≤ k → 0 ≤ u →
      GibbsQuarticPath Q' (harmonicGraphMatrix (pairSimpleGraph .shrikhande) α k) (fun _ ↦ u) 0 T) :
    let Γ := pairSimpleGraph .shrikhande
    let K := harmonicGraphMatrix Γ α κ
    let s := nativeGraphRectangle (alo, klo, 0) (ahi, khi, U)
    let μ := Q.map (S.stateSegment H)
    let ν := homogeneousObservedLaw (H := H) S
    let q₄ := nativePathFourth (H := H) R S
    let J (w : List NativeGraphParams) (θ : NativeGraphParams) (y : Call34.BrightPath H) : ℝ := by
      classical
      exact if θ ∈ s then nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T w θ y else 0
    ∀ (hJ : ∀ w θ, MemLp (J w θ) 2 ν) (hq : MemLp q₄ 2 ν),
      let b : NativeGraphParams := (α, κ, 0)
      let B w θ := (hJ w θ).toLp (J w θ)
      let A := B [nativeGraphBasis 0] b
      let U₀ := B [nativeGraphBasis 2] b
      let Kᵣ := (1/2 : ℝ) • B [nativeGraphBasis 2, nativeGraphBasis 2, nativeGraphBasis 1] b -
        (3 * nativeProfileDarkSpringSlope α κ T) • B [nativeGraphBasis 2, nativeGraphBasis 0] b
      ∃ L : Lp ℝ 2 ν →L[ℝ] ℝ, L A = 0 ∧ L U₀ = 0 ∧ L Kᵣ = 0 ∧ L ((1/2 : ℝ) • hq.toLp q₄) ≠ 0 := by
  classical
  let Γ := pairSimpleGraph .shrikhande
  let K := harmonicGraphMatrix Γ α κ
  let s := nativeGraphRectangle (alo, klo, 0) (ahi, khi, U)
  let μ := Q.map (S.stateSegment H)
  let ν := homogeneousObservedLaw (H := H) S
  let q₄ := nativePathFourth (H := H) R S
  let x : NativeGraphParams := (α, κ, 0)
  let J (w : List NativeGraphParams) (θ : NativeGraphParams) (y : Call34.BrightPath H) : ℝ :=
    if θ ∈ s then nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T w θ y else 0
  dsimp only
  intro hJ hq
  let B w θ := (hJ w θ).toLp (J w θ)
  let da : NativeGraphParams := (1, 0, 0)
  let dk : NativeGraphParams := (0, 1, 0)
  let du : NativeGraphParams := (0, 0, 1)
  let F w := nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T w x
  obtain ⟨a, b, c, habc, hsep, hW, hW0, hX⟩ := f10_pair_stiffness_graph hα hκ hT hH R S hR hS
  let W := nativeProfileFourBridgeProbe α a b c
  have hν : homogeneousObservedLaw (H := H) R = ν :=
    native_harmonic_observation_law_eq (pairSimpleGraph .rook) Γ rfl hα hκ.le hκ.le hT R S hR hS hH
  rw [hν] at hW hX
  let ℓ := nativeProfileWitnessFunctional hW
  have hab (i : Fin 4) : (a i : ℝ) ≤ b i := (habc i).2.1.le
  have hbc (i : Fin 4) : (b i : ℝ) ≤ c i := (habc i).2.2.1.le
  have hc (i j : Fin 4) (h : i < j) : (c i : ℝ) ≤ a j := (hsep i j h).le
  have hAx (t : ℝ) (ht : t ∈ Icc klo khi) : (α, t, 0) ∈ s :=
    ⟨⟨hal.le, hah.le⟩, ht, ⟨le_rfl, hU.le⟩⟩
  have hkl₀ : 0 ≤ klo := (hBox (α, klo, 0) (hAx klo ⟨le_rfl, hkl.le.trans hkh.le⟩)).2.1
  have hθ := hAx κ ⟨hkl.le, hkh.le⟩
  have hsk : IsCompact s := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have h16 : Fintype.card Site = 16 := by norm_num [Site]
  have qK := nativeProfile_four_probe_actual_k_quartic_second_zero .shrikhande hα hkl₀
    hkl hkh hT hmin hU hρ hρsmall hH hsk hBox hNear hMoment hAx S hS
    (fun k hk ↦ harmonic k (hkl₀.trans hk.1)) (fun k hk ↦ hh k (hkl₀.trans hk.1))
    (fun k hk u hu ↦ quartic k u (hkl₀.trans hk.1) hu) a b c hab hbc hc
  have qM := nativeProfile_four_probe_actual_mixed_root_zero .shrikhande hα hκ.le hT S hS hH
    a b c hab hbc hc
  have qr := nativeProfile_four_probe_regular_scores_zero Γ h16 hα hκ.le hT S hS hH a b c hab hbc hc
  have eA : F [da] =ᵐ[ν] (fun y ↦ (1/2 : ℝ) * nativeProfileTrapScoreOnPath α T y) :=
    nativeProfile_E2_trap_root_word .shrikhande hα hκ.le hT hH S hS
  have eU : F [du] =ᵐ[ν] (fun y ↦ (1/2 : ℝ) * nativeProfileE1Score α κ T y) :=
    nativeProfile_E1_quartic_root_word .shrikhande hα hκ.le hT hH S hS
  have eqB (w : List NativeGraphParams) : B w x =ᵐ[ν] F w :=
    (hJ w x).coeFn_toLp.trans (Eventually.of_forall fun _ ↦ ite_eq_left hθ)
  have via {f : Call34.BrightPath H → ℝ} {z : Lp ℝ 2 ν} (h : z =ᵐ[ν] f) :
      ℓ z = ∫ y, W y * f y ∂ν := by
    rw [show ℓ z = ∫ y, W y * z y ∂ν from nativeProfile_witness_functional_integral hW z]
    exact integral_congr_ae (h.mono (fun y hy ↦ congrArg (W y * ·) hy))
  have hA : ℓ (B [da] x) = 0 := (via (eqB [da])).trans ((qr.1.const_mul (1/2)).ae_congr eA.symm).2
  have hUn : ℓ (B [du] x) = 0 := (via (eqB [du])).trans ((qr.2.const_mul (1/2)).ae_congr eU.symm).2
  have eM : F [du, da] =ᵐ[ν] F [da, du] :=
    Eventually.of_forall fun y ↦ (native_spring_root_word_order Γ H.coe_nonneg μ K T x du da dk y).1
  have eK : F [du, du, dk] =ᵐ[ν] F [dk, du, du] :=
    Eventually.of_forall fun y ↦ (native_spring_root_word_order Γ H.coe_nonneg μ K T x du du dk y).2
  have hnM : ℓ (B [du, da] x) = 0 := (via ((eqB [du, da]).trans eM)).trans qM.2
  have hnK : ℓ (B [du, du, dk] x) = 0 := (via ((eqB [du, du, dk]).trans eK)).trans qK.2
  have hQ : ℓ (hq.toLp q₄) ≠ 0 := by rw [via hq.coeFn_toLp]; exact hX
  refine ⟨ℓ, hA, hUn, ?_, ?_⟩
  · change ℓ ((1/2 : ℝ) • B [du, du, dk] x-
      (3 * nativeProfileDarkSpringSlope α κ T) • B [du, da] x) = 0
    simp only [map_sub, map_smul, hnM, hnK, smul_zero, sub_zero]
  · simp only [map_smul, smul_eq_mul]
    exact mul_ne_zero (by norm_num) hQ

end C173.Call47
