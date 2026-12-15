/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringActualF6ProbeFunctional
public import LeanPool.C173.C173NativeSpringWordOrder
public import LeanPool.C173.C173NativeProfileDarkSpringTaylor
public import LeanPool.C173.C173HierarchyObservedLikelihood
public import LeanPool.C173.C173NativeCoordinateRectangle
public import LeanPool.C173.C173HarmonicGraphReadout
public import LeanPool.C173.C173NativeOffDiagonalRootHilbert
import LeanPool.C173.C173StaticEq30ScalarKernel
import Mathlib.Tactic.Linarith

/-! # Exact original two-bump positivity on the ordered F9 spring column -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
namespace C173.Call47
open Pathwise RootDensity Hierarchy C173.SpringBridge
open Call38 (PairGraph Site)
open C173.StaticEq30 (pairSimpleGraph)
open Call45 (stiffnessShiftSize)

/-- Use six explicit dates on the original nonzero horizon, then lift the
measured negative F6 witness to the exact original ordered F9 shear
column, on the same Shrikhande harmonic observation. The exact native
word reversal, and equality of the admitted root representatives in L²,
are the only conversions from the measured F6 formula. -/
theorem nativeProfile_actual_F6_on_F9_columns
    {Ω Ω' Ω'' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {P : Measure Ω} {P' : Measure Ω'} {P'' : Measure Ω''}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] [IsProbabilityMeasure P'']
    (G : PairGraph) {α κ T amin U ρ : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hT : 0 < T) (hmin : 0 < amin)
    (hU : 0 < U) (hρ : 0 ≤ ρ) (hρsmall : ρ < α / 4)
    {H : ℝ≥0} (hH : 0 < H) {alo ahi klo khi : ℝ}
    (hal : alo < α) (hah : α < ahi) (hkl : klo < κ) (hkh : κ < khi)
    (hBox : ∀ θ ∈ nativeGraphRectangle (alo, klo, 0) (ahi, khi, U),
      amin ≤ θ.1 ∧ 0 ≤ θ.2.1 ∧ 0 ≤ θ.2.2 ∧ θ.2.2 ≤ U)
    (hNear : ∀ θ ∈ nativeGraphRectangle (alo, klo, 0) (ahi, khi, U),
      stiffnessShiftSize (harmonicGraphMatrix (pairSimpleGraph G) α κ)
        (harmonicGraphMatrix (pairSimpleGraph G) θ.1 θ.2.1) ≤ ρ)
    (hMoment : 2 * (((ρ + 2 * absEntries (harmonicGraphMatrix (pairSimpleGraph G) α κ) * ρ +
      ρ ^ 2) / (4 * T)) *
      ((H : ℝ) + 2)) < α / (2 * T))
    (path : GibbsQuarticPath P (harmonicGraphMatrix (pairSimpleGraph G) α κ) 0 0 T)
    (hi : path.InitialNoiseIndependent)
    (harmonic : ∀ k : ℝ, 0 ≤ k →
      GibbsQuarticPath P' (harmonicGraphMatrix (pairSimpleGraph G) α k) 0 0 T)
    (hiH : ∀ k hk, (harmonic k hk).InitialNoiseIndependent)
    (quartic : ∀ k u : ℝ, 0 ≤ k → 0 ≤ u →
      GibbsQuarticPath P'' (harmonicGraphMatrix (pairSimpleGraph G) α k) (fun _ ↦ u) 0 T) :
    let Γ := pairSimpleGraph G
    let K := harmonicGraphMatrix Γ α κ
    let s := nativeGraphRectangle (alo, klo, 0) (ahi, khi, U)
    let μ := P.map (path.stateSegment H)
    let ν := homogeneousObservedLaw (H := H) path
    let J (w : List NativeGraphParams) (θ : NativeGraphParams) (y : Call34.BrightPath H) : ℝ := by
      classical
      exact if θ ∈ s then nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T w θ y else 0
    ∀ hJ : ∀ w θ, MemLp (J w θ) 2 ν,
      let x : NativeGraphParams := (α, κ, 0)
      let B w θ := (hJ w θ).toLp (J w θ)
      let A := B [nativeGraphBasis 0] x
      let U₀ := B [nativeGraphBasis 2] x
      let Kᵣ := (1/2 : ℝ) • B [nativeGraphBasis 2, nativeGraphBasis 2, nativeGraphBasis 1] x -
        (3 * nativeProfileDarkSpringSlope α κ T) • B [nativeGraphBasis 2, nativeGraphBasis 0] x
      ∃ ℓ : Lp ℝ 2 ν →L[ℝ] ℝ, ℓ A = 0 ∧ ℓ U₀ = 0 ∧ 0 < ℓ Kᵣ := by
  classical
  let Γ := pairSimpleGraph G
  let K := harmonicGraphMatrix Γ α κ
  let s := nativeGraphRectangle (alo, klo, 0) (ahi, khi, U)
  let μ := P.map (path.stateSegment H)
  let ν := homogeneousObservedLaw (H := H) path
  let x : NativeGraphParams := (α, κ, 0)
  let J (w : List NativeGraphParams) (θ : NativeGraphParams) (y : Call34.BrightPath H) : ℝ :=
    if θ ∈ s then nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T w θ y else 0
  dsimp only
  intro hJ
  let B w θ := (hJ w θ).toLp (J w θ)
  have seg (k : ℝ) (hk : k ∈ Icc klo khi) : (α, k, 0) ∈ s :=
    ⟨⟨hal.le, hah.le⟩, hk, ⟨le_rfl, hU.le⟩⟩
  have hθ := seg κ ⟨hkl.le, hkh.le⟩
  have hsk : IsCompact s := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hpH : 0 < (H : ℝ) := NNReal.coe_pos.mpr hH
  let ft (i : ℝ) (hi₀ : 0 ≤ i) (hi₇ : i ≤ 7) : Horizon (H : ℝ) :=
    ⟨i * (H : ℝ)/7, by
      exact ⟨div_nonneg (mul_nonneg hi₀ hpH.le) (by norm_num),
        (div_le_iff₀ (by norm_num : (0 : ℝ) < 7)).2 (by
          simpa only [mul_comm (H : ℝ) 7] using mul_le_mul_of_nonneg_right hi₇ hpH.le)⟩⟩
  let a := ft 1 (by norm_num) (by norm_num)
  let b := ft 2 (by norm_num) (by norm_num)
  let c := ft 3 (by norm_num) (by norm_num)
  let p := ft 4 (by norm_num) (by norm_num)
  let q := ft 5 (by norm_num) (by norm_num)
  let r := ft 6 (by norm_num) (by norm_num)
  have ha : 0 < (a : ℝ) := by dsimp [a, ft]; linarith
  have hab : (a : ℝ) < b := by dsimp [a, b, ft]; linarith
  have hbc : (b : ℝ) < c := by dsimp [b, c, ft]; linarith
  have hcp : (c : ℝ) ≤ p := by dsimp [c, p, ft]; linarith
  have hpq : (p : ℝ) < q := by dsimp [p, q, ft]; linarith
  have hqr : (q : ℝ) < r := by dsimp [q, r, ft]; linarith
  have hr : (r : ℝ) < H := by dsimp [r, ft]; linarith
  obtain ⟨hD, hB, hpos, hA, hUv, _⟩ := native_spring_actual_raw_F6_probe_functional G
    hα hκ hT hmin hU hρ hρsmall hH hsk ⟨x, hθ⟩ hBox hNear hMoment hkl hkh seg
    path hi harmonic hiH quartic a b c p q r ha hab hbc hcp hpq hqr hr
  let da : NativeGraphParams := (1, 0, 0)
  let dk : NativeGraphParams := (0, 1, 0)
  let du : NativeGraphParams := (0, 0, 1)
  let F w := nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T w x
  let B₀ (w : List NativeGraphParams) := (hB w).toLp (F w)
  let ℓ : Lp ℝ 2 ν →L[ℝ] ℝ := -nativeProfileWitnessFunctional hD
  have hRep (w : List NativeGraphParams) : B w x =ᵐ[ν] F w :=
    (hJ w x).coeFn_toLp.trans (Eventually.of_forall fun _ ↦ ite_eq_left hθ)
  have hv (w : List NativeGraphParams) : B w x = B₀ w :=
    Lp.ext ((hRep w).trans (hB w).coeFn_toLp.symm)
  have hwM : B [du, da] x = B₀ [da, du] := by
    apply Lp.ext
    filter_upwards [hRep [du, da], (hB [da, du]).coeFn_toLp] with y h₁ h₂
    exact h₁.trans ((native_spring_root_word_order Γ H.coe_nonneg μ K T x du da dk
      y).1.trans h₂.symm)
  have hwK : B [du, du, dk] x = B₀ [dk, du, du] := by
    apply Lp.ext
    filter_upwards [hRep [du, du, dk], (hB [dk, du, du]).coeFn_toLp] with y h₁ h₂
    exact h₁.trans ((native_spring_root_word_order Γ H.coe_nonneg μ K T x du du dk
      y).2.trans h₂.symm)
  refine ⟨ℓ, ?_, ?_, ?_⟩
  · change ℓ (B [da] x) = 0
    rw [hv]
    exact hA
  · change ℓ (B [du] x) = 0
    rw [hv]
    exact hUv
  · change 0 < ℓ ((1/2 : ℝ) • B [du, du, dk] x-
      (3 * nativeProfileDarkSpringSlope α κ T) • B [du, da] x)
    rw [hwK, hwM]
    exact hpos

end C173.Call47
