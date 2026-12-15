/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfilePhysicalF9Join
public import LeanPool.C173.C173NativeProfileT5NativeRootContrast

/-! # Actual Appendix F graded Taylor limit with the frozen fourth contrast -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
namespace C173.Call47

open Pathwise RootDensity Hierarchy RookPath StaticEq30
open Call38 (PairGraph Site)
open Call45 (stiffnessShiftSize)

variable {ΩR ΩS Ωh ΩRu ΩSu : Type}
  [MeasurableSpace ΩR] [MeasurableSpace ΩS] [MeasurableSpace Ωh]
  [MeasurableSpace ΩRu] [MeasurableSpace ΩSu]
  {P : Measure ΩR} {Q : Measure ΩS} {L : Measure Ωh} {P' : Measure ΩRu} {Q' : Measure ΩSu}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure L]
  [IsProbabilityMeasure P'] [IsProbabilityMeasure Q']

/-- Uniform fourth-order contrast over bounded graded coefficients. -/
def nativeProfileF9Uniform {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (α κ T : ℝ) (fR : ℝ → F) (fS : NativeGraphParams → F) (A U K q : F) : Prop :=
  ∀ M ε : ℝ, 0 < ε → ∀ᶠ g in 𝓝[Ioi (0 : ℝ)] 0, ∀ z : ℝ × ℝ × ℝ, ‖z‖ ≤ M →
    ‖(g ^ 4)⁻¹ • (fR g-fS (nativeProfileGradedPath α κ T g z))-
      ((1/2 : ℝ) • q-nativeProfileNuisance A U K z)‖ ≤ ε

/-- The frozen centered fourth coefficient enters the uniform graded
Rook-minus-Shrikhande expansion over the same unweighted observation
law. The only Rook curve input is its original conditional root
representative along the positive homogeneous quartic axis. The
alternative words and signed displacement are fully seated, without
assuming any uniform expansion or strong fourth contrast. -/
theorem nativeProfile_actual_F9_graded_expansion {α κ T amin U δ ρ : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hT : 0 < T) (hmin : 0 < amin)
    (hU : 0 < U) (hδ : 0 < δ) (hρ : 0 ≤ ρ) (hρsmall : ρ < α / 4)
    {H : ℝ≥0} (hH : 0 < H) {alo ahi klo khi : ℝ}
    (hal : alo < α) (hah : α < ahi) (hkl : klo < κ) (hkh : κ + δ ≤ khi)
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
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    (harmonic : ∀ k : ℝ, 0 ≤ k →
      GibbsQuarticPath L (harmonicGraphMatrix (pairSimpleGraph .shrikhande) α k) 0 0 T)
    (hHarmonic : ∀ (k : ℝ) (hk : 0 ≤ k), (harmonic k hk).InitialNoiseIndependent)
    (Ru : ∀ u : ℝ, 0 < u → GibbsQuarticPath P' (harmonicGraphMatrix (pairSimpleGraph .rook) α κ)
      (fun _ ↦ u) 0 T)
    (Su : ∀ (k u : ℝ), 0 ≤ k → 0 ≤ u →
      GibbsQuarticPath Q' (harmonicGraphMatrix (pairSimpleGraph .shrikhande) α k) (fun _ ↦ u) 0 T) :
    let Γ := pairSimpleGraph .shrikhande
    let K := harmonicGraphMatrix Γ α κ
    let s := nativeGraphRectangle (alo, klo, 0) (ahi, khi, U)
    let μR := P.map (R.stateSegment H)
    let μ := Q.map (S.stateSegment H)
    let ν := homogeneousObservedLaw (H := H) S
    let q₄ := nativePathFourth (H := H) R S
    let J (w : List NativeGraphParams) (θ : NativeGraphParams) (y : C(Horizon H, ℝ)) : ℝ := by
      classical
      exact if θ ∈ s then nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T w θ y else 0
    ∀ (fR : ℝ → Lp ℝ 2 ν),
      (∀ᶠ u in 𝓝[Ioi (0 : ℝ)] 0, fR u =ᵐ[ν] nativeGraphConditionalMixedRootJet
        (pairSimpleGraph .rook) H.coe_nonneg μR (harmonicGraphMatrix (pairSimpleGraph .rook) α κ)
        T [] (α, κ, u)) →
      ∃ (hJ : ∀ w θ, MemLp (J w θ) 2 ν) (hq : MemLp q₄ 2 ν),
      let b : NativeGraphParams := (α, κ, 0)
      let B (w : List NativeGraphParams) (θ : NativeGraphParams) := (hJ w θ).toLp (J w θ)
      let fS : NativeGraphParams → Lp ℝ 2 ν := nativeGraphSixReflection (B [])
      let A := B [nativeGraphBasis 0] b
      let U₀ := B [nativeGraphBasis 2] b
      let Kᵣ := (1/2 : ℝ) • B [nativeGraphBasis 2, nativeGraphBasis 2, nativeGraphBasis 1] b -
        (3 * nativeProfileDarkSpringSlope α κ T) • B [nativeGraphBasis 2, nativeGraphBasis 0] b
      (∀ θ ∈ s, fS θ = B [] θ) ∧
        nativeProfileF9Uniform α κ T fR fS A U₀ Kᵣ (hq.toLp q₄) := by
  classical
  let Γ := pairSimpleGraph .shrikhande
  let K := harmonicGraphMatrix Γ α κ
  let s := nativeGraphRectangle (alo, klo, 0) (ahi, khi, U)
  let μ := Q.map (S.stateSegment H)
  let ν := homogeneousObservedLaw (H := H) S
  let q₄ := nativePathFourth (H := H) R S
  let J (w : List NativeGraphParams) (θ : NativeGraphParams) (y : C(Horizon H, ℝ)) : ℝ :=
    if θ ∈ s then nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T w θ y else 0
  dsimp only
  intro fR hR
  obtain ⟨hJ, hRep, hGraded⟩ := nativeProfile_actual_B6_uniform_graded_words .shrikhande
    hα hκ hT hmin hU hδ hρ hρsmall hH hal hah hkl hkh hBox hNear hMoment S hiS harmonic hHarmonic Su
  let B (w : List NativeGraphParams) (θ : NativeGraphParams) := (hJ w θ).toLp (J w θ)
  let fS : NativeGraphParams → Lp ℝ 2 ν := nativeGraphSixReflection (B [])
  have hS : ∀ᶠ u in 𝓝[Ioi (0 : ℝ)] 0, fS (α, κ, u) =ᵐ[ν]
      nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T [] (α, κ, u) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hU)] with u hu hu'
    have hθ : (α, κ, u) ∈ s := ⟨⟨hal.le, hah.le⟩, ⟨hkl.le, by linarith⟩, ⟨hu.le, hu'.le⟩⟩
    rw [show fS (α, κ, u) = B [] (α, κ, u) from hRep _ hθ]
    exact (hJ [] (α, κ, u)).coeFn_toLp.trans (Eventually.of_forall fun _ ↦ ite_eq_left hθ)
  let S₀ (u : ℝ) (hu : 0 < u) := Su κ u hκ.le hu.le
  have hContrast := nativeProfile_actual_root_strong_T5 hα hκ hT hH R S hiR hiS Ru S₀
  obtain ⟨hq, hT⟩ := hContrast fR (fun u ↦ fS (α, κ, u)) hR hS
  exact ⟨hJ, hq, hRep, hGraded fR (hq.toLp q₄) hT⟩

end C173.Call47
