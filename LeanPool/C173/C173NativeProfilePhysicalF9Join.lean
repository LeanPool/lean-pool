/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileNativeKUWord
public import LeanPool.C173.C173NativeProfileNativeF9Join
public import LeanPool.C173.C173NativeSixReflectionPhysical
public import LeanPool.C173.C173NativeSpringWordOrder
import Mathlib.Tactic.FunProp

/-! # Uniform graded expansion on the original harmonic observation space -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
namespace C173.Call47
open Pathwise RootDensity
open Call38 (PairGraph Site)
open StaticEq30 (pairSimpleGraph)
open Call45 (stiffnessShiftSize)

variable {Ω Ω' Ω'' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
  {P : Measure Ω} {P' : Measure Ω'} {P'' : Measure Ω''}
  [IsProbabilityMeasure P] [IsProbabilityMeasure P'] [IsProbabilityMeasure P'']

/-- Seat the exact graded expansion in the original native B6 observation
law: the same harmonic axis, E1 shear, original parameter box and native
word kernel. The only Rook input here is its original unshifted strong
T5 contrast on this common reference, which is assembled separately
from the native unrestricted RN seating. -/
theorem nativeProfile_actual_B6_uniform_graded_words
    (G : PairGraph) {α κ T amin U δ ρ : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hT : 0 < T) (hmin : 0 < amin)
    (hU : 0 < U) (hδ : 0 < δ) (hρ : 0 ≤ ρ) (hρsmall : ρ < α / 4)
    {H : ℝ≥0} (hH : 0 < H) {alo ahi klo khi : ℝ}
    (hal : alo < α) (hah : α < ahi) (hkl : klo < κ) (hkh : κ + δ ≤ khi)
    (hBox : ∀ θ ∈ nativeGraphRectangle (alo, klo, 0) (ahi, khi, U),
      amin ≤ θ.1 ∧ 0 ≤ θ.2.1 ∧ 0 ≤ θ.2.2 ∧ θ.2.2 ≤ U)
    (hNear : ∀ θ ∈ nativeGraphRectangle (alo, klo, 0) (ahi, khi, U),
      stiffnessShiftSize (harmonicGraphMatrix (pairSimpleGraph G) α κ)
        (harmonicGraphMatrix (pairSimpleGraph G) θ.1 θ.2.1) ≤ ρ)
    (hMoment : 2 * (((ρ +
      2 * absEntries (harmonicGraphMatrix (pairSimpleGraph G) α κ) * ρ + ρ ^ 2) / (4 * T)) *
      ((H : ℝ) + 2)) < α / (2 * T))
    (path : GibbsQuarticPath P (harmonicGraphMatrix (pairSimpleGraph G) α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent)
    (harmonic : ∀ k : ℝ, 0 ≤ k →
      GibbsQuarticPath P' (harmonicGraphMatrix (pairSimpleGraph G) α k) 0 0 T)
    (hHarmonic : ∀ (k : ℝ) (hk : 0 ≤ k), (harmonic k hk).InitialNoiseIndependent)
    (quartic : ∀ (k u : ℝ), 0 ≤ k → 0 ≤ u →
      GibbsQuarticPath P'' (harmonicGraphMatrix (pairSimpleGraph G) α k) (fun _ ↦ u) 0 T) :
    let Γ := pairSimpleGraph G
    let K := harmonicGraphMatrix Γ α κ
    let s := nativeGraphRectangle (alo,klo,0) (ahi,khi,U)
    let μ := P.map (path.stateSegment H)
    let obs : StatePath Site H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
    let ν := μ.map obs
    let J (w : List NativeGraphParams) (θ : NativeGraphParams) (y : C(Horizon H, ℝ)) : ℝ := by
      classical
      exact if θ ∈ s then nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T w θ y else 0
    ∃ hJ : ∀ w θ, MemLp (J w θ) 2 ν,
      let b : NativeGraphParams := (α,κ,0)
      let B (w : List NativeGraphParams) (θ : NativeGraphParams) := (hJ w θ).toLp (J w θ)
      let fS := nativeGraphSixReflection (B [])
      let A := B [nativeGraphBasis 0] b
      let U₀ := B [nativeGraphBasis 2] b
      let Kᵣ := (1/2:ℝ) • B [nativeGraphBasis 2,nativeGraphBasis 2,nativeGraphBasis 1] b -
        (3*nativeProfileDarkSpringSlope α κ T) • B [nativeGraphBasis 2,nativeGraphBasis 0] b
      (∀ θ ∈ s, fS θ = B [] θ) ∧
      ∀ (fR : ℝ → Lp ℝ 2 ν) (q₄ : Lp ℝ 2 ν),
        Tendsto (fun g ↦ (g ^ 4)⁻¹ • (fR g-fS (α,κ,g))) (𝓝[Ioi 0] 0) (𝓝 ((1/2:ℝ) • q₄)) →
        ∀ M ε : ℝ, 0 < ε → ∀ᶠ g in 𝓝[Ioi (0:ℝ)] 0, ∀ z : ℝ × ℝ × ℝ, ‖z‖ ≤ M →
          ‖(g ^ 4)⁻¹ • (fR g-fS (nativeProfileGradedPath α κ T g z))-
            ((1/2:ℝ) • q₄-nativeProfileNuisance A U₀ Kᵣ z)‖ ≤ ε := by
  classical
  let Γ := pairSimpleGraph G
  let K : Site → Site → ℝ := harmonicGraphMatrix Γ α κ
  let μ := P.map (path.stateSegment H)
  let obs : StatePath Site H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
  let ν := μ.map obs
  let s := nativeGraphRectangle (alo,klo,0) (ahi,khi,U)
  let b : NativeGraphParams := (α,κ,0)
  let va := nativeGraphBasis 0
  let vk := nativeGraphBasis 1
  let vu := nativeGraphBasis 2
  let J (w : List NativeGraphParams) (θ : NativeGraphParams) (y : C(Horizon H, ℝ)) : ℝ :=
    if θ ∈ s then nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T w θ y else 0
  have hkh' : κ < khi := (lt_add_of_pos_right κ hδ).trans_le hkh
  have hb : b ∈ s := ⟨⟨hal.le,hah.le⟩,⟨hkl.le,hkh'.le⟩,⟨le_rfl,hU.le⟩⟩
  have hsk : IsCompact s := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨hJ,_,hRep,_,hf⟩ := nativeGraphObservedRoot_B6_joint_contDiffAt Γ hα hκ.le hT
    hmin hU hρ hH alo ahi klo khi hal hah hkl hkh' hBox hNear hMoment path hind
  obtain ⟨hJ',_,hD⟩ := nativeGraphConditionalMixedRootJet_strong_joint Γ hα hκ.le hT
    hmin hU.le hρ hH hsk ⟨b,hb⟩ hBox hNear hMoment path hind
  obtain ⟨hJ'',hK,hKU⟩ := nativeProfile_actual_B6_spring_quartic_word G hα hκ hT hmin hU hδ
    hρ hρsmall hH hal.le hah.le hkl.le hkh hBox hNear hMoment path hind harmonic hHarmonic quartic
  let B (w : List NativeGraphParams) (θ : NativeGraphParams) := (hJ w θ).toLp (J w θ)
  let fS := nativeGraphSixReflection (B [])
  let one := B [] b
  have hRepB (w : List NativeGraphParams) (θ : NativeGraphParams) (h : θ ∈ s) :
      B w θ =ᵐ[ν] nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T w θ :=
    (hJ w θ).coeFn_toLp.trans (Eventually.of_forall fun _ ↦ ite_eq_left h)
  have hOne : one =ᵐ[ν] (fun _ ↦ 1) := (hRepB [] b hb).trans (Eventually.of_forall
    (nativeGraphConditionalMixedRootJet_baseline_eq_one Γ H.coe_nonneg μ hα hκ.le hT))
  have hKC : Tendsto (fun t : ℝ ↦ κ+t) (𝓝 0) (𝓝 κ) := by
    have hc : Continuous (fun t : ℝ ↦ κ+t) := by fun_prop
    simpa only [add_zero] using (hc.continuousAt (x := (0:ℝ))).tendsto
  have hAxis : (fun t : ℝ ↦ fS (α,κ+t,0)) =ᶠ[𝓝 0] fun _ ↦ fS b := by
    filter_upwards [hKC.eventually (Ioo_mem_nhds hkl hkh')] with t ht
    have hθ : (α,κ+t,0) ∈ s := ⟨⟨hal.le,hah.le⟩,⟨ht.1.le,ht.2.le⟩,⟨le_rfl,hU.le⟩⟩
    have hk : 0 ≤ κ+t := (hBox (α,κ+t,0) hθ).2.1
    have hRN := nativeGraphConditionalRoot_harmonic_spring_ae_one Γ hα hκ.le hk hT
      ((hNear (α,κ+t,0) hθ).trans_lt hρsmall) hH path (harmonic (κ+t) hk) hind
      (hHarmonic (κ+t) hk)
    change fS (α,κ+t,0) = fS b
    rw [show fS (α,κ+t,0) = B [] (α,κ+t,0) from hRep _ hθ,
      show fS b = one from hRep b hb]
    exact Lp.ext ((hRepB [] (α,κ+t,0) hθ).trans (hRN.trans hOne.symm))
  let : IsFiniteMeasure μ := Measure.isFiniteMeasure_map P _
  have hReversed : B [vu,vk] b = B [vk,vu] b := by
    apply Lp.ext
    filter_upwards [hRepB [vu,vk] b hb,hRepB [vk,vu] b hb] with y h₁ h₂
    exact h₁.trans ((C173.SpringBridge.native_spring_root_word_order Γ H.coe_nonneg μ K T
      b vu vk va y).1.trans h₂.symm)
  have hKU' : B [vu,vk] b = (3*nativeProfileDarkSpringSlope α κ T) • B [va] b :=
    hReversed.trans hKU
  exact ⟨hJ,hRep,fun fR q₄ hT5 ↦
    nativeProfile_B6_uniform_graded_words fR B q₄ hal hah hkl hkh' hU hf hAxis hRep hD hK hKU' hT5⟩

end C173.Call47
