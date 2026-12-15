/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileE1CommonTangent
public import LeanPool.C173.C173NativeProfileE2ExactWord
public import LeanPool.C173.C173NativeProfileDarkSpringTaylor
public import LeanPool.C173.C173NativeProfileHarmonicAxis
public import LeanPool.C173.C173NativeCoordinateRectangle
public import LeanPool.C173.C173NativeOffDiagonalRootHilbert
import Mathlib.Tactic.Ring

/-! # Exact mixed spring/quartic root word at the original B6 baseline -/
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

private theorem right_window {d : ℝ} (hd : 0 < d) :
    ∀ᶠ t in 𝓝[Ioi (0:ℝ)] 0, t ∈ Icc (0:ℝ) d := by
  filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd)] with t hl hu
  exact ⟨hl.le,hu.le⟩

private theorem along_quartic (α k t : ℝ) :
    ((α,k,0) : NativeGraphParams) + t • nativeGraphBasis 2 = (α,k,t) := by
  change (α+t*0,k+t*0,0+t*1) = _
  simp

private theorem along_spring (α κ t : ℝ) :
    ((α,κ,0) : NativeGraphParams) + t • nativeGraphBasis 1 = (α,κ+t,0) := by
  change (α+t*0,κ+t*1,0+t*0) = _
  simp

/-- On the literal native common-reference B6 posterior, the spring
singleton vanishes and the ordered spring-then-quartic word equals
(3v_k) times the true trap word. This differentiates the exact E1
shear by the actual native word insertion rule, without assuming mixed
partial commutation or the reduced spring nondegeneracy. -/
theorem nativeProfile_actual_B6_spring_quartic_word
    (G : PairGraph) {α κ T amin U δ ρ : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hT : 0 < T) (hmin : 0 < amin)
    (hU : 0 < U) (hδ : 0 < δ) (hρ : 0 ≤ ρ) (hρsmall : ρ < α / 4)
    {H : ℝ≥0} (hH : 0 < H) {alo ahi klo khi : ℝ}
    (hal : alo ≤ α) (hah : α ≤ ahi) (hkl : klo ≤ κ) (hkh : κ + δ ≤ khi)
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
      B [nativeGraphBasis 1] b = 0 ∧
      B [nativeGraphBasis 1,nativeGraphBasis 2] b =
        (3*nativeProfileDarkSpringSlope α κ T) • B [nativeGraphBasis 0] b := by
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
  have hb : b ∈ s := ⟨⟨hal,hah⟩,⟨hkl,(le_add_of_nonneg_right hδ.le).trans hkh⟩,⟨le_rfl,hU.le⟩⟩
  have hbK (t : ℝ) (ht : t ∈ Icc (0:ℝ) δ) : b+t • vk ∈ s := by
    rw [show b+t • vk = (α,κ+t,0) from along_spring α κ t]
    exact ⟨⟨hal,hah⟩,⟨hkl.trans (le_add_of_nonneg_right ht.1),
      (add_le_add_right ht.2 κ).trans hkh⟩,⟨le_rfl,hU.le⟩⟩
  have hsk : IsCompact s := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨hJ,_,hD⟩ := nativeGraphConditionalMixedRootJet_strong_joint Γ hα hκ.le hT
    hmin hU.le hρ hH hsk ⟨b,hb⟩ hBox hNear hMoment path hind
  let B (w : List NativeGraphParams) (θ : NativeGraphParams) := (hJ w θ).toLp (J w θ)
  let A := B [va] b
  let W := B [vu] b
  let one := B [] b
  let shear (k : ℝ) := 3*(nativeProfileDarkVariance α k T-nativeProfileDarkVariance α κ T)
  have hRep (w : List NativeGraphParams) (θ : NativeGraphParams) (h : θ ∈ s) :
      B w θ =ᵐ[ν] nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T w θ :=
    (hJ w θ).coeFn_toLp.trans (Eventually.of_forall fun _ ↦ ite_eq_left h)
  have hA : A =ᵐ[ν] (fun y ↦ (1/2)*nativeProfileTrapScoreOnPath α T y) :=
    (hRep [va] b hb).trans (nativeProfile_E2_trap_root_word G hα hκ.le hT hH path hind)
  have hW : W =ᵐ[ν] (fun y ↦ (1/2)*nativeProfileE1Score α κ T y) :=
    (hRep [vu] b hb).trans (nativeProfile_E1_quartic_root_word G hα hκ.le hT hH path hind)
  have hOne : one =ᵐ[ν] (fun _ ↦ 1) :=
    (hRep [] b hb).trans (Eventually.of_forall
      (nativeGraphConditionalMixedRootJet_baseline_eq_one Γ H.coe_nonneg μ hα hκ.le hT))
  have hSpring₀ (t : ℝ) (ht : t ∈ Icc (0:ℝ) δ) : B [] (b+t • vk) =ᵐ[ν] one := by
    have hk : 0 ≤ κ+t := add_nonneg hκ.le ht.1
    have hb' : (α,κ+t,0) ∈ s := (along_spring α κ t) ▸ hbK t ht
    have hRN := nativeGraphConditionalRoot_harmonic_spring_ae_one Γ hα hκ.le hk hT
      ((hNear (α,κ+t,0) hb').trans_lt hρsmall) hH path (harmonic (κ+t) hk) hind
      (hHarmonic (κ+t) hk)
    rw [show b+t • vk = (α,κ+t,0) from along_spring α κ t]
    exact (hRep [] (α,κ+t,0) hb').trans (hRN.trans hOne.symm)
  have hδ0 : (0:ℝ) ∈ Icc (0:ℝ) δ := ⟨le_rfl,hδ.le⟩
  have hu0 : (0:ℝ) ∈ Icc (0:ℝ) U := ⟨le_rfl,hU.le⟩
  have hdSpring (w : List NativeGraphParams) :
      HasDerivWithinAt (fun t : ℝ ↦ B w (b+t • vk)) (B (vk::w) b) (Ioi 0) 0 := by
    have h := hD w b vk (Icc (0:ℝ) δ) (convex_Icc 0 δ) hbK 0 hδ0
    have h' := h.mono_of_mem_nhdsWithin (right_window hδ)
    simpa only [zero_smul,add_zero] using h'
  have hS₀ : B [vk] b = 0 :=
    nativeProfile_quartic_reference_tangent
      (Lp.ext (hSpring₀ 0 hδ0)) ((right_window hδ).mono (fun t ht ↦ hSpring₀ t ht))
      (hdSpring []) ((hasDerivAt_const 0 one).hasDerivWithinAt)
  have hSlopeU (t : ℝ) (ht : t ∈ Icc (0:ℝ) δ) :
      B [vu] (b+t • vk) = W+shear (κ+t) • A := by
    let k := κ+t
    let c : NativeGraphParams := (α,k,0)
    have hk : 0 ≤ k := add_nonneg hκ.le ht.1
    have hc : c ∈ s := by
      change (α,κ+t,0) ∈ s
      exact (along_spring α κ t) ▸ hbK t ht
    have hn : stiffnessShiftSize K (harmonicGraphMatrix Γ α k) ≤ ρ :=
      hNear (α,k,0) hc
    have hline (u : ℝ) (hu : u ∈ Icc (0:ℝ) U) : c+u • vu ∈ s := by
      rw [show c+u • vu = (α,k,u) from along_quartic α k u]
      exact ⟨hc.1,hc.2.1,hu⟩
    have hdu : HasDerivWithinAt (fun u : ℝ ↦ B [] (c+u • vu)) (B [vu] c) (Ioi 0) 0 := by
      have hh := hD [] c vu (Icc (0:ℝ) U) (convex_Icc 0 U) hline 0 hu0
      simpa only [zero_smul,add_zero] using hh.mono_of_mem_nhdsWithin (right_window hU)
    obtain ⟨f,x,hf,hD',hx⟩ := nativeProfile_actual_quartic_tangent_E1
      (P := P) (P' := P') (P'' := P'') G hα hκ.le hk hT hU hρ hρsmall
      hn hH hMoment path (harmonic k hk) hind (hHarmonic k hk) (quartic k · hk ·)
    have hRep' (u : ℝ) (hu : u ∈ Icc (0:ℝ) U) : B [] (c+u • vu) =ᵐ[ν] f u := by
      rw [show c+u • vu = (α,k,u) from along_quartic α k u]
      exact (hRep [] (α,k,u) ⟨hc.1,hc.2.1,hu⟩).trans (hf u hu).symm
    have hEq : B [vu] c = x :=
      nativeProfile_quartic_reference_tangent (Lp.ext (hRep' 0 hu0))
        ((right_window hU).mono (fun u hu ↦ hRep' u hu)) hdu hD'
    rw [show b+t • vk = c from along_spring α κ t,hEq]
    apply Lp.ext
    filter_upwards [hx,hA,hW,Lp.coeFn_add W (shear k • A),Lp.coeFn_smul (shear k) A]
      with y hy ha hw hsum hmul
    have hs := nativeProfile_E1_score_shear (k := k) (κ := κ) hα.ne' hT.ne' y
    change x y = (W+shear k • A) y
    change (W+shear k • A) y = W y+(shear k • A) y at hsum
    change (shear k • A) y = shear k*A y at hmul
    rw [hy,hsum,hmul,ha,hw]
    calc
      _ = (1/2)*(nativeProfileE1Score α k T y-nativeProfileE1Score α κ T y+
          nativeProfileE1Score α κ T y) := by ring
      _ = _ := by rw [hs]; unfold shear; ring
  have hDshear : HasDerivAt (fun t : ℝ ↦ W+shear (κ+t) • A)
      ((3*nativeProfileDarkSpringSlope α κ T) • A) 0 := by
    have hvar := nativeProfile_darkVariance_spring_deriv (T := T) hα hκ.le
    have hlin := (hasDerivAt_id (0:ℝ)).const_add κ
    have hvar' : HasDerivAt (fun k ↦ nativeProfileDarkVariance α k T)
        (nativeProfileDarkSpringSlope α κ T) (κ+0) := by simpa only [add_zero] using hvar
    have h := (hvar'.comp 0 hlin).sub_const (nativeProfileDarkVariance α κ T)
    have h' := h.const_mul (3:ℝ)
    have h'' := (h'.smul_const A).const_add W
    simpa only [shear,Function.comp_apply,id_eq,mul_one] using h''
  have hEq₀ : B [vu] (b+(0:ℝ) • vk) = W+shear (κ+0) • A := hSlopeU 0 hδ0
  have hGerm : ∀ᶠ t in 𝓝[Ioi (0:ℝ)] 0,
      B [vu] (b+t • vk) =ᵐ[ν] (W+shear (κ+t) • A : Lp ℝ 2 ν) := by
    filter_upwards [right_window hδ] with t ht
    rw [hSlopeU t ht]
  have hKU : B [vk,vu] b = (3*nativeProfileDarkSpringSlope α κ T) • A :=
    nativeProfile_quartic_reference_tangent hEq₀ hGerm (hdSpring [vu])
      hDshear.hasDerivWithinAt
  exact ⟨hJ,hS₀,hKU⟩

end C173.Call47
