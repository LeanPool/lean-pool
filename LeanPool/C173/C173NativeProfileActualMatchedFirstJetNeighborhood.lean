/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileNeighborhoodCalculus
public import LeanPool.C173.C173NativeProfileActualMatchedFirstShear
public import LeanPool.C173.C173NativeSixReflectionPhysical
public import LeanPool.C173.C173NativeOffDiagonalRootHilbert
public import LeanPool.C173.C173HarmonicGraphReadout
public import LeanPool.C173.C173HierarchyObservedLikelihood
public import LeanPool.C173.C173NativeCoordinateRectangle
import LeanPool.C173.C173StaticEq30ScalarKernel
import Mathlib.Tactic.FunProp

/-! # The exact matched root has the constant native quartic tangent -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace C173.Call47
open Pathwise RootDensity
open Call38 (Site PairGraph)
open C173.StaticEq30 (pairSimpleGraph)
open Call45 (stiffnessShiftSize)

/-- The true B6 first shear implies a constant quartic derivative
of the original adjusted root on the whole admitted harmonic spring
axis. The endpoint values are compared only within the physical box,
while the derivative is that of its joint smooth artificial reflection. -/
theorem nativeProfile_actual_matched_first_jet_neighborhood
    {Ω Ω' Ω'' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {P : Measure Ω} {P' : Measure Ω'} {P'' : Measure Ω''}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] [IsProbabilityMeasure P'']
    (G : PairGraph) {α κ T U δ ρ : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (hU : 0 < U)
    (hδ : 0 < δ) (hρ : 0 ≤ ρ) (hρsmall : ρ < α / 4)
    {H : ℝ≥0} (hH : 0 < H) {alo ahi klo khi : ℝ}
    (hal : alo < α) (hah : α + δ ≤ ahi) (hkl : klo < κ) (hkh : κ < khi)
    (hBox : ∀ θ ∈ nativeGraphRectangle (alo, klo, 0) (ahi, khi, U), 0 ≤ θ.2.1)
    (hNear : ∀ θ ∈ nativeGraphRectangle (alo, klo, 0) (ahi, khi, U),
      stiffnessShiftSize (harmonicGraphMatrix (pairSimpleGraph G) α κ)
        (harmonicGraphMatrix (pairSimpleGraph G) θ.1 θ.2.1) ≤ ρ)
    (hMoment : 2 * (((ρ +
      2 * absEntries (harmonicGraphMatrix (pairSimpleGraph G) α κ) * ρ + ρ ^ 2) / (4 * T)) *
      ((H : ℝ) + 2)) < α / (2 * T))
    (path : GibbsQuarticPath P (harmonicGraphMatrix (pairSimpleGraph G) α κ) 0 0 T)
    (hi : path.InitialNoiseIndependent)
    (harmonic : ∀ a k : ℝ, 0 < a → 0 ≤ k →
      GibbsQuarticPath P' (harmonicGraphMatrix (pairSimpleGraph G) a k) 0 0 T)
    (hiH : ∀ a k ha hk, (harmonic a k ha hk).InitialNoiseIndependent)
    (quartic : ∀ k u : ℝ, 0 ≤ k → 0 ≤ u →
      GibbsQuarticPath P'' (harmonicGraphMatrix (pairSimpleGraph G) α k) (fun _ ↦ u) 0 T) :
    let Γ := pairSimpleGraph G
    let K := harmonicGraphMatrix Γ α κ
    let s := nativeGraphRectangle (alo,klo,0) (ahi,khi,U)
    let μ := P.map (path.stateSegment H)
    let obs : StatePath Site H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
    let ν := μ.map obs
    let J (w : List NativeGraphParams) (θ : NativeGraphParams) (y : Call34.BrightPath H) : ℝ := by
      classical
      exact if θ ∈ s then nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T w θ y else 0
    ∀ (hJ : ∀ w θ, MemLp (J w θ) 2 ν),
      let b : NativeGraphParams := (α,κ,0)
      let B w θ := (hJ w θ).toLp (J w θ)
      let fS : NativeGraphParams → Lp ℝ 2 ν := nativeGraphSixReflection (B [])
      let A := B [nativeGraphBasis 0] b
      let U₀ := B [nativeGraphBasis 2] b
      ∀ (fR : ℝ → Lp ℝ 2 ν) (χ : ℝ × ℝ → NativeGraphParams)
        (D₀ : NativeGraphParams →L[ℝ] Lp ℝ 2 ν),
        ContDiffAt ℝ 5 fS b → HasFDerivAt fS D₀ b →
        D₀ (nativeGraphBasis 0) = A → D₀ (nativeGraphBasis 2) = U₀ →
        ContDiffAt ℝ 5 χ (0,κ) →
        (∀ᶠ k in 𝓝 κ, χ (0,k) = (α,k,0)) →
        HasDerivAt fR U₀ 0 →
        (∀ a b : ℝ, a • A+b • U₀ = 0 → a = 0 ∧ b = 0) →
        (∀ᶠ z in 𝓝 ((0,κ):ℝ × ℝ), (χ z).2.1 = z.2 ∧
          nativeRegularReadout A U₀ (fS (χ z)) = nativeRegularReadout A U₀ (fR z.1)) →
        ∀ᶠ k in 𝓝 κ, HasDerivAt (fun g ↦ fS (χ (g,k))) U₀ 0 ∧
          HasDerivAt (fun g ↦ χ (g,k))
            (-(3*(nativeProfileDarkVariance α k T-nativeProfileDarkVariance α κ T)),0,1) 0 := by
  classical
  let Γ := pairSimpleGraph G
  let K := harmonicGraphMatrix Γ α κ
  let s := nativeGraphRectangle (alo,klo,0) (ahi,khi,U)
  let μ := P.map (path.stateSegment H)
  let obs : StatePath Site H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
  let ν := μ.map obs
  let J (w : List NativeGraphParams) (θ : NativeGraphParams) (y : Call34.BrightPath H) : ℝ :=
    if θ ∈ s then nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T w θ y else 0
  intro _ _ _ _ _ _ _ hJ
  let x : NativeGraphParams := (α,κ,0)
  let B w θ := (hJ w θ).toLp (J w θ)
  let fS : NativeGraphParams → Lp ℝ 2 ν := nativeGraphSixReflection (B [])
  let A := B [nativeGraphBasis 0] x
  let U₀ := B [nativeGraphBasis 2] x
  intro _ _ _ _ _ fR χ D₀ hf hD₀ hA hUw hχ hAxis hg hRank hMatch
  have hf' : ContDiffAt ℝ 5 fS x := hf
  have hb : x ∈ s := ⟨⟨hal.le,(lt_add_of_pos_right α hδ).le.trans hah⟩,
    ⟨hkl.le,hkh.le⟩,⟨le_rfl,hU.le⟩⟩
  have aeB (w : List NativeGraphParams) (θ : NativeGraphParams) (hθ : θ ∈ s) :
      B w θ =ᵐ[ν] nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T w θ :=
    (hJ w θ).coeFn_toLp.trans (Eventually.of_forall fun _ ↦ ite_eq_left hθ)
  have aeF (θ : NativeGraphParams) (hθ : θ ∈ s) :
      fS θ =ᵐ[ν] nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T [] θ := by
    rw [show fS θ = B [] θ from ite_eq_left hθ.2.2.1]
    exact aeB [] θ hθ
  have hNeigh := nativeProfile_neighborhood_chart_calculus A U₀ hf' hχ hMatch
  filter_upwards [hNeigh,hAxis,Ioo_mem_nhds hkl hkh] with k hN hAx hK
  obtain ⟨D,z,hD,hLine,hEq⟩ := hN
  have θK : (α,k,0) ∈ s := ⟨hb.1,⟨hK.1.le,hK.2.le⟩,hb.2.2⟩
  have hk : 0 ≤ k := hBox (α,k,0) θK
  have aK (a : ℝ) (ha : a ∈ Icc α (α+δ)) : (a,k,0) ∈ s :=
    ⟨⟨hal.le.trans ha.1,ha.2.trans hah⟩,θK.2⟩
  have aB (a : ℝ) (ha : a ∈ Icc α (α+δ)) : (a,κ,0) ∈ s :=
    ⟨⟨hal.le.trans ha.1,ha.2.trans hah⟩,hb.2⟩
  have hNearA (a : ℝ) (ha : a ∈ Icc α (α+δ)) :
      stiffnessShiftSize K (harmonicGraphMatrix Γ a k) < α/4 ∧
      stiffnessShiftSize K (harmonicGraphMatrix Γ a κ) < α/4 :=
    ⟨(hNear (a,k,0) (aK a ha)).trans_lt hρsmall,(hNear (a,κ,0) (aB a ha)).trans_lt hρsmall⟩
  have qA := @nativeProfile_actual_B6_matched_first_shear Ω Ω' Ω'' _ _ _ P P' P'' _ _ _
    G α κ k T U δ ρ hα hκ hk hT hU hδ hρ hρsmall
  have hn : stiffnessShiftSize (harmonicGraphMatrix (pairSimpleGraph G) α κ)
      (harmonicGraphMatrix (pairSimpleGraph G) α k) ≤ ρ := hNear (α,k,0) θK
  have qB := qA hn
  have na : ∀ a ∈ Icc α (α+δ), stiffnessShiftSize (harmonicGraphMatrix (pairSimpleGraph G) α κ)
        (harmonicGraphMatrix (pairSimpleGraph G) a k) < α/4 ∧
      stiffnessShiftSize (harmonicGraphMatrix (pairSimpleGraph G) α κ)
        (harmonicGraphMatrix (pairSimpleGraph G) a κ) < α/4 := hNearA
  have qC := qB na (H := H) hH hMoment
  have qD := qC path hi harmonic hiH
  have q0 := qD (fun u hu ↦ quartic k u hk hu)
  have hd₀ : HasFDerivAt fS D₀ x := hD₀
  have q := q0 fS D₀ D fR (fun g ↦ χ (g,k)) z hd₀ hD
  have rA (t : ℝ) (ht : t ∈ Icc (0:ℝ) δ) :
      α+t ∈ Icc α (α+δ) := ⟨le_add_of_nonneg_right ht.1,add_le_add_right ht.2 α⟩
  have rU (t : ℝ) (ht : t ∈ Icc (0:ℝ) U) : (α,k,t) ∈ s :=
    ⟨θK.1,θK.2.1,ht⟩
  have hA₀ : D₀ (nativeGraphBasis 0) =ᵐ[ν] nativeGraphConditionalMixedRootJet Γ
      H.coe_nonneg μ K T [nativeGraphBasis 0] x := by
    rw [hA]
    exact aeB [nativeGraphBasis 0] x hb
  have hU₀ : D₀ (nativeGraphBasis 2) =ᵐ[ν] nativeGraphConditionalMixedRootJet Γ
      H.coe_nonneg μ K T [nativeGraphBasis 2] x := by
    rw [hUw]
    exact aeB [nativeGraphBasis 2] x hb
  have hRank' : ∀ a b : ℝ, a • D₀ (nativeGraphBasis 0)+b • D₀ (nativeGraphBasis 2) = 0 →
      a = 0 ∧ b = 0 := by rw [hA,hUw]; exact hRank
  have hEq' : ∀ᶠ t in 𝓝 (0:ℝ), (χ (t,k)).2.1 = k ∧
      nativeRegularReadout (D₀ (nativeGraphBasis 0)) (D₀ (nativeGraphBasis 2)) (fS (χ (t,k))) =
        nativeRegularReadout (D₀ (nativeGraphBasis 0)) (D₀ (nativeGraphBasis 2)) (fR t) := by
    rw [hA,hUw]
    exact hEq
  have hs := q (fun t ht ↦ ⟨aeF (α+t,k,0) (aK (α+t) (rA t ht)),aeF (α+t,κ,0) (aB (α+t) (rA t ht))⟩)
    (fun t ht ↦ aeF (α,k,t) (rU t ht)) hA₀ hU₀ hAx hLine (hg.congr_deriv hUw.symm) hRank' hEq'
  exact ⟨hs.2.congr_deriv hUw,hLine.congr_deriv hs.1⟩

end C173.Call47
