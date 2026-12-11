/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileFourQuarticSecondZero
public import LeanPool.C173.C173NativeProfileFourProbeHilbert
public import LeanPool.C173.C173NativeOffDiagonalRootHilbert
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-! # The native spring derivative of the exact four-probe null path word -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal ProbabilityTheory
namespace C173.Call47
open Pathwise RootDensity Hierarchy
open Call38 (Site PairGraph)
open C173.StaticEq30 (pairSimpleGraph)
open Call45 (stiffnessShiftSize)

/-- Strong original B6 differentiation in the spring coordinate carries
the fixed-k exact nullity of the second quartic word to [k,u,u]. The
observed measure and the four-probe do not move with k. Each shifted
physical graph law is used only to evaluate the word on this common law. -/
theorem nativeProfile_four_probe_actual_k_quartic_second_zero
    {Ω Ω' Ω'' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {P : Measure Ω} {P' : Measure Ω'} {P'' : Measure Ω''}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] [IsProbabilityMeasure P'']
    (G : PairGraph) {α κ T amin U ρ lo hi : ℝ}
    (hα : 0 < α) (hlo : 0 ≤ lo) (hκl : lo < κ) (hκh : κ < hi) (hT : 0 < T)
    (hmin : 0 < amin) (hU : 0 < U) (hρ : 0 ≤ ρ) (hρsmall : ρ < α / 4)
    {H : ℝ≥0} (hH : 0 < H) {s : Set NativeGraphParams}
    (hsk : IsCompact s)
    (hBox : ∀ θ ∈ s, amin ≤ θ.1 ∧ 0 ≤ θ.2.1 ∧ 0 ≤ θ.2.2 ∧ θ.2.2 ≤ U)
    (hNear : ∀ θ ∈ s, stiffnessShiftSize (harmonicGraphMatrix (pairSimpleGraph G) α κ)
      (harmonicGraphMatrix (pairSimpleGraph G) θ.1 θ.2.1) ≤ ρ)
    (hMoment : 2 * (((ρ +
      2 * absEntries (harmonicGraphMatrix (pairSimpleGraph G) α κ) * ρ + ρ ^ 2) / (4 * T)) *
      ((H : ℝ) + 2)) < α / (2 * T))
    (hAxis : ∀ k ∈ Icc lo hi, (α, k, 0) ∈ s)
    (path : GibbsQuarticPath P (harmonicGraphMatrix (pairSimpleGraph G) α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent)
    (shift : ∀ k ∈ Icc lo hi, GibbsQuarticPath P'
      (harmonicGraphMatrix (pairSimpleGraph G) α k) 0 0 T)
    (hiShift : ∀ k hk, (shift k hk).InitialNoiseIndependent)
    (target : ∀ k ∈ Icc lo hi, ∀ u : ℝ, 0 ≤ u → GibbsQuarticPath P''
      (harmonicGraphMatrix (pairSimpleGraph G) α k) (fun _ ↦ u) 0 T)
    (a b c : Fin 4 → Horizon (H:ℝ))
    (hab : ∀ i, (a i:ℝ) ≤ b i) (hbc : ∀ i, (b i:ℝ) ≤ c i)
    (hsep : ∀ i j, i < j → (c i:ℝ) ≤ a j) :
    let Γ := pairSimpleGraph G
    let K := harmonicGraphMatrix Γ α κ
    let μ := P.map (path.stateSegment H)
    let ν := homogeneousObservedLaw (H := H) path
    let W := nativeProfileFourBridgeProbe α a b c
    NativeProbeZero ν W (nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T
      [(0,1,0),(0,0,1),(0,0,1)] (α,κ,0)) := by
  classical
  let Γ := pairSimpleGraph G
  let K := harmonicGraphMatrix Γ α κ
  let μ := P.map (path.stateSegment H)
  let ν := homogeneousObservedLaw (H := H) path
  let W := nativeProfileFourBridgeProbe α a b c
  let du : NativeGraphParams := (0,0,1)
  let dk : NativeGraphParams := (0,1,0)
  let o : NativeGraphParams := (α,0,0)
  let F w θ := nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T w θ
  let Q (w : List NativeGraphParams) (θ : NativeGraphParams) (y : Call34.BrightPath H) : ℝ :=
    if θ ∈ s then F w θ y else 0
  have hk₀ : κ ∈ Icc lo hi := ⟨hκl.le,hκh.le⟩
  have hk : 0 ≤ κ := hlo.trans hκl.le
  have hs₀ : s.Nonempty := ⟨_,hAxis κ hk₀⟩
  obtain ⟨hQ,_,hDeriv⟩ := nativeGraphConditionalMixedRootJet_strong_joint Γ hα hk hT hmin hU.le hρ
    hH hsk hs₀ hBox hNear hMoment path hind
  change ∀ w θ, MemLp (Q w θ) 2 ν at hQ
  change ∀ (w : List NativeGraphParams) (o' d : NativeGraphParams) (q : Set ℝ), Convex ℝ q →
    (∀ t ∈ q, o'+t • d ∈ s) → ∀ t ∈ q,
      HasDerivWithinAt (fun z ↦ (hQ w (o'+z • d)).toLp (Q w (o'+z • d)))
      ((hQ (d::w) (o'+t • d)).toLp (Q (d::w) (o'+t • d))) q t at hDeriv
  have axis (t : ℝ) : o+t • dk = (α,t,0) := by simp [o,dk,Prod.smul_mk]
  have hA (t : ℝ) (ht : t ∈ Icc lo hi) : o+t • dk ∈ s := by rw [axis]; exact hAxis t ht
  have hD := (hDeriv [du,du] o dk (Icc lo hi) (convex_Icc _ _) hA κ hk₀).hasDerivAt
    (Icc_mem_nhds hκl hκh)
  have h16 : Fintype.card Site = 16 := by norm_num [Site]
  obtain ⟨hW,_⟩ := nativeProfile_four_bridge_observed_memLp_centered Γ h16 hα hk hT path hind
    hH a b c hab hbc hsep
  let L := nativeProfileWitnessFunctional hW
  have d := L.hasFDerivAt.comp_hasDerivAt κ hD
  let z := (hQ [dk,du,du] (o+κ • dk)).toLp (Q [dk,du,du] (o+κ • dk))
  have hNull : (fun t ↦ L ((hQ [du,du] (o+t • dk)).toLp (Q [du,du] (o+t • dk)))) =ᶠ[𝓝 κ]
      (fun _ ↦ 0) := by
    filter_upwards [Icc_mem_nhds hκl hκh] with t ht
    have q : ∀ᵐ y ∂ν, Q [du,du] (o+t • dk) y = F [du,du] (α,t,0) y := by
      filter_upwards with y
      exact (ite_eq_left (hA t ht)).trans (congrArg (fun θ ↦ F [du,du] θ y) (axis t))
    have p := nativeProfile_four_probe_common_quartic_second_zero G hα hk (hlo.trans ht.1)
      hT hU hρ hρsmall (hNear (α,t,0) (hAxis t ht)) hH hMoment path (shift t ht)
      hind (hiShift t ht) (target t ht) a b c hab hbc hsep
    change NativeProbeZero ν W (F [du,du] (α,t,0)) at p
    change nativeProfileWitnessFunctional hW ((hQ [du,du] (o+t • dk)).toLp
      (Q [du,du] (o+t • dk))) = 0
    rw [nativeProfile_witness_functional_integral]
    refine Eq.trans (integral_congr_ae ?_) p.2
    filter_upwards [(hQ [du,du] (o+t • dk)).coeFn_toLp,q] with y hy hq
    rw [hy,hq]
  have hLz : L z = 0 := d.unique ((hasDerivAt_const κ (0:ℝ)).congr_of_eventuallyEq hNull)
  have hRep : z =ᵐ[ν] F [dk,du,du] (α,κ,0) := by
    filter_upwards [(hQ [dk,du,du] (o+κ • dk)).coeFn_toLp] with y hy
    rw [show z y = Q [dk,du,du] (o+κ • dk) y from hy]
    exact (ite_eq_left (hA κ hk₀)).trans (congrArg (fun θ ↦ F [dk,du,du] θ y) (axis κ))
  have hZ : MemLp (F [dk,du,du] (α,κ,0)) 2 ν := (Lp.memLp z).ae_eq hRep
  change NativeProbeZero ν W (F [dk,du,du] (α,κ,0))
  refine ⟨hW.integrable_mul hZ,?_⟩
  rw [show (∫ y,W y*F [dk,du,du] (α,κ,0) y ∂ν) = ∫ y,W y*z y ∂ν from
    integral_congr_ae (hRep.mono (fun y hy ↦ congrArg (W y * ·) hy.symm)),
    ← nativeProfile_witness_functional_integral hW z]
  exact hLz

end C173.Call47
