/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileE1ExactWord
public import LeanPool.C173.C173NativeProfileE1ReferenceChange
public import LeanPool.C173.C173NativeOffDiagonalRootHilbert
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! # Literal E1 on the original baseline Hilbert chart at a nearby spring -/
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

private theorem affine_u (α k u : ℝ) :
    ((α, k, 0) : NativeGraphParams) + u • ((0, 0, 1) : NativeGraphParams) = (α, k, u) := by
  change (α + u * 0, k + u * 0, 0 + u * 1) = _
  simp

private theorem right_window {U : ℝ} (hU : 0 < U) :
    Icc (0 : ℝ) U ∈ 𝓝[Ioi (0 : ℝ)] 0 := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hU)] with t hl hu
  exact ⟨hl.le, hu.le⟩

/-- Original quartic tangent at a nearby physical spring, represented
on the old common harmonic observation space. Both chart curves are
the actual mixed B5 roots; equality of underlying target laws, followed
by equality of derivatives, transports Eq. (E1) to that old space. -/
theorem nativeProfile_actual_quartic_tangent_E1
    (G : PairGraph) {α κ k T U ρ : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hk : 0 ≤ k) (hT : 0 < T) (hU : 0 < U)
    (hρ : 0 ≤ ρ) (hρsmall : ρ < α / 4)
    (hNear : stiffnessShiftSize (harmonicGraphMatrix (pairSimpleGraph G) α κ)
      (harmonicGraphMatrix (pairSimpleGraph G) α k) ≤ ρ)
    {H : ℝ≥0} (hH : 0 < H)
    (hMoment : 2 * (((ρ + 2 * absEntries (harmonicGraphMatrix (pairSimpleGraph G) α κ) * ρ +
      ρ ^ 2) / (4 * T)) *
      ((H : ℝ) + 2)) < α / (2 * T))
    (path : GibbsQuarticPath P (harmonicGraphMatrix (pairSimpleGraph G) α κ) 0 0 T)
    (shifted : GibbsQuarticPath P' (harmonicGraphMatrix (pairSimpleGraph G) α k) 0 0 T)
    (hind : path.InitialNoiseIndependent) (hshifted : shifted.InitialNoiseIndependent)
    (targets : ∀ u : ℝ, 0 ≤ u →
      GibbsQuarticPath P'' (harmonicGraphMatrix (pairSimpleGraph G) α k) (fun _ ↦ u) 0 T) :
    let Γ := pairSimpleGraph G
    let K := harmonicGraphMatrix Γ α κ
    let μ := P.map (path.stateSegment H)
    let obs : StatePath Site H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
    let ν := μ.map obs
    ∃ (f : ℝ → Lp ℝ 2 ν) (x : Lp ℝ 2 ν),
      (∀ u ∈ Icc (0 : ℝ) U, f u =ᵐ[ν]
        nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T [] (α, k, u)) ∧
      HasDerivWithinAt f x (Ioi 0) 0 ∧ x =ᵐ[ν] (fun y ↦ (1/2) * nativeProfileE1Score α k T y) := by
  classical
  let Γ := pairSimpleGraph G
  let K : Site → Site → ℝ := harmonicGraphMatrix Γ α κ
  let K' : Site → Site → ℝ := harmonicGraphMatrix Γ α k
  let μ := P.map (path.stateSegment H)
  let μ' := P'.map (shifted.stateSegment H)
  let obs : StatePath Site H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
  let ν := μ.map obs
  let ν' := μ'.map obs
  let a : NativeGraphParams := (α, k, 0)
  let v : NativeGraphParams := (0, 0, 1)
  let line (u : ℝ) : NativeGraphParams := (α, k, u)
  let s := line '' Icc 0 U
  let : IsFiniteMeasure μ := Measure.isFiniteMeasure_map P _
  let : IsFiniteMeasure μ' := Measure.isFiniteMeasure_map P' _
  let Q (w : List NativeGraphParams) (θ : NativeGraphParams) (y : C(Horizon H, ℝ)) : ℝ :=
    if θ ∈ s then nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T w θ y else 0
  let Q' (w : List NativeGraphParams) (θ : NativeGraphParams) (y : C(Horizon H, ℝ)) : ℝ :=
    if θ ∈ s then nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ' K' T w θ y else 0
  have hC : Continuous line := by unfold line; fun_prop
  have hsk : IsCompact s := isCompact_Icc.image hC
  have h0 : (0 : ℝ) ∈ Icc 0 U := ⟨le_rfl, hU.le⟩
  have hsn : s.Nonempty := ⟨a, ⟨0, h0, rfl⟩⟩
  have hBox (θ : NativeGraphParams) (hθ : θ ∈ s) :
      α ≤ θ.1 ∧ 0 ≤ θ.2.1 ∧ 0 ≤ θ.2.2 ∧ θ.2.2 ≤ U := by
    obtain ⟨u, hu, rfl⟩ := hθ
    exact ⟨le_rfl, hk, hu.1, hu.2⟩
  have hn (θ : NativeGraphParams) (hθ : θ ∈ s) :
      stiffnessShiftSize K (harmonicGraphMatrix Γ θ.1 θ.2.1) ≤ ρ := by
    obtain ⟨u, _, rfl⟩ := hθ
    exact hNear
  have hn' (θ : NativeGraphParams) (hθ : θ ∈ s) :
      stiffnessShiftSize K' (harmonicGraphMatrix Γ θ.1 θ.2.1) ≤ 0 := by
    obtain ⟨u, _, rfl⟩ := hθ
    change stiffnessShiftSize K' K' ≤ 0
    simp [stiffnessShiftSize]
  have hm' : 2 * (((0 + 2 * absEntries K'*0 + 0 ^ 2)/(4 * T)) * ((H : ℝ) + 2)) < α/(2 * T) := by
    simp only [mul_zero, zero_add, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, zero_mul]
    positivity
  obtain ⟨hQ, _, hd⟩ := nativeGraphConditionalMixedRootJet_strong_joint Γ hα hκ hT hα hU.le hρ
    hH hsk hsn hBox hn hMoment path hind
  obtain ⟨hQ', _, hd'⟩ := nativeGraphConditionalMixedRootJet_strong_joint Γ hα hk hT hα hU.le
    (le_rfl : (0 : ℝ) ≤ 0) hH hsk hsn hBox hn' hm' shifted hshifted
  have hl (t : ℝ) (ht : t ∈ Icc 0 U) : a + t • v ∈ s :=
    ⟨t, ht, (affine_u α k t).symm⟩
  have hCommon : ν' = ν := native_harmonic_observation_law_eq Γ Γ rfl hα hk hκ hT
    shifted path hshifted hind hH
  let E := nativeL2EqualLaw ν' ν hCommon
  let f (u : ℝ) := (hQ [] (a + u • v)).toLp (Q [] (a + u • v))
  let g (u : ℝ) := (hQ' [] (a + u • v)).toLp (Q' [] (a + u • v))
  let b := a + (0 : ℝ) • v
  let x := (hQ [v] b).toLp (Q [v] b)
  let z := (hQ' [v] b).toLp (Q' [v] b)
  have hf : HasDerivWithinAt f x (Ioi 0) 0 :=
    (hd [] a v (Icc 0 U) (convex_Icc 0 U) hl 0 h0).mono_of_mem_nhdsWithin (right_window hU)
  have hg : HasDerivWithinAt g z (Ioi 0) 0 :=
    (hd' [] a v (Icc 0 U) (convex_Icc 0 U) hl 0 h0).mono_of_mem_nhdsWithin (right_window hU)
  have hf0 (u : ℝ) (hu : u ∈ Icc (0 : ℝ) U) :
      f u =ᵐ[ν] nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T [] (α, k, u) := by
    refine (hQ [] (a + u • v)).coeFn_toLp.trans (Eventually.of_forall fun y ↦ ?_)
    change Q [] (a + u • v) y = _
    dsimp only [Q]
    rw [ite_eq_left (hl u hu), show a + u • v = (α, k, u) from affine_u α k u]
  have hg0 (u : ℝ) (hu : u ∈ Icc (0 : ℝ) U) :
      g u =ᵐ[ν'] nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ' K' T [] (α, k, u) := by
    refine (hQ' [] (a + u • v)).coeFn_toLp.trans (Eventually.of_forall fun y ↦ ?_)
    change Q' [] (a + u • v) y = _
    dsimp only [Q']
    rw [ite_eq_left (hl u hu), show a + u • v = (α, k, u) from affine_u α k u]
  have hG (u : ℝ) (hu : u ∈ Icc (0 : ℝ) U) : f u =ᵐ[ν] E (g u) := by
    have hh := nativeProfile_quartic_reference_root_ae Γ hα hκ hk hT hu.1
      (hNear.trans_lt hρsmall) hH path shifted hind hshifted (targets u hu.1)
    have hgg : g u =ᵐ[ν] nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ' K' T [] (α, k,
      u) := by
      rw [← hCommon]
      exact hg0 u hu
    exact (hf0 u hu).trans (hh.trans (hgg.symm.trans (nativeL2EqualLaw_ae ν' ν hCommon (g u)).symm))
  have hEv : ∀ᶠ u in 𝓝[Ioi (0 : ℝ)] 0, u ∈ Icc (0 : ℝ) U := right_window hU
  have hEq : x = E z := nativeProfile_quartic_reference_tangent (Lp.ext (hG 0 h0))
    (hEv.mono (fun u hu ↦ hG u hu)) hf
    (E.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt 0 hg)
  have hb : b = (α, k, 0) := affine_u α k 0
  have hz : z =ᵐ[ν'] (fun y ↦ (1/2) * nativeProfileE1Score α k T y) := by
    refine (hQ' [v] b).coeFn_toLp.trans ?_
    have hRep : Q' [v] b =ᵐ[ν'] nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ' K' T
      [(0, 0, 1)] (α, k, 0) := by
      apply Eventually.of_forall
      intro y
      dsimp only [Q']
      rw [ite_eq_left (hl 0 h0), hb]
    exact hRep.trans (nativeProfile_E1_quartic_root_word G hα hk hT hH shifted hshifted)
  refine ⟨f, x, hf0, hf, ?_⟩
  rw [hEq]
  refine (nativeL2EqualLaw_ae ν' ν hCommon z).trans ?_
  rw [← hCommon]
  exact hz

end C173.Call47
