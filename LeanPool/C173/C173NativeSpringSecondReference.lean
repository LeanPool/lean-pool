/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringActualSecondLog
public import LeanPool.C173.C173NativeProfileE1ReferenceChange
public import LeanPool.C173.C173NativeOffDiagonalRootHilbert
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! # True reference transport of the first two quartic words -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
namespace C173.SpringBridge
open C173.Pathwise C173.RootDensity C173.Call47
open C173.Call38 (PairGraph Site)
open C173.StaticEq30 (pairSimpleGraph)
open C173.Call45 (stiffnessShiftSize)

variable {Ω Ω' Ω'' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
  {P : Measure Ω} {P' : Measure Ω'} {P'' : Measure Ω''}
  [IsProbabilityMeasure P] [IsProbabilityMeasure P'] [IsProbabilityMeasure P'']

private theorem affine_u (α k u : ℝ) :
    ((α,k,0) : NativeGraphParams) + u • ((0,0,1) : NativeGraphParams) = (α,k,u) := by
  change (α + u*0,k + u*0,0 + u*1) = _
  simp

/-- The two literal physical quartic charts agree in their observed
root words through order two at the harmonic axis. Derivative uniqueness
is used twice on the genuine physical interval with a common target,
not assumed mixed Schwarz or equality of the full-state references. -/
theorem native_spring_quartic_two_word_reference_ae
    (G : PairGraph) {α κ k T U ρ : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hk : 0 ≤ k) (hT : 0 < T) (hU : 0 < U)
    (hρ : 0 ≤ ρ) (hρsmall : ρ < α / 4)
    (hNear : stiffnessShiftSize (harmonicGraphMatrix (pairSimpleGraph G) α κ)
      (harmonicGraphMatrix (pairSimpleGraph G) α k) ≤ ρ)
    {H : ℝ≥0} (hH : 0 < H)
    (hMoment : 2 * (((ρ +
      2 * absEntries (harmonicGraphMatrix (pairSimpleGraph G) α κ) * ρ + ρ ^ 2) / (4 * T)) *
      ((H : ℝ) + 2)) < α / (2 * T))
    (path : GibbsQuarticPath P (harmonicGraphMatrix (pairSimpleGraph G) α κ) 0 0 T)
    (shifted : GibbsQuarticPath P' (harmonicGraphMatrix (pairSimpleGraph G) α k) 0 0 T)
    (hind : path.InitialNoiseIndependent) (hshifted : shifted.InitialNoiseIndependent)
    (targets : ∀ u : ℝ, 0 ≤ u →
      GibbsQuarticPath P'' (harmonicGraphMatrix (pairSimpleGraph G) α k) (fun _ ↦ u) 0 T) :
    let Γ := pairSimpleGraph G
    let K := harmonicGraphMatrix Γ α κ
    let K' := harmonicGraphMatrix Γ α k
    let μ := P.map (path.stateSegment H)
    let μ' := P'.map (shifted.stateSegment H)
    let obs : StatePath Site H → C(Horizon H, ℝ) := fun p => unweightedReadout.comp p
    let ν := μ.map obs
    ∀ w ∈ ([[],[(0,0,1)],[(0,0,1),(0,0,1)]] : List (List NativeGraphParams)),
      nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T w (α,k,0) =ᵐ[ν]
        nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ' K' T w (α,k,0) := by
  classical
  let Γ := pairSimpleGraph G
  let K : Site → Site → ℝ := harmonicGraphMatrix Γ α κ
  let K' : Site → Site → ℝ := harmonicGraphMatrix Γ α k
  let μ := P.map (path.stateSegment H)
  let μ' := P'.map (shifted.stateSegment H)
  let obs : StatePath Site H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
  let ν := μ.map obs
  let ν' := μ'.map obs
  let a : NativeGraphParams := (α,k,0)
  let v : NativeGraphParams := (0,0,1)
  let line (u : ℝ) : NativeGraphParams := (α,k,u)
  let s := line '' Icc 0 U
  let : IsFiniteMeasure μ := Measure.isFiniteMeasure_map P _
  let : IsFiniteMeasure μ' := Measure.isFiniteMeasure_map P' _
  let Q (w : List NativeGraphParams) (θ : NativeGraphParams) (y : C(Horizon H, ℝ)) : ℝ :=
    if θ ∈ s then nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T w θ y else 0
  let Q' (w : List NativeGraphParams) (θ : NativeGraphParams) (y : C(Horizon H, ℝ)) : ℝ :=
    if θ ∈ s then nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ' K' T w θ y else 0
  have hC : Continuous line := by unfold line; fun_prop
  have hsk : IsCompact s := isCompact_Icc.image hC
  have h0 : (0:ℝ) ∈ Icc 0 U := ⟨le_rfl,hU.le⟩
  have hsn : s.Nonempty := ⟨a,⟨0,h0,rfl⟩⟩
  have hBox (θ : NativeGraphParams) (hθ : θ ∈ s) :
      α ≤ θ.1 ∧ 0 ≤ θ.2.1 ∧ 0 ≤ θ.2.2 ∧ θ.2.2 ≤ U := by
    obtain ⟨u,hu,rfl⟩ := hθ
    exact ⟨le_rfl,hk,hu.1,hu.2⟩
  have hn (θ : NativeGraphParams) (hθ : θ ∈ s) :
      stiffnessShiftSize K (harmonicGraphMatrix Γ θ.1 θ.2.1) ≤ ρ := by
    obtain ⟨u,_,rfl⟩ := hθ
    exact hNear
  have hn' (θ : NativeGraphParams) (hθ : θ ∈ s) :
      stiffnessShiftSize K' (harmonicGraphMatrix Γ θ.1 θ.2.1) ≤ 0 := by
    obtain ⟨u,_,rfl⟩ := hθ
    change stiffnessShiftSize K' K' ≤ 0
    simp [stiffnessShiftSize]
  have hm' : 2*(((0+2*absEntries K'*0+0^2)/(4*T))*((H:ℝ)+2)) < α/(2*T) := by
    simp only [mul_zero,zero_add,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,zero_mul]
    positivity
  obtain ⟨hQ,_,hd⟩ := nativeGraphConditionalMixedRootJet_strong_joint Γ hα hκ hT hα hU.le hρ
    hH hsk hsn hBox hn hMoment path hind
  obtain ⟨hQ',_,hd'⟩ := nativeGraphConditionalMixedRootJet_strong_joint Γ hα hk hT hα hU.le
    (le_rfl : (0:ℝ) ≤ 0) hH hsk hsn hBox hn' hm' shifted hshifted
  have hl (t : ℝ) (ht : t ∈ Icc 0 U) : a+t • v ∈ s :=
    ⟨t,ht,(affine_u α k t).symm⟩
  have hCommon : ν' = ν := native_harmonic_observation_law_eq Γ Γ rfl hα hk hκ hT
    shifted path hshifted hind hH
  let E := nativeL2EqualLaw ν' ν hCommon
  let f (w : List NativeGraphParams) (u : ℝ) :=
    (hQ w (a+u • v)).toLp (Q w (a+u • v))
  let g (w : List NativeGraphParams) (u : ℝ) :=
    (hQ' w (a+u • v)).toLp (Q' w (a+u • v))
  have hf0 (w : List NativeGraphParams) (u : ℝ) (hu : u ∈ Icc (0:ℝ) U) :
      f w u =ᵐ[ν] nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T w (α,k,u) := by
    refine (hQ w (a+u • v)).coeFn_toLp.trans (Eventually.of_forall fun y ↦ ?_)
    change Q w (a+u • v) y = _
    dsimp only [Q]
    rw [ite_eq_left (hl u hu),show a+u • v = (α,k,u) from affine_u α k u]
  have hg0 (w : List NativeGraphParams) (u : ℝ) (hu : u ∈ Icc (0:ℝ) U) :
      g w u =ᵐ[ν'] nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ' K' T w (α,k,u) := by
    refine (hQ' w (a+u • v)).coeFn_toLp.trans (Eventually.of_forall fun y ↦ ?_)
    change Q' w (a+u • v) y = _
    dsimp only [Q']
    rw [ite_eq_left (hl u hu),show a+u • v = (α,k,u) from affine_u α k u]
  have hg₁ (w : List NativeGraphParams) (u : ℝ) (hu : u ∈ Icc (0:ℝ) U) :
      E (g w u) =ᵐ[ν] nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ' K' T w (α,k,u) := by
    refine (nativeL2EqualLaw_ae ν' ν hCommon (g w u)).trans ?_
    rw [← hCommon]
    exact hg0 w u hu
  have hG (u : ℝ) (hu : u ∈ Icc (0:ℝ) U) : f [] u = E (g [] u) := by
    have hh := nativeProfile_quartic_reference_root_ae Γ hα hκ hk hT hu.1
      (hNear.trans_lt hρsmall) hH path shifted hind hshifted (targets u hu.1)
    exact Lp.ext ((hf0 [] u hu).trans (hh.trans (hg₁ [] u hu).symm))
  have advance (w : List NativeGraphParams)
      (hw : ∀ u ∈ Icc (0:ℝ) U, f w u = E (g w u))
      (t : ℝ) (ht : t ∈ Icc (0:ℝ) U) : f (v::w) t = E (g (v::w) t) := by
    have hf : HasDerivWithinAt (f w) (f (v::w) t) (Icc 0 U) t :=
      hd w a v (Icc 0 U) (convex_Icc 0 U) hl t ht
    have hg : HasDerivWithinAt (g w) (g (v::w) t) (Icc 0 U) t :=
      hd' w a v (Icc 0 U) (convex_Icc 0 U) hl t ht
    have he : HasDerivWithinAt (fun r => E (g w r)) (E (g (v::w) t)) (Icc 0 U) t :=
      E.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hg
    have he' : HasDerivWithinAt (f w) (E (g (v::w) t)) (Icc 0 U) t := he.congr_of_mem hw ht
    have hUniq := uniqueDiffOn_Icc hU t ht
    exact (hf.derivWithin hUniq).symm.trans (he'.derivWithin hUniq)
  have h1 := advance [] hG
  have h2 := advance [v] h1
  change ∀ w ∈ ([[],[(0,0,1)],[(0,0,1),(0,0,1)]] : List (List NativeGraphParams)),
    nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T w (α,k,0) =ᵐ[ν]
      nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ' K' T w (α,k,0)
  intro w hw
  have here : f w 0 = E (g w 0) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact hG 0 h0
    · exact h1 0 h0
    · exact h2 0 h0
  refine (hf0 w 0 h0).symm.trans ?_
  rw [here]
  exact hg₁ w 0 h0

end C173.SpringBridge
