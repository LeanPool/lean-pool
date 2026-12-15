/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Swap.Permutation
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Fresh
import LeanPool.FPPFluctuations.Curvature.Found.Cond.Outside
import LeanPool.FPPFluctuations.Curvature.Found.Change.Basic

/-! Conditional decision tests over fresh hole coordinates (pl:4984–4997). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance

variable (F : Measure ℝ≥0) [IsProbabilityMeasure F]

/-- The decision test `G_r^0` (x:G, pl:4984): the conditional probability, given the coordinates
outside the hole of both samples, of `A ∩ Jᶜ` vanishes (integration over fresh hole variables). -/
noncomputable def decisionExterior (Hole : Set (Bool × RCoord)) (A Jr : Set PairSample) :
    Set PairSample :=
  {z | condOutside (fun c : Bool × RCoord => coordLaw F c.2.1) Hole (A ∩ Jrᶜ) z = 0}

/-- `G_r = A_r ∩ G_r^0` (x:G, pl:4986). -/
noncomputable def decisionSet (Hole : Set (Bool × RCoord)) (A Jr : Set PairSample) :
    Set PairSample :=
  A ∩ decisionExterior F Hole A Jr

omit [IsProbabilityMeasure F] in
theorem pairLaw_eq_infinitePi :
    pairLaw F = Measure.infinitePi fun c : Bool × RCoord => coordLaw F c.2.1 := by
  rfl

omit [IsProbabilityMeasure F] in
theorem isDeterminedOutside_decisionExterior (Hole : Set (Bool × RCoord)) (A Jr : Set PairSample) :
    IsDeterminedOutside Hole (decisionExterior F Hole A Jr) := by
  intro x y hxy
  change condOutside _ Hole (A ∩ Jrᶜ) x = 0 ↔ condOutside _ Hole (A ∩ Jrᶜ) y = 0
  rw [condOutside_congr (fun c : Bool × RCoord => coordLaw F c.2.1) Hole (A ∩ Jrᶜ) hxy]

theorem measurableSet_decisionExterior (Hole : Set (Bool × RCoord)) {A Jr : Set PairSample}
    (hA : MeasurableSet A) (hJ : MeasurableSet Jr) :
    MeasurableSet (decisionExterior F Hole A Jr) := by
  exact measurableSet_eq_fun
    (measurable_condOutside (fun c : Bool × RCoord => coordLaw F c.2.1) Hole (hA.inter hJ.compl))
    measurable_const

/-- `G_r` implies `J_r` almost surely (pl:4988). -/
theorem ae_mem_of_mem_decisionSet (Hole : Set (Bool × RCoord)) {A Jr : Set PairSample}
    (hA : MeasurableSet A) (hJ : MeasurableSet Jr) :
    ∀ᵐ z ∂pairLaw F, z ∈ decisionSet F Hole A Jr → z ∈ Jr := by
  let ν := fun c : Bool × RCoord => coordLaw F c.2.1
  have hExterior := measurableSet_decisionExterior F Hole hA hJ
  have hIntegral := setLIntegral_condOutside ν Hole (hA.inter hJ.compl) hExterior
    (isDeterminedOutside_decisionExterior F Hole A Jr)
  have hZero : pairLaw F (A ∩ Jrᶜ ∩ decisionExterior F Hole A Jr) = 0 := by
    rw [pairLaw_eq_infinitePi, ← hIntegral]
    calc
      _ = ∫⁻ _ in decisionExterior F Hole A Jr, (0 : ℝ≥0∞) ∂Measure.infinitePi ν := by
        apply setLIntegral_congr_fun hExterior
        exact fun _ hz => hz
      _ = 0 := lintegral_zero
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hZero] with z hz hDecision
  by_contra hNot
  exact hz ⟨⟨hDecision.1, hNot⟩, hDecision.2⟩

/-- The same after a change of bounded density (pl:5048, pl:5063, "by x:density"). -/
theorem ae_comp_mem_of_mem_decisionSet (Hole : Set (Bool × RCoord)) {A Jr : Set PairSample}
    (hA : MeasurableSet A) (hJ : MeasurableSet Jr) {S : Set (Bool × RCoord)} {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (T : LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1) S C) :
    ∀ᵐ q ∂(pairLaw F).prod freshLaw,
      T.toFun q ∈ decisionSet F Hole A Jr → T.toFun q ∈ Jr := by
  rw [pairLaw_eq_infinitePi]
  exact T.ae_comp hC (ae_mem_of_mem_decisionSet F Hole hA hJ)

/-- x:decision, invariance under `σ_r` (pl:4992): if the swap maps the hole to itself and leaves
`A ∩ Jᶜ` invariant up to a null set, it leaves `G_r^0` invariant almost surely. -/
theorem ae_regionSwap_mem_decisionExterior_iff {H S : Set RCoord} (hHS : H ⊆ S) (a : Vertex 1)
    {A Jr : Set PairSample} (hA : MeasurableSet A) (hJ : MeasurableSet Jr)
    (hinv : pairLaw F (symmDiff (regionSwap S a ⁻¹' (A ∩ Jrᶜ)) (A ∩ Jrᶜ)) = 0) :
    ∀ᵐ z ∂pairLaw F, (regionSwap S a z ∈ decisionExterior F (pairRegion H a) A Jr ↔
      z ∈ decisionExterior F (pairRegion H a) A Jr) := by
  let ν := fun c : Bool × RCoord => coordLaw F c.2.1
  let X := A ∩ Jrᶜ
  have hSwap := measurePreserving_regionSwap F S a
  have hSection (z : PairSample) :
      condOutside ν (pairRegion H a) X (regionSwap S a z) =
        condOutside ν (pairRegion H a) (regionSwap S a ⁻¹' X) z := by
    have hPreimage (ξ : PairSample) :
        regionSwap S a ξ ∈ {η | completion H a (regionSwap S a z) η ∈ X} ↔
          ξ ∈ {η | completion H a z η ∈ regionSwap S a ⁻¹' X} := by
      change completion H a (regionSwap S a z) (regionSwap S a ξ) ∈ X ↔
        regionSwap S a (completion H a z ξ) ∈ X
      rw [regionSwap_completion hHS]
    have hMeasurable : MeasurableSet {η | completion H a (regionSwap S a z) η ∈ X} :=
      ((measurable_refill (pairRegion H a)).comp (measurable_const.prodMk measurable_id))
        (hA.inter hJ.compl)
    have hMeasure := hSwap.measure_preimage hMeasurable.nullMeasurableSet
    rw [show regionSwap S a ⁻¹' {η | completion H a (regionSwap S a z) η ∈ X} =
      {η | completion H a z η ∈ regionSwap S a ⁻¹' X} from Set.ext hPreimage] at hMeasure
    exact hMeasure.symm
  have hInv : regionSwap S a ⁻¹' X =ᵐ[Measure.infinitePi ν] X :=
    measure_symmDiff_eq_zero_iff.mp hinv
  have hRefill := ae_ae_refill ν (pairRegion H a) hInv
  rw [pairLaw_eq_infinitePi]
  filter_upwards [hRefill] with z hz
  have hCond : condOutside ν (pairRegion H a) (regionSwap S a ⁻¹' X) z =
      condOutside ν (pairRegion H a) X z := measure_congr hz
  change condOutside ν (pairRegion H a) X (regionSwap S a z) = 0 ↔
    condOutside ν (pairRegion H a) X z = 0
  rw [hSection, hCond]

omit [IsProbabilityMeasure F] in
/-- x:decision, invariance under the smaller swaps `σ_l`, `l ≤ hr` (pl:4993): a swap inside the
hole does not change the exterior, so `G_r^0` is unchanged (everywhere). -/
theorem regionSwap_mem_decisionExterior_iff_of_subset {H S : Set RCoord} (hSH : S ⊆ H)
    (a : Vertex 1) (A Jr : Set PairSample) (z : PairSample) :
    regionSwap S a z ∈ decisionExterior F (pairRegion H a) A Jr ↔
      z ∈ decisionExterior F (pairRegion H a) A Jr := by
  exact isDeterminedOutside_decisionExterior F (pairRegion H a) A Jr _ _
    (fun _ hc => regionSwap_apply_of_subset_hole hSH a z hc)

end FPPCurvature
