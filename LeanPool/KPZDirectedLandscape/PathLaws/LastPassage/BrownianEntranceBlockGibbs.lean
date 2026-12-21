/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberBlockGibbs
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberEntranceWindows

/-! # Common block kernel for Brownian chamber entrance windows -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws

open Polymer.OCY

/-- A single Markov kernel has the normalized endpoint bridge restriction on
all positive-order-mass fibers. This is the normalization in
`compProd_normalized_weight_zero_fallback`, independent of the starting point. -/
theorem brownianChamber_common_block_kernel (N : ℕ) (I : Finset (Fin (N + 1)))
    {T a b : ℝ≥0} (hab : a < b) (hbt : b ≤ T) :
    let F := fun o : InteriorBlockObservation I T a b => Measure.pi fun i =>
      (brownianBridgeLaw (show (a : ℝ) < b from hab) (interiorBlockEndpoints hab hbt o i).1
        (interiorBlockEndpoints hab hbt o i).2 DL.standardWienerPathLaw :
          Measure (InteriorBlockWindow a b))
    let E := fun o => {z | chamberBlockInteriorOrder hbt o z}
    ∃ K : Kernel (InteriorBlockObservation I T a b) ({i // i ∈ I} → InteriorBlockWindow a b),
      IsMarkovKernel K ∧ ∀ o, F o (E o) ≠ 0 →
        K o = (F o (E o))⁻¹ • (F o).restrict (E o) := by
  classical
  intro F E
  let κ := (blockBridgeKernel (show (a : ℝ) < b from hab) DL.standardWienerPathLaw).comap
    (interiorBlockEndpoints (I := I) hab hbt) (measurable_endpoints hab hbt)
  let f := chamberBlockOrderIndicator (I := I) (a := a) hbt
  have hf : Measurable (Function.uncurry f) :=
    measurable_const.indicator (measurableSet_chamberBlockInteriorOrder I hbt)
  have hb : ∀ o z, f o z ≤ 1 := by
    intro o z
    by_cases h : chamberBlockInteriorOrder hbt o z <;> simp [f, chamberBlockOrderIndicator, h]
  let : IsMarkovKernel κ := inferInstance
  -- Normalize the common bridge kernel, using a zero reference measure.
  obtain ⟨K, hK, hKpos, _, _⟩ :=
    compProd_normalized_weight_zero_fallback (0 : Measure (InteriorBlockObservation I T a b))
      κ f hf hb (fun _ => 1) measurable_const
  have hrestrict (o : InteriorBlockObservation I T a b) :
      (κ o).withDensity (f o) = (F o).restrict (E o) := by
    rw [← Kernel.withDensity_apply _ hf]
    change chamberBlockRestrictedBridge I DL.standardWienerPathLaw hab hbt o = _
    exact chamberBlockRestrictedBridge_apply I DL.standardWienerPathLaw hab hbt o
  have hmass (o : InteriorBlockObservation I T a b) :
      (∫⁻ z, f o z ∂κ o) = F o (E o) := by
    rw [← Measure.restrict_univ (μ := κ o), ← withDensity_apply _ MeasurableSet.univ,
      hrestrict, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  -- The restricted bridge mass is exactly the order-event probability.
  refine ⟨K, hK, ?_⟩
  intro o ho
  have hm : (∫⁻ z, f o z ∂κ o) ≠ 0 := by simpa only [hmass] using ho
  simpa only [hmass, hrestrict] using hKpos o hm

/-- The common normalized kernel gives the fixed-start observed joint law,
by `brownianChamberDoob_block_gibbs` and `Measure.compProd_congr`. -/
theorem brownianChamberDoob_block_joint_common (N : ℕ) (I : Finset (Fin (N + 1)))
    {T a b : ℝ≥0} (hab : a < b) (hbt : b ≤ T)
    (K : Kernel (InteriorBlockObservation I T a b) ({i // i ∈ I} → InteriorBlockWindow a b))
    [IsMarkovKernel K]
    (hK : ∀ o, (Measure.pi fun i =>
      (brownianBridgeLaw (show (a : ℝ) < b from hab) (interiorBlockEndpoints hab hbt o i).1
        (interiorBlockEndpoints hab hbt o i).2 DL.standardWienerPathLaw :
          Measure (InteriorBlockWindow a b))) {z | chamberBlockInteriorOrder hbt o z} ≠ 0 →
      K o = ((Measure.pi fun i =>
        (brownianBridgeLaw (show (a : ℝ) < b from hab) (interiorBlockEndpoints hab hbt o i).1
          (interiorBlockEndpoints hab hbt o i).2 DL.standardWienerPathLaw :
            Measure (InteriorBlockWindow a b))) {z | chamberBlockInteriorOrder hbt o z})⁻¹ •
        (Measure.pi fun i => (brownianBridgeLaw (show (a : ℝ) < b from hab)
          (interiorBlockEndpoints hab hbt o i).1 (interiorBlockEndpoints hab hbt o i).2
          DL.standardWienerPathLaw : Measure (InteriorBlockWindow a b))).restrict
            {z | chamberBlockInteriorOrder hbt o z})
    (x : BrownianChamber (N + 1)) :
    (brownianChamberDoobPathLaw T x).map
      (fun X => (chamberBlockObserve I T a b X, chamberBlockSegment I hbt X)) =
    ((brownianChamberDoobPathLaw T x).map (chamberBlockObserve I T a b)) ⊗ₘ K := by
  -- Both kernels have the same normalized rejection formula almost surely.
  obtain ⟨L, hL, hformula, hjoint, _⟩ := brownianChamberDoob_block_gibbs N I hab hbt x
  let : IsMarkovKernel L := hL
  rw [hjoint]
  apply Measure.compProd_congr
  filter_upwards [hformula] with o ho
  exact ho.2.trans (hK o (ne_of_gt ho.1)).symm

/-- The entrance mixture inherits a common fixed-start block kernel, by
`brownianChamberEntranceWindow` and `brownianChamberDoob_block_joint_common`. -/
theorem brownianChamberEntrance_block_joint_common (N : ℕ) (I : Finset (Fin (N + 1)))
    {T a b s : ℝ≥0} (hbt : b ≤ T) (hs : 0 < s)
    (K : Kernel (InteriorBlockObservation I T a b) ({i // i ∈ I} → InteriorBlockWindow a b))
    [IsMarkovKernel K]
    (hjoint : ∀ x : BrownianChamber (N + 1),
      (brownianChamberDoobPathLaw T x).map
        (fun X => (chamberBlockObserve I T a b X, chamberBlockSegment I hbt X)) =
      ((brownianChamberDoobPathLaw T x).map (chamberBlockObserve I T a b)) ⊗ₘ K) :
    (brownianChamberEntranceWindow (N + 1) s T).map
      (fun X => (chamberBlockObserve I T a b X, chamberBlockSegment I hbt X)) =
    ((brownianChamberEntranceWindow (N + 1) s T).map (chamberBlockObserve I T a b)) ⊗ₘ K := by
  let O := chamberBlockObserve I T a b
  let U := chamberBlockSegment (a := a) I hbt
  have hO : Measurable O := measurable_chamberBlockObserve I T a b
  have hU : Measurable U := measurable_chamberBlockSegment I hbt
  let : IsProbabilityMeasure (brownianChamberEntranceMeasure (N + 1) s) :=
    brownianChamberEntranceMeasure_isProbabilityMeasure (N + 1) s hs
  let : IsMarkovKernel (brownianChamberDoobPathKernel (N + 1) T) :=
    brownianChamberDoobPathKernel_isMarkov (N + 1) T
  let : IsProbabilityMeasure (brownianChamberEntranceWindow (N + 1) s T) :=
    brownianChamberEntranceWindow_isProbabilityMeasure (N + 1) s T hs
  let : IsProbabilityMeasure ((brownianChamberEntranceWindow (N + 1) s T).map O) :=
    (Measure.isProbabilityMeasure_map_iff hO.aemeasurable).2 inferInstance
  -- Integrate a measurable test against the mixture and its exterior marginal.
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (hO.prodMk hU), Measure.lintegral_compProd hf,
    lintegral_map (hf.lintegral_kernel_prod_right' (κ := K)) hO]
  unfold brownianChamberEntranceWindow
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) (show Measurable (fun X => f (O X,
    U X)) from hf.comp (hO.prodMk hU)).aemeasurable,
    Measure.lintegral_bind (Kernel.aemeasurable _)
      (show Measurable (fun X => ∫⁻ z, f (O X, z) ∂K (O X)) from (hf.lintegral_kernel_prod_right' (κ
        := K)).comp hO).aemeasurable]
  apply lintegral_congr
  intro x
  let : IsProbabilityMeasure (brownianChamberDoobPathLaw T x) := ⟨brownianChamberDoobPathLaw_mass T
    x⟩
  let : IsProbabilityMeasure ((brownianChamberDoobPathLaw T x).map O) :=
    (Measure.isProbabilityMeasure_map_iff hO.aemeasurable).2 inferInstance
  rw [brownianChamberDoobPathKernel_apply]
  rw [← lintegral_map hf (hO.prodMk hU), hjoint x, Measure.lintegral_compProd hf,
    lintegral_map (hf.lintegral_kernel_prod_right' (κ := K)) hO]

/-- Under the entrance exterior marginal, the independent endpoint bridges
have positive order probability, by `brownianChamberDoob_block_gibbs` and
`brownianChamberEntranceWindow`. -/
theorem brownianChamberEntrance_block_order_pos (N : ℕ) (I : Finset (Fin (N + 1)))
    {T a b s : ℝ≥0} (hab : a < b) (hbt : b ≤ T) :
    ∀ᵐ o ∂(brownianChamberEntranceWindow (N + 1) s T).map (chamberBlockObserve I T a b),
      0 < (Measure.pi fun i =>
        (brownianBridgeLaw (show (a : ℝ) < b from hab) (interiorBlockEndpoints hab hbt o i).1
          (interiorBlockEndpoints hab hbt o i).2 DL.standardWienerPathLaw :
            Measure (InteriorBlockWindow a b))) {z | chamberBlockInteriorOrder hbt o z} := by
  let R := chamberBlockRestrictedBridge I DL.standardWienerPathLaw hab hbt
  let p := fun o : InteriorBlockObservation I T a b => 0 < R o Set.univ
  have hp : MeasurableSet {o | p o} := measurableSet_lt measurable_const (Kernel.measurable_coe R
    MeasurableSet.univ)
  have heq (o : InteriorBlockObservation I T a b) : p o ↔
      0 < (Measure.pi fun i =>
        (brownianBridgeLaw (show (a : ℝ) < b from hab) (interiorBlockEndpoints hab hbt o i).1
          (interiorBlockEndpoints hab hbt o i).2 DL.standardWienerPathLaw :
            Measure (InteriorBlockWindow a b))) {z | chamberBlockInteriorOrder hbt o z} := by
    simp only [p, R, chamberBlockRestrictedBridge_apply, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter]
  -- Transfer the fixed-start positive-mass certificate through the entrance mixture.
  apply Filter.Eventually.mono ?_ (fun o ho => (heq o).mp ho)
  apply (ae_map_iff (measurable_chamberBlockObserve I T a b).aemeasurable hp).2
  unfold brownianChamberEntranceWindow
  apply Measure.ae_comp_of_ae_ae ((measurable_chamberBlockObserve I T a b) hp)
  apply Filter.Eventually.of_forall
  intro x
  rw [brownianChamberDoobPathKernel_apply]
  apply (ae_map_iff (measurable_chamberBlockObserve I T a b).aemeasurable hp).1
  obtain ⟨_, _, hpos, _, _⟩ := brownianChamberDoob_block_gibbs N I hab hbt x
  filter_upwards [hpos] with o ho
  exact (heq o).mpr ho.1

/-- The positive-time entrance window has the conditional block bridge law,
by `brownianChamberEntrance_block_joint_common` and
`brownianChamberEntrance_block_order_pos`. -/
theorem brownianChamberEntrance_block_gibbs (N : ℕ) (I : Finset (Fin (N + 1)))
    {T a b s : ℝ≥0} (hab : a < b) (hbt : b ≤ T) (hs : 0 < s) :
    let Q := brownianChamberEntranceWindow (N + 1) s T
    letI : IsProbabilityMeasure Q := brownianChamberEntranceWindow_isProbabilityMeasure (N + 1) s T
      hs
    let O := chamberBlockObserve I T a b
    let U := chamberBlockSegment I hbt
    let F := fun o : InteriorBlockObservation I T a b => Measure.pi fun i =>
      (brownianBridgeLaw (show (a : ℝ) < b from hab) (interiorBlockEndpoints hab hbt o i).1
        (interiorBlockEndpoints hab hbt o i).2 DL.standardWienerPathLaw :
          Measure (InteriorBlockWindow a b))
    let E := fun o => {z | chamberBlockInteriorOrder hbt o z}
    ∃ K : Kernel (InteriorBlockObservation I T a b) ({i // i ∈ I} → InteriorBlockWindow a b),
      IsMarkovKernel K ∧
      (∀ᵐ o ∂Q.map O, 0 < F o (E o) ∧
        K o = (F o (E o))⁻¹ • (F o).restrict (E o)) ∧
      Q.map (fun X => (O X, U X)) = (Q.map O) ⊗ₘ K ∧
      condDistrib U O Q =ᵐ[Q.map O] K := by
  intro Q O U F E
  let : IsProbabilityMeasure Q := brownianChamberEntranceWindow_isProbabilityMeasure (N + 1) s T hs
  -- Choose the same normalized bridge kernel for every entrance vector.
  obtain ⟨K, hK, hformula⟩ := brownianChamber_common_block_kernel N I hab hbt
  let : IsMarkovKernel K := hK
  have hjoint : Q.map (fun X => (O X, U X)) = (Q.map O) ⊗ₘ K := by
    apply brownianChamberEntrance_block_joint_common N I hbt hs K
    intro x
    exact brownianChamberDoob_block_joint_common N I hab hbt K hformula x
  -- The bridge order mass is positive on the mixed exterior marginal.
  have hpos : ∀ᵐ o ∂Q.map O, 0 < F o (E o) :=
    brownianChamberEntrance_block_order_pos N I hab hbt
  refine ⟨K, hK, ?_, hjoint, ?_⟩
  · filter_upwards [hpos] with o ho
    exact ⟨ho, hformula o (ne_of_gt ho)⟩
  · exact condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
      (measurable_chamberBlockObserve I T a b) (measurable_chamberBlockSegment I hbt) hjoint

end PathLaws
