/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberBridge
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianOrderedBridgePositivity
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.Provider.BridgeEndpoints

/-! # Ordered Brownian bridge laws -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.DL

/-- A product bridge with a nonascending terminal vector assigns zero mass to
ordered paths, by `ae_brownianBridge_product_endpoint`. -/
theorem brownianBridge_product_ordered_eq_zero_of_not_strictMono {n : ℕ}
    (T : ℝ≥0) (hT : (0 : ℝ) < T) (x y : Fin n → ℝ)
    (hy : ¬ StrictMono y) :
    (Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i)
      standardWienerPathLaw : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)))
      {X | ∀ u : Icc (0 : ℝ) (T : ℝ), StrictMono (fun i => X i u)} = 0 := by
  let A := {X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) |
    ∀ u : Icc (0 : ℝ) (T : ℝ), StrictMono (fun i => X i u)}
  let Q := Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i)
    standardWienerPathLaw : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
  -- Terminal pinning contradicts strict order at the terminal time.
  have hz : ∀ᵐ X ∂Q, X ∉ A := by
    filter_upwards [ae_brownianBridge_product_endpoint T hT x y] with X hX hXA
    apply hy
    rw [← hX]
    exact hXA ⟨T, T.val_nonneg, le_rfl⟩
  exact measure_eq_zero_iff_ae_notMem.mpr hz


/-- The independent bridge product restricted to strict order, as in
`lintegral_brownianBridge_product_ordered`. -/
noncomputable def orderedBridgeRestricted {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x y : Fin n → ℝ) :
    Measure (Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ)) :=
  (Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw :
    Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))).restrict
      {X | ∀ u : Icc (0 : ℝ) (T : ℝ), StrictMono (fun i => X i u)}

/-- The restricted independent bridge law depends measurably on its endpoint,
by `measurable_lintegral_brownianBridge_product_ordered`. -/
theorem measurable_orderedBridgeRestricted {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x : Fin n → ℝ) :
    Measurable (orderedBridgeRestricted T hT x) := by
  -- Test the measure-valued map on measurable sets.
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have h := measurable_lintegral_brownianBridge_product_ordered T hT x
    (s.indicator fun _ => (1 : ℝ≥0∞)) (measurable_const.indicator hs)
  simp_rw [lintegral_indicator hs, lintegral_one, Measure.restrict_apply_univ] at h
  exact h

/-- The normalized restriction of the actual bridge product, with input
restricted to ascending endpoints, as in `ordered_bridge_paths_pos`. -/
noncomputable def orderedBrownianBridgeKernel {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x : Fin n → ℝ) :
    Kernel {y : Fin n → ℝ // StrictMono y}
      (Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ)) where
  toFun y := ((orderedBridgeRestricted T hT x y.val) univ)⁻¹ •
    orderedBridgeRestricted T hT x y.val
  measurable' := by
    -- Measurability follows from the restricted law and its total mass.
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [smul_apply, smul_eq_mul]
    have hm : Measurable (fun y : {y : Fin n → ℝ // StrictMono y} =>
        orderedBridgeRestricted T hT x y.val) :=
      (measurable_orderedBridgeRestricted T hT x).comp measurable_subtypeVal
    exact ((Measure.measurable_coe MeasurableSet.univ).comp hm).inv.mul
      ((Measure.measurable_coe hs).comp hm)

/-- The ordered bridge kernel is a probability kernel for ascending starts,
by `ordered_bridge_paths_pos`. -/
theorem orderedBrownianBridgeKernel_isMarkov {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x : Fin n → ℝ) (hx : StrictMono x) :
    IsMarkovKernel (orderedBrownianBridgeKernel T hT x) := by
  constructor
  intro y
  let μ := orderedBridgeRestricted T hT x y.val
  have hp : 0 < μ univ := by
    simpa only [μ, orderedBridgeRestricted, Measure.restrict_apply_univ] using
      ordered_bridge_paths_pos T hT x y.val hx y.property
  have htop : μ univ ≠ ∞ := by
    exact ne_of_lt (lt_of_le_of_lt (by
      change (Measure.pi fun i => (brownianBridgeLaw hT (x i) (y.val i)
        standardWienerPathLaw : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))).restrict _ univ ≤ _
      exact Measure.restrict_le_self _ ) (measure_lt_top _ _))
  constructor
  change (μ univ)⁻¹ * μ univ = 1
  exact ENNReal.inv_mul_cancel hp.ne' htop


/-- Samples of the ordered bridge kernel have the prescribed initial and final
vectors and remain ordered, by `brownianBridgeLaw_endpoints_ae` and
`measurableSet_ordered_paths`. -/
theorem ae_orderedBrownianBridgeKernel {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x : Fin n → ℝ)
    (y : {y : Fin n → ℝ // StrictMono y}) :
    ∀ᵐ X ∂orderedBrownianBridgeKernel T hT x y,
      (∀ i, X i ⟨0, le_rfl, hT.le⟩ = x i) ∧
      (∀ i, X i ⟨T, T.val_nonneg, le_rfl⟩ = y.val i) ∧
      (∀ u, StrictMono (fun i => X i u)) := by
  let Q := Measure.pi fun i => (brownianBridgeLaw hT (x i) (y.val i)
    standardWienerPathLaw : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
  let A := {X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) |
    ∀ u : Icc (0 : ℝ) (T : ℝ), StrictMono (fun i => X i u)}
  -- The coordinate bridge laws carry both endpoint conditions.
  have he : ∀ᵐ X ∂Q, ∀ i, X i ⟨0, le_rfl, hT.le⟩ = x i ∧
      X i ⟨T, T.val_nonneg, le_rfl⟩ = y.val i := by
    apply Filter.eventually_all.mpr
    intro i
    exact Measure.tendsto_eval_ae_ae (μ := fun j => (brownianBridgeLaw hT (x j) (y.val j)
      standardWienerPathLaw : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))) (i := i)
      (PathLaws.Provider.brownianBridgeLaw_endpoints_ae standardWienerPathLaw
        standardWienerPathLaw_isBrownian hT (x i) (y.val i))
  -- Restriction enforces order, and scaling preserves both almost-sure claims.
  have hs : ∀ᵐ X ∂Q.restrict A, (∀ i, X i ⟨0, le_rfl, hT.le⟩ = x i) ∧
      (∀ i, X i ⟨T, T.val_nonneg, le_rfl⟩ = y.val i) ∧ ∀ u, StrictMono (fun i => X i u) := by
    filter_upwards [ae_restrict_of_ae (s := A) he,
      ae_restrict_mem (μ := Q) (measurableSet_ordered_paths : MeasurableSet A)] with X hX hA
    exact ⟨fun i => (hX i).1, fun i => (hX i).2, hA⟩
  exact Measure.ae_smul_measure hs _


/-- Multiplying the normalized kernel by the survival mass recovers the
restricted bridge product, by `ordered_bridge_paths_pos`. -/
theorem orderedBrownianBridgeKernel_smul {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x : Fin n → ℝ) (hx : StrictMono x)
    (y : {y : Fin n → ℝ // StrictMono y}) :
    (orderedBridgeRestricted T hT x y.val univ) •
      orderedBrownianBridgeKernel T hT x y = orderedBridgeRestricted T hT x y.val := by
  let μ := orderedBridgeRestricted T hT x y.val
  have hp : 0 < μ univ := by
    simpa only [μ, orderedBridgeRestricted, Measure.restrict_apply_univ] using
      ordered_bridge_paths_pos T hT x y.val hx y.property
  have htop : μ univ ≠ ∞ := by
    exact ne_of_lt (lt_of_le_of_lt (by
      change (Measure.pi fun i => (brownianBridgeLaw hT (x i) (y.val i)
        standardWienerPathLaw : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))).restrict _ univ ≤ _
      exact Measure.restrict_le_self _) (measure_lt_top _ _))
  -- The survival mass is finite and positive, so normalization cancels.
  change (μ univ) • ((μ univ)⁻¹ • μ) = μ
  rw [smul_smul, ENNReal.mul_inv_cancel hp.ne' htop, one_smul]


/-- The terminal law of the killed compact path product is supported on the
ascending chamber, by `measurableSet_ordered_paths`. -/
theorem ae_brownian_chamber_killed_endpoint {n : ℕ} (T : ℝ≥0)
    (x : Fin n → ℝ) :
    ∀ᵐ y ∂(((Measure.pi fun i => (standardWienerPathLaw : Measure NonnegativePath).map
      (brownianChamberPath T (x i))).restrict
        {X | ∀ u : Icc (0 : ℝ) (T : ℝ), StrictMono (fun i => X i u)}).map
          (fun X => fun i => X i ⟨T, T.val_nonneg, le_rfl⟩)), StrictMono y := by
  let A := {X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) |
    ∀ u : Icc (0 : ℝ) (T : ℝ), StrictMono (fun i => X i u)}
  let Q := Measure.pi fun i => (standardWienerPathLaw : Measure NonnegativePath).map
    (brownianChamberPath T (x i))
  let e := fun X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
    fun i => X i ⟨T, T.val_nonneg, le_rfl⟩
  have he : Measurable e := measurable_pi_iff.mpr fun i =>
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  have hc : MeasurableSet {y : Fin n → ℝ | StrictMono y} := by
    change MeasurableSet {y : Fin n → ℝ | ∀ i j, i < j → y i < y j}
    simp_rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  -- Transfer order at the terminal time through the measurable evaluation map.
  apply (ae_map_iff he.aemeasurable hc).2
  filter_upwards [ae_restrict_mem (μ := Q) (measurableSet_ordered_paths : MeasurableSet A)] with X
    hX
  exact hX ⟨T, T.val_nonneg, le_rfl⟩


/-- The killed compact Brownian path measure is the mixture of the ordered
bridge kernel against its actual killed endpoint law, using
`lintegral_brownianBridge_product_ordered` and
`brownian_chamber_endpoint_bridge_density`. The zero extension is used only
outside the chamber, where the endpoint law has no mass. -/
theorem lintegral_orderedBrownianBridgeKernel {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x : Fin n → ℝ) (hx : StrictMono x)
    (F : (Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ)) → ℝ≥0∞) (hF : Measurable F) :
    let A := {X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) |
      ∀ u : Icc (0 : ℝ) (T : ℝ), StrictMono (fun i => X i u)}
    let E := ((Measure.pi fun i => (standardWienerPathLaw : Measure NonnegativePath).map
      (brownianChamberPath T (x i))).restrict A).map
        (fun X => fun i => X i ⟨T, T.val_nonneg, le_rfl⟩)
    (∫⁻ w, A.indicator F (fun i => brownianChamberPath T (x i) (w i))
      ∂(brownianRowLaw n : Measure (Fin n → NonnegativePath))) =
    ∫⁻ y, Function.extend (Subtype.val : {y : Fin n → ℝ // StrictMono y} → Fin n → ℝ)
      (fun z => ∫⁻ X, F X ∂orderedBrownianBridgeKernel T hT x z) (fun _ => 0) y ∂E := by
  classical
  intro A E
  let C : Set (Fin n → ℝ) := {y | StrictMono y}
  let p := fun y : Fin n → ℝ => (orderedBridgeRestricted T hT x y) univ
  let g := fun z : C => ∫⁻ X, F X ∂orderedBrownianBridgeKernel T hT x z
  let G := Function.extend (Subtype.val : C → Fin n → ℝ) g (fun _ => 0)
  have hC : MeasurableSet C := by
    change MeasurableSet {y : Fin n → ℝ | ∀ i j, i < j → y i < y j}
    simp_rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  have hg : Measurable g := (Measure.measurable_lintegral hF).comp
    (orderedBrownianBridgeKernel T hT x).measurable
  have hG : Measurable G := (MeasurableEmbedding.subtypeVal hC).measurable_extend hg
    measurable_const
  have hp : Measurable p := (Measure.measurable_coe MeasurableSet.univ).comp
    (measurable_orderedBridgeRestricted T hT x)
  -- Rewrite the killed endpoint law as Gaussian endpoints weighted by survival.
  have hE : E = (Measure.pi fun i => gaussianReal (x i) T).withDensity p := by
    simpa only [E, p, orderedBridgeRestricted, Measure.restrict_apply_univ] using
      brownian_chamber_endpoint_bridge_density T hT x
  change (∫⁻ w, A.indicator F (fun i => brownianChamberPath T (x i) (w i))
    ∂(brownianRowLaw n : Measure (Fin n → NonnegativePath))) = ∫⁻ y, G y ∂E
  rw [hE, lintegral_withDensity_eq_lintegral_mul _ hp hG,
    lintegral_brownianBridge_product_ordered T hT x F hF]
  -- On the chamber, normalization cancels; outside it, pinning gives zero mass.
  symm
  apply lintegral_congr
  intro y
  by_cases hy : StrictMono y
  · have hext : G y = g ⟨y, hy⟩ := Subtype.val_injective.extend_apply g (fun _ => 0) ⟨y, hy⟩
    rw [show (p * G) y = p y * G y from rfl, hext]
    change _ = ∫⁻ X, F X ∂orderedBridgeRestricted T hT x y
    rw [← orderedBrownianBridgeKernel_smul T hT x hx ⟨y, hy⟩, lintegral_smul_measure]
    rfl
  · have hz := brownianBridge_product_ordered_eq_zero_of_not_strictMono T hT x y hy
    have hp0 : p y = 0 := by simpa only [p, orderedBridgeRestricted, Measure.restrict_apply_univ]
      using hz
    have hQ : orderedBridgeRestricted T hT x y = 0 := by
      apply Measure.measure_univ_eq_zero.mp
      exact hp0
    change (p * G) y = ∫⁻ X, F X ∂orderedBridgeRestricted T hT x y
    simp only [Pi.mul_apply, hp0, zero_mul, hQ, lintegral_zero_measure]

end PathLaws.DL
