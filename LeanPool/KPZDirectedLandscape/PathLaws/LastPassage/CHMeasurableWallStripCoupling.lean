/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHStripNoWallCoupling
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHMeasurableWallConditioning
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHWallLipschitzApproximation
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHLeastConcaveMajorant
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVPhysicalBridgeDomination
import Mathlib.Topology.Order.ProjIcc

/-! # Corwin–Hammond strip comparisons for the original wall

The paper numbers rows from the top, starting at one. The strip providers
use increasing rows on `Fin (n + 1)`. Paper row `j` is Lean row `n + 1 - j`,
so the bottom is row zero and the top is `Fin.last n`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter PathLaws.BrownianBridgeGibbs
open PathLaws.AvoidingWalk
open scoped Topology NNReal

namespace PathLaws.DL

private abbrev Rows (n : ℕ) (T : ℝ) := Fin (n + 1) → C(Icc (0 : ℝ) T, ℝ)

private abbrev physicalProduct {n : ℕ} {T : ℝ} (hT : 0 < T) (x y : Fin (n + 1) → ℝ) :
    Measure (Rows n T) :=
  Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw : Measure _)

private abbrev unitProduct {n : ℕ} {T : ℝ} (hT : 0 < T) (x y : Fin (n + 1) → ℝ) :
    Measure (Rows n 1) :=
  Measure.pi fun i => unitBridgeKernel standardWienerPathLaw (⟨T, hT⟩, (x i, y i))

private def strips (T : ℝ) : Set (Icc (0 : ℝ) T) :=
  {t | t.val ≤ 1 ∨ T - 1 ≤ t.val}

private def stripOrder {n : ℕ} {T : ℝ} : Set (Rows n T) :=
  {p | ∀ t ∈ strips T, StrictMono (fun i => p i t)}

private def stripAvoidance {n : ℕ} {T : ℝ} (w : Icc (0 : ℝ) T → ℝ) : Set (Rows n T) :=
  {p | (∀ t ∈ strips T, StrictMono (fun i => p i t)) ∧ ∀ t ∈ strips T, w t < p 0 t}

private theorem strips_compact (T : ℝ) : IsCompact (strips T) :=
  ((isClosed_le continuous_subtype_val continuous_const).union
    (isClosed_le continuous_const continuous_subtype_val)).isCompact

private theorem measurableSet_stripAvoidance {n : ℕ} {T : ℝ} (hT : 0 < T)
    (w : C(Icc (0 : ℝ) T, ℝ)) : MeasurableSet (stripAvoidance (n := n) w) := by
  -- For a continuous wall, compactness makes strict and uniform clearance equivalent.
  let V : Set C(Icc (0 : ℝ) T, ℝ) := {p | ∀ t ∈ strips T, w t < p t}
  have hV : MeasurableSet V := by
    have he : V = {p | ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ strips T, w t + δ ≤ p t} := by
      ext p
      constructor
      · intro hp
        obtain ⟨δ, hδ, hδp⟩ := (strips_compact T).exists_forall_le'
          ((p.continuous.sub w.continuous).continuousOn)
          (fun t ht => sub_pos.mpr (hp t ht))
        exact ⟨δ, hδ, fun t ht => add_le_of_le_sub_left (hδp t ht)⟩
      · rintro ⟨δ, hδ, hp⟩ t ht
        exact (lt_add_of_pos_right _ hδ).trans_le (hp t ht)
    rw [he]
    exact measurableSet_continuousMap_uniform_wall_clearance (strips T) w
  exact (measurableSet_compact_strict_row_order (T := ⟨T, hT.le⟩)
    (strips T) (strips_compact T)).inter (hV.preimage (measurable_pi_apply 0))

private def restoreRows {n : ℕ} {T : ℝ} (hT : 0 < T) (p : Rows n 1) : Rows n T :=
  fun i => (p i).comp (dvInverseBridgeTime hT)

private theorem measurable_restoreRows {n : ℕ} {T : ℝ} (hT : 0 < T) :
    Measurable (restoreRows (n := n) hT) :=
  Measurable.of_eval fun i =>
    (ContinuousMap.continuous_precomp (dvInverseBridgeTime hT)).measurable.comp
      (measurable_pi_apply i)

private theorem map_restoreRows_product {n : ℕ} {T : ℝ} (hT : 0 < T)
    (x y : Fin (n + 1) → ℝ) :
    (unitProduct hT x y).map (restoreRows hT) = physicalProduct hT x y := by
  -- The scalar bridge law changes clock independently in every row.
  change (unitProduct hT x y).map (fun p i => (p i).comp (dvInverseBridgeTime hT)) = _
  rw [Measure.pi_map_pi (fun _ =>
    (ContinuousMap.continuous_precomp (dvInverseBridgeTime hT)).measurable.aemeasurable)]
  apply congrArg Measure.pi
  funext i
  have hmap := map_bridgeTimeChange_brownianBridgeLaw standardWienerPathLaw hT (x i) (y i)
  simp only [sub_zero] at hmap
  rw [← hmap, Measure.map_map (ContinuousMap.continuous_precomp _).measurable
    (continuous_bridgeTimeChange hT).measurable]
  have hinv : (fun p : C(Icc (0 : ℝ) 1, ℝ) => p.comp (dvInverseBridgeTime hT)) ∘
      bridgeTimeChange hT = id := by
    funext p
    ext t
    change p (bridgeUnitTime hT (dvInverseBridgeTime hT t)) = p t
    rw [bridgeUnitTime_dvInverseBridgeTime]
  rw [hinv, Measure.map_id]

private theorem mem_strips_bridgeUnitTime {T : ℝ} (hT : 0 < T)
    (u : Icc (0 : ℝ) 1) :
    bridgeUnitTime hT u ∈ strips T ↔ u ∈ stripGapSet (1 / T) ((T - 1) / T) := by
  -- Multiplying either normalized cut by the duration gives its physical cut.
  change (0 + (T - 0) * u.val ≤ 1 ∨ T - 1 ≤ 0 + (T - 0) * u.val) ↔
    (u.val ≤ 1 / T ∨ (T - 1) / T ≤ u.val)
  simp only [zero_add, sub_zero, le_div_iff₀ hT, div_le_iff₀ hT, mul_comm T]

private theorem forall_strips_iff_unit {T : ℝ} (hT : 0 < T) (P : Icc (0 : ℝ) T → Prop) :
    (∀ t ∈ strips T, P t) ↔
      ∀ u ∈ stripGapSet (1 / T) ((T - 1) / T), P (bridgeUnitTime hT u) := by
  constructor
  · intro hp u hu
    exact hp _ ((mem_strips_bridgeUnitTime hT u).mpr hu)
  · intro hp t ht
    have hu : dvInverseBridgeTime hT t ∈ stripGapSet (1 / T) ((T - 1) / T) := by
      apply (mem_strips_bridgeUnitTime hT _).mp
      rwa [bridgeUnitTime_dvInverseBridgeTime]
    simpa only [bridgeUnitTime_dvInverseBridgeTime] using hp _ hu

private theorem preimage_restoreRows_order {n : ℕ} {T : ℝ} (hT : 0 < T) :
    restoreRows (n := n) hT ⁻¹' stripOrder =
      {p | ∀ u ∈ stripGapSet (1 / T) ((T - 1) / T), StrictMono (fun i => p i u)} := by
  ext p
  change (∀ t ∈ strips T, StrictMono (fun i => p i (dvInverseBridgeTime hT t))) ↔ _
  rw [forall_strips_iff_unit hT]
  simp only [dvInverseBridgeTime_bridgeUnitTime, mem_ofPred_eq]

private theorem preimage_restoreRows_avoidance {n : ℕ} {T : ℝ} (hT : 0 < T)
    (w : C(Icc (0 : ℝ) T, ℝ)) :
    restoreRows (n := n) hT ⁻¹' stripAvoidance w =
      {p | ∀ u ∈ stripGapSet (1 / T) ((T - 1) / T),
        (∀ i, bridgeTimeChange hT w u < p i u) ∧ StrictMono (fun i => p i u)} := by
  ext p
  change ((∀ t ∈ strips T, StrictMono (fun i => p i (dvInverseBridgeTime hT t))) ∧
    ∀ t ∈ strips T, w t < p 0 (dvInverseBridgeTime hT t)) ↔ _
  rw [forall_strips_iff_unit hT, forall_strips_iff_unit hT]
  simp only [dvInverseBridgeTime_bridgeUnitTime, mem_ofPred_eq]
  -- On ordered rows, clearance of row zero gives clearance of every row.
  constructor
  · rintro ⟨ho, hw⟩ u hu
    exact ⟨fun i => (hw u hu).trans_le ((ho u hu).monotone (Fin.zero_le i)), ho u hu⟩
  · intro hp
    exact ⟨fun u hu => (hp u hu).2, fun u hu => (hp u hu).1 0⟩

private theorem restore_strip_coupling {n : ℕ} {T : ℝ} (hT : 0 < T)
    (x y X Y : Fin (n + 1) → ℝ) {A B : Set (Rows n T)}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (R : ProbabilityMeasure (Rows n 1 × Rows n 1))
    (hR₁ : (R.map Prod.fst : Measure _) = cond (unitProduct hT x y) (restoreRows hT ⁻¹' A))
    (hR₂ : (R.map Prod.snd : Measure _) = cond (unitProduct hT X Y) (restoreRows hT ⁻¹' B))
    (hRord : (R : Measure (Rows n 1 × Rows n 1)) {z | ∀ i t, z.1 i t ≤ z.2 i t} = 1) :
    ∃ Q : ProbabilityMeasure (Rows n T × Rows n T),
      (Q.map Prod.fst : Measure _) = cond (physicalProduct hT x y) A ∧
      (Q.map Prod.snd : Measure _) = cond (physicalProduct hT X Y) B ∧
      (Q : Measure (Rows n T × Rows n T)) {z | ∀ i t, z.1 i t ≤ z.2 i t} = 1 := by
  let F := fun z : Rows n 1 × Rows n 1 => (restoreRows hT z.1, restoreRows hT z.2)
  have hm := measurable_restoreRows (n := n) hT
  have hF : Measurable F := (hm.comp measurable_fst).prodMk (hm.comp measurable_snd)
  refine ⟨R.map F, ?_, ?_, ?_⟩
  · -- Conditioning commutes with restoring the clock on the first projection.
    change Measure.map Prod.fst (Measure.map F (R : Measure (Rows n 1 × Rows n 1))) = _
    rw [Measure.map_map measurable_fst hF]
    change Measure.map (restoreRows hT ∘ Prod.fst) (R : Measure (Rows n 1 × Rows n 1)) = _
    rw [← Measure.map_map hm measurable_fst]
    change Measure.map (restoreRows hT) (R.map Prod.fst : Measure (Rows n 1)) = _
    rw [hR₁, map_cond_preimage _ _ hm _ hA, map_restoreRows_product]
  · -- The second projection uses its own product and strip event.
    change Measure.map Prod.snd (Measure.map F (R : Measure (Rows n 1 × Rows n 1))) = _
    rw [Measure.map_map measurable_snd hF]
    change Measure.map (restoreRows hT ∘ Prod.snd) (R : Measure (Rows n 1 × Rows n 1)) = _
    rw [← Measure.map_map hm measurable_snd]
    change Measure.map (restoreRows hT) (R.map Prod.snd : Measure (Rows n 1)) = _
    rw [hR₂, map_cond_preimage _ _ hm _ hB, map_restoreRows_product]
  · -- Every restored evaluation is the original height at the inverse clock.
    change Measure.map F (R : Measure (Rows n 1 × Rows n 1)) {z | ∀ i t, z.1 i t ≤ z.2 i t} = 1
    rw [Measure.map_apply hF (isClosed_interpolated_order (n + 1) T).measurableSet]
    apply le_antisymm
    · calc
        _ ≤ (R : Measure (Rows n 1 × Rows n 1)) univ := measure_mono (subset_univ _)
        _ = 1 := measure_univ
    · rw [← hRord]
      exact measure_mono fun z hz i t => hz i (dvInverseBridgeTime hT t)

private theorem physical_same_wall_coupling {n : ℕ} {T : ℝ} (hT : 0 < T)
    (w : C(Icc (0 : ℝ) T, ℝ)) (x y X Y : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (hy : StrictMono y) (hX : StrictMono X) (hY : StrictMono Y)
    (hxw : w ⟨0, le_rfl, hT.le⟩ < x 0) (hyw : w ⟨T, hT.le, le_rfl⟩ < y 0)
    (hxx : ∀ i, x i ≤ X i) (hyy : ∀ i, y i ≤ Y i) :
    ∃ Q : ProbabilityMeasure (Rows n T × Rows n T),
      (Q.map Prod.fst : Measure _) = cond (physicalProduct hT x y) (stripAvoidance w) ∧
      (Q.map Prod.snd : Measure _) = cond (physicalProduct hT X Y) (stripAvoidance w) ∧
      (Q : Measure (Rows n T × Rows n T)) {z | ∀ i t, z.1 i t ≤ z.2 i t} = 1 := by
  -- Use the continuous projection to the physical interval in the real-wall API.
  let w' := IccExtend hT.le w
  have hw' : ContinuousOn w' (Icc 0 T) := (continuous_IccExtend_iff.mpr w.continuous).continuousOn
  have hback : (⟨fun t => w' t.val, hw'.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ)) = w := by
    ext t
    exact IccExtend_of_mem hT.le w t.property
  have hx' : ∀ i, w' 0 < x i := fun i =>
    (by simpa only [w', IccExtend_left] using hxw :
      w' 0 < x 0).trans_le (hx.monotone (Fin.zero_le i))
  have hy' : ∀ i, w' T < y i := fun i =>
    (by simpa only [w', IccExtend_right] using hyw :
      w' T < y 0).trans_le (hy.monotone (Fin.zero_le i))
  obtain ⟨R, h₁, h₂, hord⟩ := brownian_strip_avoiding_bridge_ordered_coupling
    T hT n (1 / T) ((T - 1) / T) (by positivity) w' w' hw' hw'
    x y X Y hx hy hX hY hx' hy' (fun i => (hx' i).trans_le (hxx i))
    (fun i => (hy' i).trans_le (hyy i)) hxx hyy (fun _ _ => le_rfl)
  rw [hback] at h₁ h₂
  exact restore_strip_coupling hT x y X Y (measurableSet_stripAvoidance hT w)
    (measurableSet_stripAvoidance hT w) R
    (by rwa [preimage_restoreRows_avoidance]) (by rwa [preimage_restoreRows_avoidance]) hord

private theorem physical_no_wall_to_wall_coupling {n : ℕ} {T : ℝ} (hT : 0 < T)
    (w : C(Icc (0 : ℝ) T, ℝ)) (x y X Y : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (hy : StrictMono y) (hX : StrictMono X) (hY : StrictMono Y)
    (hXw : w ⟨0, le_rfl, hT.le⟩ < X 0) (hYw : w ⟨T, hT.le, le_rfl⟩ < Y 0)
    (hxx : ∀ i, x i ≤ X i) (hyy : ∀ i, y i ≤ Y i) :
    ∃ Q : ProbabilityMeasure (Rows n T × Rows n T),
      (Q.map Prod.fst : Measure _) = cond (physicalProduct hT x y) stripOrder ∧
      (Q.map Prod.snd : Measure _) = cond (physicalProduct hT X Y) (stripAvoidance w) ∧
      (Q : Measure (Rows n T × Rows n T)) {z | ∀ i t, z.1 i t ≤ z.2 i t} = 1 := by
  -- Only the upper endpoints need clearance for the order-only comparison.
  let w' := IccExtend hT.le w
  have hw' : ContinuousOn w' (Icc 0 T) := (continuous_IccExtend_iff.mpr w.continuous).continuousOn
  have hback : (⟨fun t => w' t.val, hw'.domRestrict⟩ : C(Icc (0 : ℝ) T, ℝ)) = w := by
    ext t
    exact IccExtend_of_mem hT.le w t.property
  have hX' : ∀ i, w' 0 < X i := fun i =>
    (by simpa only [w', IccExtend_left] using hXw :
      w' 0 < X 0).trans_le (hX.monotone (Fin.zero_le i))
  have hY' : ∀ i, w' T < Y i := fun i =>
    (by simpa only [w', IccExtend_right] using hYw :
      w' T < Y 0).trans_le (hY.monotone (Fin.zero_le i))
  obtain ⟨R, h₁, h₂, hord⟩ := brownian_strip_avoiding_bridge_ordered_coupling_no_wall_to_wall
    T hT n (1 / T) ((T - 1) / T) (by positivity) w' hw'
    x y X Y hx hy hX hY hX' hY' hxx hyy
  rw [hback] at h₂
  exact restore_strip_coupling hT x y X Y
    (measurableSet_compact_strict_row_order (T := ⟨T, hT.le⟩) (strips T) (strips_compact T))
    (measurableSet_stripAvoidance hT w) R
    (by rwa [preimage_restoreRows_order]) (by rwa [preimage_restoreRows_avoidance]) hord

private theorem tendsto_cond_of_eventually_mem_iff {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Set Ω) (B : Set Ω) (hA : ∀ j, MeasurableSet (A j)) (hB : MeasurableSet B)
    (hpos : ∀ j, 0 < μ (A j)) (hBpos : 0 < μ B)
    (hmem : ∀ᵐ p ∂μ, ∀ᶠ j in atTop, p ∈ A j ↔ p ∈ B) :
    Tendsto (fun j => (⟨cond μ (A j), cond_isProbabilityMeasure (hpos j).ne'⟩ :
      ProbabilityMeasure Ω)) atTop
      (@nhds (ProbabilityMeasure Ω) _ ⟨cond μ B, cond_isProbabilityMeasure hBpos.ne'⟩) := by
  -- Integrate bounded tests against the almost-sure limits of the indicators.
  have htests (F : BoundedContinuousFunction Ω ℝ) :
      Tendsto (fun j => ∫ p in A j, F p ∂μ) atTop (𝓝 (∫ p in B, F p ∂μ)) := by
    simp only [← integral_indicator (hA _), ← integral_indicator hB]
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
    · exact fun j => (F.continuous.measurable.indicator (hA j)).aestronglyMeasurable
    · exact integrable_const _
    · exact fun j => Eventually.of_forall fun p =>
        (norm_indicator_le_norm_self _ _).trans (F.norm_coe_le_norm p)
    · filter_upwards [hmem] with p hp
      apply tendsto_const_nhds.congr'
      filter_upwards [hp] with j hj
      by_cases hb : p ∈ B
      · rw [indicator_of_mem hb, indicator_of_mem (hj.mpr hb)]
      · rw [indicator_of_notMem hb, indicator_of_notMem (fun ha => hb (hj.mp ha))]
  -- The constant test one gives convergence to a positive normalizing mass.
  have hden := htests (1 : BoundedContinuousFunction Ω ℝ)
  have hmass (E : Set Ω) : (∫ _ in E, (1 : ℝ) ∂μ) = (μ E).toReal := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
    rfl
  have hne : (∫ _ in B, (1 : ℝ) ∂μ) ≠ 0 := by
    rw [hmass]
    exact (ENNReal.toReal_pos hBpos.ne' (measure_ne_top _ _)).ne'
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro F
  change Tendsto (fun j => ∫ p, F p ∂(cond μ (A j))) atTop
    (𝓝 (∫ p, F p ∂(cond μ B)))
  have hquot (E : Set Ω) :
      (∫ p, F p ∂(cond μ E)) = (∫ p in E, F p ∂μ) / (∫ _ in E, (1 : ℝ) ∂μ) := by
    rw [ProbabilityTheory.cond, integral_smul_measure, hmass, ENNReal.toReal_inv,
      smul_eq_mul, div_eq_inv_mul]
  simp_rw [hquot]
  simp only [BoundedContinuousFunction.coe_one, Pi.one_apply] at hden
  exact (htests F).div hden hne

private theorem strips_nonempty {T : ℝ} (hT : 0 < T) : (strips T).Nonempty :=
  ⟨⟨0, le_rfl, hT.le⟩, Or.inl zero_le_one⟩

private def stripEnvelope {T : ℝ} (hT : 0 < T) {f g : Icc (0 : ℝ) T → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) (hfg : ∀ t, f t ≤ g t) (j : ℕ) : C(Icc (0 : ℝ) T, ℝ) :=
  ⟨chWallEnvelope (strips T) f K j,
    (chWallEnvelope_lipschitz (strips_nonempty hT) hg (fun t _ => hfg t) j).continuous⟩

private theorem strip_envelope_limit {n : ℕ} {T : ℝ} (hT : 0 < T)
    {f g : Icc (0 : ℝ) T → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) (hfg : ∀ t, f t ≤ g t)
    (x y : Fin (n + 1) → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (hxg : g ⟨0, le_rfl, hT.le⟩ < x 0) (hyg : g ⟨T, hT.le, le_rfl⟩ < y 0) :
    ∃ M : ℕ → ProbabilityMeasure (Rows n T), ∃ L : ProbabilityMeasure (Rows n T),
      (∀ j, (M j : Measure _) = cond (physicalProduct hT x y)
        (stripAvoidance (stripEnvelope hT hg hfg j))) ∧
      (L : Measure _) = cond (physicalProduct hT x y) (stripAvoidance f) ∧
      Tendsto M atTop (𝓝 L) := by
  let μ := physicalProduct hT x y
  let A := fun j => stripAvoidance (n := n) (stripEnvelope hT hg hfg j)
  let B : Set (Rows n T) := {p | (∀ t ∈ strips T, StrictMono (fun i => p i t)) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ strips T, f t + δ ≤ p 0 t}
  -- The product-conditioning theorem identifies the literal floor with uniform clearance.
  obtain ⟨hB, _, hAB, hpos, hcond⟩ := ch_bridge_product_measurable_wall_conditioning
    ⟨T, hT.le⟩ hT n x y hx hy (strips T) (strips_compact T) f ⟨g, hg.continuous⟩
    hfg hxg hyg
  change MeasurableSet B at hB
  change stripAvoidance f =ᵐ[μ] B at hAB
  change 0 < μ (stripAvoidance f) at hpos
  change cond μ (stripAvoidance f) = cond μ B at hcond
  have hBpos : 0 < μ B := by rwa [← measure_congr hAB]
  have hA (j : ℕ) : MeasurableSet (A j) :=
    measurableSet_stripAvoidance hT (stripEnvelope hT hg hfg j)
  -- Full-interval avoidance of the majorant gives positive mass for each envelope.
  have hApos (j : ℕ) : 0 < μ (A j) := by
    have hp := ordered_bridge_above_wall_pos (Nat.succ_pos n) ⟨T, hT.le⟩ hT
      x y hx hy ⟨g, hg.continuous⟩ hxg hyg
    refine hp.trans_le (measure_mono fun p h => ⟨fun t _ => h.1 t, fun t _ => ?_⟩)
    exact (chWallEnvelope_le (strips_nonempty hT) hg (fun q _ => hfg q) j t).trans_lt (h.2 t 0)
  -- Once a uniformly clearing path avoids an envelope, it avoids the entire tail.
  have hmem : ∀ᵐ p ∂μ, ∀ᶠ j in atTop, p ∈ A j ↔ p ∈ B := by
    filter_upwards [hAB] with p hp
    have hsubset (j : ℕ) (hj : p ∈ A j) : p ∈ B :=
      hp.mp ⟨hj.1, fun t ht =>
        (le_chWallEnvelope hg (fun q _ => hfg q) j ht).trans_lt (hj.2 t ht)⟩
    by_cases hb : p ∈ B
    · obtain ⟨δ, hδ, hδp⟩ := hb.2
      obtain ⟨N, hN⟩ := (chWallEnvelope_eventually_lt (strips_nonempty hT) hg
        (fun t _ => hfg t) (p 0) hδ hδp).exists
      filter_upwards [eventually_ge_atTop N] with j hj
      exact ⟨hsubset j, fun _ => ⟨hb.1, fun t ht =>
        (chWallEnvelope_antitone (strips_nonempty hT) hg
          (fun q _ => hfg q) hj t).trans_lt (hN t ht)⟩⟩
    · exact Eventually.of_forall fun j => ⟨hsubset j, fun h => (hb h).elim⟩
  -- Convergence uses the measurable representative, whose conditioned law is literal.
  let M (j : ℕ) : ProbabilityMeasure (Rows n T) :=
    ⟨cond μ (A j), cond_isProbabilityMeasure (hApos j).ne'⟩
  let L : ProbabilityMeasure (Rows n T) := ⟨cond μ B, cond_isProbabilityMeasure hBpos.ne'⟩
  exact ⟨M, L, fun _ => rfl, hcond.symm,
    tendsto_cond_of_eventually_mem_iff μ A B hA hB hApos hBpos hmem⟩

private theorem measurable_same_wall_coupling {n : ℕ} {T : ℝ} (hT : 0 < T)
    {f g : Icc (0 : ℝ) T → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) (hfg : ∀ t, f t ≤ g t)
    (x y X Y : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (hy : StrictMono y) (hX : StrictMono X) (hY : StrictMono Y)
    (hxg : g ⟨0, le_rfl, hT.le⟩ < x 0) (hyg : g ⟨T, hT.le, le_rfl⟩ < y 0)
    (hxx : ∀ i, x i ≤ X i) (hyy : ∀ i, y i ≤ Y i) :
    ∃ Q : ProbabilityMeasure (Rows n T × Rows n T),
      (Q.map Prod.fst : Measure _) = cond (physicalProduct hT x y) (stripAvoidance f) ∧
      (Q.map Prod.snd : Measure _) = cond (physicalProduct hT X Y) (stripAvoidance f) ∧
      (Q : Measure (Rows n T × Rows n T)) {z | ∀ i t, z.1 i t ≤ z.2 i t} = 1 := by
  -- Use the same envelope sequence for both endpoint pairs.
  obtain ⟨M, L, hM, hL, htL⟩ := strip_envelope_limit hT hg hfg x y hx hy hxg hyg
  obtain ⟨N, U, hN, hU, htU⟩ := strip_envelope_limit hT hg hfg X Y hX hY
    (hxg.trans_le (hxx 0)) (hyg.trans_le (hyy 0))
  have hc (j : ℕ) : ∃ Q : ProbabilityMeasure (Rows n T × Rows n T),
      Q.map Prod.fst = M j ∧ Q.map Prod.snd = N j ∧
      (Q : Measure (Rows n T × Rows n T)) {z | ∀ i t, z.1 i t ≤ z.2 i t} = 1 := by
    obtain ⟨Q, h₁, h₂, ho⟩ := physical_same_wall_coupling hT (stripEnvelope hT hg hfg j)
      x y X Y hx hy hX hY
      ((chWallEnvelope_le (strips_nonempty hT) hg (fun t _ => hfg t) j _).trans_lt hxg)
      ((chWallEnvelope_le (strips_nonempty hT) hg (fun t _ => hfg t) j _).trans_lt hyg) hxx hyy
    exact ⟨Q, ProbabilityMeasure.toMeasure_injective (h₁.trans (hM j).symm),
      ProbabilityMeasure.toMeasure_injective (h₂.trans (hN j).symm), ho⟩
  choose Q h₁ h₂ ho using hc
  -- Closedness retains all-times order when both marginals reach the literal wall.
  obtain ⟨R, hR₁, hR₂, hRord⟩ := exists_closed_coupling_of_marginal_tendsto Q L U
    (htL.congr fun j => (h₁ j).symm) (htU.congr fun j => (h₂ j).symm)
    _ (isClosed_interpolated_order (n + 1) T) ho
  exact ⟨R, by rw [hR₁, hL], by rw [hR₂, hU], hRord⟩

private theorem measurable_no_wall_to_wall_coupling {n : ℕ} {T : ℝ} (hT : 0 < T)
    {f g : Icc (0 : ℝ) T → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) (hfg : ∀ t, f t ≤ g t)
    (x y X Y : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (hy : StrictMono y) (hX : StrictMono X) (hY : StrictMono Y)
    (hXg : g ⟨0, le_rfl, hT.le⟩ < X 0) (hYg : g ⟨T, hT.le, le_rfl⟩ < Y 0)
    (hxx : ∀ i, x i ≤ X i) (hyy : ∀ i, y i ≤ Y i) :
    ∃ Q : ProbabilityMeasure (Rows n T × Rows n T),
      (Q.map Prod.fst : Measure _) = cond (physicalProduct hT x y) stripOrder ∧
      (Q.map Prod.snd : Measure _) = cond (physicalProduct hT X Y) (stripAvoidance f) ∧
      (Q : Measure (Rows n T × Rows n T)) {z | ∀ i t, z.1 i t ≤ z.2 i t} = 1 := by
  obtain ⟨N, U, hN, hU, htU⟩ := strip_envelope_limit hT hg hfg X Y hX hY hXg hYg
  have hc (j : ℕ) : ∃ Q : ProbabilityMeasure (Rows n T × Rows n T),
      (Q.map Prod.fst : Measure _) = cond (physicalProduct hT x y) stripOrder ∧
      Q.map Prod.snd = N j ∧ (Q : Measure (Rows n T × Rows n T)) {z | ∀ i t, z.1 i t ≤ z.2 i t} = 1
        := by
    obtain ⟨Q, h₁, h₂, ho⟩ := physical_no_wall_to_wall_coupling hT (stripEnvelope hT hg hfg j)
      x y X Y hx hy hX hY
      ((chWallEnvelope_le (strips_nonempty hT) hg (fun t _ => hfg t) j _).trans_lt hXg)
      ((chWallEnvelope_le (strips_nonempty hT) hg (fun t _ => hfg t) j _).trans_lt hYg) hxx hyy
    exact ⟨Q, h₁, ProbabilityMeasure.toMeasure_injective (h₂.trans (hN j).symm), ho⟩
  choose Q h₁ h₂ ho using hc
  -- The order-only marginal is constant throughout the approximation.
  let L := (Q 0).map Prod.fst
  have htL : Tendsto (fun j => (Q j).map Prod.fst) atTop (𝓝 L) :=
    tendsto_const_nhds.congr fun j => ProbabilityMeasure.toMeasure_injective
      ((h₁ 0).trans (h₁ j).symm)
  obtain ⟨R, hR₁, hR₂, hRord⟩ := exists_closed_coupling_of_marginal_tendsto Q L U
    htL (htU.congr fun j => (h₂ j).symm) _ (isClosed_interpolated_order (n + 1) T) ho
  exact ⟨R, by rw [hR₁]; exact h₁ 0, by rw [hR₂, hU], hRord⟩

/-- Corwin–Hammond Lemma 2.7 on the two closed strips used in Lemma 5.9,
with the original floor from Definition 5.3. The Lipschitz least concave
majorant supplies endpoint clearance by `ch_leastConcaveMajorant_endpoints`.
This extends `brownian_strip_avoiding_bridge_ordered_coupling` using
`ch_bridge_product_measurable_wall_conditioning`. -/
theorem brownian_strip_avoiding_bridge_ordered_coupling_measurable_wall
    (T : ℝ) (hT : 3 ≤ T) (n : ℕ) (f : ℝ → ℝ) (K : ℝ≥0)
    (hCM : ∃ g : ℝ → ℝ, ConcaveOn ℝ (Icc 0 T) g ∧
      (∀ t ∈ Icc 0 T, f t ≤ g t) ∧
      (∀ u : ℝ → ℝ, ConcaveOn ℝ (Icc 0 T) u →
        (∀ t ∈ Icc 0 T, f t ≤ u t) → ∀ t ∈ Icc 0 T, g t ≤ u t) ∧
      LipschitzWith K (fun t : Icc (0 : ℝ) T => g t))
    (x y X Y : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (hy : StrictMono y) (hX : StrictMono X) (hY : StrictMono Y)
    (hfx : f 0 < x 0) (hfy : f T < y 0)
    (hxx : ∀ i, x i ≤ X i) (hyy : ∀ i, y i ≤ Y i) :
    let hpos : 0 < T := lt_of_lt_of_le (by norm_num) hT
    let L := Fin (n + 1) → C(Icc (0 : ℝ) T, ℝ)
    let A : Set L :=
      {p | (∀ t : Icc (0 : ℝ) T, (t.val ≤ 1 ∨ T - 1 ≤ t.val) →
        StrictMono (fun i => p i t)) ∧
        ∀ t : Icc (0 : ℝ) T, (t.val ≤ 1 ∨ T - 1 ≤ t.val) → f t < p 0 t}
    ∃ Q : ProbabilityMeasure (L × L),
      (Q.map Prod.fst : Measure L) = cond (Measure.pi fun i =>
        (brownianBridgeLaw hpos (x i) (y i) standardWienerPathLaw : Measure _)) A ∧
      (Q.map Prod.snd : Measure L) = cond (Measure.pi fun i =>
        (brownianBridgeLaw hpos (X i) (Y i) standardWienerPathLaw : Measure _)) A ∧
      (Q : Measure (L × L)) {z | ∀ i t, z.1 i t ≤ z.2 i t} = 1 := by
  intro hpos L A
  -- Endpoint contact discharges the internal majorant clearance hypotheses.
  obtain ⟨g, hg, hfg, hleast, hLip⟩ := hCM
  obtain ⟨h₀, h₁⟩ := ch_leastConcaveMajorant_endpoints hpos f g hg hfg hleast
  exact measurable_same_wall_coupling hpos hLip (fun t => hfg t t.property)
    x y X Y hx hy hX hY (h₀.trans_lt hfx) (h₁.trans_lt hfy) hxx hyy

/-- Corwin–Hammond Lemma 5.13's monotone comparison on the two closed strips,
from order-only conditioning to clearance of the original floor. The floor
belongs to the class of Definition 5.3. This extends
`brownian_strip_avoiding_bridge_ordered_coupling_no_wall_to_wall` using
`ch_leastConcaveMajorant_endpoints` and `ch_bridge_product_measurable_wall_conditioning`. -/
theorem brownian_strip_avoiding_bridge_ordered_coupling_no_wall_to_measurable_wall
    (T : ℝ) (hT : 3 ≤ T) (n : ℕ) (f : ℝ → ℝ) (K : ℝ≥0)
    (hCM : ∃ g : ℝ → ℝ, ConcaveOn ℝ (Icc 0 T) g ∧
      (∀ t ∈ Icc 0 T, f t ≤ g t) ∧
      (∀ u : ℝ → ℝ, ConcaveOn ℝ (Icc 0 T) u →
        (∀ t ∈ Icc 0 T, f t ≤ u t) → ∀ t ∈ Icc 0 T, g t ≤ u t) ∧
      LipschitzWith K (fun t : Icc (0 : ℝ) T => g t))
    (x y X Y : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (hy : StrictMono y) (hX : StrictMono X) (hY : StrictMono Y)
    (hfX : f 0 < X 0) (hfY : f T < Y 0)
    (hxx : ∀ i, x i ≤ X i) (hyy : ∀ i, y i ≤ Y i) :
    let hpos : 0 < T := lt_of_lt_of_le (by norm_num) hT
    let L := Fin (n + 1) → C(Icc (0 : ℝ) T, ℝ)
    let A : Set L := {p | ∀ t : Icc (0 : ℝ) T, (t.val ≤ 1 ∨ T - 1 ≤ t.val) →
      StrictMono (fun i => p i t)}
    let B : Set L := A ∩
      {p | ∀ t : Icc (0 : ℝ) T, (t.val ≤ 1 ∨ T - 1 ≤ t.val) → f t < p 0 t}
    ∃ Q : ProbabilityMeasure (L × L),
      (Q.map Prod.fst : Measure L) = cond (Measure.pi fun i =>
        (brownianBridgeLaw hpos (x i) (y i) standardWienerPathLaw : Measure _)) A ∧
      (Q.map Prod.snd : Measure L) = cond (Measure.pi fun i =>
        (brownianBridgeLaw hpos (X i) (Y i) standardWienerPathLaw : Measure _)) B ∧
      (Q : Measure (L × L)) {z | ∀ i t, z.1 i t ≤ z.2 i t} = 1 := by
  intro hpos L A B
  -- Contact is used at the upper endpoints, which alone are subject to the floor.
  obtain ⟨g, hg, hfg, hleast, hLip⟩ := hCM
  obtain ⟨h₀, h₁⟩ := ch_leastConcaveMajorant_endpoints hpos f g hg hfg hleast
  exact measurable_no_wall_to_wall_coupling hpos hLip (fun t => hfg t t.property)
    x y X Y hx hy hX hY (h₀.trans_lt hfX) (h₁.trans_lt hfY) hxx hyy

end PathLaws.DL
