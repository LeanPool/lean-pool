/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVBridgeSpliceEvents
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHMelonTopBlockTestLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianBridgeLowerWallPositivity
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.Provider.BridgeEndpoints

/-! # DV bridge splice kernel -/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open PathLaws.BrownianBridgeGibbs PathLaws.DL

namespace PathLaws.LastPassage.DVBridgeSpliceKernel

noncomputable section

/-- Reversing the row labels and normalizing the clock and height maps the
physical free product to the unit bridge product, by
`map_physical_topBlock_free_to_unit` for positive row counts and empty products. -/
theorem map_physical_free_to_unit {n : ℕ} {a b : ℝ} (hab : a < b)
    (x y : Fin n → ℝ) :
    (Measure.pi fun i => (brownianBridgeLaw hab (x i) (y i)
      (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Icc a b, ℝ))).map
      (fun z (i : Fin n) => (Real.sqrt 2)⁻¹ • bridgeTimeChange hab (z i.rev)) =
    Measure.pi (fun (i : Fin n) => unitBridgeKernel standardWienerPathLaw
      (⟨b - a, sub_pos.mpr hab⟩, (x i.rev / Real.sqrt 2, y i.rev / Real.sqrt 2))) := by
  cases n with
  | succ m =>
    exact map_physical_topBlock_free_to_unit hab x y
  | zero =>
    -- Both empty products are point masses on their unique path family.
    rw [Measure.pi_of_empty, Measure.pi_of_empty, Measure.map_dirac]
    congr 1
    funext i
    exact Fin.elim0 i

/-- The physical ordered bridges avoid a continuous wall with positive mass,
by `normalized_ordered_bridge_above_wall_pos` and the free-law transport. -/
theorem physical_ordered_bridge_above_wall_pos {n : ℕ} (hn : 0 < n)
    {a b : ℝ} (hab : a < b) (x y : Fin n → ℝ)
    (hx : StrictAnti x) (hy : StrictAnti y) (wall : C(Icc a b, ℝ))
    (hxwall : wall ⟨a, le_rfl, hab.le⟩ < x ⟨n - 1, by omega⟩)
    (hywall : wall ⟨b, hab.le, le_rfl⟩ < y ⟨n - 1, by omega⟩) :
    0 < (Measure.pi fun i => (brownianBridgeLaw hab (x i) (y i)
      (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Icc a b, ℝ)))
      {z | (∀ i u, wall u < z i u) ∧ ∀ u, StrictAnti (fun i => z i u)} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  let W := (Real.sqrt 2)⁻¹ • bridgeTimeChange hab wall
  have hs : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.2 (by norm_num))
  have hzero : (⟨0, hn⟩ : Fin (m + 1)).rev = ⟨(m + 1) - 1, by omega⟩ := by
    apply Fin.ext
    simp [Fin.rev]
  have hw0 : W ⟨0, le_rfl, zero_le_one⟩ < x (⟨0, hn⟩ : Fin (m + 1)).rev / Real.sqrt 2 := by
    rw [hzero, div_eq_mul_inv, mul_comm]
    apply mul_lt_mul_of_pos_left _ hs
    simpa [W, bridgeTimeChange, bridgeUnitTime] using hxwall
  have hw1 : W ⟨1, zero_le_one, le_rfl⟩ < y (⟨0, hn⟩ : Fin (m + 1)).rev / Real.sqrt 2 := by
    rw [hzero, div_eq_mul_inv, mul_comm]
    apply mul_lt_mul_of_pos_left _ hs
    simpa [W, bridgeTimeChange, bridgeUnitTime] using hywall
  -- Apply support to the reversed and scaled endpoint vectors.
  have hp := normalized_ordered_bridge_above_wall_pos hn ⟨b - a, (sub_pos.mpr hab).le⟩
    (sub_pos.mpr hab) (fun i => x i.rev / Real.sqrt 2) (fun i => y i.rev / Real.sqrt 2)
    (fun _ _ hij => div_lt_div_of_pos_right (hx (Fin.rev_lt_rev.mpr hij)) (inv_pos.mp hs))
    (fun _ _ hij => div_lt_div_of_pos_right (hy (Fin.rev_lt_rev.mpr hij)) (inv_pos.mp hs))
    W hw0 hw1
  let F := fun (z : Fin (m + 1) → C(Icc a b, ℝ)) (i : Fin (m + 1)) =>
    (Real.sqrt 2)⁻¹ • bridgeTimeChange hab (z i.rev)
  have hF : Measurable F := Measurable.of_eval fun i =>
    (((continuous_bridgeTimeChange hab).const_smul (Real.sqrt 2)⁻¹).measurable).comp
      (measurable_pi_apply i.rev)
  let A := {z : Fin (m + 1) → C(Icc a b, ℝ) |
    (∀ i u, wall u < z i u) ∧ ∀ u, StrictAnti (fun i => z i u)}
  let B := {z : Fin (m + 1) → C(Icc (0 : ℝ) 1, ℝ) |
    (∀ i u, W u < z i u) ∧ ∀ u, StrictMono (fun i => z i u)}
  have hB : MeasurableSet B := measurableSet_normalizedBridge_avoiding W
  have hA : A = F ⁻¹' B := by
    ext z
    simpa [A, B, F, W, ContinuousMap.smul_apply, smul_eq_mul] using
      (topBlock_physical_event_iff_unit hab wall z)
  -- Pull the exact unit event back to the physical paths.
  change 0 < (Measure.pi fun i => (brownianBridgeLaw hab (x i) (y i)
    (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Icc a b, ℝ))) A
  rw [hA, ← Measure.map_apply hF hB, map_physical_free_to_unit]
  exact hp

/-- Every legal observation gives positive free mass to the physical cell
acceptance event, by `physical_ordered_bridge_above_wall_pos` and
`legalObservations` (DV conditioning paragraph before (64)). -/
theorem gridCellEvent_pos {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (hk : 0 < k) (r : Fin ℓ)
    (h : (Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ))
    (hlegal : h ∈ DVBridgeSpliceEvents.legalObservations k ℓ t ht hℓ hk) :
    0 < (DVAiryActualGridGibbs.gridCellFreeKernel t ht hℓ r h)
      (Prod.mk h ⁻¹' DVAiryActualGridGibbs.gridCellEvent t ht hℓ r) := by
  let hab := AiryBridgeGraph.meshTime_lt t ht ℓ hℓ r
  let wall : C(Icc (AiryBridgeGraph.meshTime t ℓ r.castSucc)
      (AiryBridgeGraph.meshTime t ℓ r.succ), ℝ) :=
    h.2.comp ⟨fun u => ((AiryBridgeCellGluing.cellHomeomorph t ht ℓ hℓ r).symm u).val,
      continuous_subtype_val.comp (AiryBridgeCellGluing.cellHomeomorph t ht ℓ hℓ r).symm.continuous⟩
  have hn : 0 < 2 * k := by omega
  have hp := physical_ordered_bridge_above_wall_pos hn hab
    (fun i => h.1 i r.castSucc) (fun i => h.1 i r.succ)
    (hlegal.1 r.castSucc) (hlegal.1 r.succ) wall
    (by change h.2 ⟨AiryBridgeGraph.meshTime t ℓ r.castSucc, _⟩ < _; exact hlegal.2 r.castSucc)
    (by change h.2 ⟨AiryBridgeGraph.meshTime t ℓ r.succ, _⟩ < _; exact hlegal.2 r.succ)
  -- The cell kernel evaluates to the free product, and its section is this event.
  simp only [DVAiryActualGridGibbs.gridCellFreeKernel, Kernel.comap_apply,
    PathLaws.Polymer.OCY.blockBridgeKernel_apply]
  convert hp using 1
  congr 1
  ext z
  simp only [DVAiryActualGridGibbs.gridCellEvent, Set.mem_preimage, Set.mem_ofPred_eq,
    wall, ContinuousMap.comp_apply]
  constructor
  · intro hz; exact ⟨fun i u => (hz u).2 i, fun u => (hz u).1⟩
  · rintro ⟨hw, ho⟩ u; exact ⟨ho u, fun i => hw i u⟩

/-- The full physical acceptance event has positive mass under the independent
free cell product, by `gridCellEvent_pos` and `Measure.pi_pi` (DV conditioning
paragraph before (64)). -/
theorem physicalAcceptance_pos {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (hk : 0 < k)
    (h : (Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ))
    (hlegal : h ∈ DVBridgeSpliceEvents.legalObservations k ℓ t ht hℓ hk) :
    0 < (Measure.pi fun r => DVAiryActualGridGibbs.gridCellFreeKernel t ht hℓ r h)
      (Prod.mk h ⁻¹' DVBridgeSpliceEvents.physicalAcceptance t ht hℓ) := by
  -- Full acceptance is the finite rectangle of the cell events.
  have he : (Prod.mk h ⁻¹' DVBridgeSpliceEvents.physicalAcceptance t ht hℓ) =
      univ.pi (fun r => Prod.mk h ⁻¹' DVAiryActualGridGibbs.gridCellEvent t ht hℓ r) := by
    ext z
    simp [DVBridgeSpliceEvents.physicalAcceptance, Set.mem_pi]
  rw [he, Measure.pi_pi]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr
    (fun r _ => ne_of_gt (gridCellEvent_pos t ht hℓ hk r h hlegal)))

/-- Full acceptance remains positive after splice conditioning, and nested
conditioning reduces to full acceptance, by `physicalAcceptance_pos`,
`physicalAcceptance_subset_spliceAcceptance`, and `cond_cond_eq_cond_inter`
(DV conditioning paragraph before (64)). -/
theorem splice_conditioning_relation {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (δ : ℝ) (hk : 0 < k)
    (h : (Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ))
    (hlegal : h ∈ DVBridgeSpliceEvents.legalObservations k ℓ t ht hℓ hk) :
    let μ := Measure.pi fun r => DVAiryActualGridGibbs.gridCellFreeKernel t ht hℓ r h
    let S := Prod.mk h ⁻¹' DVBridgeSpliceEvents.spliceAcceptance t ht hℓ δ hk
    let G := Prod.mk h ⁻¹' DVBridgeSpliceEvents.physicalAcceptance t ht hℓ
    0 < (cond μ S) G ∧ cond (cond μ S) G = cond μ G := by
  intro μ S G
  have hS : MeasurableSet S :=
    (DVBridgeSpliceEvents.measurableSet_spliceAcceptance t ht hℓ δ hk).preimage
      (measurable_const.prodMk measurable_id)
  have hG : MeasurableSet G :=
    (DVBridgeSpliceEvents.measurableSet_physicalAcceptance t ht hℓ).preimage
      (measurable_const.prodMk measurable_id)
  have hsub : G ⊆ S := fun _ hz =>
    DVBridgeSpliceEvents.physicalAcceptance_subset_spliceAcceptance t ht hℓ δ hk hz
  have hinter : S ∩ G = G := Set.inter_eq_right.mpr hsub
  have hpos : 0 < μ G := physicalAcceptance_pos t ht hℓ hk h hlegal
  constructor
  · apply cond_pos_of_inter_ne_zero hS
    rw [hinter]
    exact ne_of_gt hpos
  · rw [cond_cond_eq_cond_inter hS hG μ, hinter]

open scoped BigOperators ENNReal

private theorem prod_normalize {ι : Type*} [Fintype ι] (p q : ι → ℝ≥0∞)
    (hp : ∀ i, p i ≠ 0) :
    (∏ i, p i)⁻¹ * (∏ i, q i) = ∏ i, (p i)⁻¹ * q i := by
  classical
  rw [ENNReal.prod_inv_distrib (fun i _ _ _ _ => Or.inl (hp i)), Finset.prod_mul_distrib]

/-- Conditioning a finite product on a rectangle factors into its conditioned
coordinate measures, by `Measure.pi_eq` and `Measure.restrict_pi_pi`. -/
theorem cond_pi_rectangle {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : (i : ι) → Measure (α i))
    [∀ i, IsFiniteMeasure (μ i)] (A : (i : ι) → Set (α i))
    (hp : ∀ i, μ i (A i) ≠ 0) :
    Measure.pi (fun i => cond (μ i) (A i)) = cond (Measure.pi μ) (univ.pi A) := by
  classical
  apply Measure.pi_eq
  intro s hs
  change ((Measure.pi μ (univ.pi A))⁻¹ • (Measure.pi μ).restrict (univ.pi A)) (univ.pi s) = _
  rw [Measure.pi_pi, Measure.restrict_pi_pi, smul_apply, Measure.pi_pi]
  simp only [smul_eq_mul, ProbabilityTheory.cond, smul_apply,
    Measure.restrict_apply (hs _)]
  exact prod_normalize _ _ hp

/-- On legal observations, the actual grid product is the free product
conditioned on full physical acceptance, by `cond_pi_rectangle` and
`gridCellKernel_apply` (DV conditioning paragraph before (64)). -/
theorem gridKernel_eq_cond {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (hk : 0 < k)
    (h : (Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ))
    (hlegal : h ∈ DVBridgeSpliceEvents.legalObservations k ℓ t ht hℓ hk) :
    DVAiryActualGridGibbs.gridKernel t ht hℓ h =
      cond (Measure.pi fun r => DVAiryActualGridGibbs.gridCellFreeKernel t ht hℓ r h)
        (Prod.mk h ⁻¹' DVBridgeSpliceEvents.physicalAcceptance t ht hℓ) := by
  let A := fun r => Prod.mk h ⁻¹' DVAiryActualGridGibbs.gridCellEvent t ht hℓ r
  have he : (Prod.mk h ⁻¹' DVBridgeSpliceEvents.physicalAcceptance t ht hℓ) = univ.pi A := by
    ext z
    simp [DVBridgeSpliceEvents.physicalAcceptance, Set.mem_pi, A]
  rw [he, ← cond_pi_rectangle _ A (fun r => ne_of_gt (gridCellEvent_pos t ht hℓ hk r h hlegal))]
  change Measure.pi (DVAiryActualGridGibbs.gridCellLaw t ht hℓ h) = _
  congr 1
  funext r
  rw [← DVAiryActualGridGibbs.gridCellKernel_apply t ht hℓ r h]
  rfl

/-- The independent physical cell product is a measurable Markov kernel,
by `Measure.pi_pi` and `gridCellFreeKernel_markov`. -/
def freeGridKernel {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) :
    Kernel ((Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ))
      ((r : Fin ℓ) → Fin (2 * k) → C(Icc (AiryBridgeGraph.meshTime t ℓ r.castSucc)
        (AiryBridgeGraph.meshTime t ℓ r.succ), ℝ)) where
  toFun h := Measure.pi fun r => DVAiryActualGridGibbs.gridCellFreeKernel t ht hℓ r h
  measurable' := by
    apply Measurable.measure_of_isPiSystem generateFrom_pi.symm isPiSystem_pi
    · rintro _ ⟨s, hs, rfl⟩
      simp only [Measure.pi_pi]
      exact Finset.measurable_prod _ fun r _ =>
        (DVAiryActualGridGibbs.gridCellFreeKernel t ht hℓ r).measurable_coe (hs r (mem_univ r))
    · have hu : (univ.pi (fun r : Fin ℓ =>
          (univ : Set (Fin (2 * k) → C(Icc (AiryBridgeGraph.meshTime t ℓ r.castSucc)
            (AiryBridgeGraph.meshTime t ℓ r.succ), ℝ))))) = univ := pi_univ univ
      rw [← hu]
      simp only [Measure.pi_pi]
      exact Finset.measurable_prod _ fun r _ =>
        (DVAiryActualGridGibbs.gridCellFreeKernel (k := k) t ht hℓ r).measurable_coe
          MeasurableSet.univ

/-- The free grid product has mass one, by the Markov cell kernels and
`Measure.pi`. -/
instance freeGridKernel_markov {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) :
    IsMarkovKernel (freeGridKernel (k := k) t ht hℓ) := by
  refine ⟨fun h => ?_⟩
  change IsProbabilityMeasure (Measure.pi fun r =>
    DVAiryActualGridGibbs.gridCellFreeKernel t ht hℓ r h)
  infer_instance

/-- The legal splice kernel is the free physical cell product conditioned on
splice acceptance, using `normalizedSectionKernel`. The retained B prefix is from
DV Definition 7.1 and the A suffix from DV Lemma 7.3. The task plan extends
this to all legal observations: the sentinel retains all original components
and makes the suffix constraints vacuous. -/
def spliceKernel {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (δ : ℝ) (hk : 0 < k) :
    Kernel {h // h ∈ DVBridgeSpliceEvents.legalObservations k ℓ t ht hℓ hk}
      ((r : Fin ℓ) → Fin (2 * k) → C(Icc (AiryBridgeGraph.meshTime t ℓ r.castSucc)
        (AiryBridgeGraph.meshTime t ℓ r.succ), ℝ)) :=
  normalizedSectionKernel ((freeGridKernel (k := k) t ht hℓ).comap Subtype.val
    measurable_subtype_coe)
    ((fun p => (p.1.val, p.2)) ⁻¹' DVBridgeSpliceEvents.spliceAcceptance t ht hℓ δ hk)
    ((DVBridgeSpliceEvents.measurableSet_spliceAcceptance t ht hℓ δ hk).preimage
      (measurable_subtype_coe.comp measurable_fst |>.prodMk measurable_snd))

/-- Legal splice acceptance has positive free mass, by `physicalAcceptance_pos`
and `physicalAcceptance_subset_spliceAcceptance` (DV before (64)). -/
instance spliceKernel_markov {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (δ : ℝ) (hk : 0 < k) : IsMarkovKernel (spliceKernel t ht hℓ δ hk) := by
  refine ⟨fun h => ?_⟩
  change IsProbabilityMeasure (cond (Measure.pi fun r =>
    DVAiryActualGridGibbs.gridCellFreeKernel t ht hℓ r h.val)
    (Prod.mk h.val ⁻¹' DVBridgeSpliceEvents.spliceAcceptance t ht hℓ δ hk))
  apply cond_isProbabilityMeasure
  apply ne_of_gt
  exact lt_of_lt_of_le (physicalAcceptance_pos t ht hℓ hk h.val h.property)
    (measure_mono fun _ hz =>
      DVBridgeSpliceEvents.physicalAcceptance_subset_spliceAcceptance t ht hℓ δ hk hz)

/-- The physical grid law is the splice law conditioned on full acceptance,
by `gridKernel_eq_cond` and `splice_conditioning_relation` (DV before (64)). -/
theorem spliceKernel_conditioning {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (δ : ℝ) (hk : 0 < k)
    (h : {h // h ∈ DVBridgeSpliceEvents.legalObservations k ℓ t ht hℓ hk}) :
    0 < spliceKernel t ht hℓ δ hk h
      (Prod.mk h.val ⁻¹' DVBridgeSpliceEvents.physicalAcceptance t ht hℓ) ∧
    DVAiryActualGridGibbs.gridKernel t ht hℓ h.val =
      cond (spliceKernel t ht hℓ δ hk h)
        (Prod.mk h.val ⁻¹' DVBridgeSpliceEvents.physicalAcceptance t ht hℓ) := by
  have hrel := splice_conditioning_relation t ht hℓ δ hk h.val h.property
  change 0 < spliceKernel t ht hℓ δ hk h _ ∧
    cond (spliceKernel t ht hℓ δ hk h) _ = _ at hrel
  exact ⟨hrel.1, (gridKernel_eq_cond t ht hℓ hk h.val h.property).trans hrel.2.symm⟩

/-- The actual grid kernel on legal observations has probability mass one,
by `gridKernel_eq_cond` and `physicalAcceptance_pos`. -/
instance legalGridKernel_markov {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (hk : 0 < k) : IsMarkovKernel ((DVAiryActualGridGibbs.gridKernel (k := k) t ht hℓ).comap
      (Subtype.val : {h // h ∈ DVBridgeSpliceEvents.legalObservations k ℓ t ht hℓ hk} → _)
      measurable_subtype_coe) := by
  refine ⟨fun h => ?_⟩
  change IsProbabilityMeasure (DVAiryActualGridGibbs.gridKernel t ht hℓ h.val)
  rw [gridKernel_eq_cond t ht hℓ hk h.val h.property]
  exact cond_isProbabilityMeasure (ne_of_gt (physicalAcceptance_pos t ht hℓ hk h.val h.property))

/-- Every cell bridge under the splice law has its prescribed endpoints, by
`Provider.brownianBridgeLaw_endpoints_ae` and `map_physical_bridge_variance_two`
(DV conditioning paragraph before (64)). -/
theorem spliceKernel_endpoints_ae {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (δ : ℝ) (hk : 0 < k)
    (h : {h // h ∈ DVBridgeSpliceEvents.legalObservations k ℓ t ht hℓ hk}) :
    ∀ᵐ z ∂spliceKernel t ht hℓ δ hk h, ∀ r i,
      z r i ⟨AiryBridgeGraph.meshTime t ℓ r.castSucc, le_rfl,
        (AiryBridgeGraph.meshTime_lt t ht ℓ hℓ r).le⟩ = h.val.1 i r.castSucc ∧
      z r i ⟨AiryBridgeGraph.meshTime t ℓ r.succ,
        (AiryBridgeGraph.meshTime_lt t ht ℓ hℓ r).le, le_rfl⟩ = h.val.1 i r.succ := by
  -- Scale the standard bridge endpoint law to the physical variance.
  have hc (r : Fin ℓ) (i : Fin (2 * k)) :
      ∀ᵐ p ∂(brownianBridgeLaw (s := AiryBridgeGraph.meshTime t ℓ r.castSucc)
        (t := AiryBridgeGraph.meshTime t ℓ r.succ) (AiryBridgeGraph.meshTime_lt t ht ℓ hℓ r)
        (h.val.1 i r.castSucc) (h.val.1 i r.succ)
        (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Icc
          (AiryBridgeGraph.meshTime t ℓ r.castSucc) (AiryBridgeGraph.meshTime t ℓ r.succ), ℝ)),
        p ⟨_, le_rfl, (AiryBridgeGraph.meshTime_lt t ht ℓ hℓ r).le⟩ = h.val.1 i r.castSucc ∧
        p ⟨_, (AiryBridgeGraph.meshTime_lt t ht ℓ hℓ r).le, le_rfl⟩ = h.val.1 i r.succ := by
    rw [← map_physical_bridge_variance_two]
    apply (ae_map_iff (by fun_prop) ((measurableSet_eq_fun
      (ContinuousMap.measurable_eval _) measurable_const).inter
      (measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const))).2
    filter_upwards [Provider.brownianBridgeLaw_endpoints_ae standardWienerPathLaw
      standardWienerPathLaw_isBrownian (AiryBridgeGraph.meshTime_lt t ht ℓ hℓ r)
      (h.val.1 i r.castSucc / Real.sqrt 2) (h.val.1 i r.succ / Real.sqrt 2)] with p hp
    have hs : Real.sqrt (2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
    change p ⟨AiryBridgeGraph.meshTime t ℓ r.castSucc, le_rfl,
      (AiryBridgeGraph.meshTime_lt t ht ℓ hℓ r).le⟩ = _ ∧
      p ⟨AiryBridgeGraph.meshTime t ℓ r.succ,
        (AiryBridgeGraph.meshTime_lt t ht ℓ hℓ r).le, le_rfl⟩ = _ at hp
    change Real.sqrt 2 * p ⟨_, le_rfl, (AiryBridgeGraph.meshTime_lt t ht ℓ hℓ r).le⟩ = _ ∧
      Real.sqrt 2 * p ⟨_, (AiryBridgeGraph.meshTime_lt t ht ℓ hℓ r).le, le_rfl⟩ = _
    constructor
    · calc
        _ = Real.sqrt 2 * (h.val.1 i r.castSucc / Real.sqrt 2) := congrArg _ hp.1
        _ = _ := by field_simp
    · calc
        _ = Real.sqrt 2 * (h.val.1 i r.succ / Real.sqrt 2) := congrArg _ hp.2
        _ = _ := by field_simp
  -- Lift the coordinate claims through the two finite products.
  have he : ∀ᵐ z ∂(Measure.pi fun r => DVAiryActualGridGibbs.gridCellFreeKernel t ht hℓ r h.val),
      ∀ r i, z r i ⟨_, le_rfl, (AiryBridgeGraph.meshTime_lt t ht ℓ hℓ r).le⟩ = h.val.1 i r.castSucc
        ∧
      z r i ⟨_, (AiryBridgeGraph.meshTime_lt t ht ℓ hℓ r).le, le_rfl⟩ = h.val.1 i r.succ := by
    apply Filter.eventually_all.mpr
    intro r
    have hr : ∀ᵐ z ∂DVAiryActualGridGibbs.gridCellFreeKernel t ht hℓ r h.val,
        ∀ i, z i ⟨_, le_rfl, (AiryBridgeGraph.meshTime_lt t ht ℓ hℓ r).le⟩ = h.val.1 i r.castSucc ∧
          z i ⟨_, (AiryBridgeGraph.meshTime_lt t ht ℓ hℓ r).le, le_rfl⟩ = h.val.1 i r.succ := by
      simp only [DVAiryActualGridGibbs.gridCellFreeKernel, Kernel.comap_apply,
        PathLaws.Polymer.OCY.blockBridgeKernel_apply]
      exact Filter.eventually_all.mpr fun i => (measurePreserving_eval
        (fun j : Fin (2 * k) => (brownianBridgeLaw
          (s := AiryBridgeGraph.meshTime t ℓ r.castSucc) (t := AiryBridgeGraph.meshTime t ℓ r.succ)
          (AiryBridgeGraph.meshTime_lt t ht ℓ hℓ r) (h.val.1 j r.castSucc) (h.val.1 j r.succ)
          (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Icc
            (AiryBridgeGraph.meshTime t ℓ r.castSucc) (AiryBridgeGraph.meshTime t ℓ r.succ),
              ℝ))) i).quasiMeasurePreserving.ae (hc r i)
    exact (measurePreserving_eval (fun r => DVAiryActualGridGibbs.gridCellFreeKernel t ht hℓ r
      h.val) r).quasiMeasurePreserving.ae hr
  -- Conditioning preserves all free-law almost-sure properties.
  exact cond_absolutelyContinuous.ae_le he

-- Splitting the rows at a fixed observation leaves no component crossing the seam.
private theorem splice_seam {k ℓ : ℕ} (δ : ℝ) (hδ : 0 < δ) (hk : 0 < k)
    (r : Fin ℓ) (x : Fin (2 * k) → Fin (ℓ + 1) → ℝ) :
    ∀ (i : {i : Fin (2 * k) // i.val < DVBridgeSpliceEvents.spliceCut δ hk r x})
      (j : {j : Fin (2 * k) // ¬ j.val < DVBridgeSpliceEvents.spliceCut δ hk r x}),
      ¬ AiryBridgeComponents.Walk δ x (i.val, r) (j.val, r) := by
  intro i j
  exact DVBridgeSpliceEvents.spliceCut_no_crossing δ hδ hk r x i.val j.val
    i.property (Nat.le_of_not_gt j.property)

/-- The task plan's sentinel `2 * k` retains all original components and leaves
no suffix rows, so the suffix constraints are vacuous. -/
theorem spliceCut_sentinel_suffix_empty {k ℓ : ℕ} (δ : ℝ) (hk : 0 < k)
    (r : Fin ℓ) (x : Fin (2 * k) → Fin (ℓ + 1) → ℝ)
    (hs : DVBridgeSpliceEvents.spliceCut δ hk r x = 2 * k) :
    IsEmpty {i : Fin (2 * k) // ¬ i.val < DVBridgeSpliceEvents.spliceCut δ hk r x} := by
  refine ⟨fun i => ?_⟩
  have hi := i.val.isLt
  have hn := i.property
  omega

/-- The literal splice event is the intersection of the prefix component
restriction and the suffix order and wall restriction, with no component
crossing the seam, by `spliceCut_no_crossing` (DV before (64)). The suffix
conditions are vacuous at the sentinel cut. -/
theorem spliceAcceptance_split {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (δ : ℝ) (hδ : 0 < δ) (hk : 0 < k)
    (h : (Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ))
    (z : (r : Fin ℓ) → Fin (2 * k) → C(Icc (AiryBridgeGraph.meshTime t ℓ r.castSucc)
      (AiryBridgeGraph.meshTime t ℓ r.succ), ℝ)) :
    (h, z) ∈ DVBridgeSpliceEvents.spliceAcceptance t ht hℓ δ hk ↔
      (∀ r (i : {i : Fin (2 * k) // i.val < DVBridgeSpliceEvents.spliceCut δ hk r h.1})
        (j : {j : Fin (2 * k) // ¬ j.val < DVBridgeSpliceEvents.spliceCut δ hk r h.1}),
        ¬ AiryBridgeComponents.Walk δ h.1 (i.val, r) (j.val, r)) ∧
      (∀ r u (i j : {i : Fin (2 * k) // i.val < DVBridgeSpliceEvents.spliceCut δ hk r h.1}),
        i.val < j.val → AiryBridgeComponents.Walk δ h.1 (i.val, r) (j.val, r) →
          z r j.val u < z r i.val u) ∧
      (∀ r u (i j : {i : Fin (2 * k) // ¬ i.val < DVBridgeSpliceEvents.spliceCut δ hk r h.1}),
        i.val < j.val → z r j.val u < z r i.val u) ∧
      (∀ r u (i : {i : Fin (2 * k) // ¬ i.val < DVBridgeSpliceEvents.spliceCut δ hk r h.1}),
        h.2 ((AiryBridgeCellGluing.cellHomeomorph t ht ℓ hℓ r).symm u).val < z r i.val u) := by
  constructor
  · intro hz
    refine ⟨fun r => splice_seam δ hδ hk r h.1, ?_, ?_, ?_⟩
    · intro r u i j hij hw
      exact (hz r u).1 i.val j.val hij j.property hw
    · intro r u i j hij
      exact (hz r u).2.1 i.val j.val hij (Nat.le_of_not_gt i.property)
    · intro r u i
      exact (hz r u).2.2 i.val (Nat.le_of_not_gt i.property)
  · rintro ⟨_, hp, hs, hw⟩ r u
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij hj hwalk
      exact hp r u ⟨i, lt_trans hij hj⟩ ⟨j, hj⟩ hij hwalk
    · intro i j hij hi
      exact hs r u ⟨i, Nat.not_lt.mpr hi⟩
        ⟨j, Nat.not_lt.mpr (le_trans hi (le_of_lt hij))⟩ hij
    · intro i hi
      exact hw r u ⟨i, Nat.not_lt.mpr hi⟩

/-- Splitting the free physical cell at the observation-determined cut gives
the product of the free prefix and suffix laws, by
`measurePreserving_piEquivPiSubtypeProd` (DV before (64)). -/
theorem gridCellFreeKernel_split {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (δ : ℝ) (hk : 0 < k) (r : Fin ℓ)
    (h : (Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ)) :
    let E := C(Icc (AiryBridgeGraph.meshTime t ℓ r.castSucc)
      (AiryBridgeGraph.meshTime t ℓ r.succ), ℝ)
    let p := fun i : Fin (2 * k) => i.val < DVBridgeSpliceEvents.spliceCut δ hk r h.1
    let μ := fun i : Fin (2 * k) => (brownianBridgeLaw
      (AiryBridgeGraph.meshTime_lt t ht ℓ hℓ r) (h.1 i r.castSucc) (h.1 i r.succ)
      (scaledPathLaw 2 standardWienerPathLaw)).toMeasure
    (DVAiryActualGridGibbs.gridCellFreeKernel t ht hℓ r h).map
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (2 * k) => E) p) =
      (Measure.pi fun i : Subtype p => μ i.val).prod
        (Measure.pi fun i : {i // ¬ p i} => μ i.val) := by
  dsimp only
  simp only [DVAiryActualGridGibbs.gridCellFreeKernel, Kernel.comap_apply,
    PathLaws.Polymer.OCY.blockBridgeKernel_apply]
  exact (measurePreserving_piEquivPiSubtypeProd _ _).map_eq

end
end PathLaws.LastPassage.DVBridgeSpliceKernel
