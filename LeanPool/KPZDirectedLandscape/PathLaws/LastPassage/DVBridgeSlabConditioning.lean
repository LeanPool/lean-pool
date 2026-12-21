/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVBridgeSpliceKernel
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AvoidingWalkConditioningLimit

/-! Full-slab acceptance and the physical cell conditioning in DV before (64). -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory
open PathLaws.LastPassage.AiryBridgeGraph
open PathLaws.LastPassage.AiryBridgeCellGluing
open PathLaws.LastPassage.DVAiryActualGridGibbs
open PathLaws.LastPassage.DVBridgeSpliceEvents

namespace PathLaws.LastPassage.DVBridgeSlabConditioning

noncomputable section

/-- Full physical slab acceptance, using the inequalities of `gridCellEvent` (DV before (64)). -/
def slabEvent {k ℓ : ℕ} (t : ℝ) : Set
    (((Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ)) ×
      (Fin (2 * k) → C(Icc (0 : ℝ) t, ℝ))) :=
  {p | ∀ u, StrictAnti (fun i => p.2 i u) ∧ ∀ i, p.1.2 u < p.2 i u}

/-- Restrict full paths to the physical cells using `cellHomeomorph` (DOV Definition D:bridge-rep). -/
def restrictRows {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (f : Fin (2 * k) → C(Icc (0 : ℝ) t, ℝ)) :
    (r : Fin ℓ) → Fin (2 * k) →
      C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ) :=
  fun r i => (f i).comp ⟨fun u => ((cellHomeomorph t ht ℓ hℓ r).symm u).val,
    continuous_subtype_val.comp (cellHomeomorph t ht ℓ hℓ r).symm.continuous⟩

/-- Full slab acceptance is the finite intersection of the `gridCellEvent` restrictions. -/
theorem slabEvent_iff_physicalAcceptance {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (h : (Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ))
    (f : Fin (2 * k) → C(Icc (0 : ℝ) t, ℝ))
    (z : (r : Fin ℓ) → Fin (2 * k) →
      C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ))
    (hz : restrictRows t ht hℓ f = z) :
    (h, f) ∈ slabEvent t ↔ (h, z) ∈ physicalAcceptance t ht hℓ := by
  -- The cell coordinates are the literal physical restrictions.
  subst z
  constructor
  · intro hf r u
    exact hf ((cellHomeomorph t ht ℓ hℓ r).symm u).val
  · intro hz u
    -- The closed cover includes every mesh endpoint.
    have hu : u ∈ ⋃ r, cell t ℓ r := by rw [cell_cover t ℓ hℓ]; trivial
    obtain ⟨r, hr⟩ := mem_iUnion.mp hu
    have hh := hz r (cellHomeomorph t ht ℓ hℓ r ⟨u, hr⟩)
    simpa [restrictRows] using hh

/-- The full-slab event is measurable by `measurableSet_physicalAcceptance`. -/
theorem measurableSet_slabEvent {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) :
    MeasurableSet (slabEvent (k := k) (ℓ := ℓ) t) := by
  -- Evaluate each restricted continuous path at a fixed physical time.
  have hm : Measurable (fun p :
      (((Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ)) ×
       (Fin (2 * k) → C(Icc (0 : ℝ) t, ℝ))) =>
       (p.1, restrictRows t ht hℓ p.2)) := by
    apply measurable_fst.prodMk
    apply measurable_pi_iff.mpr
    intro r
    apply measurable_pi_iff.mpr
    intro i
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    dsimp only [restrictRows, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    exact (ContinuousMap.measurable_eval _).comp ((measurable_pi_apply i).comp measurable_snd)
  -- Pull back the measurable finite intersection of cell events.
  have he : slabEvent (k := k) (ℓ := ℓ) t =
      (fun p => (p.1, restrictRows t ht hℓ p.2)) ⁻¹' physicalAcceptance t ht hℓ := by
    ext p
    exact slabEvent_iff_physicalAcceptance t ht hℓ p.1 p.2 _ rfl
  rw [he]
  exact (measurableSet_physicalAcceptance t ht hℓ).preimage hm

/-- The `spliceKernel_conditioning` identity transfers through any measurable total
physical glue whose restrictions agree almost everywhere (DV before (64)). -/
theorem slab_conditioning {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (δ : ℝ) (hk : 0 < k)
    (h : {h // h ∈ legalObservations k ℓ t ht hℓ hk})
    (glue : ((r : Fin ℓ) → Fin (2 * k) →
      C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ)) →
      Fin (2 * k) → C(Icc (0 : ℝ) t, ℝ))
    (hglue : Measurable glue)
    (hconsistent : ∀ᵐ z ∂DVBridgeSpliceKernel.spliceKernel t ht hℓ δ hk h,
      restrictRows t ht hℓ (glue z) = z) :
    0 < (DVBridgeSpliceKernel.spliceKernel t ht hℓ δ hk h).map glue
      (Prod.mk h.val ⁻¹' slabEvent t) ∧
    (gridKernel t ht hℓ h.val).map glue =
      cond ((DVBridgeSpliceKernel.spliceKernel t ht hℓ δ hk h).map glue)
        (Prod.mk h.val ⁻¹' slabEvent t) := by
  let μ := DVBridgeSpliceKernel.spliceKernel t ht hℓ δ hk h
  let A := Prod.mk h.val ⁻¹' physicalAcceptance t ht hℓ
  let B := Prod.mk h.val ⁻¹' slabEvent t
  have hB : MeasurableSet B :=
    (measurableSet_slabEvent t ht hℓ).preimage (measurable_const.prodMk measurable_id)
  -- Consistency identifies physical and slab acceptance almost everywhere.
  have hae : A =ᵐ[μ] glue ⁻¹' B := by
    filter_upwards [hconsistent] with z hz
    exact propext (slabEvent_iff_physicalAcceptance t ht hℓ h.val (glue z) z hz).symm
  have hmass : μ A = μ (glue ⁻¹' B) := measure_congr hae
  have hcond : cond μ A = cond μ (glue ⁻¹' B) := by
    unfold ProbabilityTheory.cond
    rw [hmass, Measure.restrict_congr_set hae]
  -- Conditioning on a measurable preimage commutes with measurable pushforward.
  have hmap : (cond μ (glue ⁻¹' B)).map glue = cond (μ.map glue) B :=
    PathLaws.DL.map_cond_preimage μ glue hglue B hB
  -- Apply the positive nested-conditioning law to the equivalent event.
  have hs := DVBridgeSpliceKernel.spliceKernel_conditioning t ht hℓ δ hk h
  constructor
  · rw [Measure.map_apply hglue hB, ← hmass]
    exact hs.1
  · rw [hs.2, hcond]
    exact hmap

end
end PathLaws.LastPassage.DVBridgeSlabConditioning
