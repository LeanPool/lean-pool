/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Prüfer attachment and corridor theorems (part 1)

Consolidated module combining the following components:
- `PrueferAttachment`: An explicit planar attachment along a slit
- `PrueferAttachmentCharts`: Plane charts for the slit attachment
- `PrueferAttachmentEnvelope`: Compact fibre envelopes with clopen origin traces
- `PrueferAttachmentFamilies`: Locally finite families of controlled fibre envelopes
- `PrueferAttachmentLadder`: A planar target for compact fibre tails
- `PrueferAttachmentRelative`: A localized relative slit homeomorphism
- `PrueferAttachmentRelativeControl`: Support and boundary control for the relative slit map
- `PrueferAttachmentCompactTail`: Compact origin tails after attachment
- `PrueferAttachmentRay`: The new ray and its retained insertion chart

This file was written by Codex (OpenAI's AI model) and Gemini (Google's AI model) working under
the direction of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

/-! ## An explicit planar attachment along a slit -/

noncomputable section
open Set Topology Filter

namespace TopologyByExample.PrueferAttachment

/-- The new fibre, with its usual interval topology. -/
abbrev Fibre := Ico (0 : ℝ) 1

/-- The origin of the new fibre. -/
def fibreZero : Fibre := ⟨0, by simp⟩

/-- The half-open unit interval parametrizes the nonnegative half-line. -/
def fibreHalfLine : Fibre ≃ₜ Ici (0 : ℝ) where
  toFun t := ⟨t / (1 - t), div_nonneg t.property.1 (sub_pos.mpr t.property.2).le⟩
  invFun u := ⟨u / (1 + u), by
    have hu : 0 < 1 + (u : ℝ) := by linarith [show (0 : ℝ) ≤ u from u.property]
    exact ⟨div_nonneg u.property hu.le, (div_lt_one hu).mpr (by linarith)⟩⟩
  left_inv t := by
    apply Subtype.ext
    dsimp
    have ht : 1 - (t : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr t.property.2)
    field_simp [ht]
    ring
  right_inv u := by
    apply Subtype.ext
    dsimp
    have hu : 1 + (u : ℝ) ≠ 0 := by
      linarith [show (0 : ℝ) ≤ u from u.property]
    field_simp [hu]
    ring
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.div (continuous_const.sub continuous_subtype_val)
      (fun t ↦ ne_of_gt (sub_pos.mpr t.property.2))
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.div (continuous_const.add continuous_subtype_val)
      (fun u ↦ ne_of_gt (by linarith [show (0 : ℝ) ≤ u from u.property]))

/-- The nonnegative half-line parametrizes the complement of the slit plane. -/
def halfLineSlitComplement : Ici (0 : ℝ) ≃ₜ (Complex.slitPlaneᶜ : Set ℂ) where
  toFun u := ⟨-((u : ℝ) : ℂ), by
    simp only [mem_compl_iff, Complex.mem_slitPlane_iff, Complex.neg_re,
      Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero, ne_eq,
      not_true_eq_false, or_false, not_lt]
    exact neg_nonpos.mpr u.property⟩
  invFun z := ⟨-z.val.re, by
    have hz := z.property
    simp only [mem_compl_iff, Complex.mem_slitPlane_iff, not_or, not_lt, ne_eq,
      not_not] at hz
    exact neg_nonneg.mpr hz.1⟩
  left_inv u := by ext; simp
  right_inv z := by
    apply Subtype.ext
    apply Complex.ext
    · simp
    · have hz := z.property
      simp only [mem_compl_iff, Complex.mem_slitPlane_iff, not_or, not_lt, ne_eq,
        not_not] at hz
      simpa using hz.2.symm
  continuous_toFun := by fun_prop
  continuous_invFun := continuous_induced_rng.mpr
    (Complex.continuous_re.comp continuous_subtype_val).neg

/-- The explicit parametrization of the deleted real ray. -/
def fibreSlitComplement : Fibre ≃ₜ (Complex.slitPlaneᶜ : Set ℂ) :=
  fibreHalfLine.trans halfLineSlitComplement

@[simp] theorem fibreSlitComplement_zero :
    (fibreSlitComplement fibreZero : ℂ) = 0 := by
  simp [fibreSlitComplement, fibreHalfLine, halfLineSlitComplement, fibreZero]

variable {X : Type*} [TopologicalSpace X]

/-- The carrier of one attachment. Its topology depends on the old-plane chart. -/
def Attached (_e : X ≃ₜ Complex.slitPlane) := X ⊕ Fibre

/-- The explicit bijection from the attachment carrier to the complex plane. -/
def coordinateEquiv (e : X ≃ₜ Complex.slitPlane) : Attached e ≃ ℂ := by
  classical
  exact (e.toEquiv.sumCongr fibreSlitComplement.toEquiv).trans
    (Equiv.Set.sumCompl Complex.slitPlane)

instance (e : X ≃ₜ Complex.slitPlane) : TopologicalSpace (Attached e) :=
  TopologicalSpace.induced (coordinateEquiv e) inferInstance

/-- The old stage inclusion. -/
def old (e : X ≃ₜ Complex.slitPlane) (x : X) : Attached e := Sum.inl x

/-- The newly attached fibre inclusion. -/
def fibre (e : X ≃ₜ Complex.slitPlane) (t : Fibre) : Attached e := Sum.inr t

/-- The new fibre's origin. -/
def origin (e : X ≃ₜ Complex.slitPlane) : Attached e := fibre e fibreZero

/-- The attachment is a plane by the defining coordinate bijection. -/
def coordinate (e : X ≃ₜ Complex.slitPlane) : Attached e ≃ₜ ℂ :=
  (coordinateEquiv e).toHomeomorphOfIsInducing (.induced _)

@[simp] theorem coordinate_old (e : X ≃ₜ Complex.slitPlane) (x : X) :
    coordinate e (old e x) = (e x : ℂ) := rfl

@[simp] theorem coordinate_fibre (e : X ≃ₜ Complex.slitPlane) (t : Fibre) :
    coordinate e (fibre e t) = (fibreSlitComplement t : ℂ) := rfl

@[simp] theorem coordinate_origin (e : X ≃ₜ Complex.slitPlane) :
    coordinate e (origin e) = 0 := by
  simpa only [origin, coordinate_fibre] using fibreSlitComplement_zero

/-- The given old topology is preserved by an open embedding. -/
theorem isOpenEmbedding_old (e : X ≃ₜ Complex.slitPlane) : IsOpenEmbedding (old e) := by
  apply (coordinate e).isOpenEmbedding.of_comp
  exact Complex.isOpen_slitPlane.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

/-- The new fibre is a closed embedded half-open interval. -/
theorem isClosedEmbedding_fibre (e : X ≃ₜ Complex.slitPlane) :
    IsClosedEmbedding (fibre e) := by
  apply IsClosedEmbedding.of_comp (hg := (coordinate e).isEmbedding)
  exact Complex.isOpen_slitPlane.isClosed_compl.isClosedEmbedding_subtypeVal.comp
    fibreSlitComplement.isClosedEmbedding

/-- Deleting the nonpositive real ray leaves a dense complex domain. -/
theorem dense_slitPlane : Dense Complex.slitPlane := by
  rw [Metric.dense_iff]
  intro z ε hε
  by_cases hz : z ∈ Complex.slitPlane
  · exact ⟨z, Metric.mem_ball_self hε, hz⟩
  · have him : z.im = 0 := by
      by_contra him
      exact hz (Or.inr him)
    let w := z + ((ε / 2 : ℝ) : ℂ) * Complex.I
    refine ⟨w, ?_, Or.inr ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      simp only [w, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    · simpa [w, him] using (ne_of_gt (half_pos hε))

/-- The old stage is dense in the completed attachment. -/
theorem denseRange_old (e : X ≃ₜ Complex.slitPlane) : DenseRange (old e) := by
  have hsub : DenseRange (Subtype.val : Complex.slitPlane → ℂ) := by
    simpa only [DenseRange, Subtype.range_coe] using dense_slitPlane
  have hchart := hsub.comp e.surjective.denseRange continuous_subtype_val
  have hwhole := (coordinate e).symm.surjective.denseRange.comp hchart
    (coordinate e).symm.continuous
  convert hwhole using 1
  funext x
  apply (coordinate e).injective
  simp

/-- The closed coordinate disk of radius `r` at the new origin. -/
def originDisk (e : X ≃ₜ Complex.slitPlane) (r : ℝ) : Set (Attached e) :=
  coordinate e ⁻¹' Metric.closedBall 0 r

/-- Coordinate disks are compact. -/
theorem isCompact_originDisk (e : X ≃ₜ Complex.slitPlane) (r : ℝ) :
    IsCompact (originDisk e r) :=
  (coordinate e).isCompact_preimage.mpr (isCompact_closedBall (0 : ℂ) r)

/-- Every positive-radius coordinate disk is a neighborhood of the new origin. -/
theorem originDisk_mem_nhds (e : X ≃ₜ Complex.slitPlane) {r : ℝ} (hr : 0 < r) :
    originDisk e r ∈ 𝓝 (origin e) := by
  exact (coordinate e).continuous.continuousAt.preimage_mem_nhds
    (by simpa using Metric.closedBall_mem_nhds (0 : ℂ) hr)

/-- The old part of an origin disk is exactly its prescribed coordinate trace. -/
theorem old_preimage_originDisk (e : X ≃ₜ Complex.slitPlane) (r : ℝ) :
    old e ⁻¹' originDisk e r = {x | ‖(e x : ℂ)‖ ≤ r} := by
  ext x
  simp [originDisk, Metric.mem_closedBall, dist_zero_right]

/-- The positive real radius in the old chart approaches the new fibre's origin. -/
def incoming (e : X ≃ₜ Complex.slitPlane) (r : ℝ) : Attached e :=
  (coordinate e).symm (r : ℂ)

@[simp] theorem incoming_zero (e : X ≃ₜ Complex.slitPlane) :
    incoming e 0 = origin e := by
  apply (coordinate e).injective
  simp [incoming]

/-- The incoming radius, including its new endpoint, is continuous. -/
theorem continuous_incoming (e : X ≃ₜ Complex.slitPlane) : Continuous (incoming e) :=
  (coordinate e).symm.continuous.comp Complex.continuous_ofReal

/-- Positive parameters of the incoming radius belong to the old stage. -/
theorem incoming_pos (e : X ≃ₜ Complex.slitPlane) {r : ℝ} (hr : 0 < r) :
    incoming e r = old e (e.symm ⟨(r : ℂ), Or.inl hr⟩) := by
  apply (coordinate e).injective
  simp [incoming]

/-- The old incoming arc converges to the new origin. -/
theorem tendsto_incoming_zero (e : X ≃ₜ Complex.slitPlane) :
    Tendsto (incoming e) (𝓝[>] 0) (𝓝 (origin e)) := by
  simpa only [incoming_zero] using
    (continuous_incoming e).continuousAt (x := 0) |>.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))

end TopologyByExample.PrueferAttachment
end

/-! ## Plane charts for the slit attachment -/

noncomputable section
open Set Topology Filter

namespace TopologyByExample.PrueferAttachment

/-- Doubling identifies the tangent interval with the logarithm interval. -/
def doubleAngle : Ioo (-(Real.pi / 2)) (Real.pi / 2) ≃o Ioo (-Real.pi) Real.pi where
  toFun x := ⟨2 * x, by constructor <;> linarith [x.property.1, x.property.2]⟩
  invFun x := ⟨x / 2, by constructor <;> linarith [x.property.1, x.property.2]⟩
  left_inv x := by ext; dsimp; ring
  right_inv x := by ext; dsimp; ring
  map_rel_iff' := by intro x y; change 2 * (x : ℝ) ≤ 2 * (y : ℝ) ↔ x ≤ y; simp

/-- A real coordinate for the imaginary part of the logarithm strip. -/
def angle : ℝ ≃ₜ Ioo (-Real.pi) Real.pi :=
  Real.tanOrderIso.symm.toHomeomorph.trans doubleAngle.toHomeomorph

/-- Cartesian coordinates identify the real plane with the logarithm strip. -/
def planeLogStrip : (ℝ × ℝ) ≃ₜ {z : ℂ | z.im ∈ Ioo (-Real.pi) Real.pi} where
  toFun p := ⟨⟨p.1, angle p.2⟩, (angle p.2).property⟩
  invFun z := (z.val.re, angle.symm ⟨z.val.im, z.property⟩)
  left_inv p := by simp
  right_inv z := by
    apply Subtype.ext
    apply Complex.ext
    · rfl
    · exact congrArg Subtype.val (angle.apply_symm_apply ⟨z.val.im, z.property⟩)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_fst.prodMk (angle.continuous.comp continuous_snd).subtype_val)
  continuous_invFun := by
    exact (Complex.continuous_re.comp continuous_subtype_val).prodMk
      (angle.symm.continuous.comp
        ((Complex.continuous_im.comp continuous_subtype_val).subtype_mk _))

/-- The explicit exponential chart from the real plane onto the slit plane. -/
def planeSlit : (ℝ × ℝ) ≃ₜ Complex.slitPlane :=
  planeLogStrip.trans Complex.expOpenPartialHomeomorph.toHomeomorphSourceTarget

variable {X : Type*} [TopologicalSpace X]

/-- Every old-plane chart supplies an actual attachment chart. -/
def ofPlane (e : X ≃ₜ ℝ × ℝ) : X ≃ₜ Complex.slitPlane := e.trans planeSlit

/-- The completed attachment in real Cartesian coordinates. -/
def planeCoordinate (e : X ≃ₜ Complex.slitPlane) : Attached e ≃ₜ ℝ × ℝ :=
  (coordinate e).trans Complex.equivRealProdCLM.toHomeomorph

/-- The fibre half-line parametrization also preserves the order. -/
def fibreHalfLineOrder : Fibre ≃o Ici (0 : ℝ) where
  toEquiv := fibreHalfLine.toEquiv
  map_rel_iff' := by
    intro s t
    change (s : ℝ) / (1 - s) ≤ (t : ℝ) / (1 - t) ↔ s ≤ t
    rw [div_le_div_iff₀ (sub_pos.mpr s.property.2) (sub_pos.mpr t.property.2)]
    change _ ↔ (s : ℝ) ≤ t
    constructor <;> intro h <;> nlinarith

/-- Closed rectangular coordinate neighborhoods around an initial fibre segment. -/
def fibreTube (e : X ≃ₜ Complex.slitPlane) (t : Fibre) (ε : ℝ) : Set (Attached e) :=
  planeCoordinate e ⁻¹'
    (Icc (-(fibreHalfLine t : ℝ) - ε) ε ×ˢ Icc (-ε) ε)

/-- The coordinate tube is compact, including at its two end caps. -/
theorem isCompact_fibreTube (e : X ≃ₜ Complex.slitPlane) (t : Fibre) (ε : ℝ) :
    IsCompact (fibreTube e t ε) := by
  exact (planeCoordinate e).isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)

@[simp] theorem planeCoordinate_fibre (e : X ≃ₜ Complex.slitPlane) (t : Fibre) :
    planeCoordinate e (fibre e t) = (-(fibreHalfLine t : ℝ), 0) := by
  simp [planeCoordinate, fibreSlitComplement, halfLineSlitComplement]

/-- Every compact initial segment of the new fibre has an explicit compact tube. -/
theorem fibre_initial_subset_interior_tube (e : X ≃ₜ Complex.slitPlane)
    (t : Fibre) {ε : ℝ} (hε : 0 < ε) :
    fibre e '' Iic t ⊆ interior (fibreTube e t ε) := by
  rintro _ ⟨s, hs, rfl⟩
  have hst : (fibreHalfLine s : ℝ) ≤ fibreHalfLine t := by
    change (s : ℝ) / (1 - s) ≤ (t : ℝ) / (1 - t)
    rw [div_le_div_iff₀ (sub_pos.mpr s.property.2) (sub_pos.mpr t.property.2)]
    nlinarith [show (s : ℝ) ≤ t from hs]
  have hnonneg : (0 : ℝ) ≤ fibreHalfLine s := (fibreHalfLine s).property
  apply mem_interior_iff_mem_nhds.mpr
  apply (planeCoordinate e).continuous.continuousAt.preimage_mem_nhds
  rw [planeCoordinate_fibre]
  exact prod_mem_nhds
    (Icc_mem_nhds (by linarith) (by linarith)) (Icc_mem_nhds (by linarith) hε)

/-- A compact fibre head is a horizontal segment in the defining chart. -/
theorem image_initial_fibre (e : X ≃ₜ Complex.slitPlane) (t : Fibre) :
    planeCoordinate e '' (fibre e '' Iic t) =
      Icc (-(fibreHalfLine t : ℝ)) 0 ×ˢ ({0} : Set ℝ) := by
  ext p
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    simp only [planeCoordinate_fibre, mem_prod, mem_Icc, mem_singleton_iff, and_true]
    exact ⟨neg_le_neg (fibreHalfLineOrder.monotone hs),
      neg_nonpos.mpr (fibreHalfLine s).property⟩
  · rintro ⟨⟨hp, hp'⟩, hzero⟩
    let u : Ici (0 : ℝ) := ⟨-p.1, neg_nonneg.mpr hp'⟩
    let s := fibreHalfLine.symm u
    have hsu : fibreHalfLine s = u := fibreHalfLine.apply_symm_apply u
    have hst : s ≤ t := fibreHalfLineOrder.le_iff_le.mp (by
      change (fibreHalfLine s : ℝ) ≤ fibreHalfLine t
      rw [hsu]
      dsimp [u]
      linarith)
    refine ⟨fibre e s, ⟨s, hst, rfl⟩, ?_⟩
    rw [planeCoordinate_fibre, hsu]
    apply Prod.ext
    · simp [u]
    · exact hzero.symm

/-- A rectangle of thickness `ε` around a horizontal segment lies in its metric thickening. -/
theorem rectangle_subset_cthickening {a ε : ℝ} (ha : a ≤ 0) (hε : 0 ≤ ε) :
    Icc (a - ε) ε ×ˢ Icc (-ε) ε ⊆
      Metric.cthickening ε (Icc a 0 ×ˢ ({0} : Set ℝ)) := by
  rintro p ⟨hp, hy⟩
  let q : ℝ × ℝ := (max a (min 0 p.1), 0)
  have hq : q ∈ Icc a 0 ×ˢ ({0} : Set ℝ) := by
    exact ⟨⟨le_max_left _ _, max_le ha (min_le_left _ _)⟩, rfl⟩
  apply Metric.mem_cthickening_of_dist_le p q ε _ hq
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  constructor
  · dsimp [q]
    rw [abs_le]
    rcases le_total p.1 a with hpa | hap
    · rw [min_eq_right (hpa.trans ha), max_eq_left hpa]
      constructor <;> linarith [hp.1, hp.2]
    · rcases le_total p.1 0 with hp0 | h0p
      · rw [min_eq_right hp0, max_eq_right hap]
        simp [hε]
      · rw [min_eq_left h0p, max_eq_right ha]
        constructor <;> linarith [hp.1, hp.2]
  · simpa only [q, sub_zero, abs_le, mem_Icc] using hy

/-- The explicit tubes can be chosen inside every open neighborhood of a compact fibre head. -/
theorem exists_fibreTube_subset (e : X ≃ₜ Complex.slitPlane) (t : Fibre)
    {U : Set (Attached e)} (hU : IsOpen U) (ht : fibre e '' Iic t ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ fibreTube e t ε ⊆ U := by
  have hseg : Icc (-(fibreHalfLine t : ℝ)) 0 ×ˢ ({0} : Set ℝ) ⊆
      planeCoordinate e '' U := by
    rw [← image_initial_fibre e t]
    exact image_mono ht
  have hcompact : IsCompact (Icc (-(fibreHalfLine t : ℝ)) 0 ×ˢ ({0} : Set ℝ)) :=
    isCompact_Icc.prod isCompact_singleton
  obtain ⟨ε, hε, hsub⟩ := hcompact.exists_cthickening_subset_open
    ((planeCoordinate e).isOpenMap U hU) hseg
  refine ⟨ε, hε, fun p hp ↦ ?_⟩
  have hmem := hsub (rectangle_subset_cthickening
    (neg_nonpos.mpr (fibreHalfLine t).property) hε.le hp)
  exact (planeCoordinate e).injective.mem_set_image.mp hmem

end TopologyByExample.PrueferAttachment
end

/-! ## Compact fibre envelopes with clopen origin traces -/

noncomputable section
open Set Topology Filter

namespace TopologyByExample.PrueferAttachment

variable {X : Type*} [TopologicalSpace X]

/-- The rectangular distance to a compact initial fibre segment in its insertion chart. -/
def fibreGauge (e : X ≃ₜ Complex.slitPlane) (t : Fibre) (p : Attached e) : ℝ :=
  max (max (-(fibreHalfLine t : ℝ) - (planeCoordinate e p).1)
    (planeCoordinate e p).1) |(planeCoordinate e p).2|

/-- The rectangular gauge is continuous. -/
theorem continuous_fibreGauge (e : X ≃ₜ Complex.slitPlane) (t : Fibre) :
    Continuous (fibreGauge e t) := by unfold fibreGauge; fun_prop

/-- Its closed sublevel sets are precisely the explicit fibre tubes. -/
theorem fibreTube_eq_sublevel (e : X ≃ₜ Complex.slitPlane) (t : Fibre) (ε : ℝ) :
    fibreTube e t ε = {p | fibreGauge e t p ≤ ε} := by
  ext p
  simp only [fibreTube, mem_preimage, mem_prod, mem_Icc, mem_ofPred_eq, fibreGauge,
    max_le_iff, abs_le]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    exact ⟨⟨by linarith, h₂⟩, h₃⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    exact ⟨⟨by linarith, h₂⟩, h₃⟩

/-- Tube widths increase their enclosed sets. -/
theorem fibreTube_mono (e : X ≃ₜ Complex.slitPlane) (t : Fibre) {ε δ : ℝ}
    (hεδ : ε ≤ δ) : fibreTube e t ε ⊆ fibreTube e t δ := by
  simp only [fibreTube_eq_sublevel]
  exact fun _ hp ↦ hp.trans hεδ

/-- A strict increase in width places the whole smaller tube in the larger tube's interior. -/
theorem fibreTube_subset_interior (e : X ≃ₜ Complex.slitPlane) (t : Fibre)
    {ε δ : ℝ} (hεδ : ε < δ) : fibreTube e t ε ⊆ interior (fibreTube e t δ) := by
  intro p hp
  have hlt : fibreGauge e t p < δ := by
    rw [fibreTube_eq_sublevel] at hp
    exact hp.trans_lt hεδ
  apply mem_interior_iff_mem_nhds.mpr
  apply mem_of_superset
    ((isOpen_lt (continuous_fibreGauge e t) continuous_const).mem_nhds hlt)
  intro q hq
  rw [fibreTube_eq_sublevel]
  exact le_of_lt (show fibreGauge e t q < δ from hq)

/-- A countable family of forbidden widths cannot exhaust any nonempty real interval. -/
theorem exists_width_avoiding_interval {B : Set ℝ} (hB : B.Countable)
    {a b : ℝ} (hab : a < b) : ∃ ε ∈ Ioo a b, ε ∉ B := by
  have hnot : ¬Ioo a b ⊆ B := by
    intro h
    exact (Cardinal.Real.Ioo_countable_iff.mp (hB.mono h)).not_gt hab
  simpa only [not_subset] using hnot

/-- There is an arbitrarily small positive width avoiding a countable forbidden set. -/
theorem exists_width_avoiding {B : Set ℝ} (hB : B.Countable) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε ∈ Ioo (0 : ℝ) δ, ε ∉ B := exists_width_avoiding_interval hB hδ

/-- On the right-cap sector, the tube gauge is exactly the horizontal coordinate.
An open strip patch here therefore supplies gates for a whole interval of tube widths. -/
theorem fibreGauge_right_cap (e : X ≃ₜ Complex.slitPlane) (t : Fibre)
    (p : ℝ × ℝ) (hp : 0 ≤ p.1) (hpy : |p.2| ≤ p.1) :
    fibreGauge e t ((planeCoordinate e).symm p) = p.1 := by
  have hu : (0 : ℝ) ≤ fibreHalfLine t := (fibreHalfLine t).property
  simp only [fibreGauge, Homeomorph.apply_symm_apply]
  have hinner : max (-(fibreHalfLine t : ℝ) - p.1) p.1 = p.1 :=
    max_eq_right (by linarith)
  rw [hinner, max_eq_left hpy]

variable {Y : Type*} {A : Type*} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace A] [Countable A]

omit [T2Space Y] in
/-- The image of an insertion-chart tube remains a compact neighborhood of its head. -/
theorem transported_fibreTube (e : X ≃ₜ Complex.slitPlane) (t : Fibre)
    {j : Attached e → Y} (hj : IsOpenEmbedding j) {ε : ℝ} (hε : 0 < ε) :
    IsCompact (j '' fibreTube e t ε) ∧
      (j ∘ fibre e) '' Iic t ⊆ interior (j '' fibreTube e t ε) := by
  refine ⟨(isCompact_fibreTube e t ε).image hj.continuous, ?_⟩
  rw [image_comp]
  exact (image_mono (fibre_initial_subset_interior_tube e t hε)).trans
    (hj.isOpenMap.image_interior_subset _)

/-- An old fibre head has arbitrarily small tame compact envelopes whose origin traces are
compact and clopen. The proof uses its retained insertion chart, not ambient straightening. -/
theorem exists_originEnvelope (e : X ≃ₜ Complex.slitPlane) (t : Fibre)
    {j : Attached e → Y} (hj : IsOpenEmbedding j)
    {o : A → Y} (ho : IsClosedEmbedding o)
    {U : Set Y} (hU : IsOpen U) (hhead : (j ∘ fibre e) '' Iic t ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ j '' fibreTube e t ε ⊆ U ∧
      IsClopen (o ⁻¹' (j '' fibreTube e t ε)) ∧
      IsCompact (o ⁻¹' (j '' fibreTube e t ε)) := by
  have hpre : fibre e '' Iic t ⊆ j ⁻¹' U := by
    rintro _ ⟨s, hs, rfl⟩
    exact hhead ⟨s, hs, rfl⟩
  obtain ⟨δ, hδ, hδU⟩ := exists_fibreTube_subset e t (hU.preimage hj.continuous) hpre
  let B := fibreGauge e t '' (j ⁻¹' range o)
  have hB : B.Countable := ((countable_range o).preimage hj.injective).image _
  obtain ⟨ε, hε, hεB⟩ := exists_width_avoiding hB hδ
  have hcompact : IsCompact (j '' fibreTube e t ε) :=
    (isCompact_fibreTube e t ε).image hj.continuous
  have hsub : j '' fibreTube e t ε ⊆ U := by
    rintro _ ⟨p, hp, rfl⟩
    apply hδU
    rw [fibreTube_eq_sublevel] at hp ⊢
    exact hp.trans hε.2.le
  have htrace : o ⁻¹' (j '' fibreTube e t ε) =
      o ⁻¹' (j '' {p | fibreGauge e t p < ε}) := by
    ext a
    constructor
    · rintro ⟨p, hp, hpa⟩
      refine ⟨p, ?_, hpa⟩
      have hle : fibreGauge e t p ≤ ε := by rwa [fibreTube_eq_sublevel] at hp
      apply hle.lt_of_ne
      intro heq
      apply hεB
      exact ⟨p, ⟨a, hpa.symm⟩, heq⟩
    · rintro ⟨p, hp, hpa⟩
      refine ⟨p, ?_, hpa⟩
      rw [fibreTube_eq_sublevel]
      exact le_of_lt (show fibreGauge e t p < ε from hp)
  refine ⟨ε, hε.1, hsub, ⟨hcompact.isClosed.preimage ho.continuous, ?_⟩,
    ho.isCompact_preimage hcompact⟩
  rw [htrace]
  exact (hj.isOpenMap _ (isOpen_lt (continuous_fibreGauge e t) continuous_const)).preimage
    ho.continuous

/-- The envelope trace can refine any prescribed open origin neighborhood when the compact
head meets the origin subspace only at its own endpoint. -/
theorem exists_originEnvelope_refining (e : X ≃ₜ Complex.slitPlane) (t : Fibre)
    {j : Attached e → Y} (hj : IsOpenEmbedding j)
    {o : A → Y} (ho : IsClosedEmbedding o) (a : A)
    (hzero : o a = j (fibre e fibreZero))
    (hunique : ∀ s ∈ Iic t, ∀ b, j (fibre e s) = o b → b = a)
    {C : Set A} (hC : IsOpen C) (haC : a ∈ C)
    {U : Set Y} (hU : IsOpen U) (hhead : (j ∘ fibre e) '' Iic t ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ j '' fibreTube e t ε ⊆ U ∧
      a ∈ o ⁻¹' (j '' fibreTube e t ε) ∧
      o ⁻¹' (j '' fibreTube e t ε) ⊆ C ∧
      IsClopen (o ⁻¹' (j '' fibreTube e t ε)) ∧
      IsCompact (o ⁻¹' (j '' fibreTube e t ε)) := by
  let W := U ∩ (o '' Cᶜ)ᶜ
  have hW : IsOpen W := hU.inter (ho.isClosedMap _ hC.isClosed_compl).isOpen_compl
  have hheadW : (j ∘ fibre e) '' Iic t ⊆ W := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨hhead ⟨s, hs, rfl⟩, ?_⟩
    rintro ⟨b, hb, hbs⟩
    exact hb ((hunique s hs b hbs.symm) ▸ haC)
  obtain ⟨ε, hε, hsub, hclopen, hcompact⟩ :=
    exists_originEnvelope e t hj ho hW hheadW
  refine ⟨ε, hε, hsub.trans inter_subset_left, ?_, ?_, hclopen, hcompact⟩
  · rw [mem_preimage, hzero]
    apply interior_subset
    apply (transported_fibreTube e t hj hε).2
    exact ⟨fibreZero, (show (0 : ℝ) ≤ t from t.property.1), rfl⟩
  · intro b hb
    by_contra hbC
    exact (hsub hb).2 ⟨b, hbC, rfl⟩

omit [T2Space Y] [Countable A] in
/-- A tube whose boundary misses the closed origin subspace can be slightly enlarged without
changing its origin trace. This gives room for motions supported around the smaller tube. -/
theorem exists_larger_width_same_trace (e : X ≃ₜ Complex.slitPlane) (t : Fibre)
    {j : Attached e → Y} (hj : IsOpenEmbedding j)
    {o : A → Y} (ho : IsClosedEmbedding o) {ε δ : ℝ} (hεδ : ε < δ)
    (havoid : ε ∉ fibreGauge e t '' (j ⁻¹' range o)) :
    ∃ ε' : ℝ, ε < ε' ∧ ε' < δ ∧
      o ⁻¹' (j '' fibreTube e t ε) = o ⁻¹' (j '' fibreTube e t ε') := by
  let K := fibreTube e t δ ∩ j ⁻¹' range o
  have hK : IsCompact K :=
    (isCompact_fibreTube e t δ).inter_right (ho.isClosed_range.preimage hj.continuous)
  let B := fibreGauge e t '' K
  have hB : IsCompact B := hK.image (continuous_fibreGauge e t)
  have hεB : ε ∉ B := by
    rintro ⟨p, hp, heq⟩
    exact havoid ⟨p, hp.2, heq⟩
  obtain ⟨η, hη, hηB⟩ := Metric.mem_nhds_iff.mp (hB.isClosed.isOpen_compl.mem_nhds hεB)
  let r := min ((δ - ε) / 2) (η / 2)
  have hr : 0 < r := lt_min (half_pos (sub_pos.mpr hεδ)) (half_pos hη)
  have hrδ : r < δ - ε := (min_le_left _ _).trans_lt (half_lt_self (sub_pos.mpr hεδ))
  have hrη : r < η := (min_le_right _ _).trans_lt (half_lt_self hη)
  have hsmall : ε + r < δ := by linarith
  refine ⟨ε + r, by linarith, hsmall, ?_⟩
  ext a
  constructor
  · rintro ⟨p, hp, hpa⟩
    refine ⟨p, ?_, hpa⟩
    rw [fibreTube_eq_sublevel] at hp ⊢
    exact hp.trans (le_add_of_nonneg_right hr.le)
  · rintro ⟨p, hp, hpa⟩
    refine ⟨p, ?_, hpa⟩
    rw [fibreTube_eq_sublevel] at hp ⊢
    by_contra hle
    have hlt : ε < fibreGauge e t p := lt_of_not_ge hle
    have hpK : p ∈ K := by
      refine ⟨?_, ⟨a, hpa.symm⟩⟩
      rw [fibreTube_eq_sublevel]
      exact hp.trans hsmall.le
    apply hηB ?_ ⟨p, hpK, rfl⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hlt)]
    linarith [show fibreGauge e t p ≤ ε + r from hp]

end TopologyByExample.PrueferAttachment
end

/-! ## Locally finite families of controlled fibre envelopes -/

noncomputable section
open Set Topology Filter

namespace TopologyByExample.PrueferAttachment

variable {Y : Type*} {Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Z]

/-- Supports converging under a continuous blowdown to a missing boundary point are locally
finite in the old stage. No properness assumption on the blowdown is needed. -/
theorem locallyFinite_of_missing_limit {f : Y → Z} (hf : Continuous f) {z : Z}
    (hz : z ∉ range f) {D : ℕ → Set Y}
    (hD : ∀ V ∈ 𝓝 z, ∀ᶠ n : ℕ in atTop, D n ⊆ f ⁻¹' V) : LocallyFinite D := by
  intro y
  have hy : f y ≠ z := fun h ↦ hz ⟨y, h⟩
  obtain ⟨U, V, hU, hV, hUV⟩ := t2_separation_nhds hy
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hD V hV)
  refine ⟨f ⁻¹' U, hf.continuousAt.preimage_mem_nhds hU, (finite_Iio N).subset ?_⟩
  intro n hn
  obtain ⟨p, hpD, hpU⟩ := hn
  change n < N
  by_contra hnN
  exact disjoint_left.mp hUV hpU (hN n (le_of_not_gt hnN) hpD)

variable [T2Space Y]

/-- A locally finite family of compact envelopes has a closed union. -/
theorem isClosed_union_envelopes {D : ℕ → Set Y} (hD : LocallyFinite D)
    (hcompact : ∀ n, IsCompact (D n)) : IsClosed (⋃ n, D n) :=
  hD.isClosed_iUnion fun n ↦ (hcompact n).isClosed

variable {A : Type*} [TopologicalSpace A] [Countable A]
  {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]

/-- Retained insertion charts construct a disjoint locally finite sequence of compact fibre
envelopes inside specified open supports, with compact clopen traces on the origins. -/
theorem exists_originEnvelope_family (e : ∀ n, X n ≃ₜ Complex.slitPlane)
    (t : ℕ → Fibre) (j : ∀ n, Attached (e n) → Y)
    (hj : ∀ n, IsOpenEmbedding (j n)) {o : A → Y} (ho : IsClosedEmbedding o)
    (V : ℕ → Set Y) (hV : ∀ n, IsOpen (V n))
    (hhead : ∀ n, (j n ∘ fibre (e n)) '' Iic (t n) ⊆ V n)
    (hloc : LocallyFinite V) (hdisj : Pairwise fun m n ↦ Disjoint (V m) (V n)) :
    ∃ ε : ℕ → ℝ,
      (∀ n, 0 < ε n ∧ j n '' fibreTube (e n) (t n) (ε n) ⊆ V n ∧
        IsCompact (j n '' fibreTube (e n) (t n) (ε n)) ∧
        (j n ∘ fibre (e n)) '' Iic (t n) ⊆
          interior (j n '' fibreTube (e n) (t n) (ε n)) ∧
        IsClopen (o ⁻¹' (j n '' fibreTube (e n) (t n) (ε n))) ∧
        IsCompact (o ⁻¹' (j n '' fibreTube (e n) (t n) (ε n)))) ∧
      LocallyFinite (fun n ↦ j n '' fibreTube (e n) (t n) (ε n)) ∧
      Pairwise (fun m n ↦ Disjoint (j m '' fibreTube (e m) (t m) (ε m))
        (j n '' fibreTube (e n) (t n) (ε n))) := by
  choose ε hε hsub hclopen hcompact using
    fun n ↦ exists_originEnvelope (e n) (t n) (hj n) ho (hV n) (hhead n)
  refine ⟨ε, fun n ↦ ?_, hloc.subset hsub, ?_⟩
  · have htube := transported_fibreTube (e n) (t n) (hj n) (hε n)
    exact ⟨hε n, hsub n, htube.1, htube.2, hclopen n, hcompact n⟩
  · intro m n hmn
    exact (hdisj hmn).mono (hsub m) (hsub n)

end TopologyByExample.PrueferAttachment
end

/-! ## A planar target for compact fibre tails -/

noncomputable section
open Set Topology Filter

namespace TopologyByExample.PrueferAttachment

/-- Every compact subset of the half-open fibre is contained in an initial segment. -/
theorem compact_subset_initial {K : Set Fibre} (hK : IsCompact K) :
    ∃ t : Fibre, K ⊆ Iic t := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fibreZero, empty_subset _⟩
  · obtain ⟨t, ht⟩ := hK.exists_isGreatest hne
    exact ⟨t, ht.2⟩

/-- The `n`th old fibre in logarithm coordinates. -/
def ladderChart (n : ℕ) (t : Fibre) : ℝ × ℝ :=
  ((fibreHalfLine t : ℝ) - n, n)

/-- The corresponding old fibre in the completed slit attachment. -/
def ladder (n : ℕ) (t : Fibre) : Attached planeSlit := old planeSlit (ladderChart n t)

/-- The old ladder fibres are pairwise disjoint. -/
theorem ladder_injective : Function.Injective (fun p : ℕ × Fibre ↦ ladder p.1 p.2) := by
  intro p q hpq
  have hchart : ladderChart p.1 p.2 = ladderChart q.1 q.2 := Sum.inl.inj hpq
  have hn : p.1 = q.1 := by
    have := congrArg Prod.snd hchart
    dsimp [ladderChart] at this
    exact_mod_cast this
  have ht : p.2 = q.2 := by
    apply fibreHalfLine.injective
    apply Subtype.ext
    have := congrArg Prod.fst hchart
    dsimp [ladderChart] at this
    rw [hn] at this
    linarith
  exact Prod.ext hn ht

/-- The size of a ladder point is explicitly exponential in its head coordinate. -/
theorem norm_coordinate_ladder (n : ℕ) (t : Fibre) :
    ‖coordinate planeSlit (ladder n t)‖ = Real.exp ((fibreHalfLine t : ℝ) - n) := by
  change ‖Complex.exp (planeLogStrip (ladderChart n t))‖ = _
  rw [Complex.norm_exp]
  rfl

/-- The compact origin disks have exactly the final-segment trace on ladder origins. -/
theorem ladder_origin_mem_disk_iff (j n : ℕ) :
    ladder n fibreZero ∈ originDisk planeSlit (Real.exp (-(j : ℝ))) ↔ j ≤ n := by
  simp only [originDisk, mem_preimage, Metric.mem_closedBall, dist_zero_right,
    norm_coordinate_ladder]
  have hz : (fibreHalfLine fibreZero : ℝ) = 0 := by simp [fibreHalfLine, fibreZero]
  rw [hz, zero_sub, Real.exp_le_exp, neg_le_neg_iff]
  exact_mod_cast Iff.rfl

/-- Every fixed compact initial fibre segment eventually lies in every positive origin disk. -/
theorem ladder_initial_eventually_disk (t : Fibre) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ladder n '' Iic t ⊆ originDisk planeSlit ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((fibreHalfLine t : ℝ) - Real.log ε)
  filter_upwards [eventually_ge_atTop N] with n hn
  rintro _ ⟨s, hs, rfl⟩
  simp only [originDisk, mem_preimage, Metric.mem_closedBall, dist_zero_right,
    norm_coordinate_ladder]
  have hsn : (fibreHalfLine s : ℝ) - n < Real.log ε := by
    have hst : (fibreHalfLine s : ℝ) ≤ fibreHalfLine t := fibreHalfLineOrder.monotone hs
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact ((Real.exp_lt_exp.mpr hsn).trans_eq (Real.exp_log hε)).le

/-- Compact pieces of the old ladder fibres converge uniformly to the new origin. -/
theorem ladder_compact_eventually_subset {K : Set Fibre} (hK : IsCompact K)
    {U : Set (Attached planeSlit)} (hU : U ∈ 𝓝 (origin planeSlit)) :
    ∀ᶠ n : ℕ in atTop, ladder n '' K ⊆ U := by
  obtain ⟨t, hKt⟩ := compact_subset_initial hK
  have hzero : (coordinate planeSlit).symm (0 : ℂ) = origin planeSlit := by
    apply (coordinate planeSlit).injective
    simp
  have hpre : (coordinate planeSlit).symm ⁻¹' U ∈ 𝓝 (0 : ℂ) := by
    exact (coordinate planeSlit).symm.continuous.continuousAt.preimage_mem_nhds
      (by simpa only [hzero] using hU)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
  filter_upwards [ladder_initial_eventually_disk t (half_pos hε)] with n hn
  intro p hp
  have hnorm : ‖coordinate planeSlit p‖ ≤ ε / 2 := by
    have := hn (image_mono hKt hp)
    simpa only [originDisk, mem_preimage, Metric.mem_closedBall, dist_zero_right] using this
  have hmem := hball (by
    simpa only [Metric.mem_ball, dist_zero_right] using hnorm.trans_lt (half_lt_self hε))
  simpa using hmem

end TopologyByExample.PrueferAttachment
end

/-! ## A localized relative slit homeomorphism -/

noncomputable section
open Set Topology Filter

namespace TopologyByExample.PrueferAttachment

/-- A continuous triangular map with strictly increasing vertical fibres is open. -/
theorem isOpenMap_triangular (φ : ℝ × ℝ → ℝ) (hφ : Continuous φ)
    (hmono : ∀ x, StrictMono fun y ↦ φ (x, y)) :
    IsOpenMap (fun p : ℝ × ℝ ↦ (p.1, φ p)) := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨u, v, hu, hv, hpu, hpv, huv⟩ := isOpen_prod_iff.mp hU p.1 p.2 hp
  obtain ⟨a, b, hab, habv⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hv.mem_nhds hpv)
  let V : Set (ℝ × ℝ) := {q | q.1 ∈ u ∧ φ (q.1, a) < q.2 ∧ q.2 < φ (q.1, b)}
  have hV : IsOpen V := by
    exact (hu.preimage continuous_fst).inter
      ((isOpen_lt (hφ.comp (continuous_fst.prodMk continuous_const)) continuous_snd).inter
        (isOpen_lt continuous_snd (hφ.comp (continuous_fst.prodMk continuous_const))))
  have hpV : (p.1, φ p) ∈ V := ⟨hpu, hmono p.1 hab.1, hmono p.1 hab.2⟩
  apply mem_of_superset (hV.mem_nhds hpV)
  rintro q ⟨hqu, hqa, hqb⟩
  obtain ⟨y, hy, heq⟩ := intermediate_value_Ioo (hab.1.trans hab.2).le
    (hφ.comp (continuous_const.prodMk continuous_id)).continuousOn ⟨hqa, hqb⟩
  exact ⟨(q.1, y), huv ⟨hqu, habv hy⟩, Prod.ext rfl heq⟩

/-- The untruncated vertical coordinate used to open the slit. -/
def relativeCore (a y : ℝ) : ℝ :=
  y / (1 + max y 0) + a * (max y 0) ^ 2

/-- Truncation makes the slit-opening map the identity away from its central end. -/
def relativeHeight (a y : ℝ) : ℝ := min y (relativeCore a y)

/-- The relative slit height is jointly continuous in its coefficient and height. -/
theorem continuous_relativeHeight :
    Continuous (fun p : ℝ × ℝ ↦ relativeHeight p.1 p.2) := by
  unfold relativeHeight relativeCore
  apply continuous_snd.min
  apply Continuous.add
  · exact continuous_snd.div (continuous_const.add (continuous_snd.max continuous_const))
      (fun p ↦ ne_of_gt (by linarith [le_max_right p.2 0]))
  · fun_prop

/-- The untruncated coordinate fixes all nonpositive heights. -/
theorem relativeCore_of_nonpos (a : ℝ) {y : ℝ} (hy : y ≤ 0) : relativeCore a y = y := by
  simp [relativeCore, max_eq_right hy]

/-- The localized coordinate fixes the lower half-plane pointwise. -/
theorem relativeHeight_of_nonpos (a : ℝ) {y : ℝ} (hy : y ≤ 0) :
    relativeHeight a y = y := by simp [relativeHeight, relativeCore_of_nonpos a hy]

/-- A nonnegative coefficient gives a strictly increasing untruncated height. -/
theorem strictMono_relativeCore {a : ℝ} (ha : 0 ≤ a) : StrictMono (relativeCore a) := by
  intro y z hyz
  by_cases hz : z ≤ 0
  · rw [relativeCore_of_nonpos a (hyz.le.trans hz), relativeCore_of_nonpos a hz]
    exact hyz
  · have hzpos : 0 < z := lt_of_not_ge hz
    by_cases hy : y ≤ 0
    · rw [relativeCore_of_nonpos a hy]
      have hf : 0 < z / (1 + z) := div_pos hzpos (by linarith)
      have hg : 0 ≤ a * z ^ 2 := mul_nonneg ha (sq_nonneg z)
      simp only [relativeCore, max_eq_left hzpos.le]
      linarith
    · have hypos : 0 < y := lt_of_not_ge hy
      have hf : y / (1 + y) < z / (1 + z) := by
        rw [div_lt_div_iff₀ (by linarith : 0 < 1 + y) (by linarith : 0 < 1 + z)]
        nlinarith
      have hg : a * y ^ 2 ≤ a * z ^ 2 := by gcongr
      simpa only [relativeCore, max_eq_left hypos.le, max_eq_left hzpos.le] using
        add_lt_add_of_lt_of_le hf hg

/-- The localized vertical map is strictly increasing. -/
theorem strictMono_relativeHeight {a : ℝ} (ha : 0 ≤ a) : StrictMono (relativeHeight a) := by
  intro y z hyz
  exact lt_min ((min_le_left _ _).trans_lt hyz)
    ((min_le_right _ _).trans_lt (strictMono_relativeCore ha hyz))

/-- At coefficient zero the positive half-line is compressed below height one. -/
theorem relativeHeight_zero_coefficient (y : ℝ) :
    relativeHeight 0 y = y / (1 + max y 0) := by
  simp only [relativeHeight, relativeCore, zero_mul, add_zero]
  apply min_eq_right
  by_cases hy : y ≤ 0
  · simp [max_eq_right hy]
  · have hypos : 0 < y := lt_of_not_ge hy
    rw [max_eq_left hypos.le, div_le_iff₀ (by linarith : 0 < 1 + y)]
    nlinarith [sq_nonneg y]

/-- Every image height on a zero-coefficient line is strictly below one. -/
theorem relativeHeight_zero_lt_one (y : ℝ) : relativeHeight 0 y < 1 := by
  rw [relativeHeight_zero_coefficient]
  by_cases hy : y ≤ 0
  · simp only [max_eq_right hy, add_zero, div_one]
    linarith
  · rw [max_eq_left (le_of_not_ge hy), div_lt_one (by linarith : 0 < 1 + y)]
    linarith

/-- Every sufficiently high point on a positive-coefficient vertical line is fixed. -/
theorem relativeHeight_of_large {a y : ℝ} (hy : 0 ≤ y) (hay : 1 ≤ a * y) :
    relativeHeight a y = y := by
  apply min_eq_left
  have hf : 0 ≤ y / (1 + y) := div_nonneg hy (by linarith)
  have hg : y ≤ a * y ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hay hy]
  simp only [relativeCore, max_eq_left hy]
  linarith

/-- Positive coefficients give surjective vertical maps. -/
theorem surjective_relativeHeight {a : ℝ} (ha : 0 < a) :
    Function.Surjective (relativeHeight a) := by
  intro v
  by_cases hv : v ≤ 0
  · exact ⟨v, relativeHeight_of_nonpos a hv⟩
  · have hvpos : 0 < v := lt_of_not_ge hv
    let b := max v (1 / a)
    have hb : 0 ≤ b := hvpos.le.trans (le_max_left _ _)
    have hab : 1 ≤ a * b := by
      have := mul_le_mul_of_nonneg_left (le_max_right v (1 / a)) ha.le
      simpa [b, ha.ne'] using this
    have hbfix := relativeHeight_of_large hb hab
    obtain ⟨y, _, hy⟩ := intermediate_value_Icc hb
      (continuous_relativeHeight.comp (continuous_const.prodMk continuous_id)).continuousOn
      (show v ∈ Icc (relativeHeight a 0) (relativeHeight a b) from by
        rw [relativeHeight_of_nonpos a le_rfl, hbfix]
        exact ⟨hvpos.le, le_max_left _ _⟩)
    exact ⟨y, hy⟩

/-- The zero-coefficient map covers exactly the open lower half-line. -/
theorem exists_relativeHeight_zero {v : ℝ} (hv : v < 1) :
    ∃ y : ℝ, relativeHeight 0 y = v := by
  by_cases hv0 : v ≤ 0
  · exact ⟨v, relativeHeight_of_nonpos 0 hv0⟩
  · have hvpos : 0 < v := lt_of_not_ge hv0
    let y := v / (1 - v)
    have hy : 0 < y := div_pos hvpos (sub_pos.mpr hv)
    refine ⟨y, ?_⟩
    rw [relativeHeight_zero_coefficient, max_eq_left hy.le]
    dsimp [y]
    field_simp
    ring

/-- The target of the slit map for a nonnegative coefficient function. -/
def RelativeTarget (c : ℝ → ℝ) : Set (ℝ × ℝ) := {p | 0 < c p.1 ∨ p.2 < 1}

/-- The explicit relative slit map before restricting its range. -/
def relativeMap (c : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, relativeHeight (c p.1) p.2)

/-- The explicit map takes values in the stated slit domain. -/
theorem relativeMap_mem (c : ℝ → ℝ) (hc : ∀ x, 0 ≤ c x) (p : ℝ × ℝ) :
    relativeMap c p ∈ RelativeTarget c := by
  rcases (hc p.1).eq_or_lt with h | h
  · exact Or.inr (by simpa [relativeMap, h.symm] using relativeHeight_zero_lt_one p.2)
  · exact Or.inl h

/-- The relative slit map is injective. -/
theorem relativeMap_injective (c : ℝ → ℝ) (hc : ∀ x, 0 ≤ c x) :
    Function.Injective (relativeMap c) := by
  intro p q hpq
  have hx : p.1 = q.1 := by simpa only [relativeMap] using congrArg Prod.fst hpq
  have hy := congrArg Prod.snd hpq
  change relativeHeight (c p.1) p.2 = relativeHeight (c q.1) q.2 at hy
  rw [← hx] at hy
  exact Prod.ext hx ((strictMono_relativeHeight (hc p.1)).injective hy)

/-- Every point of the stated slit domain occurs. -/
theorem relativeMap_surjective (c : ℝ → ℝ) (hc : ∀ x, 0 ≤ c x) :
    SurjOn (relativeMap c) univ (RelativeTarget c) := by
  intro p hp
  obtain ⟨y, hy⟩ : ∃ y, relativeHeight (c p.1) y = p.2 := by
    rcases (hc p.1).eq_or_lt with h | h
    · have hp' : p.2 < 1 := hp.resolve_left (not_lt.mpr (by linarith))
      simpa only [h.symm] using exists_relativeHeight_zero hp'
    · exact surjective_relativeHeight h p.2
  exact ⟨(p.1, y), mem_univ _, Prod.ext rfl hy⟩

/-- The relative slit map is an actual homeomorphism onto its open target. -/
def relativeHomeomorph (c : ℝ → ℝ) (hcont : Continuous c) (hc : ∀ x, 0 ≤ c x) :
    (ℝ × ℝ) ≃ₜ RelativeTarget c := by
  let f : (ℝ × ℝ) → RelativeTarget c := fun p ↦ ⟨relativeMap c p, relativeMap_mem c hc p⟩
  have hinj : Function.Injective f := fun _ _ h ↦
    relativeMap_injective c hc (congrArg Subtype.val h)
  have hsurj : Function.Surjective f := by
    intro p
    obtain ⟨q, _, hq⟩ := relativeMap_surjective c hc p.property
    exact ⟨q, Subtype.ext hq⟩
  have hheight : Continuous (fun p : ℝ × ℝ ↦ relativeHeight (c p.1) p.2) :=
    continuous_relativeHeight.comp ((hcont.comp continuous_fst).prodMk continuous_snd)
  apply (Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen
  · exact (continuous_fst.prodMk hheight).subtype_mk _
  · exact (isOpenMap_triangular _ hheight (fun x ↦ strictMono_relativeHeight (hc x))).subtype_mk _

end TopologyByExample.PrueferAttachment
end

/-! ## Support and boundary control for the relative slit map -/

noncomputable section
open Set Topology Filter

namespace TopologyByExample.PrueferAttachment

@[simp] theorem relativeHomeomorph_apply (c : ℝ → ℝ) (hcont : Continuous c)
    (hc : ∀ x, 0 ≤ c x) (p : ℝ × ℝ) :
    (relativeHomeomorph c hcont hc p : ℝ × ℝ) = relativeMap c p := rfl

/-- The relative inverse preserves the horizontal coordinate exactly. -/
@[simp] theorem relativeHomeomorph_symm_fst (c : ℝ → ℝ) (hcont : Continuous c)
    (hc : ∀ x, 0 ≤ c x) (p : RelativeTarget c) :
    ((relativeHomeomorph c hcont hc).symm p).1 = p.val.1 := by
  have h := congrArg (fun q : RelativeTarget c ↦ q.val.1)
    ((relativeHomeomorph c hcont hc).apply_symm_apply p)
  exact h

/-- The inverse height solves the explicit triangular equation. -/
theorem relativeHomeomorph_symm_height (c : ℝ → ℝ) (hcont : Continuous c)
    (hc : ∀ x, 0 ≤ c x) (p : RelativeTarget c) :
    relativeHeight (c p.val.1) ((relativeHomeomorph c hcont hc).symm p).2 = p.val.2 := by
  have h := congrArg (fun q : RelativeTarget c ↦ q.val.2)
    ((relativeHomeomorph c hcont hc).apply_symm_apply p)
  change relativeHeight (c ((relativeHomeomorph c hcont hc).symm p).1)
    ((relativeHomeomorph c hcont hc).symm p).2 = p.val.2 at h
  simpa only [relativeHomeomorph_symm_fst] using h

/-- A moved point has positive height and lies below the coefficient-dependent cutoff. -/
theorem relativeHeight_ne_self {a y : ℝ} (h : relativeHeight a y ≠ y) :
    0 < y ∧ a * y < 1 := by
  have hy : 0 < y := by
    by_contra hy
    exact h (relativeHeight_of_nonpos a (le_of_not_gt hy))
  refine ⟨hy, ?_⟩
  by_contra hay
  exact h (relativeHeight_of_large hy.le (le_of_not_gt hay))

/-- Near a positive-coefficient longitude, a uniform upper strip is fixed pointwise. -/
theorem exists_fixed_upper_strip (c : ℝ → ℝ) (hcont : Continuous c)
    {x : ℝ} (hx : 0 < c x) :
    ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ ∃ R : ℝ, 0 < R ∧
      ∀ u ∈ U, ∀ y, R ≤ y → relativeMap c (u, y) = (u, y) := by
  let d := c x / 2
  have hd : 0 < d := half_pos hx
  let U := {u | d < c u}
  refine ⟨U, isOpen_lt continuous_const hcont, half_lt_self hx, 1 / d,
    one_div_pos.mpr hd, ?_⟩
  intro u hu y hy
  change (u, relativeHeight (c u) y) = (u, y)
  apply congrArg (Prod.mk u)
  apply relativeHeight_of_large ((one_div_pos.mpr hd).le.trans hy)
  have hmul := mul_le_mul_of_nonneg_left hy hd.le
  have hdy : 1 ≤ d * y := by simpa [hd.ne'] using hmul
  exact hdy.trans (mul_le_mul_of_nonneg_right (le_of_lt (show d < c u from hu))
    ((one_div_pos.mpr hd).le.trans hy))

/-- A nonnegative height is compressed by at most its vanishing coefficient error. -/
theorem relativeHeight_bounds {a y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) :
    y / (1 + y) ≤ relativeHeight a y ∧
      relativeHeight a y ≤ y / (1 + y) + a * y ^ 2 := by
  have hfrac : y / (1 + y) ≤ y := by
    rw [div_le_iff₀ (by linarith : 0 < 1 + y)]
    nlinarith [sq_nonneg y]
  simp only [relativeHeight, relativeCore, max_eq_left hy]
  exact ⟨le_min hfrac (le_add_of_nonneg_right (mul_nonneg ha (sq_nonneg y))),
    min_le_right _ _⟩

/-- Quantitative convergence to the new origin's height. -/
theorem relativeHeight_error {a y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) :
    |relativeHeight a y - 1| ≤ 1 / (1 + y) + a * y ^ 2 := by
  obtain ⟨hlower, hupper⟩ := relativeHeight_bounds ha hy
  have hden : 0 < 1 + y := by linarith
  have hsum : y / (1 + y) + 1 / (1 + y) = 1 := by field_simp; ring
  have hinv : 0 ≤ 1 / (1 + y) := (one_div_pos.mpr hden).le
  have herr : 0 ≤ a * y ^ 2 := mul_nonneg ha (sq_nonneg y)
  rw [abs_le]
  constructor <;> linarith

/-- Flat coefficients send heights escaping to infinity to the new origin's height. -/
theorem tendsto_relativeHeight_of_flat {ι : Type*} {l : Filter ι} {a y : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hy : Tendsto y l atTop)
    (hflat : Tendsto (fun i ↦ a i * (max (y i) 0) ^ 2) l (𝓝 0)) :
    Tendsto (fun i ↦ relativeHeight (a i) (y i)) l (𝓝 1) := by
  have hy' : Tendsto (fun i ↦ 1 + y i) l atTop :=
    tendsto_atTop_mono (fun i ↦ by linarith) hy
  have hinv : Tendsto (fun i ↦ 1 / (1 + y i)) l (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hy'
  have hsum : Tendsto (fun i ↦ 1 / (1 + y i) + a i * (max (y i) 0) ^ 2) l (𝓝 0) := by
    simpa only [zero_add] using hinv.add hflat
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hy.eventually (eventually_ge_atTop 0), hsum.eventually (gt_mem_nhds hε)]
    with i hyi hsum_i
  rw [Real.dist_eq]
  apply (relativeHeight_error (ha i) hyi).trans_lt
  simpa only [max_eq_left hyi] using hsum_i

/-- The central incoming line approaches the new origin. -/
theorem tendsto_relativeHeight_central : Tendsto (relativeHeight 0) atTop (𝓝 1) :=
  tendsto_relativeHeight_of_flat (fun _ ↦ le_rfl) tendsto_id
    (by simpa only [zero_mul] using (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ))
      atTop (𝓝 0)))

/-- Uniform horizontal, height and coefficient bounds give uniform convergence of whole
compact head images, not merely convergence of one chosen point on each head. -/
theorem relativeMap_eventually_subset (c : ℝ → ℝ) (hc : ∀ x, 0 ≤ c x)
    (B : ℕ → Set (ℝ × ℝ))
    (hx : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ p ∈ B n, |p.1| < ε)
    (hy : ∀ R : ℝ, ∀ᶠ n : ℕ in atTop, ∀ p ∈ B n, R ≤ p.2)
    (hflat : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ p ∈ B n, c p.1 * (max p.2 0) ^ 2 < ε)
    {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 ((0, 1) : ℝ × ℝ)) :
    ∀ᶠ n : ℕ in atTop, relativeMap c '' B n ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hinv : Tendsto (fun y : ℝ ↦ 1 / (1 + y)) atTop (𝓝 0) := by
    have hy' : Tendsto (fun y : ℝ ↦ 1 + y) atTop atTop :=
      tendsto_atTop_mono (fun y ↦ by dsimp; linarith) tendsto_id
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hy'
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hinv.eventually (gt_mem_nhds (half_pos hε)))
  filter_upwards [hx ε hε, hy (max R 0), hflat (ε / 2) (half_pos hε)]
    with n hnx hny hnf
  rintro _ ⟨p, hp, rfl⟩
  apply hball
  have hp0 : 0 ≤ p.2 := (le_max_right R 0).trans (hny p hp)
  have hpR : R ≤ p.2 := (le_max_left R 0).trans (hny p hp)
  have hcorr : c p.1 * p.2 ^ 2 < ε / 2 := by
    simpa only [max_eq_left hp0] using hnf p hp
  have hheight : |relativeHeight (c p.1) p.2 - 1| < ε :=
    (relativeHeight_error (hc p.1) hp0).trans_lt (by linarith [hR p.2 hpR])
  simpa only [Metric.mem_ball, relativeMap, Prod.dist_eq, Real.dist_eq, sub_zero,
    max_lt_iff] using And.intro (hnx p hp) hheight

/-- Approaching a point of the omitted slit forces inverse heights to infinity. -/
theorem tendsto_inverse_height {ι : Type*} {l : Filter ι} (c : ℝ → ℝ)
    (hcont : Continuous c) (hc : ∀ x, 0 ≤ c x) {x v : ℝ} (hx : c x = 0)
    (hv : 1 ≤ v) {q : ι → RelativeTarget c}
    (hq : Tendsto (fun i ↦ (q i : ℝ × ℝ)) l (𝓝 (x, v))) :
    Tendsto (fun i ↦ ((relativeHomeomorph c hcont hc).symm (q i)).2) l atTop := by
  apply tendsto_atTop.2
  intro R
  have hlim : Tendsto (fun i ↦ relativeHeight (c (q i).val.1) R) l
      (𝓝 (relativeHeight 0 R)) := by
    have := continuous_relativeHeight.continuousAt.tendsto.comp
      ((hcont.continuousAt.tendsto.comp (hq.fst_nhds)).prodMk_nhds (tendsto_const_nhds (x := R)))
    simpa only [hx, Function.comp_def] using this
  have hlt : relativeHeight 0 R < v := (relativeHeight_zero_lt_one R).trans_le hv
  filter_upwards [hlim.eventually_lt (hq.snd_nhds) hlt] with i hi
  have heq := relativeHomeomorph_symm_height c hcont hc (q i)
  rw [← heq] at hi
  exact ((strictMono_relativeHeight (hc (q i).val.1)).lt_iff_lt.mp hi).le

end TopologyByExample.PrueferAttachment
end

/-! ## Compact origin tails after attachment -/

noncomputable section
open Set Topology Filter

namespace TopologyByExample.PrueferAttachment

variable {Y : Type*} [TopologicalSpace Y]

/-- Compact sets converging uniformly to a point have compact union with that point. -/
theorem isCompact_adjoin_convergent_family (K : ℕ → Set Y) (hK : ∀ n, IsCompact (K n))
    (p : Y) (htail : ∀ U ∈ 𝓝 p, ∀ᶠ n : ℕ in atTop, K n ⊆ U) :
    IsCompact (insert p (⋃ n, K n)) := by
  classical
  apply isCompact_iff_finite_subcover.mpr
  intro ι U hU hcover
  obtain ⟨i, hpi⟩ := mem_iUnion.mp (hcover (mem_insert p _))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htail (U i) ((hU i).mem_nhds hpi))
  have hfinite : IsCompact (⋃ n : Fin N, K n.val) := isCompact_iUnion fun n ↦ hK n.val
  obtain ⟨s, hs⟩ := hfinite.elim_finite_subcover U hU (by
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact hcover (mem_insert_of_mem _ (mem_iUnion.mpr ⟨n.val, hn⟩)))
  refine ⟨insert i s, ?_⟩
  intro x hx
  rcases hx with rfl | hx
  · exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_self _ _, hpi⟩
  · obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    by_cases hnN : n < N
    · obtain ⟨j, hjs, hxj⟩ := mem_iUnion₂.mp (hs (mem_iUnion.mpr ⟨⟨n, hnN⟩, hn⟩))
      exact mem_iUnion₂.mpr ⟨j, Finset.mem_insert_of_mem hjs, hxj⟩
    · exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_self _ _, hN n (le_of_not_gt hnN) hn⟩

/-- The new origin and all selected compact origin pieces form a closed set in a Hausdorff
stage once their envelopes converge uniformly to the new origin. -/
theorem isClosed_adjoin_convergent_family [T2Space Y] (K : ℕ → Set Y)
    (hK : ∀ n, IsCompact (K n)) (p : Y)
    (htail : ∀ U ∈ 𝓝 p, ∀ᶠ n : ℕ in atTop, K n ⊆ U) :
    IsClosed (insert p (⋃ n, K n)) :=
  (isCompact_adjoin_convergent_family K hK p htail).isClosed

end TopologyByExample.PrueferAttachment
end

/-! ## The new ray and its retained insertion chart -/

noncomputable section
open Set Topology Filter

namespace TopologyByExample.PrueferAttachment

/-- A quarter turn and translation from Cartesian coordinates to the new vertical ray. -/
def rayTurn : (ℝ × ℝ) ≃ₜ ℝ × ℝ where
  toFun p := (p.2, 1 - p.1)
  invFun q := (1 - q.2, q.1)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The same rotation and translation in complex coordinates. -/
def rayPlane : ℂ ≃ₜ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph.trans rayTurn

/-- The new fibre parametrizes the omitted vertical ray. -/
def verticalRay (t : Fibre) : ℝ × ℝ := (0, 1 + (fibreHalfLine t : ℝ))

@[simp] theorem rayPlane_fibre (t : Fibre) :
    rayPlane (fibreSlitComplement t) = verticalRay t := by
  simp [rayPlane, rayTurn, fibreSlitComplement, halfLineSlitComplement, verticalRay]

/-- The new fibre is a closed embedded half-open interval in the plane. -/
theorem isClosedEmbedding_verticalRay : IsClosedEmbedding verticalRay := by
  have h := rayPlane.isClosedEmbedding.comp
    (Complex.isOpen_slitPlane.isClosed_compl.isClosedEmbedding_subtypeVal.comp
      fibreSlitComplement.isClosedEmbedding)
  convert h using 1
  funext t
  exact (rayPlane_fibre t).symm

/-- The new fibre fills exactly the central vertical ray from height one upward. -/
theorem range_verticalRay : range verticalRay = {p : ℝ × ℝ | p.1 = 0 ∧ 1 ≤ p.2} := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨rfl, le_add_of_nonneg_right (fibreHalfLine t).property⟩
  · rintro ⟨hx, hy⟩
    let u : Ici (0 : ℝ) := ⟨p.2 - 1, sub_nonneg.mpr hy⟩
    refine ⟨fibreHalfLine.symm u, ?_⟩
    simp only [verticalRay, Homeomorph.apply_symm_apply]
    apply Prod.ext
    · exact hx.symm
    · dsimp [u]
      ring

@[simp] theorem verticalRay_zero : verticalRay fibreZero = (0, 1) := by
  simp [verticalRay, fibreHalfLine, fibreZero]

/-- A fixed standard attachment chart maps its new fibre onto the vertical ray. -/
def verticalRayChart : Attached planeSlit ≃ₜ ℝ × ℝ := (coordinate planeSlit).trans rayPlane

@[simp] theorem verticalRayChart_fibre (t : Fibre) :
    verticalRayChart (fibre planeSlit t) = verticalRay t := by
  exact rayPlane_fibre t

/-- The range of the relative slit map is its explicit open target. -/
theorem range_relativeMap (c : ℝ → ℝ) (hc : ∀ x, 0 ≤ c x) :
    range (relativeMap c) = RelativeTarget c := by
  apply subset_antisymm
  · rintro _ ⟨p, rfl⟩
    exact relativeMap_mem c hc p
  · intro p hp
    obtain ⟨q, _, hq⟩ := relativeMap_surjective c hc hp
    exact ⟨q, hq⟩

/-- The relative slit map is an open embedding into the ambient plane. -/
theorem isOpenEmbedding_relativeMap (c : ℝ → ℝ) (hcont : Continuous c)
    (hc : ∀ x, 0 ≤ c x) : IsOpenEmbedding (relativeMap c) := by
  have ht : IsOpen (RelativeTarget c) :=
    (isOpen_lt continuous_const (hcont.comp continuous_fst)).union
      (isOpen_lt continuous_snd continuous_const)
  exact ht.isOpenEmbedding_subtypeVal.comp (relativeHomeomorph c hcont hc).isOpenEmbedding

/-- A coefficient vanishing exactly at zero leaves precisely the new vertical fibre missing. -/
theorem verticalRay_complementary (c : ℝ → ℝ) (hc : ∀ x, 0 ≤ c x)
    (hzero : ∀ x, c x = 0 ↔ x = 0) : range verticalRay = (range (relativeMap c))ᶜ := by
  rw [range_verticalRay, range_relativeMap c hc]
  ext p
  simp only [RelativeTarget, mem_compl_iff, mem_ofPred_eq, not_or, not_lt]
  constructor
  · rintro ⟨hx, hy⟩
    exact ⟨(hzero p.1).mpr hx ▸ le_rfl, hy⟩
  · rintro ⟨hx, hy⟩
    exact ⟨(hzero p.1).mp (le_antisymm hx (hc p.1)), hy⟩

end TopologyByExample.PrueferAttachment
end
