/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Closure of the interior directional hypograph, with no boundary convention.
All raw compactness, projection, bottom face and mass needed by the common
stretch theorem follow from the actual finite-mesh concave integrable roof. -/
public section
noncomputable section
open Filter Set MeasureTheory
open scoped Topology Pointwise ENNReal
namespace C181Broader
/-- Closure of the vertical subgraph over the interior of the momentum body. -/
@[expose] def eq10ClosedProfile {d : ℕ} (F : Set (Fin d → ℝ)) (g : (Fin d → ℝ) → ℝ) :=
  closure {z : (Fin d → ℝ) × ℝ | z.1 ∈ interior F ∧ 0 ≤ z.2 ∧ z.2 ≤ g z.1}

private theorem profile_control {d : ℕ} {F : Set (Fin d → ℝ)} {g : (Fin d → ℝ) → ℝ} {u : ℝ}
    (hF : IsCompact F) (bounds : ∀ x, g x ∈ Icc 0 u)
    (c : ConcaveOn ℝ (interior F) g) : Convex ℝ (eq10ClosedProfile F g) ∧ IsCompact
      (eq10ClosedProfile F g) := by
  let raw := {z : (Fin d → ℝ) × ℝ | z.1 ∈ interior F ∧ 0 ≤ z.2 ∧ z.2 ≤ g z.1}
  let box := F ×ˢ Icc (0 : ℝ) u
  have cv : Convex ℝ raw := by
    rintro ⟨p, x⟩ ⟨hp, x0, hx⟩ ⟨q, y⟩ ⟨hq, y0, hy⟩ a b a0 b0 ab
    have hypos := c.convex_hypograph (show (p, x) ∈ _ from ⟨hp, hx⟩)
      (show (q, y) ∈ _ from ⟨hq, hy⟩) a0 b0 ab
    exact ⟨hypos.1, add_nonneg (mul_nonneg a0 x0) (mul_nonneg b0 y0), hypos.2⟩
  have bc : IsCompact box := hF.prod isCompact_Icc
  have sub : raw ⊆ box := by
    rintro ⟨x, z⟩ ⟨hx, z0, hi⟩
    exact ⟨interior_subset hx, z0, hi.trans (bounds x).2⟩
  exact ⟨cv.closure, bc.of_isClosed_subset isClosed_closure (closure_minimal sub bc.isClosed)⟩

theorem eq10ClosedProfile_readback {d : ℕ} (F : Set (Fin d → ℝ)) (cF : Convex ℝ F) (hF :
  IsCompact F)
    (hiF : (interior F).Nonempty) (g : (Fin d → ℝ) → ℝ) {u : ℝ}
    (bounds : ∀ x, g x ∈ Icc 0 u) (gi : Integrable g volume) (c : ConcaveOn ℝ (interior F) g) :
    let H := eq10ClosedProfile F g
    IsCompact H ∧ Convex ℝ H ∧ H ⊆ F ×ˢ Ici (0 : ℝ) ∧
      (∀ q ∈ F, (q, (0 : ℝ)) ∈ H) ∧ (volume H).toReal = (∫ p in F, g p ∂volume) ∧ Prod.fst '' H = F
        := by
  classical
  intro H
  have pair := profile_control hF bounds c
  have hH := pair.2
  have gcont := c.continuousOn isOpen_interior
  have base : H ⊆ F ×ˢ Ici (0 : ℝ) :=
    closure_minimal (fun _ hx => ⟨interior_subset hx.1, hx.2.1⟩) (hF.isClosed.prod isClosed_Ici)
  have floorMap : MapsTo (fun q : Fin d → ℝ => (q, (0 : ℝ))) (interior F) H := by
    intro q hq
    exact subset_closure ⟨hq, le_rfl, (bounds q).1⟩
  have floor (q : Fin d → ℝ) (hq : q ∈ F) : (q, (0 : ℝ)) ∈ H := by
    have hc : q ∈ closure (interior F) := by
      rw [cF.closure_interior_eq_closure_of_nonempty_interior hiF, hF.isClosed.closure_eq]
      exact hq
    have hz := floorMap.closure (continuous_id.prodMk continuous_const) hc
    rwa [hH.isClosed.closure_eq] at hz
  refine ⟨hH, pair.1, base, floor, ?_⟩
  have sec (p : Fin d → ℝ) (hp : p ∈ interior F) :
      Prod.mk p ⁻¹' H = Icc 0 (g p) := by
    ext z; constructor
    · intro hz
      refine ⟨(base hz).2, ?_⟩
      by_contra! high
      obtain ⟨m, gm, mz⟩ := exists_between high
      let U := (interior F ∩ g ⁻¹' Iio m) ×ˢ Ioi m
      have op : IsOpen U := (gcont.isOpen_inter_preimage isOpen_interior isOpen_Iio).prod
        isOpen_Ioi
      obtain ⟨⟨q, w⟩, hU, hr⟩ := mem_closure_iff.1 hz U op ⟨⟨hp, gm⟩, mz⟩
      exact (not_lt_of_ge hr.2.2) ((show g q < m from hU.1.2).trans (show m < w from hU.2))
    · intro hz
      exact subset_closure ⟨hp, hz.1, hz.2⟩
  have out (p : Fin d → ℝ) (hp : p ∉ F) : Prod.mk p ⁻¹' H = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ hz => hp (base hz).1
  have offFr : ∀ᵐ p ∂(volume : Measure (Fin d → ℝ)), p ∉ frontier F := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using cF.addHaar_frontier (volume : Measure (Fin d → ℝ))
  have aeFib :
      (fun p : Fin d → ℝ => volume (Prod.mk p ⁻¹' H)) =ᵐ[volume]
        F.indicator (fun p => ENNReal.ofReal (g p)) := by
    filter_upwards [offFr] with p hp
    by_cases hin : p ∈ F
    · have hi : p ∈ interior F := by
        by_contra h
        exact hp (by rw [frontier, hF.isClosed.closure_eq]; exact ⟨hin, h⟩)
      rw [sec p hi, Real.volume_Icc, sub_zero, indicator_of_mem hin]
    · rw [out p hin, measure_empty, indicator_of_notMem hin]
  constructor
  · have gm : AEStronglyMeasurable g (volume.restrict F) := gi.integrableOn.aestronglyMeasurable
    have nonneg : 0 ≤ᵐ[volume.restrict F] g := Filter.Eventually.of_forall fun p => (bounds p).1
    rw [Measure.volume_eq_prod, Measure.prod_apply hH.isClosed.measurableSet,
      lintegral_congr_ae aeFib, lintegral_indicator hF.isClosed.measurableSet,
      integral_eq_lintegral_of_nonneg_ae nonneg gm]
  · apply Subset.antisymm
    · rintro p ⟨z, hz, rfl⟩
      exact (base hz).1
    · have closedProj := (hH.image continuous_fst).isClosed
      have intProj : interior F ⊆ Prod.fst '' H := by
        intro p hp
        exact ⟨(p, 0), subset_closure ⟨hp, le_rfl, (bounds p).1⟩, rfl⟩
      have incl := closure_minimal intProj closedProj
      rw [cF.closure_interior_eq_closure_of_nonempty_interior hiF, hF.isClosed.closure_eq] at incl
      exact incl

end C181Broader
