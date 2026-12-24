/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.AiryHit.ReflectionGrid
import Mathlib.Data.Finset.Sort

/-! The finite wedge in scaled coordinates and in the rightmost packed frame. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- Translate and rescale a finite wedge in the parabolic spatial units. -/
noncomputable def rescaleWedge (q : TASEP.Positive) (x a : ℝ) (h : FiniteWedge) : FiniteWedge := by
  classical
  let f := fun y : ℝ => (y - x) / q.val ^ 2
  let g := fun y : ℝ => x + q.val ^ 2 * y
  have hg (y : ℝ) : g (f y) = y := by
    dsimp [g, f]
    field_simp [q.property.ne']
    ring
  refine ⟨h.sites.image f, h.nonempty.image _, fun y => ?_⟩
  have hy : g y.val ∈ h.sites := by
    obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp y.property
    rw [← heq, hg]
    exact hz
  exact (h.height ⟨g y.val, hy⟩ - a) / q.val

/-- Enumerate the sites from the right and use distance from the rightmost site as time. -/
noncomputable def packedWedge (h : FiniteWedge) :
    TASEP.PackedWedge (h.sites.card - 1) := by
  let hc : h.sites.card - 1 + 1 = h.sites.card :=
    Nat.sub_add_cancel (Finset.card_pos.mpr h.nonempty)
  let e := h.sites.orderEmbOfFin hc.symm
  let x := fun i : Fin (h.sites.card - 1 + 1) => e i.rev
  refine ⟨fun i => h.sites.max' h.nonempty - x i, ?_, ?_, fun i => h.height ⟨x i, ?_⟩⟩
  · intro i
    exact sub_nonneg.mpr (Finset.le_max' _ _ (Finset.orderEmbOfFin_mem _ _ _))
  · intro i j hij
    exact sub_lt_sub_left (e.strictMono (Fin.rev_strictAnti hij)) _
  · exact Finset.orderEmbOfFin_mem _ _ _

/-- The support in translated spatial coordinates. -/
theorem rescaleWedge_one_sites (x : ℝ) (h : FiniteWedge) :
    (rescaleWedge ⟨1, zero_lt_one⟩ x 0 h).sites = h.sites.image (fun y => y - x) := by
  simp [rescaleWedge]

/-- At scale one the translated site keeps its original height. -/
theorem rescaleWedge_one_height (x : ℝ) (h : FiniteWedge) (y : h.sites)
    (hy : y.val - x ∈ (rescaleWedge ⟨1, zero_lt_one⟩ x 0 h).sites) :
    (rescaleWedge ⟨1, zero_lt_one⟩ x 0 h).height ⟨y.val - x, hy⟩ = h.height y := by
  simp only [rescaleWedge, one_pow, one_mul, sub_zero, div_one]
  congr 1
  apply Subtype.ext
  change x + (y.val - x) = y.val
  ring

theorem packedReflectionWedge_packedWedge (h : FiniteWedge) :
    packedReflectionWedge (packedWedge h) 0 =
      rescaleWedge ⟨1, zero_lt_one⟩ (h.sites.max' h.nonempty) 0 h := by
  classical
  let M := h.sites.max' h.nonempty
  let hc : h.sites.card = h.sites.card - 1 + 1 :=
    (Nat.sub_add_cancel (Finset.card_pos.mpr h.nonempty)).symm
  let e := h.sites.orderIsoOfFin hc
  let f (i : Fin (h.sites.card - 1 + 1)) := (e i.rev : ℝ) - M
  have hf (i) : 0 - (packedWedge h).time i = f i := by
    change 0 - (M - (e i.rev : ℝ)) = _
    dsimp [f]
    ring
  have hinj : Function.Injective f := by
    intro i j hij
    have heq : e i.rev = e j.rev := Subtype.ext (sub_left_inj.mp hij)
    simpa only [Fin.rev_rev] using congrArg Fin.rev (e.injective heq)
  have hsites : (packedReflectionWedge (packedWedge h) 0).sites =
      (rescaleWedge ⟨1, zero_lt_one⟩ M 0 h).sites := by
    rw [rescaleWedge_one_sites]
    change Finset.univ.image (fun i => 0 - (packedWedge h).time i) = _
    simp_rw [hf]
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e i.rev, (e i.rev).property, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(e.symm ⟨z, hz⟩).rev, ?_⟩
      simp [f]
  have hheight (y : (packedReflectionWedge (packedWedge h) 0).sites) :
      (packedReflectionWedge (packedWedge h) 0).height y =
        (rescaleWedge ⟨1, zero_lt_one⟩ M 0 h).height ⟨y.val, hsites ▸ y.property⟩ := by
    have hy := y.property
    change y.val ∈ Finset.univ.image (fun i => 0 - (packedWedge h).time i) at hy
    simp_rw [hf] at hy
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy
    change (∑ j, if 0 - (packedWedge h).time j = y.val then (packedWedge h).height j else 0) = _
    simp_rw [hf, ← hi, hinj.eq_iff]
    rw [Finset.sum_ite_eq']
    rw [ite_eq_left (Finset.mem_univ _)]
    change h.height (e i.rev) = (rescaleWedge ⟨1, zero_lt_one⟩ M 0 h).height _
    exact (rescaleWedge_one_height M h (e i.rev) _).symm
  generalize packedReflectionWedge (packedWedge h) 0 = H at hsites hheight ⊢
  generalize rescaleWedge ⟨1, zero_lt_one⟩ M 0 h = G at hsites hheight ⊢
  cases H
  cases G
  cases hsites
  congr
  exact funext hheight

end KPZDirectedLandscape.KPZFixedPoint
