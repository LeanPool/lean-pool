/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Cells.Defs
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.TimeConstant.SettingBounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.IsLUB

/-!
# Bounds and measurability for the cell deviation

The deviation dominates each endpoint pair on bounded sets. Its real supremum is also
a.e. measurable for arbitrary endpoint sets, including when the deviation family is unbounded.
-/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory
open scoped ENNReal NNReal

namespace FPPFluctuations.Cells

universe u

open Infra.TimeConstant (passage_bounds passage_eq_surface aestronglyMeasurable_passTime)

theorem bddAbove_cellDev (X : Setting.{u} 1) {m M : ℝ} (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) {I J : Set (Pt 1)}
    (hI : Bornology.IsBounded I) (hJ : Bornology.IsBounded J) (ω : X.Ω) :
    BddAbove (Set.range fun p : I × J => |X.passTime ω p.1 p.2 - dist (p.1 : Pt 1) p.2|) := by
  obtain ⟨r, hr⟩ := hI.subset_closedBall 0
  obtain ⟨s, hs⟩ := hJ.subset_closedBall 0
  have hM : 0 ≤ M := hm.le.trans ((hX ω 0).1.trans (hX ω 0).2)
  refine ⟨(M + 1) * (r + s), ?_⟩
  rintro _ ⟨⟨v, w⟩, rfl⟩
  have hd : dist (v : Pt 1) w ≤ r + s := by
    refine (dist_triangle (v : Pt 1) 0 (w : Pt 1)).trans ?_
    rw [dist_comm 0 (w : Pt 1)]
    exact add_le_add (Metric.mem_closedBall.mp (hr v.property))
      (Metric.mem_closedBall.mp (hs w.property))
  have hb : m * dist (v : Pt 1) w ≤ X.passTime ω v w ∧
      X.passTime ω v w ≤ M * dist (v : Pt 1) w := by
    simpa only [Setting.passTime, passage_eq_surface] using
      passage_bounds hm.le (hX ω) (v : Pt 1) (w : Pt 1)
  have ht : 0 ≤ X.passTime ω v w := (mul_nonneg hm.le dist_nonneg).trans hb.1
  calc
    |X.passTime ω v w - dist (v : Pt 1) w| ≤ X.passTime ω v w + dist (v : Pt 1) w := by
      simpa only [abs_of_nonneg ht, abs_of_nonneg (dist_nonneg : 0 ≤ dist (v : Pt 1) w)]
        using abs_sub (X.passTime ω v w) (dist (v : Pt 1) w)
    _ ≤ (M + 1) * (r + s) := by
      rw [add_mul, one_mul]
      exact add_le_add (hb.2.trans (mul_le_mul_of_nonneg_left hd hM)) hd

theorem abs_passTime_sub_dist_le_cellDev (X : Setting.{u} 1) {m M : ℝ} (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) {I J : Set (Pt 1)}
    (hI : Bornology.IsBounded I) (hJ : Bornology.IsBounded J) (ω : X.Ω) {v w : Pt 1}
    (hv : v ∈ I) (hw : w ∈ J) :
    |X.passTime ω v w - dist v w| ≤ cellDev X I J ω := by
  have hb := bddAbove_cellDev X hm hX hI hJ ω
  rw [cellDev, ← ciSup_prod hb]
  exact le_ciSup hb (⟨v, hv⟩, ⟨w, hw⟩)

theorem cellDev_le_of_forall (X : Setting.{u} 1) {I J : Set (Pt 1)} (ω : X.Ω) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ v ∈ I, ∀ w ∈ J, |X.passTime ω v w - dist v w| ≤ a) :
    cellDev X I J ω ≤ a :=
  Real.iSup_le (fun v => Real.iSup_le (fun w => h v v.property w w.property) ha) ha

theorem cellDev_nonneg (X : Setting.{u} 1) (I J : Set (Pt 1)) (ω : X.Ω) : 0 ≤ cellDev X I J ω :=
  Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _

private theorem cellDev_lipschitz_endpoints (X : Setting.{u} 1) {M : ℝ} (hM : 0 ≤ M)
    (ω : X.Ω) (hUpper : ∀ x, X.ρ ω x ≤ M) :
    LipschitzWith (2 * Real.toNNReal M + 2)
      (fun p : Pt 1 × Pt 1 => |X.passTime ω p.1 p.2 - dist p.1 p.2|) := by
  have hρ : Measurable (X.ρ ω) := X.measurable_ρ.comp measurable_prodMk_left
  have hT : LipschitzWith (2 * Real.toNNReal M)
      (fun p : Pt 1 × Pt 1 => X.passTime ω p.1 p.2) := by
    apply Infra.Measurability.lipschitzWith_passageTime hρ.ennreal_ofReal
    intro x
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal M hM]
    exact ENNReal.ofReal_le_ofReal (hUpper x)
  have hD : LipschitzWith 2 (fun p : Pt 1 × Pt 1 => dist p.1 p.2) := LipschitzWith.dist
  have hdiff := hT.sub hD
  apply LipschitzWith.of_dist_le_mul
  intro p q
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans (hdiff.dist_le_mul p q)

/-- Uniform Lipschitz control in the first endpoint makes the boundedness of each
fiber independent of that endpoint. This lets the two real suprema be combined
even when the full family is unbounded. -/
private theorem cellDev_ciSup_prod {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {K : ℝ≥0} {f : α × β → ℝ} (hf : LipschitzWith K f) :
    (⨆ i, ⨆ j, f (i, j)) = ⨆ p, f p := by
  by_cases hb : BddAbove (Set.range f)
  · exact (ciSup_prod hb).symm
  rw [Real.iSup_of_not_bddAbove hb]
  by_cases h : ∃ i : α, BddAbove (Set.range fun j => f (i, j))
  · obtain ⟨i₀, a, ha⟩ := h
    have hFiber (i : α) : BddAbove (Set.range fun j => f (i, j)) := by
      refine ⟨a + (K : ℝ) * dist i i₀, ?_⟩
      rintro _ ⟨j, rfl⟩
      have hShift := hf.le_add_mul (i, j) (i₀, j)
      rw [dist_prod_same_right] at hShift
      exact hShift.trans (add_le_add_left (ha (Set.mem_range_self j)) _)
    apply Real.iSup_of_not_bddAbove
    rintro ⟨b, hb'⟩
    apply hb
    refine ⟨b, ?_⟩
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact (le_ciSup (hFiber i) j).trans (hb' (Set.mem_range_self i))
  · have hFiber (i : α) : ¬BddAbove (Set.range fun j => f (i, j)) := fun hi => h ⟨i, hi⟩
    simp only [Real.iSup_of_not_bddAbove (hFiber _), Real.iSup_const_zero]

theorem aemeasurable_cellDev (X : Setting.{u} 1) {m M : ℝ} (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (I J : Set (Pt 1)) :
    AEMeasurable (cellDev X I J) X.P := by
  obtain ⟨D, hD, hDense⟩ := TopologicalSpace.exists_countable_dense (I × J)
  let : Countable D := hD.to_subtype
  let f (ω : X.Ω) (p : I × J) := |X.passTime ω p.1 p.2 - dist (p.1 : Pt 1) p.2|
  have hEq : cellDev X I J = fun ω => ⨆ p : D, f ω p := by
    funext ω
    have hM : 0 ≤ M := hm.le.trans ((hX ω 0).1.trans (hX ω 0).2)
    have hIncl : LipschitzWith 1 (fun p : I × J => ((p.1 : Pt 1), (p.2 : Pt 1))) :=
      ((isometry_subtype_coe (s := I)).prodMap (isometry_subtype_coe (s := J))).lipschitzWith
    have hLip := (cellDev_lipschitz_endpoints X hM ω (fun x => (hX ω x).2)).comp hIncl
    have hf : LipschitzWith ((2 * Real.toNNReal M + 2) * 1) (f ω) := hLip
    exact (cellDev_ciSup_prod hf).trans (hDense.ciSup' hf.continuous).symm
  rw [hEq]
  exact AEMeasurable.iSup fun p =>
    continuous_abs.measurable.comp_aemeasurable
      ((aestronglyMeasurable_passTime X _ _).aemeasurable.sub_const
        (dist (p.val.1 : Pt 1) p.val.2))

end FPPFluctuations.Cells
