/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14NearFullInteriorMeshFamily
import all LeanPool.FermiWindowDepletion.C181Broader.ReverseCellAverage
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Eq14 Near Full Concentric Spatial Collars -/

public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal Pointwise

namespace C181Broader

/-- A genuine concentric subcube with center k*h and side q*h; scaling
its side does not move its original physical center. -/
@[expose] def eq14ConcentricPhysicalSubcube {d : ℕ} (h : ℝ) (k : Fin d → ℤ) (q : ℝ) :
    Set (PhysicalSpace d) :=
  (WithLp.ofLp : PhysicalSpace d → Fin d → ℝ) ⁻¹'
    univ.pi (fun i => Icc ((k i : ℝ) * h-q * h / 2) ((k i : ℝ) * h + q * h / 2))

/-- The angular coordinate readback gives the true spatial Haar volume of
the concentric closed cube, including the power d. -/
theorem eq14_concentric_subcube_volume {d : ℕ} {h q : ℝ} (hh : 0 ≤ h) (hq : 0 ≤ q)
    (k : Fin d → ℤ) : volume (eq14ConcentricPhysicalSubcube h k q) = ENNReal.ofReal ((q * h)^d)
      := by
  unfold eq14ConcentricPhysicalSubcube
  rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi (fun _ => measurableSet_Icc)).nullMeasurableSet, volume_pi_pi]
  have hwidth (i : Fin d) :
      (k i : ℝ) * h + q * h / 2 - ((k i : ℝ) * h - q * h / 2) = q * h := by ring
  simp only [Real.volume_Icc, hwidth, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow (mul_nonneg hq hh)]

/-- For q<1 the smaller closed cube lies in the genuinely half-open
full cell. Thus distinct smaller closed cubes are disjoint, not merely
disjoint up to the measure-zero faces of the outer cubes. -/
theorem eq14_concentric_subcube_subset_cell {d : ℕ} {h q : ℝ}
    (hh : 0 < h) (hq : q < 1) (k : Fin d → ℤ) :
    eq14ConcentricPhysicalSubcube h k q ⊆ frequencyCell h k := by
  intro x hx i hi
  have hx' := hx i hi
  change (k i : ℝ) * h-q * h / 2 ≤ x.ofLp i ∧ x.ofLp i ≤ (k i : ℝ) * h + q * h / 2 at hx'
  change (k i : ℝ) * h-h / 2 ≤ x.ofLp i ∧ x.ofLp i < (k i : ℝ) * h + h / 2
  have hW : q * h < h := by simpa only [one_mul] using mul_lt_mul_of_pos_right hq hh
  exact ⟨by linarith only [hx'.1, hW], by linarith only [hx'.2, hW]⟩

/-- Strict positive collar between two concentric cubes, in the actual
Euclidean coordinates. The quarter factor deliberately leaves room on the
faces and can seat the positive sinc-power displacement. -/
theorem eq14_concentric_subcube_padded {d : ℕ} {h q q' : ℝ}
    (hh : 0 < h) (hq : q < q') (k : Fin d → ℤ) :
    eq14ConcentricPhysicalSubcube h k q + Metric.closedBall 0 ((q'-q) * h / 4) ⊆
      eq14ConcentricPhysicalSubcube h k q' := by
  rintro z ⟨x, hx, v, hv, rfl⟩
  intro i hi
  have hx' := hx i hi
  change (k i : ℝ) * h-q * h / 2 ≤ x.ofLp i ∧ x.ofLp i ≤ (k i : ℝ) * h + q * h / 2 at hx'
  change (k i : ℝ) * h-q'*h / 2 ≤ x.ofLp i + v.ofLp i ∧ x.ofLp i + v.ofLp i ≤ (k i : ℝ) * h +
    q'*h / 2
  have hv' : ‖v‖ ≤ (q'-q) * h / 4 := by simpa only [Metric.mem_closedBall, dist_zero_right] using
    hv
  have hi' : |v.ofLp i| ≤ (q'-q) * h / 4 :=
    (PiLp.norm_apply_le v i).trans hv'
  have hd := abs_le.mp hi'
  have hW : 0 < (q'-q) * h := mul_pos (sub_pos.mpr hq) hh
  constructor <;> linarith only [hx'.1, hx'.2, hd.1, hd.2, hW]

/-- The exact unshrunk finite spatial volume budget may be read as the
number of selected cubes multiplied by the common physical mesh volume. -/
theorem eq14_finite_interior_mesh_volume {d : ℕ} (A : Set (PhysicalSpace d)) {h : ℝ}
    (hh : 0 < h) (J : Finset (Eq14InteriorMeshIndex A h)) :
    volume (⋃ k ∈ J, frequencyCell h k.val) = ENNReal.ofReal ((J.card : ℝ) * h^d) := by
  have hd : (↑J : Set (Eq14InteriorMeshIndex A h)).PairwiseDisjoint
      (fun k => frequencyCell h k.val) := by
    intro i _ j _ hij
    exact disjoint_frequencyCell hh (fun h => hij (Subtype.ext h))
  rw [measure_biUnion_finset hd (fun k _ => frequencyCell_measurable h k.val)]
  simp only [frequencyCell_volume hh, Finset.sum_const, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg J.card)]

end C181Broader
