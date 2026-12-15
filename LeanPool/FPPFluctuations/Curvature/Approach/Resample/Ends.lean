/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Approach.ODefs.Defs
public import LeanPool.FPPFluctuations.Curvature.Approach.Total.Ends
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation
import LeanPool.FPPFluctuations.Curvature.Approach.Resample.Encounter
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Shift
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Move
import LeanPool.FPPFluctuations.Curvature.Approach.ODefs.API
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Measurable

/-! The one-layer end event after translating the fine cut to the time origin.
The layer estimates apply uniformly over locations, including intervals with a distant initial cut.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP
open CurvatureVariance.Infra.Percolation (latticeShift)

private theorem resample_ms_all {α : Sort*} [Countable α] {p : α → Config 1 → Prop}
    (h : ∀ a, MeasurableSet {ω | p a ω}) : MeasurableSet {ω | ∀ a, p a ω} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h

private theorem resample_ms_ex {α : Sort*} [Countable α] {p : α → Config 1 → Prop}
    (h : ∀ a, MeasurableSet {ω | p a ω}) : MeasurableSet {ω | ∃ a, p a ω} := by
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion h

private theorem resample_ms_and {p q : Config 1 → Prop} (hp : MeasurableSet {ω | p ω})
    (hq : MeasurableSet {ω | q ω}) : MeasurableSet {ω | p ω ∧ q ω} := hp.inter hq

private theorem resample_measurable_reducedCost (μ : PtNorm 1) (t : ℝ) {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) :
    Measurable fun ω => reducedCost μ t (deriv (slopeCost μ) t) ω p :=
  (measurable_walkCost p).coe_nnreal_real.sub_const _

/-- The box of one-layer end tests is a measurable event. -/
theorem resample_measurableSet_layerEnds (μ : PtNorm 1) (k : ℕ) (t Cp Bp : ℝ) :
    MeasurableSet (encounterLayerEnds μ k t Cp Bp) := by
  unfold encounterLayerEnds
  repeat' first
    | exact MeasurableSet.const _
    | exact measurableSet_le (resample_measurable_reducedCost ..) measurable_const
    | apply resample_ms_all; intro _
    | apply resample_ms_ex; intro _
    | apply resample_ms_and

/-- The replacement tests used in the conditional probability are a measurable event. -/
theorem resample_measurableSet_cylinderGood (μ : PtNorm 1) (t : ℝ) (L ρ T : ℕ)
    (D Creg CD : ℝ) (i h : ℤ) :
    MeasurableSet {ω | CylinderConnections μ t L ρ T D Creg CD i h ω ∧
      CylinderLowerBounds μ t L ρ T D Creg CD i h ω} := by
  unfold CylinderConnections CylinderLowerBounds
  repeat' first
    | exact MeasurableSet.const _
    | exact measurableSet_le (resample_measurable_reducedCost ..) measurable_const
    | exact measurableSet_le measurable_const (resample_measurable_reducedCost ..)
    | apply resample_ms_all; intro _
    | apply resample_ms_ex; intro _
    | apply resample_ms_and

/-- The translated cylinder has first coordinate at most `(T+1/2)r`, with its second
coordinate bounded by the location's height plus the tilt and width contributions. -/
theorem resample_cylinder_position (μ : PtNorm 1) (t : ℝ) {L ρ T : ℕ}
    (hρ : 1 ≤ ρ) (D : ℝ) (i h : ℤ) (hW : 1 ≤ scaleW μ (ρ * L) t) (v : Vertex 1)
    (hv : v ∈ resampleCylinder μ t L ρ T D (gridCut ρ i) (gridHeight μ t L ρ i h)) :
    let r : ℝ := ρ * L
    |((v.1 - i * L : ℤ) : ℝ)| ≤ ((T : ℝ) + 1 / 2) * r ∧
    |(v.2 0 : ℝ)| ≤ |(h : ℝ)| + |t| * (((T : ℝ) + 1 / 2) * r) + (D + 1) * scaleW μ r t := by
  dsimp only
  have ht := resample_abs_time_of_grid_window hρ i h T v hv.1 hv.2.1
  have hs := encounter_abs_lineOffset_le t hv.2.2
    ((encounter_abs_lineOffset_comm t _ _).trans_le (abs_lineOffset_sub_gridHeight_le μ t L ρ hρ i h
    hW))
  rw [← add_one_mul] at hs
  have he : (v.2 0 : ℝ) = h + t * (((v.1 - i * L : ℤ)) : ℝ) +
      lineOffset t 0 (v - cutSite L i h) := by
    simp only [lineOffset, cutSite, vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub,
      Int.cast_mul, Int.cast_natCast, sub_zero]
    ring
  refine ⟨ht, ?_⟩
  rw [he]
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans ?_) hs)
  rw [abs_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left ht (abs_nonneg t)) _

/-- Use l:ends in the field translated by the fine cut. Translating the two layer walks back
preserves the bounds relative to the original vertex. -/
theorem resample_layer_ends_translated (μ : PtNorm 1) (k : ℕ) (t Cp Bp : ℝ)
    (ρ : ℕ) (ω : Config 1) (i : ℤ) (hL : 0 < k ^ 19)
    (hEnds : translate (vtx (i * (k ^ 19 : ℕ)) 0) ω ∈ encounterLayerEnds μ k t Cp Bp)
    (v : Vertex 1) (l : ℤ)
    (hxb : |((v.1 - i * (k ^ 19 : ℕ) : ℤ) : ℝ)| ≤ ((k ^ 20 : ℕ) : ℝ) ^ 4)
    (hyb : |(v.2 0 : ℝ)| ≤ ((k ^ 20 : ℕ) : ℝ) ^ 4)
    (hvl : l * (k ^ 19 : ℕ) ≤ v.1) (hvr : v.1 ≤ (l + 1) * (k ^ 19 : ℕ))
    (hEq : Cp * Real.log ((k ^ 20 : ℕ) : ℝ) ^ Bp * scaleR μ (k ^ 19 : ℕ) t ≤
      scaleR μ ((ρ : ℝ) * (k ^ 19 : ℕ)) t)
    (hEw : Cp * Real.log ((k ^ 20 : ℕ) : ℝ) ^ Bp * scaleW μ (k ^ 19 : ℕ) t ≤
      scaleW μ ((ρ : ℝ) * (k ^ 19 : ℕ)) t) :
    let L := k ^ 19
    let r : ℝ := ρ * L
    let lo := round ((v.2 0 : ℝ) + t * ((l * L : ℝ) - v.1))
    let hi := round ((v.2 0 : ℝ) + t * ((((l + 1 : ℤ) : ℝ) * L) - v.1))
    (∃ p : (latticeGraph 1).Walk (cutSite L l lo) v,
      IsLayeredWalk L l (l + 1) p ∧ reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ scaleR μ r t ∧
      ∀ x ∈ p.support, |lineOffset t 0 (x - v)| ≤ scaleW μ r t) ∧
    ∃ q : (latticeGraph 1).Walk v (cutSite L (l + 1) hi),
      IsLayeredWalk L l (l + 1) q ∧ reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ scaleR μ r t ∧
      ∀ x ∈ q.support, |lineOffset t 0 (x - v)| ≤ scaleW μ r t := by
  dsimp only
  let L : ℕ := k ^ 19
  let a := vtx (i * L) 0
  let u := v - a
  let e := latticeShift a
  have he : e u = v := sub_add_cancel _ _
  have hu₁ : u.1 = v.1 - i * L := rfl
  have hu₂ : u.2 0 = v.2 0 := by simp [u, a, vtx]
  have hl : (l - i) * (L : ℤ) ≤ u.1 := by rw [hu₁, sub_mul]; exact sub_le_sub_right hvl _
  have hr : u.1 ≤ (l - i + 1) * (L : ℤ) := by
    rw [hu₁, show (l - i + 1) * (L : ℤ) = (l + 1) * L - i * L by ring]
    exact sub_le_sub_right hvr _
  obtain ⟨⟨p, hp, hp', hpw⟩, q, hq, hq', hqw⟩ :=
    encounter_layer_ends_at_vertex μ k t Cp Bp ρ (translate a ω) hEnds u (l - i)
      (by rwa [hu₁]) (by rwa [hu₂]) hl hr hEq hEw
  have har (j : ℤ) : (u.2 0 : ℝ) + t * (((j - i : ℤ) : ℝ) * L - u.1) =
      (v.2 0 : ℝ) + t * ((j * L : ℝ) - v.1) := by
    rw [hu₁, hu₂]
    push_cast
    ring
  have hleft (y : ℤ) : e (cutSite L (l - i) y) = cutSite L l y := by
    dsimp only [e, a]
    rw [encounter_shift_cutSite, sub_add_cancel]
  have hright (y : ℤ) : e (cutSite L (l - i + 1) y) = cutSite L (l + 1) y := by
    dsimp only [e, a]
    rw [encounter_shift_cutSite, show l - i + 1 + i = l + 1 by omega]
  have hmove {x y : Vertex 1} (w : (latticeGraph 1).Walk x y) :
      ∀ z ∈ (w.map e.toHom).support, ∃ z' ∈ w.support, z = e z' := by
    intro z hz
    rw [Walk.support_map, List.mem_map] at hz
    exact ⟨hz.choose, hz.choose_spec.1, hz.choose_spec.2.symm⟩
  have hpL := (encounter_shift_layered hL i (l - i) (l - i + 1) p).mpr hp
  have hqL := (encounter_shift_layered hL i (l - i) (l - i + 1) q).mpr hq
  have hpC := (encounter_shift_reducedCost μ t a ω p).trans_le hp'
  have hqC := (encounter_shift_reducedCost μ t a ω q).trans_le hq'
  have hpW (x : Vertex 1) (hx : x ∈ (p.map e.toHom).support) :
      |lineOffset t 0 (x - v)| ≤ scaleW μ (ρ * L) t := by
    obtain ⟨x', hx', rfl⟩ := hmove p x hx
    rw [← he]
    change |lineOffset t 0 ((x' + a) - (u + a))| ≤ _
    rw [add_sub_add_right_eq_sub]
    exact hpw _ hx'
  have hqW (x : Vertex 1) (hx : x ∈ (q.map e.toHom).support) :
      |lineOffset t 0 (x - v)| ≤ scaleW μ (ρ * L) t := by
    obtain ⟨x', hx', rfl⟩ := hmove q x hx
    rw [← he]
    change |lineOffset t 0 ((x' + a) - (u + a))| ≤ _
    rw [add_sub_add_right_eq_sub]
    exact hqw _ hx'
  have hpend : e (cutSite L (l - i)
      (round ((u.2 0 : ℝ) + t * (((l - i : ℤ) : ℝ) * L - u.1)))) =
      cutSite L l (round ((v.2 0 : ℝ) + t * ((l * L : ℝ) - v.1))) := by
    rw [har, hleft]
  have hqend : e (cutSite L (l - i + 1)
      (round ((u.2 0 : ℝ) + t * ((((l - i + 1 : ℤ) : ℝ) * L) - u.1)))) =
      cutSite L (l + 1) (round ((v.2 0 : ℝ) + t * ((((l + 1 : ℤ) : ℝ) * L) - v.1))) := by
    rw [show l - i + 1 = l + 1 - i by omega, har]
    rw [← show l - i + 1 = l + 1 - i by omega, hright]
  have hmap (x y x' y' : Vertex 1) (w : (latticeGraph 1).Walk x y) (hx : x = x') (hy : y = y') :
      reducedCost μ t (deriv (slopeCost μ) t) ω (w.copy hx hy) =
        reducedCost μ t (deriv (slopeCost μ) t) ω w := by subst x' y'; rfl
  refine ⟨⟨(p.map e.toHom).copy hpend he, ?_, ?_, ?_⟩,
    (q.map e.toHom).copy he hqend, ?_, ?_, ?_⟩
  · simpa only [IsLayeredWalk, Walk.darts_copy, sub_add_cancel,
      show l - i + 1 + i = l + 1 by omega] using hpL
  · exact (hmap ..).trans_le hpC
  · simpa only [Walk.support_copy] using hpW
  · simpa only [IsLayeredWalk, Walk.darts_copy, sub_add_cancel,
      show l - i + 1 + i = l + 1 by omega] using hqL
  · exact (hmap ..).trans_le hqC
  · simpa only [Walk.support_copy] using hqW

end FPPCurvature
