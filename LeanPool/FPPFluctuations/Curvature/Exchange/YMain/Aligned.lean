/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Transport
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Laws
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Probability.Independence.InfinitePi

/-! Reading the two samples and the four assignments at aligned coordinates. -/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The same coordinate in a specified sample, expressed relative to the first sample. -/
def yMainAligned (a : Vertex 1) (g : Bool) (x : RCoord) : Bool × RCoord :=
  (g, if g then coordShift a x else x)

/-- A pair region has the same membership test in each sample's aligned coordinates. -/
theorem yMain_aligned_mem_pairRegion (S : Set RCoord) (a : Vertex 1) (g : Bool) (x : RCoord) :
    yMainAligned a g x ∈ pairRegion S a ↔ x ∈ S := by
  cases g <;> simp [yMainAligned, pairRegion]

open scoped Classical in
/-- At an aligned coordinate, an assignment selects the inner or outer sample. -/
theorem yMain_assignment_aligned (S : Set RCoord) (a : Vertex 1) (e f : Bool)
    (z : PairSample) (x : RCoord) :
    assignment S a e f z (yMainAligned a e x).2 =
      if _ : x ∈ S then z (yMainAligned a f x) else z (yMainAligned a e x) := by
  classical
  have h (g : Bool) : regionSwapFun S a (yMainAligned a g x) =
      if x ∈ S then yMainAligned a (!g) x else yMainAligned a g x := by
    cases g <;> simp [regionSwapFun, yMainAligned]
  change (if e = f then z else regionSwap S a z) (yMainAligned a e x) = _
  by_cases hef : e = f
  · subst f
    simp
  · have hf : (!e) = f := by cases e <;> cases f <;> simp_all
    rw [ite_eq_right hef]
    change z (regionSwapFun S a (yMainAligned a e x)) = _
    rw [h, hf]
    split <;> rfl

/-- Completion leaves aligned coordinates outside the refill region fixed. -/
theorem yMain_completion_aligned {H : Set RCoord} (a : Vertex 1) (g : Bool) {x : RCoord}
    (hx : x ∉ H) (z ζ : PairSample) :
    completion H a z ζ (yMainAligned a g x) = z (yMainAligned a g x) :=
  refill_apply_of_notMem _ _ (mt (yMain_aligned_mem_pairRegion H a g x).mp hx)

/-- Every primary field read in aligned coordinates has the IID marginal of the original field. -/
theorem yMain_measurePreserving_aligned (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (S : Set RCoord) (a : Vertex 1) (e f : Bool) :
    MeasurePreserving
      (fun z x => assignment S a e f z (yMainAligned a e (WeightKind.primary, x)).2)
      (pairLaw F) P := by
  let select (x : Edge 1) : RCoord := (yMainAligned a e (WeightKind.primary, x)).2
  have hi : Function.Injective select := by
    intro x y he
    cases e
    · exact congrArg Prod.snd he
    · exact (edgeShift a).injective (congrArg Prod.snd he)
  have he (x : Edge 1) : (select x).1 = WeightKind.primary := by cases e <;> rfl
  have hselect : MeasurePreserving (fun ω x => ω (select x)) (sampleLaw F) P := by
    refine ⟨Measurable.of_eval (fun x => measurable_pi_apply (select x)), ?_⟩
    rw [CurvatureVariance.Infra.FPP.IsIIDWeights.eq_infinitePi hP]
    change (Measure.infinitePi fun c : RCoord => coordLaw F c.1).map
      (fun ω x => ω (select x)) = _
    rw [Measure.map_infinitePi_infinitePi_of_inj hi]
    simp only [he]
    rfl
  exact hselect.comp (measurePreserving_assignment F S a e f)

/-- The selected original sample and its other assignment for the row, in aligned coordinates.
For an inner row the original sample supplies the swapped weights, and for an outer row it supplies
the exterior weights. -/
noncomputable def yMainEnvironments (S : Set RCoord) (a : Vertex 1) (inner g : Bool)
    (z : PairSample) (κ : Fin 2) (x : Edge 1) : ℝ≥0 :=
  let e := if κ = 0 ∨ !inner then g else !g
  let f := if κ = 0 ∨ inner then g else !g
  assignment S a e f z (yMainAligned a e (WeightKind.primary, x)).2

/-- Each of the two environments read by the row tests has the original primary law. -/
theorem yMain_environments_marginal (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (S : Set RCoord) (a : Vertex 1) (inner g : Bool) (κ : Fin 2) :
    MeasurePreserving (fun z => yMainEnvironments S a inner g z κ) (pairLaw F) P :=
  yMain_measurePreserving_aligned F P hP S a _ _

/-- The two environments read the same weights on the region changed by their row. -/
theorem yMain_environments_agree {S : Set RCoord} (a : Vertex 1) (inner g : Bool) (z : PairSample)
    (κ : Fin 2) {x : Edge 1} (hx : (WeightKind.primary, x) ∈ S ↔ inner = true) :
    yMainEnvironments S a inner g z κ x = z (yMainAligned a g (WeightKind.primary, x)) := by
  unfold yMainEnvironments
  dsimp only
  rw [yMain_assignment_aligned]
  cases inner <;> simp_all

/-- Agreement of both samples at an aligned edge gives agreement of the test environments there. -/
theorem yMain_environments_congr (S : Set RCoord) (a : Vertex 1) (inner g : Bool)
    {z z' : PairSample} (κ : Fin 2) (x : Edge 1)
    (hx : ∀ b, z (yMainAligned a b (WeightKind.primary, x)) =
      z' (yMainAligned a b (WeightKind.primary, x))) :
    yMainEnvironments S a inner g z κ x = yMainEnvironments S a inner g z' κ x := by
  unfold yMainEnvironments
  dsimp only
  rw [yMain_assignment_aligned, yMain_assignment_aligned]
  split <;> exact hx _

/-- An assignment's aligned weights on a row are one of the prepared environments. -/
theorem yMain_environments_assignment (S : Set RCoord) (a : Vertex 1) (inner e f : Bool)
    (z : PairSample) :
    yMainEnvironments S a inner (if inner then f else e) z (if e = f then 0 else 1) =
      fun x => assignment S a e f z (yMainAligned a e (WeightKind.primary, x)).2 := by
  cases inner <;> cases e <;> cases f <;> rfl

/-- A completion outside a row agrees there with the same environment read directly from the pair.
-/
theorem yMain_environments_completion {H S : Set RCoord} (a : Vertex 1) (inner g : Bool)
    (z ζ : PairSample) (κ : Fin 2) {x : Edge 1} (hx : (WeightKind.primary, x) ∉ H) :
    yMainEnvironments S a inner g (completion H a z ζ) κ x =
      yMainEnvironments S a inner g z κ x :=
  yMain_environments_congr S a inner g κ x (fun b => yMain_completion_aligned a b hx z ζ)

end FPPCurvature
