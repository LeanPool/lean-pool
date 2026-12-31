/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Gauge
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Defect
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Measurable
public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Shape.Radial
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.Floor

/-! # Measurable evaluations of prepared roads -/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement

/-- Borel measurable structure on the Euclidean plane. -/
local instance : MeasurableSpace Plane := borel Plane
local instance : BorelSpace Plane := ⟨rfl⟩

variable {Ω : Type*} [MeasurableSpace Ω]

theorem copyMeasurable_select {β α : Type*} [Countable β] [MeasurableSpace β]
    [MeasurableSingletonClass β] [MeasurableSpace α] {k : Ω → β} (hk : Measurable k)
    {F : β → Ω → α} (hF : ∀ b, Measurable (F b)) : Measurable (fun x => F (k x) x) :=
  (measurable_from_prod_countable_right (f := fun q : β × Ω => F q.1 q.2) hF).comp
    (hk.prodMk measurable_id)

theorem copyMeasurable_potential (h : Plane →L[ℝ] ℝ) (n : ℕ+)
    {w : Ω → Config} (hw : Measurable w) {v : Ω → ℤ × ℤ} (hv : Measurable v) :
    Measurable (fun x => potential h n (w x) (v x)) := by
  refine copyMeasurable_select hv (F := fun v x => potential h n (w x) v) ?_
  intro v
  exact Measurable.iSup fun z =>
    (measurable_const.sub ((Shape.measurable_passageTime_real v z).comp hw)).ennreal_ofReal

theorem copyMeasurable_occurrencePotential (h : Plane →L[ℝ] ℝ) (n : ℕ+)
    {w : Ω → Config} (hw : Measurable w) {R : Ω → ParametrizedWalk}
    (hR : Measurable (fun x => (R x).val)) {u : Ω → ℝ} (hu : Measurable u) :
    Measurable (fun x => (occurrencePotential h n (w x) (R x) (u x)).toReal) := by
  have hf := Int.measurable_floor.comp hu
  have hc : Measurable (fun x => u x - (⌊u x⌋ : ℤ)) :=
    hu.sub ((measurable_of_countable (fun i : ℤ => (i : ℝ))).comp hf)
  exact (((measurable_const.sub hc).ennreal_ofReal.mul
    (copyMeasurable_potential h n hw (Roads.measurable_walkVertex hR hf))).add
      (hc.ennreal_ofReal.mul (copyMeasurable_potential h n hw
        (Roads.measurable_walkVertex hR (hf.add_const 1))))).ennreal_toReal

theorem copyMeasurable_forward (h : Plane →L[ℝ] ℝ) (n : ℕ+)
    {w : Ω → Config} (hw : Measurable w) {R : Ω → ParametrizedWalk}
    (hR : Measurable (fun x => (R x).val)) {a b : Ω → ℝ}
    (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x => forwardExcess h n (w x) (R x) (a x) (b x)) := by
  have hcost : Measurable (fun x => fractionalOccurrenceCost (w x) (R x) (a x) (b x)) := by
    unfold fractionalOccurrenceCost
    refine copyMeasurable_select ((Int.measurable_floor.comp ha).prodMk
      (Int.measurable_ceil.comp hb)) (F := fun bounds x =>
        ∑ k ∈ Finset.Icc bounds.1 bounds.2, Roads.occurrenceOverlap (a x) (b x) k *
          ((w x) ⟨s((R x).val.1 k, (R x).val.1 (k + 1)), (R x).property.1 k⟩ : ℝ)) ?_
    intro bounds
    apply Finset.measurable_sum
    intro k _
    have hv := Roads.measurable_walkVertex hR (measurable_const (a := k))
    have hv' := Roads.measurable_walkVertex hR (measurable_const (a := k + 1))
    have hweight : Measurable (fun x => ((w x) ⟨s((R x).val.1 k, (R x).val.1 (k + 1)),
        (R x).property.1 k⟩ : ℝ)) := by
      classical
      have hm := copyMeasurable_select (hv.prodMk hv')
        (F := fun v x => if h : grid.Adj v.1 v.2 then
          ((w x) ⟨s(v.1, v.2), h⟩ : ℝ) else 0) (fun v => by
            split_ifs
            · exact ((measurable_pi_apply _).comp hw).coe_nnreal_real
            · exact measurable_const)
      simpa only [(R _).property.1 k, dite_true] using hm
    exact (measurable_const.max ((hb.min measurable_const).sub
      (ha.max measurable_const))).mul hweight
  exact hcost.sub (measurable_const.mul (h.continuous.measurable.comp
    ((Roads.measurable_walkPoint hR hb).sub (Roads.measurable_walkPoint hR ha))))

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
    {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

theorem copyMeasurable_walk (π : RoadPair P g n) (c : RoadCopy Λ) :
    letI := worldMeasurableSpace π.U Λ
    Measurable (fun x : World π.U Λ => (copyWalk π c x).val) := by
  let _ := π.U.sampleMeasurable
  have hw : Measurable (fun x : World π.U Λ =>
      mixConfig (stripEdges g n (copyDirection g c) c.shift) x.1 (x.2 c.label).2
        ∘ Bridge.edgeShift c.shift) := by
    classical
    apply Measurable.of_eval
    intro e
    dsimp [mixConfig]
    split_ifs
    · exact (measurable_pi_apply _).comp measurable_fst
    · exact (measurable_pi_apply _).comp
        (measurable_snd.comp ((measurable_pi_apply c.label).comp measurable_snd))
  have hu : Measurable (fun x : World π.U Λ => (x.2 c.label).1 ∘ π.U.shift c.shift) := by
    apply Measurable.of_eval
    intro j
    exact (measurable_pi_apply _).comp
      (measurable_fst.comp ((measurable_pi_apply c.label).comp measurable_snd))
  have hr : Measurable (fun x : World π.U Λ =>
      ((cond c.isB π.roadB.rule π.roadA.rule)
        (mixConfig (stripEdges g n (copyDirection g c) c.shift) x.1 (x.2 c.label).2
          ∘ Bridge.edgeShift c.shift, (x.2 c.label).1 ∘ π.U.shift c.shift)).val) := by
    cases c.isB
    · exact π.roadA.measurable_rule.comp (hw.prodMk hu)
    · exact π.roadB.measurable_rule.comp (hw.prodMk hu)
  exact (Measurable.of_eval fun j =>
    (((measurable_pi_apply j).comp (measurable_fst.comp hr)).add_const c.shift)).prodMk
      (measurable_snd.comp hr)

theorem copyMeasurable_merge (U : PrivateField) (I : Set Plane) :
    letI := worldMeasurableSpace U Λ
    Measurable (fun z : World U Λ × World U Λ => mergeWorld I z.1 z.2) := by
  classical
  let _ := U.sampleMeasurable
  refine Measurable.prodMk (Measurable.of_eval fun e => ?_)
    (Measurable.of_eval fun l => Measurable.prodMk
      (Measurable.of_eval fun j => ?_) (Measurable.of_eval fun e => ?_))
  · split_ifs <;> fun_prop
  · split_ifs <;> fun_prop
  · split_ifs <;> fun_prop

theorem copyMeasurable_centered (π : RoadPair P g n) (I : Set Plane)
    {F : World π.U Λ → ℝ}
    (hF : @Measurable _ _ (worldMeasurableSpace π.U Λ) _ F) :
    letI := worldMeasurableSpace π.U Λ
    Measurable (fun x => centeredCond P I F x) := by
  let _ := π.U.sampleMeasurable
  let _ : ∀ j, IsProbabilityMeasure (π.U.law j) := π.U.probability
  have : IsProbabilityMeasure (worldLaw P π.U Λ) := by
    unfold worldLaw
    infer_instance
  exact ((hF.comp (copyMeasurable_merge π.U
    I)).stronglyMeasurable.integral_prod_right').measurable.sub
    measurable_const

end AhlbergHoffman.Strict.Improvement
