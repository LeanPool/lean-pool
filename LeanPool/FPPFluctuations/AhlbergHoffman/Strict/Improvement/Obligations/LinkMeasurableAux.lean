/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Links
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyQuantitiesMeasurableAux

/-! Measurability of road-link selection and cost. -/

@[expose] public section

open MeasureTheory Set
namespace AhlbergHoffman.Strict.Improvement.LinkMeasurableAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
    {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

theorem gauge (π : RoadPair P g n) (c : RoadCopy Λ)
    {u : World π.U Λ → ℝ}
    (hu : @Measurable _ _ (worldMeasurableSpace π.U Λ) _ u) :
    let _ := worldMeasurableSpace π.U Λ
    Measurable (fun x => gaugeAt π c x (u x)) := by
  let _ := worldMeasurableSpace π.U Λ
  have hr := copyMeasurable_walk π c
  have ht : Measurable (fun x => (copyWalk π c x).val.2 (u x)) :=
    continuous_eval.measurable.comp ((measurable_snd.comp hr).prodMk hu)
  have hi := Int.measurable_floor.comp ht
  have hc (t : ℝ) := Roads.measurable_cutParameter hr t
  have hf (i : ℤ) (j : ℕ) : Measurable (fun x => copyForward π c x i j) :=
    copyMeasurable_forward f.h n measurable_fst hr (hc i) (hc (i + j))
  have hm (i : ℤ) : Measurable (fun x : World π.U Λ => markedGauge π c x i) :=
    measurable_const.sub (copyMeasurable_centered π (gaugeWindow g n c i) (hf i 100))
  have hs (i : ℤ) : Measurable (fun x : World π.U Λ => periodSlope π c x i) :=
    ((hf i 1).sub (hm (i + 1))).add (hm i)
  exact ((copyMeasurable_select hi hm).add
    (copyMeasurable_forward f.h n measurable_fst hr (copyMeasurable_select hi (fun i =>
      hc i)) hu)).sub
      ((ht.sub ((measurable_of_countable (fun i : ℤ => (i : ℝ))).comp hi)).mul
        (copyMeasurable_select hi hs))

theorem corrected (π : RoadPair P g n) (c : RoadCopy Λ)
    {a b : World π.U Λ → ℝ}
    (ha : @Measurable _ _ (worldMeasurableSpace π.U Λ) _ a)
    (hb : @Measurable _ _ (worldMeasurableSpace π.U Λ) _ b) :
    let _ := worldMeasurableSpace π.U Λ
    Measurable (fun x => correctedCost π c x (a x) (b x)) := by
  let _ := worldMeasurableSpace π.U Λ
  have hr := copyMeasurable_walk π c
  exact ((Measurable.ite (measurableSet_le ha hb)
    (copyMeasurable_forward f.h n measurable_fst hr ha hb)
    (copyMeasurable_forward f.h n measurable_fst hr hb ha).neg).sub (gauge π c hb)).add
      (gauge π c ha)

/-- Corrected cost of a link walk between the specified cuts of consecutive walls. -/
noncomputable def cost (π : RoadPair P g n) (φ : ℝ) (j k a b : ℤ)
    {u v : ℤ × ℤ} (γ : grid.Walk u v) (x : World π.U (Bool × ℤ)) : ℝ :=
  correctedCost π (gridRoad g n φ (true, j)) x (wallCenter π φ j k x) a +
    walkExcess f.h n x.1 γ - gaugeAt π (gridRoad g n φ (true, j + 1)) x b +
    gaugeAt π (gridRoad g n φ (true, j)) x a +
    correctedCost π (gridRoad g n φ (true, j + 1)) x b (wallCenter π φ (j + 1) k x)

theorem cost_measurable (π : RoadPair P g n) (φ : ℝ) (j k a b : ℤ)
    {u v : ℤ × ℤ} (γ : grid.Walk u v) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    Measurable (cost π φ j k a b γ) := by
  let _ := worldMeasurableSpace π.U (Bool × ℤ)
  have hc (j : ℤ) : Measurable (wallCenter π φ j k) :=
    Roads.measurable_cutParameter (copyMeasurable_walk π (gridRoad g n φ (true, j))) _
  exact (((corrected π _ (hc j) measurable_const).add
    (((Shape.measurable_walkCost γ).coe_nnreal_real.comp measurable_fst).sub
      measurable_const)).sub (gauge π _ measurable_const)).add
        (gauge π _ measurable_const) |>.add (corrected π _ measurable_const (hc (j + 1)))

theorem link_eq (π : RoadPair P g n) (φ : ℝ) (j k : ℤ)
    (x : World π.U (Bool × ℤ)) :
    open scoped Classical in
    link π φ j k x =
      ⨅ (a : ℤ) (b : ℤ) (u : ℤ × ℤ) (v : ℤ × ℤ) (γ : grid.Walk u v),
        open scoped Classical in if (copyWalk π (gridRoad g n φ (true, j)) x).val.1 a = u ∧
          (copyWalk π (gridRoad g n φ (true, j + 1)) x).val.1 b = v ∧
          IsAdmissibleCrossing g n φ j k γ
        then (cost π φ j k a b γ x : EReal) else ⊤ := by
  classical
  apply le_antisymm
  · refine le_iInf fun a => le_iInf fun b => le_iInf fun u => le_iInf fun v =>
      le_iInf fun γ => ?_
    split_ifs with h
    · obtain ⟨hu, hv, hγ⟩ := h
      subst u
      subst v
      exact link_le_linkCost π φ j k x a b γ hγ
    · exact le_top
  · unfold link
    refine le_iInf fun a => le_iInf fun b => le_iInf fun γ => le_iInf fun hγ => ?_
    exact (iInf_le_of_le a (iInf_le_of_le b (iInf_le_of_le _ (iInf_le_of_le _
      (iInf_le_of_le γ (by simp only [ite_true, and_self, hγ]; rfl))))))

theorem measurable_link (π : RoadPair P g n) (φ : ℝ) (j k : ℤ) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    Measurable (link π φ j k) := by
  classical
  let _ := worldMeasurableSpace π.U (Bool × ℤ)
  let (u v : ℤ × ℤ) : Countable (grid.Walk u v) :=
    SimpleGraph.Walk.support_injective.countable
  change Measurable (fun x => link π φ j k x)
  simp_rw [link_eq]
  refine Measurable.iInf fun a => Measurable.iInf fun b => Measurable.iInf fun u =>
    Measurable.iInf fun v => Measurable.iInf fun γ => ?_
  apply Measurable.ite
  · exact (measurableSet_eq_fun
      (Roads.measurable_walkVertex (copyMeasurable_walk π _) measurable_const)
      measurable_const).inter ((measurableSet_eq_fun
        (Roads.measurable_walkVertex (copyMeasurable_walk π _) measurable_const)
        measurable_const).inter (MeasurableSet.const _))
  · exact (cost_measurable π φ j k a b γ).coe_real_ereal
  · exact measurable_const

end AhlbergHoffman.Strict.Improvement.LinkMeasurableAux
