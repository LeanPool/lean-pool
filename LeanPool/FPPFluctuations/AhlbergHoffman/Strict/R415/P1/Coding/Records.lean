/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.R415.P1.Coding.Cuts
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.RoadRecord
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Data.List.Monad

/-! # Measurability of the full occurrence record

The list includes pauses, fractions and continuous clocks.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Topology

namespace AhlbergHoffman.Strict.R415.P1

instance : MeasurableSpace Plane := borel _

instance : BorelSpace Plane := ⟨rfl⟩

/-- Directed lattice edge, retained fraction interval, and local clock for one road occurrence.
-/
abbrev RoadEntry := ((ℤ × ℤ) × (ℤ × ℤ)) × (ℝ × ℝ) × C(unitInterval, ℝ)

instance : MeasurableSpace (List RoadEntry) := borel _

instance : BorelSpace (List RoadEntry) := ⟨rfl⟩

instance : BorelSpace RoadEntry := by
  unfold RoadEntry
  infer_instance

instance : SecondCountableTopology RoadEntry := by
  unfold RoadEntry
  infer_instance

theorem measurable_vertex_eval :
    Measurable (fun x : ParametrizedWalk × ℤ => x.1.val.1 x.2) := by
  apply measurable_from_prod_countable_left
  intro i
  exact (measurable_pi_apply i).comp (measurable_fst.comp measurable_subtypeVal)

theorem measurable_clock_joint :
    Measurable (fun x : ParametrizedWalk × ℝ => x.1.val.2 x.2) :=
  ((continuous_eval : Continuous (fun x : C(ℝ, ℝ) × ℝ => x.1 x.2)).measurable).comp
    ((measurable_clock.comp measurable_fst).prodMk measurable_snd)

theorem measurable_walkPoint :
    Measurable (fun x : ParametrizedWalk × ℝ => walkPoint x.1 x.2) := by
  have hi : Measurable (fun x : ParametrizedWalk × ℝ => (⌊x.2⌋ : ℤ)) :=
    Int.measurable_floor.comp measurable_snd
  have hp : Measurable (fun x : ParametrizedWalk × ℝ => toPlane (x.1.val.1 ⌊x.2⌋)) :=
    (measurable_of_countable toPlane).comp
      (measurable_vertex_eval.comp (measurable_fst.prodMk hi))
  have hq : Measurable (fun x : ParametrizedWalk × ℝ => toPlane (x.1.val.1 (⌊x.2⌋ + 1))) :=
    (measurable_of_countable toPlane).comp
      (measurable_vertex_eval.comp (measurable_fst.prodMk (hi.add_const 1)))
  have hf : Measurable (fun x : ParametrizedWalk × ℝ => x.2 - (⌊x.2⌋ : ℤ)) :=
    measurable_snd.sub ((measurable_of_countable (fun i : ℤ => (i : ℝ))).comp hi)
  exact (measurable_const.sub hf).smul hp |>.add (hf.smul hq)

/-- The entire clock on an occurrence segment, rather than its two endpoint values. -/
def segmentClock (R : ParametrizedWalk) (u v : ℝ) : C(unitInterval, ℝ) :=
  ⟨fun t => R.val.2 (u + (t : ℝ) * (v - u)),
    R.val.2.continuous.comp (by fun_prop)⟩

theorem measurable_segmentClock :
    Measurable (fun x : ParametrizedWalk × (ℝ × ℝ) => segmentClock x.1 x.2.1 x.2.2) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact measurable_clock_joint.comp (measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).add
      (measurable_const.mul ((measurable_snd.comp measurable_snd).sub
        (measurable_fst.comp measurable_snd)))))

/-- A parametrized road together with the two endpoints of its recorded interval. -/
abbrev RecordDomain := ParametrizedWalk × (ℝ × ℝ)

/-- Integer occurrence index obtained by counting from the floor of the left endpoint. -/
def occurrenceIndex (x : RecordDomain) (k : ℕ) : ℤ := ⌊x.2.1⌋ + k

/-- Left endpoint of the occurrence after clipping it to the recorded interval. -/
def occurrenceLeft (x : RecordDomain) (k : ℕ) : ℝ := max x.2.1 (occurrenceIndex x k)

/-- Right endpoint of the occurrence after clipping it to the recorded interval. -/
def occurrenceRight (x : RecordDomain) (k : ℕ) : ℝ := min x.2.2 (occurrenceIndex x k + 1)

/-- Directed edge, clipped fractions, and clock of one occurrence in the record domain. -/
def occurrenceEntry (x : RecordDomain) (k : ℕ) : RoadEntry :=
  ((x.1.val.1 (occurrenceIndex x k), x.1.val.1 (occurrenceIndex x k + 1)),
    (occurrenceLeft x k - occurrenceIndex x k, occurrenceRight x k - occurrenceIndex x k),
    segmentClock x.1 (occurrenceLeft x k) (occurrenceRight x k))

/-- Record entry for an occurrence with a nonempty clipped interval. -/
def occurrenceOption (x : RecordDomain) (k : ℕ) : Option RoadEntry :=
  if occurrenceLeft x k < occurrenceRight x k then some (occurrenceEntry x k) else none

theorem measurable_occurrenceIndex (k : ℕ) : Measurable (fun x => occurrenceIndex x k) :=
  (Int.measurable_floor.comp (measurable_fst.comp measurable_snd)).add_const k

theorem measurable_occurrenceIndex_real (k : ℕ) :
    Measurable (fun x => (occurrenceIndex x k : ℝ)) :=
  (measurable_of_countable (fun i : ℤ => (i : ℝ))).comp (measurable_occurrenceIndex k)

theorem measurable_occurrenceLeft (k : ℕ) : Measurable (fun x => occurrenceLeft x k) :=
  (measurable_fst.comp measurable_snd).max (measurable_occurrenceIndex_real k)

theorem measurable_occurrenceRight (k : ℕ) : Measurable (fun x => occurrenceRight x k) :=
  (measurable_snd.comp measurable_snd).min ((measurable_occurrenceIndex_real k).add_const 1)

theorem measurable_occurrenceEntry (k : ℕ) : Measurable (fun x => occurrenceEntry x k) := by
  have hi := measurable_occurrenceIndex k
  have hu := measurable_occurrenceLeft k
  have hv := measurable_occurrenceRight k
  exact ((measurable_vertex_eval.comp (measurable_fst.prodMk hi)).prodMk
    (measurable_vertex_eval.comp (measurable_fst.prodMk (hi.add_const 1)))).prodMk
    (((hu.sub (measurable_occurrenceIndex_real k)).prodMk
      (hv.sub (measurable_occurrenceIndex_real k))).prodMk
      (measurable_segmentClock.comp (measurable_fst.prodMk (hu.prodMk hv))))

theorem measurable_occurrenceList (ks : List ℕ) :
    Measurable (fun x : RecordDomain => ks.filterMap (occurrenceOption x)) := by
  induction ks with
  | nil => exact measurable_const
  | cons k ks ih =>
    have heq : (fun x : RecordDomain => (k :: ks).filterMap (occurrenceOption x)) =
        (fun x => if occurrenceLeft x k < occurrenceRight x k then
          occurrenceEntry x k :: ks.filterMap (occurrenceOption x)
        else ks.filterMap (occurrenceOption x)) := by
      funext x
      by_cases h : occurrenceLeft x k < occurrenceRight x k <;>
        simp only [List.filterMap_cons, occurrenceOption, h, ite_true, ite_false]
    rw [heq]
    have hc : Measurable (fun p : RoadEntry × List RoadEntry => p.1 :: p.2) :=
      List.continuous_cons.measurable
    exact (hc.comp
      ((measurable_occurrenceEntry k).prodMk ih)).ite
      (measurableSet_lt (measurable_occurrenceLeft k) (measurable_occurrenceRight k)) ih

theorem measurable_occurrenceRange :
    Measurable (fun x : RecordDomain × ℕ =>
      (List.range x.2).filterMap (occurrenceOption x.1)) :=
  measurable_from_prod_countable_left fun n => measurable_occurrenceList (List.range n)

/-- Joint measurability for all occurrence intervals, including degenerate ones. -/
theorem measurable_occurrenceRecord :
    Measurable (fun x : RecordDomain =>
      ((walkPoint x.1 x.2.1, walkPoint x.1 x.2.2),
        (List.range ((⌈x.2.2⌉ - ⌊x.2.1⌋).toNat + 1)).filterMap (occurrenceOption x))) := by
  have hN : Measurable (fun x : RecordDomain => (⌈x.2.2⌉ - ⌊x.2.1⌋ : ℤ).toNat + 1) :=
    ((measurable_of_countable Int.toNat).comp
      ((Int.measurable_ceil.comp (measurable_snd.comp measurable_snd)).sub
        (Int.measurable_floor.comp (measurable_fst.comp measurable_snd)))).add_const 1
  exact ((measurable_walkPoint.comp (measurable_fst.prodMk
    (measurable_fst.comp measurable_snd))).prodMk
    (measurable_walkPoint.comp (measurable_fst.prodMk
      (measurable_snd.comp measurable_snd)))).prodMk
    (measurable_occurrenceRange.comp (measurable_id.prodMk hN))

/-- The codomain is exactly the Borel space used by `AdmissibleRoad.locality`. -/
theorem measurable_roadRecord (a b : ℝ) (hab : a ≤ b) :
    Measurable (fun R : ParametrizedWalk => roadRecord R a b hab) := by
  have hl : Measurable (fun R : ParametrizedWalk => cutParameter R a) :=
    measurable_cutParameter.comp (measurable_id.prodMk measurable_const)
  have hr : Measurable (fun R : ParametrizedWalk => lastParameter R b) :=
    measurable_lastParameter.comp (measurable_id.prodMk measurable_const)
  have h := measurable_occurrenceRecord.comp (measurable_id.prodMk (hl.prodMk hr))
  convert h using 1
  funext R
  dsimp only [roadRecord, lastParameter, Function.comp_apply, id_eq]
  congr 1
  simp only [List.bind_eq_flatMap, List.pure_def, ← List.map_eq_flatMap, List.filterMap_map]
  apply List.filterMap_congr rfl
  intro k hk
  dsimp only [Function.comp_apply, occurrenceOption, occurrenceEntry, occurrenceLeft,
    occurrenceRight, occurrenceIndex, segmentClock]
  simp only [Int.cast_add, Int.cast_natCast]

end AhlbergHoffman.Strict.R415.P1
