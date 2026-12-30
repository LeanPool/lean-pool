/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkMeasurableAuxEnds

/-!
# Helpers for `blockWalk_measurable`: the walk of the alternative path

Source: Part V, Sections 3.2, 4.3 and 9.3.

Once the four nodes `c_t, c_{u'}, b_l, b_k` are fixed (each node has measurable fibres, selecting by
their countably many
values keeps measurability) the walk of the alternative path is a chain of `Option.bind` of
measurable pieces: the two
segments of `G` (with the measurable offsets `⌊longShift⌋`), the list of the column pieces
(`offerStep`: the minimizing
crossing of the column, the segment of the wall from the previous crossing and the crossing itself),
the last
crossing and the last wall segment.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.BlockWalkMeasurableAux

open CrossingCostLocalAux CrossingCostAbsMeanAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-- The piece of the alternative walk in the column `l + i`: the wall segment from the entry
occurrence to the
minimizing crossing, then the crossing. -/
noncomputable def offerStep (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (c : Fin 4) (wl : ℤ) (i :
ℤ)
    (x : World π.U BlockLabel) : Option (List AnyWalk) :=
  (crossingMinimizer π φ ((pairEnds L m c).1 + 1 + i) (offerRowIndex (pairEnds L m c).1 ((pairEnds L
  m c).1 + 1 + i))
      (completionWorld π L (.offer m c) x)).bind fun tj =>
    (if i = 0 then some wl
      else (crossingMinimizer π φ ((pairEnds L m c).1 + 1 + i - 1)
        (offerRowIndex (pairEnds L m c).1 ((pairEnds L m c).1 + 1 + i - 1))
        (completionWorld π L (.offer m c) x)).map fun tp => tp.2.1).bind
      fun entry =>
      (occSegment (copyWalk π (wall g n φ ((pairEnds L m c).1 + 1 + i)) (completionWorld π L (.offer
      m c) x))
        entry tj.1).bind fun wp =>
        some [wp, (⟨_, _, tj.2.2⟩ : AnyWalk)]

/-- The walk of the alternative path once the four nodes are fixed. -/
noncomputable def offerWalkBody (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (c : Fin 4)
    (gt gu gl wl gk wk : ℤ) (x : World π.U BlockLabel) : Option AnyWalk :=
  (occSegment (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x))
      (gt + ⌊longShift π L (.offer m c) (pairEnds L m c).1 x⌋) gl).bind fun g₁ =>
  (occSegment (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x)) gk
      (gu + ⌊longShift π L (.offer m c) (pairEnds L m c).2 x⌋)).bind fun g₂ =>
  ((List.range (((pairEnds L m c).2 - 1) - ((pairEnds L m c).1 + 1)).toNat).mapM
      fun i => offerStep π L φ m c wl i x).bind fun mids =>
  (crossingMinimizer π φ ((pairEnds L m c).2 - 1 - 1)
      (offerRowIndex (pairEnds L m c).1 ((pairEnds L m c).2 - 1 - 1))
      (completionWorld π L (.offer m c) x)).bind fun tlast =>
  (occSegment (copyWalk π (wall g n φ ((pairEnds L m c).2 - 1)) (completionWorld π L (.offer m c)
  x))
      tlast.2.1 wk).bind fun wlast =>
  concatList ([g₁] ++ mids.flatten ++ [wlast, g₂])

/-- The alternative walk as a selection of `offerWalkBody` by the four nodes. -/
noncomputable def offerSelect (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (c : Fin 4)
    (a b d e : Option (ℤ × ℤ)) (x : World π.U BlockLabel) : Option AnyWalk :=
  match a, b, d, e with
  | some (gt, _), some (gu, _), some (gl, wl), some (gk, wk) =>
    offerWalkBody π L φ m c gt gu gl wl gk wk x
  | _, _, _, _ => none

theorem offerBlockWalk_eq (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (c : Fin 4)
    (x : World π.U BlockLabel) :
    offerBlockWalk π L φ m c x =
      offerSelect π L φ m c (primaryNode π L φ (pairEnds L m c).1 x) (primaryNode π L φ (pairEnds L
      m c).2 x)
        (offerNode π L φ m c ((pairEnds L m c).1 + 1) x) (offerNode π L φ m c ((pairEnds L m c).2 -
        1) x) x := by
  unfold offerBlockWalk offerSelect
  generalize primaryNode π L φ (pairEnds L m c).1 x = a
  generalize primaryNode π L φ (pairEnds L m c).2 x = b
  generalize offerNode π L φ m c ((pairEnds L m c).1 + 1) x = d
  generalize offerNode π L φ m c ((pairEnds L m c).2 - 1) x = e
  rcases a with _ | ⟨gt, wt⟩ <;> rcases b with _ | ⟨gu, wu⟩ <;> rcases d with _ | ⟨gl, wl⟩ <;>
    rcases e with _ | ⟨gk, wk⟩ <;> rfl

/-- One piece of the alternative walk is measurable. -/
theorem measurable_offerStep (hPF : IsIIDWeights P F) (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ)
(c : Fin 4)
    (wl : ℤ) (i : ℤ) :
    letI := worldMeasurableSpace π.U BlockLabel
    Measurable (offerStep π L φ m c wl i) := by
  let _ := worldMeasurableSpace π.U BlockLabel
  let _ := worldMeasurableSpace π.U (Bool × ℤ)
  have hO := OfferIndependenceAux.measurable_completionWorld hPF π L (.offer m c)
  have hR (r : RoadCopy (Bool × ℤ)) : Measurable (fun x : World π.U BlockLabel =>
      (copyWalk π r (completionWorld π L (.offer m c) x)).val) := (copyMeasurable_walk π _).comp hO
  have hentry : Measurable (fun x : World π.U BlockLabel =>
      (if i = 0 then some wl
        else (crossingMinimizer π φ ((pairEnds L m c).1 + 1 + i - 1)
          (offerRowIndex (pairEnds L m c).1 ((pairEnds L m c).1 + 1 + i - 1))
          (completionWorld π L (.offer m c) x)).map fun tp => tp.2.1)) := by
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]
      exact measurable_const
    · simp only [hi, ↓reduceIte]
      exact measurable_map_minimizer (π := π) (φ := φ) (j := (pairEnds L m c).1 + 1 + i - 1)
        (k := offerRowIndex (pairEnds L m c).1 ((pairEnds L m c).1 + 1 + i - 1)) hO
        (fun _ b _ => b)
  unfold offerStep
  exact measurable_bind_minimizer (π := π) (φ := φ) (j := (pairEnds L m c).1 + 1 + i)
    (k := offerRowIndex (pairEnds L m c).1 ((pairEnds L m c).1 + 1 + i)) hO
    (fun a _ γ x => (if i = 0 then some wl
      else (crossingMinimizer π φ ((pairEnds L m c).1 + 1 + i - 1)
        (offerRowIndex (pairEnds L m c).1 ((pairEnds L m c).1 + 1 + i - 1))
        (completionWorld π L (.offer m c) x)).map fun tp => tp.2.1).bind
      fun entry =>
      (occSegment (copyWalk π (wall g n φ ((pairEnds L m c).1 + 1 + i)) (completionWorld π L (.offer
      m c) x))
        entry a).bind fun wp => some [wp, γ])
    (fun a _ γ => measurable_bind hentry fun entry =>
      measurable_bind (measurable_occSegment_const (hR _) _ _) fun wp => measurable_const)

/-- The walk of the alternative path with fixed nodes is measurable. -/
theorem measurable_offerWalkBody (hPF : IsIIDWeights P F) (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m :
ℤ)
    (c : Fin 4) (gt gu gl wl gk wk : ℤ) :
    letI := worldMeasurableSpace π.U BlockLabel
    Measurable (offerWalkBody π L φ m c gt gu gl wl gk wk) := by
  let _ := worldMeasurableSpace π.U BlockLabel
  let _ := worldMeasurableSpace π.U (Bool × ℤ)
  have hO := OfferIndependenceAux.measurable_completionWorld hPF π L (.offer m c)
  have hR (r : RoadCopy (Bool × ℤ)) : Measurable (fun x : World π.U BlockLabel =>
      (copyWalk π r (completionWorld π L (.offer m c) x)).val) := (copyMeasurable_walk π _).comp hO
  have hls (e : ℤ) : Measurable (fun x : World π.U BlockLabel =>
      ⌊longShift π L (.offer m c) e x⌋) :=
    Int.measurable_floor.comp (OfferIndependenceAux.measurable_longShift hPF π L (.offer m c) e)
  unfold offerWalkBody
  refine measurable_bind (measurable_occSegment (hR _) (measurable_const.add (hls _))
  measurable_const)
    fun g₁ => ?_
  refine measurable_bind (measurable_occSegment (hR _) measurable_const (measurable_const.add (hls
  _)))
    fun g₂ => ?_
  refine measurable_bind (measurable_mapM (fun i x => offerStep π L φ m c wl i x)
    (fun i => measurable_offerStep hPF π L φ m c wl i) _) fun mids => ?_
  exact measurable_bind_minimizer (π := π) (φ := φ) (j := (pairEnds L m c).2 - 1 - 1)
    (k := offerRowIndex (pairEnds L m c).1 ((pairEnds L m c).2 - 1 - 1)) hO
    (fun _ b _ x => (occSegment (copyWalk π (wall g n φ ((pairEnds L m c).2 - 1))
      (completionWorld π L (.offer m c) x)) b wk).bind fun wlast =>
        concatList ([g₁] ++ mids.flatten ++ [wlast, g₂]))
    (fun _ b _ => measurable_bind (measurable_occSegment_const (hR _) _ _) fun wlast =>
    measurable_const)

/-- The walk of the alternative path is measurable. -/
theorem measurable_offerBlockWalk (hPF : IsIIDWeights P F) (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m :
ℤ)
    (c : Fin 4) :
    letI := worldMeasurableSpace π.U BlockLabel
    Measurable (offerBlockWalk π L φ m c) := by
  let _ := worldMeasurableSpace π.U BlockLabel
  have key := measurable_select_nodes (measurable_primaryNode hPF π L φ (pairEnds L m c).1)
    (measurable_primaryNode hPF π L φ (pairEnds L m c).2)
    (G := fun a b x => offerSelect π L φ m c a b
      (offerNode π L φ m c ((pairEnds L m c).1 + 1) x) (offerNode π L φ m c ((pairEnds L m c).2 - 1)
      x) x)
    (fun a b => measurable_select_nodes (measurable_offerNode hPF π L φ m c ((pairEnds L m c).1 +
    1))
      (measurable_offerNode hPF π L φ m c ((pairEnds L m c).2 - 1))
      (G := fun d e x => offerSelect π L φ m c a b d e x)
      (fun d e => by
        rcases a with _ | ⟨gt, wt⟩ <;> rcases b with _ | ⟨gu, wu⟩ <;> rcases d with _ | ⟨gl, wl⟩ <;>
          rcases e with _ | ⟨gk, wk⟩ <;> first
            | exact measurable_const
            | exact measurable_offerWalkBody hPF π L φ m c gt gu gl wl gk wk))
  convert key using 1
  funext x
  exact offerBlockWalk_eq π L φ m c x

end AhlbergHoffman.Strict.Improvement.BlockWalkMeasurableAux
