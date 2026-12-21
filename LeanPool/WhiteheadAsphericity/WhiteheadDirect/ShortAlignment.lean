/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.IntervalTarget
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ShortRose
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ShortReading
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.WordCycle
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.BalancedDeletion

/-!
# Reading the shortened bouquet

Compatibility of the retained lists and lifted ends suffices to identify
every signed interval in the projected attaching loops. The ambient
presentation comes from algebraic deletion, with the same signed words.
-/
@[expose] public section

open Topology CyclicTowers.Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon.Shortened.Numbering.Reading
universe u

variable {m : Model.{u}} {P : Polygon m} {F : Finset (Fin m.faces)}
    {L : Finset (Fin m.letters)} {h : Supported m.X F L} {S : P.Shortened F L h}
    {N : S.Numbering} {w : Fin N.faces → List (Fin N.positions)} (R : N.Reading w)
include R

theorem interval (T : S.RoseData N.face N.letter)
    (j : Fin N.faces) (p : Fin N.positions) (u v : List (Fin N.positions))
    (word : w j = u ++ p :: v) (t s : I)
    (time : (s : ℝ) * ((w j).length : ℝ) = (v.length : ℝ) + (t : ℝ)) :
    T.loop j s = T.b.edge (N.X.letter (N.W.start p))
      (if (N.X.direction (N.W.start p)).2 then t else unitInterval.symm t) := by
  let f := fun i => (N.position i).val
  have old : (P.tgt.positions (N.face j).val).filter (keepPos m L) =
      u.map f ++ f p :: v.map f := by
    rw [← R.words, word, List.map_append, List.map_cons]
  have scale : (s : ℝ) *
      (((P.tgt.positions (N.face j).val).filter (keepPos m L)).length : ℝ) =
      ((v.map f).length : ℝ) + (t : ℝ) := by
    rw [← R.words, List.length_map, List.length_map]
    exact time
  apply Subtype.ext
  rw [← T.bottom, T.charts, T.edges]
  have he := (S.disk (N.face j).val (N.face j).property).reads (f p)
    (u.map f) (v.map f) old t s scale
  dsimp only [f] at he
  rw [← R.direction, P.signed] at he
  refine (S.tgt_chart (N.face j).val (N.face j).property _).trans (congrArg S.targetHomeo ?_)
  simpa only [oldDir, CyclicTowers.Counting.Diagram.letter, Equiv.apply_symm_apply] using he

/-- All target marking data on the shortened complex follow from the
chosen finite numbering, word order and vertex incidence. -/
theorem alignment (eq : F.card = L.card)
    (nodup : ∀ j, (w j).Nodup) (mem : ∀ j p, p ∈ w j ↔ N.X.owner p = j)
    (order : ∀ j p (u v : List (Fin N.positions)),
      w j = u ++ p :: v → N.W.next p = (v ++ u).getLast?.getD p)
    (starts : ∀ a : N.model.End,
      S.sourceHomeo (P.sourceProj F L h (m.vertexPoint (m.X.vertex (N.oldEnd a)))) =
        N.model.vertexPoint (N.X.vertex a)) :
    Nonempty N.Alignment := by
  obtain ⟨T⟩ := S.rose N.face N.letter
  let t := intervalTarget N.model w nodup mem T.disks T.pt T.b T.loop T.bottom T.sides
    (R.interval T) ((P.tgt.presented.ambient_deleted F L h eq).renumber
      N.face N.letter R.compatible)
  exact ⟨⟨t, starts, R.labels, R.lifted, R.words, order, T.charts, T.edges⟩⟩

end WhiteheadDirect.Model.Polygon.Shortened.Numbering.Reading
