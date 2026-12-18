/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ShortRoseCells

/-!
# Geometric realization of the target after shortening

The reparametrized graph still has a single vertex. Its edge paths
are the original loops followed by the quotient projection, and
the disk paths along the bottom edge give the new attaching loops.
-/
@[expose] public section

open Set Metric Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon.Shortened
universe u

variable {m : Model.{u}} {P : Polygon m} {F : Finset (Fin m.faces)}
    {L : Finset (Fin m.letters)} {h : Supported m.X F L} (S : P.Shortened F L h)
    {J B : Type} (face : J ≃ {j : Fin m.faces // j ∉ F})
    (letter : B ≃ {a : Fin m.letters // a ∉ L})

attribute [local instance] Stage.internal

theorem point_eq (v : EdgeMap.vertex S.tgt.carrier) :
    (EdgeMap.point v).val = S.targetHomeo (P.targetProj F L h P.tgt.marking.pt.val) := by
  let := Rose.Charts.cw P.tgt.marking
  let z := diskCenter 0
  let i := ComponentCW.keep (P.tgt.marking.subcomplex F L (P.tgt.support F L h))
    (P.projectTarget F L h).proj 0 v
  have eq : RelCWComplex.map (C := (univ : Set m.tgt.carrier)) 0 i z.val =
      P.tgt.marking.pt.val := by
    change Rose.Charts.total P.tgt.marking i z.val = _
    rw [Rose.Charts.total_apply _ _ _ z.property]
    change Rose.Charts.Cell.{u} (Fin m.faces) (Fin m.letters) 0 at i
    cases i
    rfl
  apply Subtype.ext
  exact (RetainedCW.internal_value S.tgt 0 v z.val (mem_univ _)).trans
    (((P.targetCW F L h).map_stage 0 v z.val).trans (congrArg (P.targetProj F L h) eq))

theorem target_sides (v : EdgeMap.vertex S.tgt.carrier) (j : Fin m.faces) (hj : j ∉ F)
    (s t : I) (hs : s = 0 ∨ s = 1 ∨ t = 1) :
    chart S.tgt (P.newFaces F L h ⟨j, hj⟩) (Rose.square s t) = (EdgeMap.point v).val := by
  let D := S.disk j hj
  rw [S.tgt_chart, S.point_eq]
  apply congrArg S.targetHomeo
  have eq := D.below (Rose.square s t)
  rw [Pause.sides D.time D.zero D.one s t hs, P.target_chart,
      P.tgt.marking.sides j s t hs] at eq
  exact eq

theorem rose : Nonempty (S.RoseData face letter) := by
  let : Unique (EdgeMap.vertex S.tgt.carrier) :=
    P.targetSurvivingVertex F L h (P.projectTarget F L h).proj
  let : CompactSpace S.tgt.carrier :=
    letI := S.tf
    isCompact_iff_compactSpace.mp (CyclicTowers.CWStage.finite_compact _)
  let : Finite J := Finite.of_injective _ face.injective
  let : Finite B := Finite.of_injective _ letter.injective
  let d := Rose.numbered (X := S.tgt.carrier) S.tgt.dim
    (face.trans (P.newFaces F L h))
  let p : d.lower := EdgeMap.point (default : EdgeMap.vertex S.tgt.carrier)
  let b : Rose.Bouquet B p := EdgeMap.bouquet (X := S.tgt.carrier)
    (letter.trans (P.newLetters F L h))
  have hs (j : J) (s t : I) (side : s = 0 ∨ s = 1 ∨ t = 1) :
      d.chart j (Rose.square s t) = p.val :=
    S.target_sides default (face j).val (face j).property s t side
  refine ⟨⟨d, p, b, fun j => Rose.bottomPath d p j (hs j), fun _ _ => rfl, hs,
    fun _ _ => rfl, ?_⟩⟩
  intro a t
  exact S.target_walk (letter a).val (letter a).property true t

end WhiteheadDirect.Model.Polygon.Shortened
