/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Preimage
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ComponentCW
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.RetainedStage

/-!
# Canonical source and target of a supported collapse

A single support determines both quotients and their CW structures. The
new map is the descent of the original map. The construction precedes
the choice of an ordering and parametrizations for the surviving words.
-/
@[expose] public section

open Set Topology CyclicTowers.Topology
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

variable {m : Model.{u}} (P : Polygon m) (F : Finset (Fin m.faces))
    (L : Finset (Fin m.letters)) (h : Supported m.X F L)

theorem compactStage (A : Stage) (hf : CWComplex.Finite A.carrier) :
    CompactSpace A.carrier :=
  isCompact_iff_compactSpace.mp (CyclicTowers.CWStage.finite_compact A.carrier)

/-- The continuous projection from the old source to its collapsed source. -/
def projectSource :=
  letI := compactStage m.src m.sf
  letI := P.preimageLocal F L h
  QuotientMoves.source m.f (P.tgt.closed F L h)

/-- The continuous projection from the old target to its collapsed target. -/
def projectTarget :=
  letI := compactStage m.tgt m.tf
  QuotientMoves.target (P.tgt.closed F L h)

theorem sourceCW :
    letI := m.src.internal
    let D := P.preimage F L h
    let p := (P.projectSource F L h).proj
    RetainedCW p (ComponentCW.K D p) (ComponentCW.keep D p) := by
  let := m.src.internal
  let : CWComplex.Finite (univ : Set m.src.carrier) := finite_internal _ m.sf
  let p := P.projectSource F L h
  exact ComponentCW.retained_components (X := m.src.carrier) m.src.dim (P.preimage F L h) p.proj
    p.quotient.surjective p.fibers

theorem targetCW :
    letI := Rose.Charts.cw P.tgt.marking
    let D := P.tgt.marking.subcomplex F L (P.tgt.support F L h)
    let q := (P.projectTarget F L h).proj
    RetainedCW q (ComponentCW.K D q) (ComponentCW.keep D q) := by
  let := Rose.Charts.cw P.tgt.marking
  let : CWComplex.Finite (univ : Set m.tgt.carrier) := P.tgt.marking.finiteCW
  let q := P.projectTarget F L h
  exact ComponentCW.retained_single (X := m.tgt.carrier) (Rose.Charts.no_cells (J := Fin
    m.faces) (L := Fin m.letters))
    (P.tgt.marking.subcomplex F L (P.tgt.support F L h)) q.proj
    ⟨q.quotient.surjective, q.fibers⟩

/-- The CW stage obtained by collapsing the selected part of the source. -/
def sourceStage : Stage.{u} :=
  letI := m.src.internal
  (P.sourceCW F L h).stage

/-- The CW stage of the reduced target presentation. -/
def targetStage : Stage.{u} :=
  letI := Rose.Charts.cw P.tgt.marking
  (P.targetCW F L h).stage

/-- The source collapse map with codomain the underlying space of the source stage. -/
def sourceProj : C(m.src.carrier, (P.sourceStage F L h).carrier) :=
  letI := m.src.internal
  (P.sourceCW F L h).project

/-- The target collapse map with codomain the underlying space of the target stage. -/
def targetProj : C(m.tgt.carrier, (P.targetStage F L h).carrier) :=
  letI := Rose.Charts.cw P.tgt.marking
  (P.targetCW F L h).project

/-- The map between the resulting CW stages induced by the compatible collapse projections. -/
def quotientMap : C((P.sourceStage F L h).carrier, (P.targetStage F L h).carrier) :=
  letI := m.src.internal
  letI := Rose.Charts.cw P.tgt.marking
  letI := compactStage m.src m.sf
  letI := compactStage m.tgt m.tf
  letI := P.preimageLocal F L h
  let e := (P.sourceCW F L h).homeo
  let r := (P.targetCW F L h).homeo
  let g := QuotientMoves.collapsed m.f (P.tgt.closed F L h)
  ⟨r ∘ g ∘ e.symm, r.continuous.comp (g.continuous.comp e.symm.continuous)⟩

theorem quotient_commutes :
    (P.targetProj F L h).comp m.f =
      (P.quotientMap F L h).comp (P.sourceProj F L h) := by
  let := m.src.internal
  let := Rose.Charts.cw P.tgt.marking
  let := compactStage m.src m.sf
  let := compactStage m.tgt m.tf
  let := P.preimageLocal F L h
  exact ContinuousMap.ext fun x => congrArg (P.targetCW F L h).homeo
    (DFunLike.congr_fun (QuotientMoves.collapse_square m.f (P.tgt.closed F L h)) x)

theorem quotient_surjective : Function.Surjective (P.quotientMap F L h) := by
  let := m.src.internal
  let := Rose.Charts.cw P.tgt.marking
  intro y
  obtain ⟨x, rfl⟩ := ((P.targetCW F L h).ontoProject.comp m.onto) y
  exact ⟨_, (DFunLike.congr_fun (P.quotient_commutes F L h) x).symm⟩

theorem quotient_connected : ConnectedSpace (P.sourceStage F L h).carrier := by
  let := m.src.internal
  let := Rose.Charts.cw P.tgt.marking
  let := m.sc
  exact (P.sourceCW F L h).ontoProject.connectedSpace (P.sourceProj F L h).continuous

theorem quotient_paths : PathConnectedFibres (P.sourceProj F L h) := by
  let := m.src.internal
  let := Rose.Charts.cw P.tgt.marking
  let := compactStage m.src m.sf
  let := P.preimageLocal F L h
  exact (P.projectSource F L h).transport_paths (P.sourceCW F L h).homeo
    (QuotientMoves.source_paths m.f (P.tgt.closed F L h))

/-- Renumbering and reparametrization compatible with the induced map. -/
def Rechart (n : Model.{u}) : Prop :=
  ∃ (e : (P.sourceStage F L h).carrier ≃ₜ n.src.carrier)
    (r : (P.targetStage F L h).carrier ≃ₜ n.tgt.carrier),
      ∀ x, r (P.quotientMap F L h x) = n.f (e x)

theorem component {n : Model.{u}} (w : P.Rechart F L h n) :
    ComponentModel m n (P.tgt.closed F L h) := by
  let := m.src.internal
  let := Rose.Charts.cw P.tgt.marking
  obtain ⟨e, r, comm⟩ := w
  exact ⟨P.preimageLocal F L h, (P.sourceCW F L h).homeo.trans e,
    (P.targetCW F L h).homeo.trans r, fun x => comm ((P.sourceCW F L h).homeo x)⟩

end WhiteheadDirect.Model.Polygon
