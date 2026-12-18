/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.RetainedStage
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.GraphSpaceCW
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.GraphSpaceDisks

/-!
# Adjoining arbitrary attaching circles to a finite graph

The stages are realized by the finite CW structure on the quotient.
Vertex and edge charts agree with the given graph, pointwise and
including both ends of each oriented edge.
-/

@[expose] public section

open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover (Disk diskCenter)
open OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.GraphSpace
universe u

attribute [local instance] Stage.internal

variable {V E J : Type} {v : E × Bool → V}
  [Finite V] [Finite E] [Finite J]

namespace Charts

variable {X : Type u} [TopologicalSpace X] [T2Space X]
    {G : GraphSpace.{u} V E v} {a : Attachment X J 2} (m : Atlas G a)

theorem map_stage (n : ℕ) (i : Cell.{u} V E J n) (z : Disk n) :
    RelCWComplex.map (C := (univ : Set (stage m).carrier)) n i z.val =
      homeo m (diskMap m n i z) := by
  apply Subtype.ext
  exact (RetainedCW.internal_value (stage m) n i z.val (mem_univ _)).trans
    (total_apply m i z.val z.property)

end Charts

theorem attachDisks (G : GraphSpace.{u} V E v) (r : J → C(Period.S, G.space)) : Nonempty
  (G.Attached r) := by
  let e := Homeomorph.refl (G.filled r).space
  let m : Charts.Atlas G (Filled.disks G r e) := ⟨Filled.base G r e⟩
  let h := Charts.homeo m
  refine ⟨{
    stage := Charts.stage m
    finite := Charts.finiteStage m
    disks := Filled.disks G r h
    base := Filled.base G r h
    vertices := Charts.vertices
    edges := Charts.edges
    faces := Charts.faces
    attach := Filled.attach G r h
    point := fun i => Charts.map_stage m 0 (.point i) (diskCenter 0)
    path := ?_
    chart := fun j z => Charts.map_stage m 2 (.face j) z }⟩
  intro i t
  let z := TwoSphere.pack (fun _ : Fin 1 => t)
  have ht : Rose.Charts.time z = t := congrFun
    (TwoSphere.unpack_pack (fun _ : Fin 1 => t)) 0
  refine (Charts.map_stage m 1 (.edge i) z).trans ?_
  exact congrArg (fun s => (Filled.base G r h (G.path i s)).val) ht

end WhiteheadDirect.GraphSpace
