/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.OrientedEdge
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Period

/-!
# Vertex incidence in a connected two-complex

A discrete-valued map on the graph extends over each two-cell by the
constant value on its boundary. Hence a connected space with an edge
cannot have an isolated vertex.
-/

@[expose] public section

open Set Metric Topology CyclicTowers.Topology CyclicTowers.CWStage
open OAI.EilenbergGanea.CWCollar
open scoped unitInterval
namespace WhiteheadDirect.EdgeMap

private theorem discrete_constant {X Y : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [TopologicalSpace Y] [DiscreteTopology Y] (f : C(X, Y)) (x y : X) : f x = f y :=
  f.continuous.isConst_of_preconnectedSpace x y

private theorem rim_constant {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y]
    (f : C(Period.S, Y)) (z : Period.S) : f (Period.first 0) = f z := by
  obtain ⟨w,rfl⟩ := Period.arcs_quotient.surjective z
  rcases w with t|t
  · exact discrete_constant (f.comp Period.first) 0 t
  · rw [Period.first_zero]
    exact discrete_constant (f.comp Period.second) 0 t

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [CWComplex.Finite (univ : Set X)] [ConnectedSpace X]

omit [CWComplex.Finite (univ : Set X)] in
theorem graph_constant (hd : DimLETwo (univ : Set X)) {Y : Type*}
    [TopologicalSpace Y] [DiscreteTopology Y] (l : C(graph X, Y)) (x y : graph X) :
    l x = l y := by
  let a := actualAttachment 2 hd
  let d := fun j => ContinuousMap.const (Disk 2) (l (Cells.attach a j (Period.first 0)))
  obtain ⟨g,hl,_⟩ := Cells.glue a l d (fun j z hz =>
    rim_constant (l.comp (Cells.attach a j)) ⟨z.val,by rw [mem_sphere,dist_zero_right]; exact hz⟩)
  exact (hl x).symm.trans ((discrete_constant g x.val y.val).trans (hl y))

theorem vertex_incident (hd : DimLETwo (univ : Set X)) (e : edge X) (v : vertex X) :
    ∃ f : edge X, ∃ b : Bool, oriented f b 0 = (point v).val := by
  classical
  by_contra hn
  let : CompactSpace X := isCompact_univ_iff.mp (finite_compact univ)
  let : Finite (vertex X) := RelCWComplex.FiniteType.finite_cell 0
  let V := Skel (univ : Set X) 1
  let : Finite V := Finite.of_injective (fun x : V => (vertex_of_skeleton x).choose) (by
    intro x y he
    have hxy := (vertex_of_skeleton x).choose_spec.trans
      ((congrArg point he).trans (vertex_of_skeleton y).choose_spec.symm)
    exact Subtype.ext (congrArg (fun z : graph X => z.val) hxy))
  let p : V := charSkel 0 v (OAI.EilenbergGanea.CWCover.diskCenter 0)
  let l : C(V,ℕ) := ⟨fun x => if x = p then 1 else 0,continuous_of_discreteTopology⟩
  let d := fun _ : edge X => ContinuousMap.const (Disk 1) (0 : ℕ)
  have side (f : edge X) (y : Boundary 1) :
      d f ⟨y.val,sphere_subset_closedBall y.property⟩ = l (boundarySkel 1 f y) := by
    have ne : boundarySkel 1 f y ≠ p := by
      intro he
      let z : Disk 1 := ⟨y.val,sphere_subset_closedBall y.property⟩
      have hz : TwoSphere.pack (fun _ : Fin 1 => Rose.Charts.time z) = z := by
        apply Rose.Charts.time_injective
        exact congrFun (TwoSphere.unpack_pack (fun _ : Fin 1 => Rose.Charts.time z)) 0
      have ht : (path f (Rose.Charts.time z)).val = (point v).val :=
        (congrArg (fun w : Disk 1 => (charSkel 1 f w).val) hz).trans
          (congrArg (fun w : V => w.val) he)
      rcases Rose.Charts.time_boundary z y.property with h|h
      · rw [h] at ht
        exact hn ⟨f,true,ht⟩
      · rw [h] at ht
        exact hn ⟨f,false,(oriented_reverse f true).trans ht⟩
    change 0 = if boundarySkel 1 f y = p then 1 else 0
    rw [ite_eq_right ne]
  let z := OAI.EilenbergGanea.CWCover.diskCenter 1
  have hh := graph_constant hd (extendSkel 1 l d side) (skelIncl 1 p) (charSkel 1 e z)
  rw [extendSkel_prior,extendSkel_disk] at hh
  simp [l,d] at hh

end WhiteheadDirect.EdgeMap
