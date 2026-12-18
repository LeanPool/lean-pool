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
# Indices of the cells surviving a supported collapse

The projection may identify vertices. Every retained positive-dimensional
cell is indexed by its old edge or face number. Source disks keep the
second index specifying which copy of a target disk they cover.
-/

@[expose] public section

open Set Topology CyclicTowers.Topology
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

/-- Restrict an equivalence to the complements of corresponding deleted subsets. -/
def surviving {A B : Type*} (e : A ≃ B) {p : A → Prop} {s : B → Prop}
    (h : ∀ a, s (e a) ↔ p a) : {b : B // ¬ s b} ≃ {a : A // ¬ p a} where
  toFun b := ⟨e.symm b.val, fun hp => b.property (by
    rw [← e.apply_symm_apply b.val]
    exact (h _).mpr hp)⟩
  invFun a := ⟨e a.val, fun hs => a.property ((h _).mp hs)⟩
  left_inv b := Subtype.ext (e.apply_symm_apply b.val)
  right_inv a := Subtype.ext (e.symm_apply_apply a.val)

variable {m : Model.{u}} (P : Polygon m)
  (F : Finset (Fin m.faces)) (L : Finset (Fin m.letters)) (h : Supported m.X F L)

theorem preimage_face (j : Σ j : Fin m.faces, Fin (m.X.k j)) :
    letI := m.src.internal
    P.face j ∈ (P.preimage F L h).I 2 ↔ j.1 ∈ F := by
  let := m.src.internal
  change RelCWComplex.openCell (C := (univ : Set m.src.carrier)) 2 (P.face j) ⊆
    m.f ⁻¹' P.tgt.marking.selected F L ↔ _
  have ho := RelCWComplex.map_zero_mem_openCell (C := (univ : Set m.src.carrier)) 2 (P.face j)
  exact ⟨fun hs => (P.face_preimage_iff F L h j ho).mp (hs ho),
    fun hj _ hx => (P.face_preimage_iff F L h j hx).mpr hj⟩

theorem preimage_edge (e : Fin m.edges) :
    letI := m.src.internal
    P.src.edge e ∈ (P.preimage F L h).I 1 ↔ m.X.letter (m.X.label (e, true)) ∈ L := by
  let := m.src.internal
  change RelCWComplex.openCell (C := (univ : Set m.src.carrier)) 1 (P.src.edge e) ⊆
    m.f ⁻¹' P.tgt.marking.selected F L ↔ _
  have ho := RelCWComplex.map_zero_mem_openCell (C := (univ : Set m.src.carrier)) 1 (P.src.edge e)
  exact ⟨fun hs => (P.edge_preimage_iff F L h (e, true) ho).mp (hs ho),
    fun he _ hx => (P.edge_preimage_iff F L h (e, true) hx).mpr he⟩

section Source

variable {Y : Type u} [TopologicalSpace Y] (q : C(m.src.carrier, Y))

/-- Identify surviving source relator copies with the retained source two-cells. -/
def sourceSurvivingFaces :
    letI := m.src.internal
    ComponentCW.K (P.preimage F L h) q 2 ≃
      {j : (Σ j : Fin m.faces, Fin (m.X.k j)) // j.1 ∉ F} := by
  letI := m.src.internal
  exact surviving P.face (s := fun i => i ∈ (P.preimage F L h).I 2)
    (p := fun j => j.1 ∈ F) (P.preimage_face F L h)

/-- Identify the surviving source edges with the retained source one-cells. -/
def sourceSurvivingEdges :
    letI := m.src.internal
    ComponentCW.K (P.preimage F L h) q 1 ≃
      {e : Fin m.edges // m.X.letter (m.X.label (e, true)) ∉ L} := by
  letI := m.src.internal
  exact surviving P.src.edge (s := fun i => i ∈ (P.preimage F L h).I 1)
    (p := fun e => m.X.letter (m.X.label (e, true)) ∈ L) (P.preimage_edge F L h)

@[simp] theorem keep_source_face (j : {j : (Σ j : Fin m.faces, Fin (m.X.k j)) // j.1 ∉ F}) :
    letI := m.src.internal
    ComponentCW.keep (P.preimage F L h) q 2 ((P.sourceSurvivingFaces F L h q).symm j) =
      P.face j.val := rfl

@[simp] theorem keep_source_edge
    (e : {e : Fin m.edges // m.X.letter (m.X.label (e, true)) ∉ L}) :
    letI := m.src.internal
    ComponentCW.keep (P.preimage F L h) q 1 ((P.sourceSurvivingEdges F L h q).symm e) =
      P.src.edge e.val := rfl

end Source

section Target

open Rose.Charts
variable {Z : Type u} [TopologicalSpace Z] (r : C(m.tgt.carrier, Z))

/-- Identify retained relator types with retained target two-cells. -/
def targetSurvivingFaces :
    letI := Rose.Charts.cw P.tgt.marking
    ComponentCW.K (P.tgt.marking.subcomplex F L (P.tgt.support F L h)) r 2 ≃
      {j : Fin m.faces // j ∉ F} :=
  surviving (GraphSpace.Charts.faces.{u} (V := Unit) (E := Fin m.letters) (J := Fin m.faces))
    (s := fun i => i ∈ Rose.Marking.retained F L 2)
    (p := fun j => j ∈ F) (fun _ => Iff.rfl)

/-- Identify surviving generators with retained target one-cells. -/
def targetSurvivingEdges :
    letI := Rose.Charts.cw P.tgt.marking
    ComponentCW.K (P.tgt.marking.subcomplex F L (P.tgt.support F L h)) r 1 ≃
      {l : Fin m.letters // l ∉ L} :=
  surviving (GraphSpace.Charts.edges.{u} (V := Unit) (E := Fin m.letters) (J := Fin m.faces))
    (s := fun i => i ∈ Rose.Marking.retained F L 1)
    (p := fun l => l ∈ L) (fun _ => Iff.rfl)

@[simp] theorem keep_target_face (j : {j : Fin m.faces // j ∉ F}) :
    letI := Rose.Charts.cw P.tgt.marking
    ComponentCW.keep (P.tgt.marking.subcomplex F L (P.tgt.support F L h)) r 2
      ((P.targetSurvivingFaces F L h r).symm j) = GraphSpace.Charts.Cell.face j.val := rfl

@[simp] theorem keep_target_edge (l : {l : Fin m.letters // l ∉ L}) :
    letI := Rose.Charts.cw P.tgt.marking
    ComponentCW.keep (P.tgt.marking.subcomplex F L (P.tgt.support F L h)) r 1
      ((P.targetSurvivingEdges F L h r).symm l) = GraphSpace.Charts.Cell.edge l.val := rfl

/-- Every target quotient still has exactly one vertex. -/
@[instance_reducible] def targetSurvivingVertex :
    letI := Rose.Charts.cw P.tgt.marking
    Unique (ComponentCW.K (P.tgt.marking.subcomplex F L (P.tgt.support F L h)) r 0) := by
  letI := Rose.Charts.cw P.tgt.marking
  change Unique (Set.range fun v : Cell.{u} (Fin m.faces) (Fin m.letters) 0 =>
    r (EdgeMap.point (X := m.tgt.carrier) v).val)
  refine ⟨⟨⟨_, Set.mem_range_self (GraphSpace.Charts.Cell.point ())⟩⟩, ?_⟩
  rintro ⟨_, v, rfl⟩
  cases v
  rfl

end Target
end WhiteheadDirect.Model.Polygon
