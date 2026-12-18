/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.CellChart
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.GraphSpace

/-!
# Cell structure on an attachment over a finite graph

Each vertex gives a zero-cell, including the isolated vertices. We use
the parametrized graph paths as the one-cell charts. Their open parts
are embedded and avoid all vertices, while the two-cell interiors
are disjoint from the entire lower graph.
-/

@[expose] public section

open Set Metric Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover (Disk diskCenter)
open OAI.EilenbergGanea.CWCollar
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Rose.Charts

/-- Read the unit-interval coordinate from the one-dimensional disk model. -/
def time : C(Disk 1,I) :=
  ⟨fun z => TwoSphere.unpack z 0, (continuous_apply _).comp TwoSphere.unpack.continuous⟩

theorem time_injective : Function.Injective time := by
  intro z w h
  have he : TwoSphere.unpack z = TwoSphere.unpack w := by
    funext i
    rw [Fin.eq_zero i]
    exact h
  exact (TwoSphere.pack_unpack z).symm.trans
    ((congrArg TwoSphere.pack he).trans (TwoSphere.pack_unpack w))

theorem time_onto (s : I) : ∃ z, time z = s := by
  refine ⟨TwoSphere.pack (fun _ : Fin 1 => s),?_⟩
  exact congrFun (TwoSphere.unpack_pack (fun _ : Fin 1 => s)) 0

theorem time_boundary (z : Disk 1) (hz : z.val ∈ sphere 0 1) :
    time z = 0 ∨ time z = 1 := by
  obtain ⟨i,hi⟩ := TwoSphere.unpack_rim hz
  rw [Fin.eq_zero i] at hi
  exact hi

end WhiteheadDirect.Rose.Charts

namespace WhiteheadDirect.GraphSpace.Charts
open Rose.Charts (time time_onto time_boundary time_injective)
universe u

/-- The cells of the attached graph, indexed by degree zero, one or two. -/
inductive Cell (V E J : Type) : ℕ → Type u where
  | point (i : V) : Cell V E J 0
  | edge (e : E) : Cell V E J 1
  | face (j : J) : Cell V E J 2

variable {V E J : Type} {v : E × Bool → V} {n : ℕ}

/-- The equivalence identifying graph vertices with the zero-cells of the attachment. -/
def vertices : V ≃ Cell.{u} V E J 0 :=
  Equiv.ofBijective Cell.point
    ⟨fun _ _ h => Cell.point.inj h,by intro i; cases i; exact ⟨_,rfl⟩⟩

/-- The equivalence identifying graph edges with the one-cells of the attachment. -/
def edges : E ≃ Cell.{u} V E J 1 :=
  Equiv.ofBijective Cell.edge
    ⟨fun _ _ h => Cell.edge.inj h,by intro i; cases i; exact ⟨_,rfl⟩⟩

/-- The equivalence identifying the attached disks with the two-cells. -/
def faces : J ≃ Cell.{u} V E J 2 :=
  Equiv.ofBijective Cell.face
    ⟨fun _ _ h => Cell.face.inj h,by intro i; cases i; exact ⟨_,rfl⟩⟩

theorem no_cells (n : ℕ) (hn : 2 < n) : IsEmpty (Cell.{u} V E J n) := by
  constructor
  intro i
  cases i <;> omega

theorem eventually_empty : ∀ᶠ n in Filter.atTop, IsEmpty (Cell.{u} V E J n) :=
  Filter.eventually_atTop.mpr ⟨3,fun n hn => no_cells n hn⟩

theorem finite_cells [Finite V] [Finite E] [Finite J] (n : ℕ) : Finite (Cell.{u} V E J n) := by
  match n with
  | 0 => exact Finite.of_surjective vertices vertices.surjective
  | 1 => exact Finite.of_surjective edges edges.surjective
  | 2 => exact Finite.of_surjective faces faces.surjective
  | k+3 =>
    let : IsEmpty (Cell.{u} V E J (k+3)) := no_cells _ (by omega)
    infer_instance

variable {X : Type u} [TopologicalSpace X]

/-- A graph realization of the lower part of an attachment. -/
structure Atlas (G : GraphSpace.{u} V E v) (a : Attachment X J 2) where
  /-- The homeomorphism between the graph realization and the lower part. -/
  base : G.space ≃ₜ a.lower

variable {G : GraphSpace.{u} V E v} {a : Attachment X J 2} (m : Atlas G a)

/-- The characteristic maps for the vertices, edges and attached disks. -/
def diskMap : (n : ℕ) → Cell.{u} V E J n → C(Disk n,X)
  | _, .point i => ContinuousMap.const _ (m.base (G.point i)).val
  | _, .edge e => ⟨fun z => (m.base (G.path e (time z))).val,
      continuous_subtype_val.comp (m.base.continuous.comp
        ((G.path e).continuous.comp time.continuous))⟩
  | _, .face j => a.chart j

private theorem edge_away (z : Disk 1) (hz : ‖z.val‖ < 1) :
    ¬ (time z = 0 ∨ time z = 1) := by
  intro h
  have hh := TwoSphere.pack_rim (x := TwoSphere.unpack z) ⟨0,h⟩
  rw [TwoSphere.pack_unpack,mem_sphere,dist_zero_right] at hh
  exact hz.ne hh

theorem same (c d : Cell.{u} V E J n) (x y : Disk n) (hx : ‖x.val‖ < 1)
    (he : diskMap m n c x = diskMap m n d y) : c = d ∧ x = y := by
  cases c with
  | point i =>
    cases d with
    | point k =>
      have h : G.point i = G.point k := m.base.injective (Subtype.ext he)
      exact ⟨congrArg Cell.point (G.pinj h),Subsingleton.elim _ _⟩
  | edge e =>
    cases d with
    | edge f =>
      have h : G.path e (time x) = G.path f (time y) := m.base.injective (Subtype.ext he)
      have away := edge_away x hx
      obtain ⟨rfl,ht⟩ := G.disj e f _ _ (fun h => away (.inl h)) (fun h => away (.inr h)) h
      exact ⟨rfl,time_injective ht⟩
  | face j =>
    cases d with
    | face k =>
      change a.chart j x = a.chart k y at he
      have hy : ‖y.val‖ < 1 := by
        apply lt_of_le_of_ne (Attachment.disk_norm_le _)
        intro eq
        exact a.interior j x hx (he.symm ▸ a.boundary k y eq)
      obtain ⟨rfl,h⟩ := a.disjoint j k x y hx hy he
      exact ⟨rfl,h⟩

theorem higher {k : ℕ} (c : Cell.{u} V E J n) (d : Cell.{u} V E J k)
    (x : Disk n) (y : Disk k) (hx : ‖x.val‖ < 1) (h : k < n) :
    diskMap m n c x ≠ diskMap m k d y := by
  cases c <;> cases d <;> try omega
  · rename_i e i
    intro he
    exact edge_away x hx (G.away e (time x) i (m.base.injective (Subtype.ext he)))
  · rename_i j i
    intro he
    change a.chart j x = (m.base (G.point i)).val at he
    exact a.interior j x hx (he.symm ▸ Subtype.property _)
  · rename_i j e
    intro he
    change a.chart j x = (m.base (G.path e (time y))).val at he
    exact a.interior j x hx (he.symm ▸ Subtype.property _)

/-- Extend a characteristic disk map to the full coordinate space. -/
abbrev total (c : Cell.{u} V E J n) := CellChart.total (diskMap m n c)

theorem total_apply (c : Cell.{u} V E J n) (z : Fin n → ℝ) (hz : z ∈ closedBall 0 1) :
    total m c z = diskMap m n c ⟨z,hz⟩ :=
  CellChart.total_apply (diskMap m n c) z hz

theorem disk_unique (c : Cell.{u} V E J n) (x y : Disk n) (hx : ‖x.val‖ < 1)
    (he : diskMap m n c x = diskMap m n c y) : x = y :=
  (same m c c x y hx he).2

/-- Regard a characteristic disk map as a partial equivalence on the open cell. -/
def chart (n : ℕ) (c : Cell.{u} V E J n) : PartialEquiv (Fin n → ℝ) X :=
  CellChart.ofDisk (diskMap m n c) (disk_unique m c)

theorem separate :
    (univ : Set (Σ n, Cell.{u} V E J n)).PairwiseDisjoint
      (fun z => chart m z.1 z.2 '' ball 0 1) := by
  rintro ⟨n,c⟩ _ ⟨k,d⟩ _ hn
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  change total m d y = total m c x at he
  let z : Disk n := ⟨x,ball_subset_closedBall hx⟩
  let w : Disk k := ⟨y,ball_subset_closedBall hy⟩
  rw [total_apply m d _ w.property,total_apply m c _ z.property] at he
  have hz : ‖z.val‖ < 1 := by simpa only [mem_ball,dist_zero_right] using hx
  have hw : ‖w.val‖ < 1 := by simpa only [mem_ball,dist_zero_right] using hy
  rcases lt_trichotomy n k with h|h|h
  · exact higher m d c w z hw h he
  · subst k
    have eq := (same m d c w z hw he).1
    subst d
    exact hn rfl
  · exact higher m c d z w hz h he.symm

theorem chart_disk (c : Cell.{u} V E J n) (z : Disk n) :
    diskMap m n c z ∈ chart m n c '' closedBall 0 1 :=
  ⟨z.val,z.property,total_apply m c z.val z.property⟩

theorem base_mem (i : V) :
    (m.base (G.point i)).val ∈ chart m 0 (Cell.point i) '' closedBall 0 1 :=
  chart_disk m (Cell.point i) (diskCenter 0)

theorem lower_mem (y : a.lower) :
    ∃ (n : ℕ) (_ : n < 2) (c : Cell.{u} V E J n), y.val ∈ chart m n c '' closedBall 0 1 := by
  obtain ⟨x,rfl⟩ := m.base.surjective y
  rcases G.cover x with ⟨i,rfl⟩|⟨e,t,rfl⟩
  · exact ⟨0,by decide,Cell.point i,base_mem m i⟩
  · obtain ⟨z,rfl⟩ := time_onto t
    exact ⟨1,by decide,Cell.edge e,chart_disk m (.edge e) z⟩

theorem frontier (n : ℕ) (c : Cell.{u} V E J n) :
    MapsTo (chart m n c) (sphere 0 1)
      (⋃ k, ⋃ (_ : k < n), ⋃ d, chart m k d '' closedBall 0 1) := by
  intro x hx
  let z : Disk n := ⟨x,sphere_subset_closedBall hx⟩
  change total m c x ∈ _
  rw [total_apply m c _ z.property]
  cases c with
  | point i =>
    rw [Subsingleton.elim x 0,mem_sphere,dist_self] at hx
    exact (zero_ne_one hx).elim
  | edge e =>
    refine mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨by decide,mem_iUnion.mpr ?_⟩⟩
    change ∃ i, (m.base (G.path e (time z))).val ∈ chart m 0 i '' closedBall 0 1
    rcases time_boundary z hx with h|h
    · rw [h,G.zero]
      exact ⟨_,base_mem m _⟩
    · rw [h,G.one]
      exact ⟨_,base_mem m _⟩
  | face j =>
    have hz : ‖z.val‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hx
    obtain ⟨k,hk,d,hd⟩ := lower_mem m ⟨a.chart j z,a.boundary j z hz⟩
    exact mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨hk,mem_iUnion.mpr ⟨d,hd⟩⟩⟩

theorem cover : (⋃ n, ⋃ c, chart m n c '' closedBall 0 1) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨p,rfl⟩ := a.quotient.surjective x
  rcases p with y|⟨j,z⟩
  · obtain ⟨k,_,d,hd⟩ := lower_mem m y
    exact mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨d,hd⟩⟩
  · exact mem_iUnion.mpr ⟨2,mem_iUnion.mpr ⟨Cell.face j,chart_disk m (.face j) z⟩⟩

variable [Finite J] [Finite E] [Finite V] [T2Space X]

/-- The CW structure constructed from the graph atlas and attaching disks. -/
@[instance_reducible] def cw : CWComplex (univ : Set X) :=
  CWComplex.mkFinite _ (Cell.{u} V E J) (chart m) eventually_empty finite_cells
    (fun _ _ => rfl) (fun n c => CellChart.continuous (diskMap m n c))
    (fun n c => CellChart.ofDisk_inverse (diskMap m n c) (disk_unique m c))
    (separate m) (frontier m) (cover m)

/-- The finite two-dimensional CW stage associated with the atlas. -/
def stage : Stage.{u} where
  ambient := X
  carrier := univ
  cw := cw m
  dim := no_cells (V := V) (E := E) (J := J)

theorem finiteStage : CWComplex.Finite (stage m).carrier :=
  { eventually_isEmpty_cell := eventually_empty (V := V) (E := E) (J := J)
    finite_cell := finite_cells (V := V) (E := E) (J := J) }

/-- Identify the ambient space with the carrier of the associated CW stage. -/
def homeo : X ≃ₜ (stage m).carrier := (Homeomorph.Set.univ X).symm

end WhiteheadDirect.GraphSpace.Charts
