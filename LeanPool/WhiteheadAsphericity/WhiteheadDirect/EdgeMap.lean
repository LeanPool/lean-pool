/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.RoseCW
public import LeanPool.WhiteheadAsphericity.CyclicTowers.CWPair

/-!
# Integer weights on the actual one-skeleton

The orientation of a one-cell is the increasing parameter in its chart.
Integral weights wind about the unit circle and agree at zero on all
vertices. A real lift recovers the weights as differences of vertex values.
Neither a maximal tree nor a presentation of the fundamental group is needed.
-/

@[expose] public section

open Set Metric Topology CyclicTowers.Topology CyclicTowers.CWStage
open OAI.EilenbergGanea.CWCollar WhiteheadDirect.Rose
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.EdgeMap
universe u

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]

/-- The index type of zero-dimensional cells. -/
abbrev vertex (X : Type u) [TopologicalSpace X] [CWComplex (univ : Set X)] :=
  RelCWComplex.cell (univ : Set X) 0

/-- The index type of one-dimensional cells. -/
abbrev edge (X : Type u) [TopologicalSpace X] [CWComplex (univ : Set X)] :=
  RelCWComplex.cell (univ : Set X) 1

/-- The one-skeleton regarded as a subspace of the CW complex. -/
abbrev graph (X : Type u) [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)] :=
  Skel (univ : Set X) 2

/-- The additive circle of period one. -/
abbrev unitCircle := AddCircle (1 : ℝ)

/-- The point of the one-skeleton corresponding to a vertex. -/
def point (v : vertex X) : graph X :=
  skelIncl 1 (charSkel 0 v (OAI.EilenbergGanea.CWCover.diskCenter 0))

/-- The path parametrizing the characteristic disk of a one-cell. -/
def path (e : edge X) : C(I,graph X) :=
  (charSkel 1 e).comp ⟨fun t => TwoSphere.pack (fun _ : Fin 1 => t),
    TwoSphere.pack.continuous.comp (continuous_pi fun _ => continuous_id)⟩

theorem vertex_of_skeleton (x : Skel (univ : Set X) 1) :
    ∃ v : vertex X, skelIncl 1 x = point v := by
  obtain ⟨p,hp⟩ := stageQuot_surjective (C := (univ : Set X)) 0 x
  rcases p with y|⟨v,z⟩
  · have hy : y.val ∈ (CWComplex.skeletonLT (univ : Set X) 0 : Set X) := y.property
    rw [CWComplex.skeletonLT_zero_eq_empty] at hy
    exact hy.elim
  · change charSkel 0 v z = x at hp
    rw [← hp,Subsingleton.elim z (OAI.EilenbergGanea.CWCover.diskCenter 0)]
    exact ⟨v,rfl⟩

theorem endpoint (e : edge X) (t : I) (h : t = 0 ∨ t = 1) :
    ∃ v : vertex X, path e t = point v := by
  let z := TwoSphere.pack (fun _ : Fin 1 => t)
  have hz : z.val ∈ sphere 0 1 := TwoSphere.pack_rim ⟨0,h⟩
  obtain ⟨v,hv⟩ := vertex_of_skeleton (boundarySkel 1 e ⟨z.val,hz⟩)
  exact ⟨v,hv⟩

/-- The vertex at parameter zero of the edge. -/
def left (e : edge X) : vertex X := (endpoint e 0 (.inl rfl)).choose
/-- The vertex at parameter one of the edge. -/
def right (e : edge X) : vertex X := (endpoint e 1 (.inr rfl)).choose

theorem path_zero (e : edge X) : path e 0 = point (left e) :=
  (endpoint e 0 (.inl rfl)).choose_spec

theorem path_one (e : edge X) : path e 1 = point (right e) :=
  (endpoint e 1 (.inr rfl)).choose_spec

/-- Every point of the one-skeleton is a vertex or belongs to the image
of a characteristic path. This includes isolated vertices. -/
theorem cover (x : graph X) : (∃ v : vertex X, x = point v) ∨
    ∃ (e : edge X) (t : I), x = path e t := by
  obtain ⟨p,hp⟩ := stageQuot_surjective (C := (univ : Set X)) 1 x
  rcases p with y|⟨e,z⟩
  · rw [← hp]
    exact .inl (vertex_of_skeleton y)
  · refine .inr ⟨e,Charts.time z,?_⟩
    have hz : TwoSphere.pack (fun _ : Fin 1 => Charts.time z) = z := by
      apply Charts.time_injective
      exact congrFun (TwoSphere.unpack_pack (fun _ : Fin 1 => Charts.time z)) 0
    change charSkel 1 e z = x at hp
    exact hp.symm.trans (congrArg (charSkel 1 e) hz.symm)

/-- Every point is on the one-skeleton or inside a closed disk whose
boundary meets that skeleton. Every edge in turn has a vertex. -/
theorem vertex_nonempty (hd : DimLETwo (univ : Set X)) (x : X) :
    Nonempty (vertex X) := by
  let a := actualAttachment 2 hd
  have lower : Nonempty (graph X) := by
    obtain ⟨p,_⟩ := a.quotient.surjective x
    rcases p with y|⟨j,_⟩
    · exact ⟨y⟩
    · let z := TwoSphere.pack (fun _ : Fin 2 => (0 : I))
      have hz : z.val ∈ sphere 0 1 := TwoSphere.pack_rim ⟨0,.inl rfl⟩
      rw [mem_sphere,dist_zero_right] at hz
      exact ⟨⟨a.chart j z,a.boundary j z hz⟩⟩
  obtain ⟨y⟩ := lower
  rcases cover y with ⟨v,_⟩|⟨e,_⟩
  · exact ⟨v⟩
  · exact ⟨left e⟩

/-- Wrap the coordinate interval around the additive circle with the indicated integer winding. -/
def wind (n : ℤ) : C(Disk 1,unitCircle) :=
  ⟨fun z => (((Charts.time z : ℝ) * (n : ℝ) : ℝ) : unitCircle),
    QuotientAddGroup.continuous_mk.comp
      ((continuous_subtype_val.comp Charts.time.continuous).mul continuous_const)⟩

theorem wind_boundary (n : ℤ) (z : Boundary 1) :
    wind n ⟨z.val,sphere_subset_closedBall z.property⟩ = 0 := by
  let x : Disk 1 := ⟨z.val,sphere_subset_closedBall z.property⟩
  change (((Charts.time x : ℝ) * (n : ℝ) : ℝ) : AddCircle (1 : ℝ)) = 0
  apply (AddCircle.coe_eq_zero_iff 1).mpr
  rcases Charts.time_boundary x z.property with h|h
  · exact ⟨0,by simp [h]⟩
  · exact ⟨n,by simp [h]⟩

variable [CWComplex.Finite (univ : Set X)]

/-- Glue the prescribed edge windings while sending every vertex to zero. -/
def realize (w : edge X → ℤ) : C(graph X,unitCircle) := by
  letI : CompactSpace X := isCompact_univ_iff.mp (finite_compact univ)
  exact extendSkel (C := (univ : Set X)) 1 (ContinuousMap.const _ 0)
    (fun e => wind (w e)) (fun e z => wind_boundary (w e) z)

private theorem realize_point (w : edge X → ℤ) (v : vertex X) :
    realize w (point v) = 0 := by
  let : CompactSpace X := isCompact_univ_iff.mp (finite_compact univ)
  exact extendSkel_prior (C := (univ : Set X)) 1 (ContinuousMap.const _ 0)
    (fun e => wind (w e)) (fun e z => wind_boundary (w e) z)
    (charSkel 0 v (OAI.EilenbergGanea.CWCover.diskCenter 0))

private theorem realize_path (w : edge X → ℤ) (e : edge X) (t : I) :
    realize w (path e t) = (((t : ℝ) * (w e : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
  let : CompactSpace X := isCompact_univ_iff.mp (finite_compact univ)
  let z := TwoSphere.pack (fun _ : Fin 1 => t)
  have he : realize w (path e t) = wind (w e) z :=
    extendSkel_disk (C := (univ : Set X)) 1 (ContinuousMap.const _ 0)
      (fun i => wind (w i)) (fun i y => wind_boundary (w i) y) e z
  have ht : Charts.time z = t := congrFun (TwoSphere.unpack_pack (fun _ : Fin 1 => t)) 0
  rw [he]
  change (((Charts.time z : ℝ) * (w e : ℝ) : ℝ) : AddCircle (1 : ℝ)) = _
  rw [ht]

/-- The winding assignment on the entire one-skeleton is additive. -/
def phi : (edge X → ℤ) →+ C(graph X,AddCircle (1 : ℝ)) where
  toFun := realize
  map_zero' := by
    apply ContinuousMap.ext
    intro x
    change realize (0 : edge X → ℤ) x = 0
    rcases cover x with ⟨v,rfl⟩|⟨e,t,rfl⟩
    · exact realize_point _ _
    · rw [realize_path]
      simp
  map_add' w u := by
    apply ContinuousMap.ext
    intro x
    change realize (w + u) x = realize w x + realize u x
    rcases cover x with ⟨v,rfl⟩|⟨e,t,rfl⟩
    · rw [realize_point,realize_point,realize_point,add_zero]
    · rw [realize_path,realize_path,realize_path,Pi.add_apply,Int.cast_add,mul_add,
        AddCircle.coe_add]

theorem phi_vertex (w : edge X → ℤ) (v : vertex X) : phi w (point v) = 0 :=
  realize_point w v

theorem phi_apply (w : edge X → ℤ) (e : edge X) (t : I) :
    phi w (path e t) = (((t : ℝ) * (w e : ℝ) : ℝ) : AddCircle (1 : ℝ)) :=
  realize_path w e t

/-- On each closed edge the difference between the real lift and the
linear function has constant projection, hence is constant. -/
theorem variation (w : edge X → ℤ) (g : C(graph X, ℝ))
    (hg : ∀ x, (↑(g x) : AddCircle (1 : ℝ)) = phi w x) (e : edge X) :
    g (point (right e)) - g (point (left e)) = (w e : ℝ) := by
  let d : I → ℝ := fun t => g (path e t) - (t : ℝ) * (w e : ℝ)
  have hc : Continuous d := (g.continuous.comp (path e).continuous).sub
    (continuous_subtype_val.mul continuous_const)
  have hz (t : I) : (↑(d t) : AddCircle (1 : ℝ)) = 0 := by
    unfold d
    rw [AddCircle.coe_sub,hg,phi_apply,sub_self]
  have he := (AddCircle.isCoveringMap_coe (1 : ℝ)).const_of_comp hc
    (fun s t => (hz s).trans (hz t).symm) 1 0
  simp only [d,path_one,path_zero,Set.Icc.coe_one,Set.Icc.coe_zero,one_mul,zero_mul,sub_zero] at he
  exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp he).trans (add_comm _ _))

theorem potential (w : edge X → ℤ) (g : C(graph X, ℝ))
    (hg : ∀ x, (↑(g x) : AddCircle (1 : ℝ)) = phi w x) :
    ∃ f : vertex X → ℤ, ∀ e, w e = f (right e) - f (left e) := by
  have hs (v : vertex X) : ∃ n : ℤ, (n : ℝ) = g (point v) := by
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff 1).mp
      ((hg (point v)).trans (phi_vertex w v))
    exact ⟨n,by simpa only [zsmul_eq_mul,mul_one] using hn⟩
  choose f hf using hs
  refine ⟨f,fun e => ?_⟩
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_sub,hf,hf,variation w g hg e]

end WhiteheadDirect.EdgeMap
