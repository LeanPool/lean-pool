/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.PoincareA

/-! # Projection coordinates on a real tree in the four-point characterization -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace Tree
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}


/-- The zero-hyperbolicity condition. Together with geodesicity this is the
four-point definition of a real tree. -/
def FourPoint (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y z u : X, dist x y + dist z u ≤ max (dist x z + dist y u) (dist x u + dist y z)

/-- The set of points satisfying the geodesic distance equality between the endpoints. -/
def arc (x y : X) := {z | dist x z + dist z y = dist x y}

theorem arc_closed (x y : X) : IsClosed (arc x y) :=
  isClosed_eq ((continuous_const.dist continuous_id).add (continuous_id.dist continuous_const))
    continuous_const

theorem on_arc (p : FourPoint X) (a : z ∈ arc x y) (b : u ∈ arc x y)
    (e : dist x z = dist x u) : z = u := by
  change dist x z + dist z y = dist x y at a
  change dist x u + dist u y = dist x y at b
  have t := p x y z u
  rw [dist_comm y u,dist_comm y z] at t
  apply dist_le_zero.mp
  rcases le_max_iff.mp t with h|h <;> linarith

/-- The tree projection coordinate along the segment from the first endpoint to the second. -/
def coord (x y z : X) := (dist x z + dist x y - dist y z)/2

@[simp] theorem coord_left (x y : X) : coord x y x = 0 := by simp [coord,dist_comm y x]
@[simp] theorem coord_right (x y : X) : coord x y y = dist x y := by
  unfold coord
  rw [dist_self]
  ring

theorem coord_lip (x y : X) : LipschitzWith 1 (coord x y) := by
  refine LipschitzWith.of_dist_le_mul fun z u => ?_
  rw [Real.dist_eq,NNReal.coe_one,one_mul,abs_le]
  unfold coord
  constructor <;> linarith [dist_triangle x z u,dist_triangle x u z,dist_triangle y z u,
    dist_triangle y u z,dist_comm z u]

theorem coord_flat (p : FourPoint X) (m : z ∉ arc x y) :
    ∀ᶠ u in 𝓝 z, coord x y u = coord x y z := by
  have h : dist x y + dist z z < dist x z + dist y z := by
    rw [dist_self,add_zero,dist_comm y z]
    exact lt_of_le_of_ne (dist_triangle x z y) (Ne.symm m)
  have a : Continuous (fun u => dist x y + dist z u) := by fun_prop
  have b : Continuous (fun u => dist x u + dist y z) := by fun_prop
  have c : Continuous (fun u => dist x z + dist y u) := by fun_prop
  filter_upwards [(isOpen_lt a b).mem_nhds h,(isOpen_lt a c).mem_nhds h] with u hu hv
  have i := p x u y z
  have j := p x z y u
  rw [dist_comm u y,dist_comm u z] at i
  rw [dist_comm z y] at j
  have k := (le_max_iff.mp i).resolve_left (not_le.mpr hu)
  have l := (le_max_iff.mp j).resolve_left (not_le.mpr hv)
  unfold coord
  linarith

end Tree
end
end LiYau
