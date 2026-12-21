/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Tree.Length

/-! # Unit speed geodesic segments -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace Tree
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}


/-- A unit-speed metric segment specified by its length and a parametrization on the real line. -/
structure Segment (X : Type*) [MetricSpace X] where
  /-- The length of the segment. -/
  len : ℝ
  pos : 0 < len
  /-- The parametrization, restricted to the interval from zero to the segment length. -/
  γ : ℝ → X
  lip : LipschitzWith 1 γ
  ends : dist (γ 0) (γ len) = len

namespace Segment
variable (A : Segment X)

/-- The image of the closed parameter interval. -/
def carrier := A.γ '' Icc 0 A.len
/-- The segment with its two endpoints omitted. -/
def inside := A.γ '' Ioo 0 A.len
/-- The distance to the initial endpoint, which recovers the parameter on the segment. -/
def param := dist (A.γ 0)

theorem compact : IsCompact A.carrier := isCompact_Icc.image A.lip.continuous

theorem param_lip : LipschitzWith 1 A.param := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [Real.dist_eq,NNReal.coe_one,one_mul,abs_le,param]
  constructor <;> linarith [dist_triangle (A.γ 0) a b,dist_triangle (A.γ 0) b a,dist_comm a b]

theorem bound (h : r ≤ s) : dist (A.γ r) (A.γ s) ≤ s-r := by
  simpa [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr h)] using A.lip.dist_le_mul r s

theorem unit (a : 0 ≤ r) (b : r ≤ s) (c : s ≤ A.len) :
    dist (A.γ r) (A.γ s) = s-r := by
  have t := dist_triangle (A.γ 0) (A.γ r) (A.γ A.len)
  rw [A.ends] at t
  linarith [A.bound a,A.bound b,A.bound c,dist_triangle (A.γ r) (A.γ s) (A.γ A.len)]

theorem coord (a : r ∈ Icc 0 A.len) : A.param (A.γ r) = r := by
  simpa [param] using A.unit le_rfl a.1 a.2

theorem inv (h : x ∈ A.carrier) : A.param x ∈ Icc 0 A.len ∧ A.γ (A.param x) = x := by
  obtain ⟨r,a,rfl⟩ := h
  rw [A.coord a]
  exact ⟨a,rfl⟩

theorem isom (a : x ∈ A.carrier) (b : y ∈ A.carrier) :
    dist (A.param x) (A.param y) = dist x y := by
  apply le_antisymm (by simpa using A.param_lip.dist_le_mul x y)
  simpa only [NNReal.coe_one,one_mul,(A.inv a).2,(A.inv b).2] using
    A.lip.dist_le_mul (A.param x) (A.param y)

theorem join [GeodesicSpace X] (h : x ≠ y) :
    ∃ A : Segment X, A.γ 0 = x ∧ A.γ A.len = y := by
  obtain ⟨γ,i,j,k⟩ := GeodesicSpace.exists_curve x y
  have p := dist_pos.mpr h
  let f := fun t => γ (t/dist x y)
  have a : f 0 = x := by simpa [f] using i
  have b : f (dist x y) = y := by simpa [f,div_self p.ne'] using j
  have l : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun u v => (k _ _).trans ?_
    rw [← sub_div,abs_div,abs_of_pos p,mul_div_cancel₀ _ p.ne',NNReal.coe_one,one_mul,Real.dist_eq]
  exact ⟨⟨dist x y,p,f,l,by rw [a,b]⟩,a,b⟩

end Segment
end Tree
end
end LiYau
