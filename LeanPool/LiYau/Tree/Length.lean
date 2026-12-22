/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import LeanPool.LiYau.Tree.Projection

/-! # Length of segments and volume lower bounds for Hausdorff measure -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace Tree
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}


variable [GeodesicSpace X]

theorem exists_dist (a : 0 ≤ r) (b : r ≤ dist x y) :
    ∃ z, dist x z = r ∧ dist z y = dist x y - r := by
  obtain ⟨z,i,j⟩ := geo_step x y r a
  rw [max_eq_left (sub_nonneg.mpr b)] at j
  exact ⟨z,by linarith [dist_triangle x z y],by linarith [dist_triangle x z y]⟩

theorem cover_arc (p : FourPoint X) (x y : X) :
    ∃ γ : ℝ → X, LipschitzWith (nndist x y) γ ∧ arc x y ⊆ γ '' Icc 0 1 := by
  obtain ⟨γ,h,k,b⟩ := GeodesicSpace.exists_curve x y
  refine ⟨γ,LipschitzWith.of_dist_le_mul fun a c => by rw [Real.dist_eq];exact b _ _,?_⟩
  intro z hz
  have e : dist x z + dist z y = dist x y := hz
  by_cases q : x = y
  · have l : x = z := dist_le_zero.mp (by
      rw [q, dist_self] at e
      rw [q]
      linarith [dist_nonneg (x := z) (y := y)])
    exact ⟨0,left_mem_Icc.mpr zero_le_one,h.trans l⟩
  have a := dist_pos.mpr q
  let t := dist x z / dist x y
  have m : t ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg dist_nonneg a.le,(div_le_iff₀ a).mpr (by linarith [dist_nonneg (x:=z) (y:=y)])⟩
  have d : dist x y * t = dist x z := mul_div_cancel₀ _ a.ne'
  have u := b 0 t
  have v := b t 1
  rw [h,zero_sub,abs_neg,abs_of_nonneg m.1,d] at u
  rw [k,abs_of_nonpos (sub_nonpos.mpr m.2)] at v
  have w := dist_triangle x (γ t) y
  exact ⟨t,m,on_arc p (show γ t ∈ arc x y from (show dist x (γ t) + dist (γ t) y =
    dist x y by linarith)) hz (by linarith)⟩

variable [MeasurableSpace X] [BorelSpace X]
theorem arc_length_le (p : FourPoint X) (x y : X) :
    μH[1] (arc x y) ≤ ENNReal.ofReal (dist x y) := by
  obtain ⟨γ,h,i⟩ := cover_arc p x y
  refine (measure_mono i).trans ?_
  rw [← edist_dist,edist_nndist]
  simpa [Real.volume_Icc] using h.hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 1) (Icc 0 1)

theorem ball_length_le (h : r ≤ dist x y) :
    ENNReal.ofReal r ≤ μH[1] (ball x r) := by
  have i : Ico 0 r ⊆ dist x '' ball x r := by
    intro t ht
    obtain ⟨z,e,_⟩ := exists_dist ht.1 (ht.2.le.trans h)
    exact ⟨z,by rw [mem_ball,dist_comm,e]; exact ht.2,e⟩
  have l : LipschitzWith 1 (dist x) := LipschitzWith.of_dist_le_mul fun a b => by
    rw [Real.dist_eq,NNReal.coe_one,one_mul,abs_le]
    constructor <;> linarith [dist_triangle x a b,dist_triangle x b a,dist_comm a b]
  have a := (measure_mono (μ := μH[1]) i).trans
    (l.hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 1) _)
  simpa [Real.volume_Ico] using a

end Tree
end
end LiYau
