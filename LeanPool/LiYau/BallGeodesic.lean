/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.BallInterpolation

/-! # Geodesics by compactness of the space of pointwise interpolants -/

@[expose] public section

open Set Filter Topology Metric
namespace LiYau

variable {X : Type*} [MetricSpace X]

namespace BallIntersection

variable [ProperSpace X] (h : BallIntersection X)
include h

theorem curve (x y : X) :
    ∃ g : Time → X,
      (∀ i, dist x (g i) ≤ dist x y * (i:ℝ) ∧ dist (g i) y ≤ dist x y * (1-(i:ℝ))) ∧
      ∀ i j, dist (g i) (g j) ≤ dist x y * |(i:ℝ)-j| := by
  classical
  let D := dist x y
  have p : 0 ≤ D := dist_nonneg
  let K := {g : Time → X | ∀ i, g i ∈ closedBall x D}
  have k : IsCompact K := isCompact_pi_infinite (fun _ => isCompact_closedBall _ _)
  let A (t : Time × Time) := {g : Time → X |
    (dist x (g t.1) ≤ D * (t.1:ℝ) ∧ dist (g t.1) y ≤ D * (1-(t.1:ℝ))) ∧
      dist (g t.1) (g t.2) ≤ D * |(t.1:ℝ)-t.2|}
  have c (t) : IsClosed (A t) := by
    have a := isClosed_le
      (continuous_const.dist (continuous_apply t.1) : Continuous (fun g : Time →
        X => dist x (g t.1)))
      (continuous_const (y := D * (t.1 : ℝ)))
    have b := isClosed_le
      ((continuous_apply t.1).dist continuous_const : Continuous (fun g : Time →
        X => dist (g t.1) y))
      (continuous_const (y := D * (1 - (t.1 : ℝ))))
    have continuousDistance : Continuous (fun g : Time → X => dist (g t.1) (g t.2)) :=
      (continuous_apply t.1).dist (continuous_apply t.2)
    have r := isClosed_le continuousDistance (continuous_const (y := D * |(t.1 : ℝ) - t.2|))
    exact (a.inter b).inter r
  have f (T : Finset (Time × Time)) : (K ∩ ⋂ t ∈ T, A t).Nonempty := by
    let S := T.image Prod.fst ∪ T.image Prod.snd
    obtain ⟨g,b,r⟩ := h.finite_grid D p y S x 0 (fun i _ => i.property.1) (by simp [D])
    simp only [sub_zero] at b
    let w := fun i => if i ∈ S then g i else x
    have e (i) (hi : i ∈ S) : w i = g i := ite_eq_left hi
    refine ⟨w,?_,mem_iInter₂.mpr ?_⟩
    · intro i
      by_cases hi : i ∈ S
      · rw [e i hi,mem_closedBall,dist_comm]
        exact (b i hi).1.trans (mul_le_of_le_one_right p i.property.2)
      simpa [w,hi] using mem_closedBall_self (x := x) p
    rintro ⟨i,j⟩ hij
    have hi : i ∈ S := Finset.mem_union.mpr (.inl (Finset.mem_image_of_mem Prod.fst hij))
    have hj : j ∈ S := Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem Prod.snd hij))
    change (dist x (w i) ≤ D*i ∧ dist (w i) y ≤ D*(1-i)) ∧ dist (w i) (w j) ≤ D*|(i:ℝ)-j|
    rw [e i hi,e j hj]
    refine ⟨b i hi,?_⟩
    rcases le_total (i:ℝ) j with a|a
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr a)]
      exact r i hi j hj a
    rw [dist_comm,abs_of_nonneg (sub_nonneg.mpr a)]
    exact r j hj i hi a
  obtain ⟨g,_,z⟩ := k.inter_iInter_nonempty A c f
  exact ⟨g,fun i => (mem_iInter.mp z (i,i)).1,fun i j => (mem_iInter.mp z (i,j)).2⟩

theorem geodesic : GeodesicSpace X := by
  constructor
  intro x y
  obtain ⟨g,b,r⟩ := h.curve x y
  let P := projIcc (0:ℝ) 1 zero_le_one
  refine ⟨g ∘ P,?_,?_,?_⟩
  · exact (dist_le_zero.mp (by simpa [P] using (b (P 0)).1 : dist x (g (P 0)) ≤ 0)).symm
  · exact dist_le_zero.mp (by simpa [P] using (b (P 1)).2 : dist (g (P 1)) y ≤ 0)
  intro i j
  apply (r (P i) (P j)).trans
  apply mul_le_mul_of_nonneg_left _ dist_nonneg
  simpa only [Subtype.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul] using
    (LipschitzWith.projIcc (zero_le_one : (0:ℝ) ≤ 1)).dist_le_mul i j

end BallIntersection
end LiYau
