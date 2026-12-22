/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.IntrinsicEnergy

/-! # Intersections of intrinsic balls -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)


open Metric
variable (m : h.Intrinsic d)
include m

theorem local_lip_global {f : X → ℝ}
    (l : ∀ x : X, ∃ V, IsOpen V ∧ x ∈ V ∧ LipschitzOnWith 1 f V) :
    LipschitzWith 1 f := by
  apply h.admissible_lip d m
  apply h.admissible_patch d
  intro x
  obtain ⟨V,o,i,j⟩ := l x
  refine ⟨V,o,i,j.continuousOn,?_⟩
  simpa using h.intrinsic_rademacher d m o j

theorem intrinsic_balls (x y : X) {r s : ℝ} (p : 0 < r) (q : 0 < s) (t : dist x y < r + s) :
    ∃ z, dist z x < r ∧ dist z y < s := by
  by_contra! e
  obtain ⟨ε,a,b⟩ := exists_between (show 0 < min (min r s) ((r+s-dist x y)/2) by
    exact lt_min (lt_min p q) (by linarith))
  simp only [lt_min_iff] at b
  let A (w : X) (k : ℝ) (z : X) := max 0 (k-ε-dist z w)
  have l (w : X) (k : ℝ) : LipschitzWith 1 (A w k) := by
    have u : LipschitzWith 1 (fun z => k-ε-dist z w) := by
      apply LipschitzWith.of_dist_le_mul
      intro i j
      rw [Real.dist_eq,sub_sub_sub_cancel_left,NNReal.coe_one,one_mul]
      simpa [Real.dist_eq,dist_comm j i] using (LipschitzWith.dist_left w).dist_le_mul j i
    simpa [A] using (LipschitzWith.const 0).max u
  let f := fun z => A x r z - A y s z
  have g : LipschitzWith 1 f := by
    apply h.local_lip_global d m
    intro z
    by_cases hz : dist z x < r
    · have eq (w : X) (hw : w ∈ ball x r) : f w = A x r w := by
        unfold f
        rw [show A y s w = 0 from max_eq_left (by linarith [e w (mem_ball.mp hw)]),sub_zero]
      refine ⟨ball x r,isOpen_ball,hz,LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_⟩
      rw [eq u hu,eq v hv]
      exact (l _ _).dist_le_mul u v
    have eq (w : X) (hw : w ∈ (closedBall x (r-ε))ᶜ) : f w = -A y s w := by
      have j : r-ε < dist w x := lt_of_not_ge (fun h' => hw (mem_closedBall.mpr h'))
      unfold f
      rw [show A x r w = 0 from max_eq_left (by linarith),zero_sub]
    refine ⟨_,isClosed_closedBall.isOpen_compl,show z ∈ (closedBall x (r-ε))ᶜ from
      fun h' => hz ((mem_closedBall.mp h').trans_lt (by linarith)),
      LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_⟩
    rw [eq u hu,eq v hv,dist_neg_neg]
    exact (l _ _).dist_le_mul u v
  have B : s ≤ dist x y := e x (by simpa)
  have C : r ≤ dist y x := le_of_not_gt fun j => q.not_ge (by simpa using e y j)
  have z := g.dist_le_mul x y
  rw [Real.dist_eq,NNReal.coe_one,one_mul] at z
  unfold f A at z
  rw [dist_self,dist_self,max_eq_right (by linarith : 0 ≤ r-ε-0),
    max_eq_right (by linarith : 0 ≤ s-ε-0),max_eq_left (by linarith : s-ε-dist x y ≤ 0),
    max_eq_left (by linarith : r-ε-dist y x ≤ 0)] at z
  linarith [(abs_le.mp z).2]

end
end LiYau.FormData.IsDirichlet
