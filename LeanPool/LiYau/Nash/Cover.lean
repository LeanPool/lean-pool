/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Row.Volume

/-! # Finite covers with uniformly bounded overlap at a doubling scale -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau
noncomputable section
namespace ShortTimeKernel
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (G : ShortTimeKernel X) {c R t r s M : ℝ} {x y o : X}
variable [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X]

omit [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
  [GeodesicSpace X] in
theorem finite_net (o : X) (r : ℝ) (hs : 0 < s) :
    ∃ S : Finset X, (↑S : Set X) ⊆ closedBall o r ∧
      (↑S : Set X).Pairwise (fun a b => s ≤ dist a b) ∧
      ∀ y ∈ ball o r, ∃ a ∈ S, y ∈ ball a s := by
  classical
  obtain ⟨A,hA,hp,h⟩ := exists_maximal_separated (closedBall o r) hs
  obtain ⟨T,k⟩ := (isCompact_closedBall o r).elim_finite_subcover (fun a : A => ball (a:X) s)
    (fun _ => isOpen_ball) (by
      intro y hy
      obtain ⟨a,i,j⟩ := h y hy
      exact mem_iUnion.mpr ⟨⟨a,i⟩,j⟩)
  let S := T.image Subtype.val
  have i : (↑S : Set X) ⊆ A := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    exact a.property
  refine ⟨S,i.trans hA,hp.mono i,?_⟩
  intro y hy
  obtain ⟨a,ha,hya⟩ := mem_iUnion₂.mp (k (ball_subset_closedBall hy))
  exact ⟨a,Finset.mem_image_of_mem _ ha,hya⟩

omit [ProperSpace X] [SecondCountableTopology X] [GeodesicSpace X] in
theorem packing (hc : 1 ≤ c) (D : G.rowVolume R c) (hs : 0 < s) (j : s ≤ R)
    {S : Finset X} (hp : (↑S : Set X).Pairwise (fun a b => s ≤ dist a b))
    (i : ∀ a ∈ S, x ∈ ball a s) : (S.card:ℝ) ≤ c^3 := by
  have dis : (↑S : Set X).PairwiseDisjoint (fun a => ball a (s/2)) :=
    fun a ha b hb hab => ball_disjoint_ball (by linarith [hp ha hb hab])
  have e : (⋃ a ∈ S, ball a (s/2)) ⊆ ball x (2*s) := by
    intro y hy
    obtain ⟨a,ha,hya⟩ := mem_iUnion₂.mp hy
    rw [mem_ball] at hya ⊢
    linarith [mem_ball.mp (i a ha),dist_triangle_right y x a]
  have z : ∑ a ∈ S, G.V a (s/2) ≤ c*G.V x s := by
    refine le_trans ?_ (G.volume_double hc D hs j x)
    unfold HeatKernelSpace.V
    change ∑ a ∈ S, G.μ.real (ball a (s/2)) ≤ _
    rw [← measureReal_biUnion_finset dis (fun _ _ => measurableSet_ball)
      (fun a _ => (G.measure_ball_lt_top a _).ne)]
    exact measureReal_mono e (G.measure_ball_lt_top _ _).ne
  have w (a : X) (ha : a ∈ S) : G.V x s ≤ c^2 * G.V a (s/2) := by
    have l := G.volume_double hc D (half_pos hs) (by linarith) a
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at l
    rw [sq,mul_assoc]
    refine le_trans (b:=G.V a (2*s)) ?_ ((G.volume_double hc D hs j a).trans
      (mul_le_mul_of_nonneg_left l (by linarith)))
    apply ENNReal.toReal_mono (G.measure_ball_lt_top _ _).ne
    apply measure_mono
    intro y hy
    rw [mem_ball] at hy ⊢
    linarith [dist_triangle y x a,mem_ball.mp (i a ha)]
  have l := Finset.sum_le_sum w
  rw [← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at l
  exact le_of_mul_le_mul_right (l.trans ((mul_le_mul_of_nonneg_left z (sq_nonneg _)).trans_eq
    (by ring))) (G.V_pos x hs)

end ShortTimeKernel
end
end LiYau
