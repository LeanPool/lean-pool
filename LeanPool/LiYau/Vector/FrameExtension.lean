/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.SumAccess

/-! # Extending a smooth Euclidean system by a constant frame at infinity -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
local notation "J" => 𝓘(ℝ,E)
variable {V : ι → Field 𝓘(ℝ, E) E} {K : Set E}

variable {β : Type*}

theorem extend_overlap (V : ι → Field J E) (D : β → E)
    (d : Submodule.span ℝ (range D) = ⊤) (o : E) {r : ℝ} (p : 0 < r)
    (h : ∀ x ∈ ball o (2 * r), BracketRank V x) :
    ∃ W : ι ⊕ β → Field J E,
      (∀ x ∈ ball o (2*r), ∀ i, (W (.inl i)).val x = (V i).val x) ∧
      (∀ x ∉ closedBall o (3*r/2), ∀ j, coordinateWord W (.leaf (.inr j)) x = D j) ∧
      (∀ x ∈ closedBall o r, (∀ i, (W (.inl i)).val x = (V i).val x) ∧
        ∀ j, (W (.inr j)).val x = 0) ∧
      (∀ x ∉ ball o (3*r), (∀ i, (W (.inl i)).val x = 0) ∧
        ∀ j, coordinateWord W (.leaf (.inr j)) x = D j) ∧
      ∃ (S : Finset (Word (ι ⊕ β))) (c : ℝ), 0 < c ∧ ∀ x, ∀ l : E →L[ℝ] ℝ,
        c * ‖l‖^2 ≤ ∑ w ∈ S, (l (coordinateWord W w x))^2 := by
  let χ : ContDiffBump o := ⟨2*r,3*r,by positivity,by linarith⟩
  let η : ContDiffBump o := ⟨r,3*r/2,p,by linarith⟩
  let z : E → ℝ := fun x => 1 - η x
  have cz : ContDiff ℝ ∞ z := contDiff_const.sub η.contDiff
  let W : ι ⊕ β → Field J E := Sum.elim
    (fun i => ⟨fun x => χ x • (V i).val x,χ.contDiff.contMDiff.smul_section (V i).property⟩)
    (fun j => ⟨fun x => z x • D j,contMDiff_vectorSpace_iff_contDiff.mpr
      (cz.smul contDiff_const)⟩)
  have f (x) (i : x ∈ closedBall o (2*r)) (j : ι) :
      (W (.inl j)).val x = (V j).val x := by
    change χ x • (V j).val x = _
    rw [χ.one_of_mem_closedBall i,one_smul]
  have g (x) (i : x ∉ ball o (2*r)) : z x = 1 := by
    rw [mem_ball,not_lt] at i
    exact sub_eq_self.mpr (η.zero_of_le_dist (show 3*r/2 ≤ dist x o by linarith))
  refine ⟨W,fun x i => f x (ball_subset_closedBall i),?_,?_,?_,?_⟩
  · intro y j l
    rw [mem_closedBall,not_le] at j
    change (1-η y) • D l = _
    rw [η.zero_of_le_dist j.le,sub_zero,one_smul]
  · intro x i
    refine ⟨f x (closedBall_subset_closedBall (by linarith : r ≤ 2*r) i),fun j => ?_⟩
    change (1-η x) • D j = (0:E)
    rw [η.one_of_mem_closedBall i,sub_self,zero_smul]
  · intro x i
    have e := g x (fun y => i (ball_subset_ball (by linarith : 2*r ≤ 3*r) y))
    rw [mem_ball,not_lt] at i
    constructor
    · intro j
      change χ x • (V j).val x = _
      rw [χ.zero_of_le_dist i,zero_smul]
    intro j
    change z x • D j = _
    rw [e,one_smul]
  refine cutoff_bracket_bound (isCompact_closedBall o (2*r)) Sum.inl Sum.inr
    Sum.inr_injective D d h ?_ z (fun x i => by rw [g x i]; exact one_ne_zero)
    (fun x i => g x (fun y => i (ball_subset_closedBall y))) (fun _ _ => rfl)
  intro x i j
  filter_upwards [isOpen_ball.mem_nhds i] with y hy
  exact (f y (ball_subset_closedBall hy) j).symm

theorem extend_rank (V : ι → Field J E) (D : β → E)
    (d : Submodule.span ℝ (range D) = ⊤) (o : E) {r : ℝ} (p : 0 < r)
    (h : ∀ x ∈ ball o (2 * r), BracketRank V x) :
    ∃ W : ι ⊕ β → Field J E,
      (∀ x, (∀ᶠ z in 𝓝 x, ∀ i, (W (.inl i)).val z = (V i).val z) ∨
        (∀ᶠ z in 𝓝 x, ∀ j, coordinateWord W (.leaf (.inr j)) z = D j)) ∧
      (∀ x ∈ closedBall o r, (∀ i, (W (.inl i)).val x = (V i).val x) ∧
        ∀ j, (W (.inr j)).val x = 0) ∧
      (∀ x ∉ ball o (3*r), (∀ i, (W (.inl i)).val x = 0) ∧
        ∀ j, coordinateWord W (.leaf (.inr j)) x = D j) ∧
      ∃ (S : Finset (Word (ι ⊕ β))) (c : ℝ), 0 < c ∧ ∀ x, ∀ l : E →L[ℝ] ℝ,
        c * ‖l‖^2 ≤ ∑ w ∈ S, (l (coordinateWord W w x))^2 := by
  obtain ⟨W,c,d,a,b,k⟩ := extend_overlap V D d o p h
  refine ⟨W,fun x => ?_,a,b,k⟩
  by_cases i : x ∈ ball o (2*r)
  · left
    filter_upwards [isOpen_ball.mem_nhds i] with y j
    exact c y j
  right
  rw [mem_ball,not_lt] at i
  have m : x ∉ closedBall o (3*r/2) := by rw [mem_closedBall]; linarith
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds m] with y j
  exact d y j

end
end LiYau.VectorForm
