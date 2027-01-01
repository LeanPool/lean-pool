/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Neighborhood

/-! # Simultaneous cutoff and addition of a constant exterior frame -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff Manifold
namespace LiYau.Varying
noncomputable section
open VectorForm VectorForm.Parabolic
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Y : P → ι → LiYau.VectorForm.Field 𝓘(ℝ, X) X} {A : Set P}
local notation "D" => ℝ × X

local notation "J" => 𝓘(ℝ,X)
variable [Fintype ι] {x : X} {U : Set X} {r a t : ℝ}
variable (k : IsCompact A) (c : ∀ i, ContDiff ℝ ∞ (fun z : P × X => ((Y z.1 i).val z.2 : X)))

include k c

omit [Fintype ι] in
theorem extension (b : ∀ α ∈ A, BracketRank (Y α) x) :
    ∃ (W : P → ι ⊕ Fin (Module.finrank ℝ X) → VectorForm.Field J X) (r : ℝ), 0 < r ∧
      (∀ i, ContDiff ℝ ∞ (fun z : P × X => ((W z.1 i).val z.2 : X))) ∧
      (∀ α ∈ A, BoundedSystem (W α)) ∧ (∀ α ∈ A, ∀ y, BracketRank (W α) y) ∧
      ∀ α, Agrees (Y α) (W α) (ball x r) := by
  obtain ⟨r,p,q⟩ := neighborhood k c b
  let F := Module.finBasis ℝ X
  let χ : ContDiffBump x := ⟨2*r,3*r,by positivity,by linarith⟩
  let η : ContDiffBump x := ⟨r,2*r,p,by linarith⟩
  let z : X → ℝ := fun y => 1 - η y
  have cz : ContDiff ℝ ∞ z := contDiff_const.sub η.contDiff
  let W (α : P) : ι ⊕ Fin (Module.finrank ℝ X) → VectorForm.Field J X := Sum.elim
    (fun i => ⟨fun y => χ y • (Y α i).val y,χ.contDiff.contMDiff.smul_section (Y α i).property⟩)
    (fun j => ⟨fun y => z y • F j,contMDiff_vectorSpace_iff_contDiff.mpr
      (cz.smul contDiff_const)⟩)
  have f (α : P) (y) (i : y ∈ ball x (2*r)) (j : ι) :
      (W α (.inl j)).val y = (Y α j).val y := by
    change χ y • (Y α j).val y = _
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall i),one_smul]
  have g (y) (i : y ∉ ball x (2*r)) : z y = 1 := by
    rw [mem_ball,not_lt] at i
    exact sub_eq_self.mpr (η.zero_of_le_dist i)
  refine ⟨W,r,p,?_,?_,?_,?_⟩
  · rintro (i|j)
    · exact (χ.contDiff.comp contDiff_snd).smul (c i)
    exact (cz.comp contDiff_snd).smul (contDiff_const (c:=F j))
  · intro α _ i n
    have d : ContDiff ℝ ∞ (coordinateWord (W α) (.leaf i)) :=
      contMDiff_vectorSpace_iff_contDiff.mp (W α i).property
    apply bounded_derivatives_of_constant_off d (isCompact_closedBall x (3*r))
      (Sum.elim (fun _ => 0) F i) _ n
    intro y l
    rw [mem_closedBall,not_le] at l
    cases i with
    | inl i =>
      change χ y • ((Y α i).val y : X) = 0
      rw [χ.zero_of_le_dist l.le,zero_smul]
    | inr j =>
      change z y • F j = F j
      rw [g y (by rw [mem_ball]; linarith),one_smul]
  · intro α a y
    by_cases h : y ∈ ball x (2*r)
    · refine (q α a y h).locality Sum.inl (fun j => ?_)
      filter_upwards [isOpen_ball.mem_nhds h] with u hu
      exact (f α u hu j).symm
    exact rank_of_scaled_frame Sum.inr F F.span_eq (show z y ≠ 0 by rw [g y h]; simp)
      (fun _ => rfl)
  intro α y i
  refine ⟨f α y (ball_subset_ball (by linarith : r ≤ 2*r) i),fun j => ?_⟩
  change (1-η y) • F j = (0:X)
  rw [η.one_of_mem_closedBall (ball_subset_closedBall i),sub_self,zero_smul]
end
end LiYau.Varying
