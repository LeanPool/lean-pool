/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Bounded
public import LeanPool.LiYau.Vector.LiftRank

/-! # A common neighborhood of full bracket rank -/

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

omit k [Fintype ι] in
theorem smooth_word (w : Word ι) :
    ContDiff ℝ ∞ (fun z : P × X => coordinateWord (Y z.1) w z.2) := by
  induction w with
  | leaf i => exact c i
  | bracket u w i j =>
    simp only [coordinate_bracket]
    let g (a : Word ι) := fun p => coordinateWord (Y p) a
    exact ((partial_space (f:=g w) j).clm_apply i).sub ((partial_space (f:=g u) i).clm_apply j)

omit k [Fintype ι] in
theorem open_rank : IsOpen {z : P × X | BracketRank (Y z.1) z.2} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨w,j⟩
  let G (z : P × X) i := coordinateWord (Y z.1) (w i) z.2
  have d : Continuous G := continuous_pi fun i => (smooth_word c (w i)).continuous
  have h : LinearIndependent ℝ (G z) := j
  filter_upwards [(d.tendsto z).eventually (isOpen_setOfPred_linearIndependent.mem_nhds h)]
    with y hy
  exact ⟨w,hy⟩

omit [Fintype ι] in
theorem neighborhood (b : ∀ α ∈ A, BracketRank (Y α) x) :
    ∃ r : ℝ, 0 < r ∧ ∀ α ∈ A, ∀ z ∈ ball x (2*r), BracketRank (Y α) z := by
  obtain ⟨S,T,_,o,g,h,i⟩ := generalized_tube_lemma k (isCompact_singleton (x:=x))
    (open_rank c) (by rintro ⟨α,y⟩ ⟨a,j⟩; change y = x at j; subst y; exact b α a)
  obtain ⟨r,p,m⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds (h (mem_singleton x)))
  refine ⟨r/2,by positivity,fun α a z l => i (show (α,z) ∈ S ×ˢ T from ⟨g a,m ?_⟩)⟩
  rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at l
end
end LiYau.Varying
