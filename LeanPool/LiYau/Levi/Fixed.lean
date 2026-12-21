/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Tactic.Monotonicity.Lemmas

/-! # Fixed points of compact families of linear maps on closed convex sets -/

@[expose] public section

open Set Filter Topology NormedSpace
namespace LiYau.Levi
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
local notation "Op" => E →L[ℝ] E

open Metric
theorem strict_middle {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    {x y : D} {r : ℝ} (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) (h : x ≠ y) :
    ‖(1/2:ℝ) • (x+y)‖ < r := by
  by_cases e : ‖x‖ = ‖y‖
  · exact ((norm_midpoint_lt_iff e).mpr h).trans_le a
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  rcases lt_or_gt_of_ne e with l|l <;> linarith [norm_add_le x y]

theorem fixed {S : Set (E →L[ℝ] E)} (s : IsCompact S) (i : 1 ∈ S)
    (m : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (j : ∀ a ∈ S, Function.Injective a)
    {D : Set E} (d : IsClosed D) (c : Convex ℝ D) (p : D.Nonempty)
    (k : ∀ a ∈ S, MapsTo a D D) :
    ∃ x ∈ D, ∀ a ∈ S, a x = x := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let T : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let f (x : E) (a : Op) := ‖T (a x)‖
  let R (x : E) := sSup (f x '' S)
  have g : Continuous R := s.continuous_sSup (f:=f) (by unfold f;fun_prop)
  have b (x) (a) (h : a ∈ S) : f x a ≤ R x := le_csSup
    (s.image (show Continuous (f x) by unfold f;fun_prop)).bddAbove (mem_image_of_mem _ h)
  obtain ⟨y,hy⟩ := p
  let B := closedBall (0:E) (‖T.symm.toContinuousLinearMap‖ * R y)
  have l (x : E) (h : R x ≤ R y) : x ∈ B := by
    unfold B
    rw [Metric.mem_closedBall,dist_zero_right]
    calc
      _ = ‖T.symm (T x)‖ := by rw [T.symm_apply_apply]
      _ ≤ ‖T.symm.toContinuousLinearMap‖ * ‖T x‖ := T.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_left ((b x 1 i).trans h) (norm_nonneg _)
  obtain ⟨x,⟨hx,hx'⟩,q⟩ := ((isCompact_closedBall _ _).inter_right d).exists_isMinOn
    (show (B ∩ D).Nonempty from ⟨y,l y le_rfl,hy⟩) g.continuousOn
  have t : R x ≤ R y := q ⟨l y le_rfl,hy⟩
  refine ⟨x,hx',fun a ha => ?_⟩
  by_contra n
  let z := (1/2:ℝ) • (a x + x)
  obtain ⟨u,hu,e⟩ := s.exists_sSup_image_eq ⟨1,i⟩
    (show Continuous (f z) by unfold f;fun_prop).continuousOn
  have v : R z < R x := by
    unfold R
    rw [e]
    unfold f z
    rw [map_smul,map_add,map_smul,map_add]
    exact strict_middle (b x (u*a) (m u hu a ha)) (b x u hu)
      (fun h => n (j u hu (T.injective h)))
  have o : z ∈ D := by
    unfold z
    rw [smul_add]
    exact c (k a ha hx') hx' (by norm_num) (by norm_num) (by norm_num)
  exact v.not_ge (q ⟨l z (v.le.trans t),o⟩)

end
end LiYau.Levi
