/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import LeanPool.LiYau.Rotation.Bounded
public import LeanPool.LiYau.Growth.Flag

/-! # Uniformly bounded rotations from a bounded-quotient filtration -/

@[expose] public section

open Set Filter Topology NormedSpace
namespace LiYau
noncomputable section
namespace Rotation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "Op" => E →L[ℝ] E
variable {A D S : E →L[ℝ] E} {U W : Submodule ℝ E}

theorem Split.step (h : Split A S D) (p : Preserves A W) (u : U ≤ bounded S)
    (b : ∀ v ∈ W, ∃ C : ℝ, ∀ t : ℝ, ‖U.mkQ (exp (t • A) v)‖ ≤ C) :
    W ≤ bounded S := by
  let : IsClosed (U : Set E) := U.isClosed_of_finiteDimensional
  let L := (U.liftQ (bounded S).mkQ (by rw [Submodule.ker_mkQ];exact u)).toContinuousLinearMap
  have g (m : ℕ) (v) (i : v ∈ W) (e : (D^m) v = 0) : v ∈ bounded S := by
    induction m generalizing v with
    | zero =>
      change v = 0 at e
      rw [e];exact Submodule.zero_mem _
    | succ m ih =>
      rw [pow_succ] at e
      obtain ⟨C,c⟩ := b v i
      refine h.promote (ih (D v) ((h.stable p).2 _ i) e) (C:=‖L‖*C) (fun t => ?_)
      exact (L.le_opNorm (U.mkQ (exp (t • A) v))).trans (mul_le_mul_of_nonneg_left (c t)
        (norm_nonneg _))
  obtain ⟨m,e⟩ := h.nil
  exact fun v i => g m v i (by rw [e];rfl)

open Growth
variable {X : Type*} [Group X] {F : X →* (E →L[ℝ] E)}

theorem Split.flag (h : Split A S D) (g : ∀ t : ℝ, ∃ x, exp (t • A) = F x)
    (n : ℕ) : Growth.flag F n ≤ bounded S := by
  have a (k : ℕ) : Preserves A (Growth.flag F k) := by
    intro v hv
    have d := exp_line A v 0
    rw [zero_smul,exp_zero] at d
    apply (Growth.flag F k).isClosed_of_finiteDimensional.mem_of_tendsto d.tendsto_slope_zero_right
    apply Eventually.of_forall
    intro t
    obtain ⟨x,e⟩ := g (0+t)
    obtain ⟨y,f⟩ := g 0
    rw [e,f]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (flag_stable F k x v hv)
      (flag_stable F k y v hv))
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    refine h.step (a _) ih (fun v i => ?_)
    obtain ⟨C,c⟩ := flag_bound F n i
    refine ⟨C,fun t => ?_⟩
    obtain ⟨x,e⟩ := g t
    rw [e]
    exact c x

theorem Split.uniform (h : Split A S D) (g : ∀ t : ℝ, ∃ x, exp (t • A) = F x)
    {n : ℕ} (f : Growth.flag F n = ⊤) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, ‖exp (t • S)‖ ≤ B := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨C,c⟩ := banach_steinhaus (g:=fun t : ℝ => exp (t • S))
    (fun v => show v ∈ bounded S from h.flag g n (show v ∈ Growth.flag F n by rw [f];trivial))
  exact ⟨max C 1,zero_lt_one.trans_le (le_max_right _ _),fun t => (c t).trans (le_max_left _ _)⟩

end Rotation
end
end LiYau
