/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Monotonicity.Lemmas

/-! # A first-exit estimate for continuous paths with interior speed control -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff
namespace LiYau.Horizontal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
open Metric
variable {ρ t M : ℝ} {f : ℝ → E}

theorem path_speed (p : 0 ≤ t) (m : 0 ≤ M) (c : ContinuousOn f (Icc 0 t))
    (d : ∀ s ∈ Ioo 0 t, ∃ v, HasDerivAt f v s ∧ ‖v‖ ≤ M) :
    ‖f t‖ ≤ ‖f 0‖ + M*t := by
  rcases p.eq_or_lt with rfl|q
  · simp
  by_cases z : ‖f t‖ = 0
  · rw [z]; positivity
  obtain ⟨l,a,b⟩ := exists_dual_vector ℝ (f t) z
  have k (s) (i : s ∈ Ioo 0 t) : DifferentiableAt ℝ (l ∘ f) s ∧ deriv (l ∘ f) s ≤ M := by
    obtain ⟨v,j,u⟩ := d s i
    have e := l.hasFDerivAt.comp_hasDerivAt s j
    refine ⟨e.differentiableAt,?_⟩
    rw [e.deriv]
    exact (le_abs_self _).trans ((l.le_opNorm v).trans (by rwa [a,one_mul]))
  obtain ⟨s,i,e⟩ := exists_deriv_eq_slope (l ∘ f) q (l.continuous.comp_continuousOn c)
    (fun s i => (k s i).1.differentiableWithinAt)
  have h := (k s i).2
  rw [e,sub_zero,div_le_iff₀ q,Function.comp_apply,Function.comp_apply] at h
  have y := (le_abs_self (l (f 0))).trans (l.le_opNorm _)
  rw [a,one_mul] at y
  have w : l (f t) = ‖f t‖ := b
  linarith

theorem path_barrier (p : 0 ≤ t) (m : 0 ≤ M) (c : ContinuousOn f (Icc 0 t))
    (k : ‖f 0‖ + M * t < ρ)
    (d : ∀ s ∈ Ioo 0 t, ‖f s‖ < ρ → ∃ v, HasDerivAt f v s ∧ ‖v‖ ≤ M) :
    ‖f t‖ ≤ ‖f 0‖ + M*t := by
  suffices i : ∀ s ∈ Icc 0 t, ‖f s‖ < ρ from
    path_speed p m c (fun s j => d s j (i s (Ioo_subset_Icc_self j)))
  by_contra! h
  obtain ⟨s,j,u⟩ := h
  have b : IsCompact (Icc 0 t ∩ (fun w => ‖f w‖) ⁻¹' Ici ρ) :=
    isCompact_Icc.of_isClosed_subset (c.norm.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Ici)
      inter_subset_left
  obtain ⟨r,⟨⟨a,l⟩,q⟩,v⟩ := b.exists_isLeast ⟨s,j,u⟩
  have y := path_speed a m (c.mono (Icc_subset_Icc_right l)) (fun w i =>
    d w ⟨i.1,i.2.trans_le l⟩ (lt_of_not_ge fun z =>
      i.2.not_ge (v ⟨⟨i.1.le,i.2.le.trans l⟩,z⟩)))
  exact (show ρ ≤ ‖f r‖ from q).not_gt (y.trans_lt
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left l m)).trans_lt k))

end
end LiYau.Horizontal
