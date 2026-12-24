/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import LeanPool.LiYau.PathBarrier

/-! # Endpoint coverage by compact continuation without global injectivity -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff
namespace LiYau.Horizontal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
open Metric
variable {ρ t M : ℝ} {f : ℝ → E}

variable {X : Type*} [TopologicalSpace X] [T2Space X]
variable {P : E → X} {γ : ℝ → X}

theorem segment_speed {r : ℝ} (p : r ≤ t) (m : 0 ≤ M) (c : ContinuousOn f (Icc r t))
    (d : ∀ s ∈ Ioo r t, ∃ v, HasDerivAt f v s ∧ ‖v‖ ≤ M) :
    ‖f t‖ ≤ ‖f r‖ + M*(t-r) := by
  rcases p.eq_or_lt with rfl|q
  · simp
  by_cases z : ‖f t‖ = 0
  · rw [z]; positivity
  obtain ⟨l,a,b⟩ := exists_dual_vector ℝ (f t) z
  have k (s) (i : s ∈ Ioo r t) : DifferentiableAt ℝ (l ∘ f) s ∧ deriv (l ∘ f) s ≤ M := by
    obtain ⟨v,j,u⟩ := d s i
    have e := l.hasFDerivAt.comp_hasDerivAt s j
    refine ⟨e.differentiableAt,?_⟩
    rw [e.deriv]
    exact (le_abs_self _).trans ((l.le_opNorm v).trans (by rwa [a,one_mul]))
  obtain ⟨s,i,e⟩ := exists_deriv_eq_slope (l ∘ f) q (l.continuous.comp_continuousOn c)
    (fun s i => (k s i).1.differentiableWithinAt)
  have h := (k s i).2
  rw [e,div_le_iff₀ (sub_pos.mpr q),Function.comp_apply,Function.comp_apply] at h
  have y := (le_abs_self (l (f r))).trans (l.le_opNorm _)
  rw [a,one_mul] at y
  have w : l (f t) = ‖f t‖ := b
  linarith


variable [FiniteDimensional ℝ E]

theorem continue_lift (p : 0 ≤ t) (m : 0 ≤ M) (c : ContinuousOn γ (Icc 0 t))
    (l : Continuous P) {u : E} (i : P u = γ 0) (b : ‖u‖ + M * t < ρ)
    (inv : ∀ v, ‖v‖ < ρ → ∃ Q : X → E, Q (P v) = v ∧
      ∀ᶠ x in 𝓝 (P v), P (Q x) = x ∧ ContinuousAt Q x ∧
        ∀ s ∈ Ioo 0 t, γ s = x → ∃ w, HasDerivAt (Q ∘ γ) w s ∧ ‖w‖ ≤ M) :
    ∃ v, P v = γ t ∧ ‖v‖ ≤ ‖u‖ + M*t := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let S := Icc 0 t ×ˢ closedBall (0:E) ρ
  let A := {z : ℝ × E | z ∈ S ∧ P z.2 = γ z.1 ∧ ‖z.2‖ ≤ ‖u‖ + M*z.1}
  have k : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  have a : IsCompact A := by
    let : CompactSpace S := isCompact_iff_compactSpace.mp k
    have j : Continuous (fun z : S => γ z.val.1) :=
      c.comp_continuous (continuous_subtype_val.fst) (fun z => z.property.1)
    have h : IsClosed {z : S | P z.val.2 = γ z.val.1 ∧ ‖z.val.2‖ ≤ ‖u‖ + M*z.val.1} :=
      (isClosed_eq (l.comp continuous_subtype_val.snd) j).inter
        (isClosed_le continuous_subtype_val.snd.norm (continuous_const.add
          (continuous_const.mul continuous_subtype_val.fst)))
    convert h.isCompact.image continuous_subtype_val using 1
    ext z
    exact ⟨fun hz => ⟨⟨z,hz.1⟩,hz.2,rfl⟩,by rintro ⟨w,hw,rfl⟩;exact ⟨w.property,hw⟩⟩
  have j : (0,u) ∈ A :=
    ⟨⟨⟨le_rfl,p⟩,by simp [show ‖u‖ ≤ ρ by linarith [mul_nonneg m p]]⟩,i,by simp⟩
  obtain ⟨⟨s,v⟩,⟨⟨⟨hs,st⟩,_⟩,e,hv⟩,max⟩ := a.exists_isMaxOn ⟨_,j⟩ continuous_fst.continuousOn
  change 0 ≤ s at hs
  change s ≤ t at st
  change P v = γ s at e
  change ‖v‖ ≤ ‖u‖ + M*s at hv
  rcases st.eq_or_lt with rfl|st
  · exact ⟨v,e,hv⟩
  obtain ⟨Q,hQ,R⟩ := inv v (by nlinarith)
  rw [e] at hQ R
  obtain ⟨δ,d,H⟩ := Metric.mem_nhdsWithin_iff.mp ((c s ⟨hs,st.le⟩).eventually R)
  obtain ⟨r,sr,q⟩ := exists_between (lt_min st (lt_add_of_pos_right s d))
  have y (x : ℝ) (hx : x ∈ Icc s r) : x ∈ ball s δ ∩ Icc 0 t :=
    ⟨by
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
      linarith [q.trans_le (min_le_right _ _), hx.2],
      hs.trans hx.1,hx.2.trans (q.le.trans (min_le_left _ _))⟩
  have B := segment_speed (f:=Q ∘ γ) sr.le m
    ((show ContinuousOn Q (γ '' Icc s r) by
      rintro _ ⟨x,hx,rfl⟩
      exact (H (y x hx)).2.1.continuousWithinAt).comp
      (c.mono (fun x hx => (y x hx).2)) (mapsTo_image _ _))
    (fun x hx => (H (y x (Ioo_subset_Icc_self hx))).2.2 x
      ⟨hs.trans_lt hx.1,hx.2.trans (q.trans_le (min_le_left _ _))⟩ rfl)
  rw [Function.comp_apply,Function.comp_apply,hQ] at B
  have h₀ := y r (right_mem_Icc.mpr sr.le)
  have h₁ : ‖Q (γ r)‖ ≤ ‖u‖ + M*r := by linarith
  have h₂ : (r,Q (γ r)) ∈ A :=
    ⟨⟨h₀.2,by rw [mem_closedBall,dist_zero_right];exact h₁.trans (by nlinarith [h₀.2.2])⟩,
      (H h₀).1,h₁⟩
  exact (sr.not_ge (max h₂)).elim

end
end LiYau.Horizontal
