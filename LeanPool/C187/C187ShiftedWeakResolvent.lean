/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187WeakGraphBilinear
public import Mathlib.Analysis.InnerProductSpace.Positive

/-! Positive ambient weak resolvents and the shift identity for a real form graph. -/

@[expose] public section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace C187.PassB

variable {E H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The same bounded bilinear form with an additional mass shift. -/
noncomputable def addGraphMass (B : E →L[ℝ] E →L[ℝ] ℝ) (J : E →L[ℝ] H)
    (a : ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  let mass : E →L[ℝ] E →L[ℝ] ℝ := (innerSL ℝ).bilinearComp J J
  B + a • mass

theorem addGraphMass_apply (B : E →L[ℝ] E →L[ℝ] ℝ) (J : E →L[ℝ] H)
    (a : ℝ) (x y : E) :
    addGraphMass B J a x y = B x y + a * ⟪J x, J y⟫_ℝ := rfl

theorem addGraphMass_coercive {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : IsCoercive B)
    (J : E →L[ℝ] H) {a : ℝ} (ha : 0 ≤ a) : IsCoercive (addGraphMass B J a) := by
  obtain ⟨c, hc, h⟩ := hB
  refine ⟨c, hc, fun x => ?_⟩
  rw [addGraphMass_apply]
  exact (h x).trans (le_add_of_nonneg_right (mul_nonneg ha real_inner_self_nonneg))

theorem addGraphMass_symmetric {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hB : ∀ x y, B x y = B y x) (J : E →L[ℝ] H) (a : ℝ) :
    ∀ x y, addGraphMass B J a x y = addGraphMass B J a y x := by
  intro x y
  exact (addGraphMass_apply B J a x y).trans
    ((congrArg₂ (· + ·) (hB x y)
      (congrArg (a * ·) (real_inner_comm (J y) (J x)))).trans
        (addGraphMass_apply B J a y x).symm)

theorem weakGraph_eq_of_same_pairing {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hB : IsCoercive B) {x y : E} (h : ∀ z, B x z = B y z) : x = y := by
  obtain ⟨c, hc, hco⟩ := hB
  have hz : B (x - y) (x - y) = 0 := by
    rw [map_sub B x y]
    change B x (x-y) - B y (x-y) = 0
    exact sub_eq_zero.mpr (h (x-y))
  by_contra hne
  have hp := mul_pos (mul_pos hc (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
    (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  exact (not_le_of_gt hp) ((hco (x-y)).trans_eq hz)

/-- The weak solution on the graph induces a positive ambient operator. -/
theorem weakGraph_ambient_positive {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hB : IsCoercive B) (hsym : ∀ x y, B x y = B y x)
    (J : E →L[ℝ] H) (S : H →L[ℝ] E)
    (hS : ∀ f y, B (S f) y = ⟪f, J y⟫_ℝ) :
    (J.comp S).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  constructor
  · intro f g
    change ⟪J (S f), g⟫_ℝ = ⟪f, J (S g)⟫_ℝ
    calc
      _ = ⟪g, J (S f)⟫_ℝ := real_inner_comm _ _
      _ = B (S g) (S f) := (hS g (S f)).symm
      _ = B (S f) (S g) := hsym _ _
      _ = _ := hS f (S g)
  · intro f
    change 0 ≤ ⟪J (S f), f⟫_ℝ
    obtain ⟨c, hc, h⟩ := hB
    calc
      0 ≤ c * ‖S f‖ * ‖S f‖ := by positivity
      _ ≤ B (S f) (S f) := h _
      _ = ⟪f, J (S f)⟫_ℝ := hS f _
      _ = _ := real_inner_comm _ _

/-- Resolvents of the same graph form differ by the exact mass resolvent identity. -/
theorem weakGraph_resolvent_shift {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : IsCoercive B)
    (J : E →L[ℝ] H) {a b : ℝ} (ha : 0 ≤ a) (S T : H →L[ℝ] E)
    (hS : ∀ f y, addGraphMass B J a (S f) y = ⟪f, J y⟫_ℝ)
    (hT : ∀ f y, addGraphMass B J b (T f) y = ⟪f, J y⟫_ℝ) (f : H) :
    J (T f) + (b - a) • J (S (J (T f))) = J (S f) := by
  have hE : T f = S (f - (b - a) • J (T f)) := by
    apply weakGraph_eq_of_same_pairing (addGraphMass_coercive hB J ha)
    intro y
    rw [hS, addGraphMass_apply, inner_sub_left, real_inner_smul_left]
    have h := hT f y
    rw [addGraphMass_apply] at h
    linarith only [h]
  have h := congrArg J hE
  rw [map_sub S, map_smul S, map_sub J, map_smul J] at h
  simpa only [add_comm] using (eq_add_of_sub_eq' h.symm).symm

/-- The coercivity constant bounds the ambient resolvent uniformly. -/
theorem weakGraph_resolvent_norm_le {B : E →L[ℝ] E →L[ℝ] ℝ}
    {c : ℝ} (hc : 0 < c) (hB : ∀ x, c * ‖x‖ * ‖x‖ ≤ B x x)
    (J : E →L[ℝ] H) (S : H →L[ℝ] E)
    (hS : ∀ f y, B (S f) y = ⟪f, J y⟫_ℝ) :
    ‖J.comp S‖ ≤ ‖J‖ ^ 2 / c := by
  refine (J.comp S).opNorm_le_bound (div_nonneg (sq_nonneg _) hc.le) fun f => ?_
  change ‖J (S f)‖ ≤ ‖J‖ ^ 2 / c * ‖f‖
  by_cases hz : S f = 0
  · rw [hz, map_zero, norm_zero]
    positivity
  have hpos : 0 < ‖S f‖ := norm_pos_iff.mpr hz
  have h := (hB (S f)).trans ((hS f (S f)).trans_le (real_inner_le_norm _ _))
  have hprod := h.trans (mul_le_mul_of_nonneg_left (J.le_opNorm (S f)) (norm_nonneg f))
  rw [← mul_assoc] at hprod
  have hcancel := le_of_mul_le_mul_right hprod hpos
  have hvalue : ‖S f‖ ≤ ‖f‖ * ‖J‖ / c := by
    apply (le_div_iff₀ hc).2
    simpa only [mul_comm] using hcancel
  calc
    _ ≤ ‖J‖ * ‖S f‖ := J.le_opNorm _
    _ ≤ ‖J‖ * (‖f‖ * ‖J‖ / c) := mul_le_mul_of_nonneg_left hvalue (norm_nonneg _)
    _ = _ := by ring

/-- At every nonnegative extra shift, the same coercive form has an exact
native weak solution, with a common bound on the ambient inverse. -/
theorem exists_shifted_weakGraph_resolvents [CompleteSpace E] [CompleteSpace H]
    {B : E →L[ℝ] E →L[ℝ] ℝ} {c : ℝ} (hc : 0 < c)
    (hB : ∀ x, c * ‖x‖ * ‖x‖ ≤ B x x) (hsym : ∀ x y, B x y = B y x)
    (J : E →L[ℝ] H) :
    ∀ a : ℝ, 0 ≤ a → ∃ S : H →L[ℝ] E,
      (∀ f y, addGraphMass B J a (S f) y = ⟪f, J y⟫_ℝ) ∧
      (J.comp S).IsPositive ∧ ‖J.comp S‖ ≤ ‖J‖ ^ 2 / c := by
  intro a ha
  have hco : IsCoercive (addGraphMass B J a) := addGraphMass_coercive ⟨c, hc, hB⟩ J ha
  obtain ⟨S, hS⟩ := exists_weakGraphBilin_solver hco J
  have hlow (x : E) : c * ‖x‖ * ‖x‖ ≤ addGraphMass B J a x x := by
    rw [addGraphMass_apply]
    exact (hB x).trans (le_add_of_nonneg_right (mul_nonneg ha real_inner_self_nonneg))
  exact ⟨S, hS, weakGraph_ambient_positive hco (addGraphMass_symmetric hsym J a) J S hS,
    weakGraph_resolvent_norm_le hc hlow J S hS⟩

end C187.PassB
