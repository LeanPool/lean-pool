/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.Detector
public import Mathlib.Algebra.Group.AddChar

/-! # Walsh -/

@[expose] public section
namespace U1
open Finset
variable {G I H : Type*} [AddCommGroup G] [Fintype G] [Fintype I] [DecidableEq I] [Fintype H]

omit [DecidableEq I] in
/-- Uniform latent finite phase. Total character zero means trivial, not zero-valued. -/
theorem mark_orthogonal (center : AddChar G ℝ) (label : I → AddChar G ℝ) :
    (∑ g, center g * (∏ i, label i g)) =
      if center + ∑ i, label i = 0 then (Fintype.card G : ℝ) else 0 :=
  by
  simp_rw [← AddChar.sum_apply, ← AddChar.add_apply]
  exact AddChar.sum_eq_ite _

/-- The actual raw marked moment. Site and target corrections may be arbitrary
functions of ONE common thermal state. Only the Haar, thermal and detector blocks factor. -/
noncomputable def markedMoment (center : AddChar G ℝ) (label : I → AddChar G ℝ) (μ h₀ : H → ℝ)
    (h : H → I → ℝ) (δ : ℝ) :=
  (∑ τ,
      ∑ g,
        ∑ e : I → Bool,
          μ τ * (∏ i, bsc δ (e i)) * (center g * h₀ τ) *
            (∏ i, (label i g * h τ i * sign (e i)))) /
    Fintype.card G

theorem marked_formula (center : AddChar G ℝ) (label : I → AddChar G ℝ) (μ h₀ : H → ℝ)
    (h : H → I → ℝ) (δ : ℝ) :
    markedMoment center label μ h₀ h δ =
      if center + ∑ i, label i = 0 then
        δ ^ (Fintype.card I) * (∑ τ, μ τ * h₀ τ * (∏ i, h τ i))
      else 0 :=
  by
  classical
  unfold markedMoment
  have row (τ : H) (g : G) :
    (∑ e : I → Bool,
        μ τ * (∏ i, bsc δ (e i)) * (center g * h₀ τ) *
          (∏ i, (label i g * h τ i * sign (e i)))) =
      (μ τ * h₀ τ * (∏ i, h τ i)) * (center g * (∏ i, label i g)) * δ ^ (Fintype.card I) :=
    by
    rw [← detector_monomial I δ, mul_sum]
    apply sum_congr rfl
    intro e _
    simp only [prod_mul_distrib]; ring
  simp_rw [row, ← sum_mul, ← mul_sum, mark_orthogonal]
  split_ifs with hm
  · rw [← sum_mul]
    have ne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [div_eq_iff ne]; ring
  · simp
end U1
