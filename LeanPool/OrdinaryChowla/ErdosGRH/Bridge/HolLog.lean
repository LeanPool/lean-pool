/-
Copyright (c) 2026 Rahil Banthia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rahil Banthia
-/
/-
Adapted from anotb/grh-bridge-lean, revision ab0e8163e21bc233c03754a61094256d8d1bb962.
Modified for the Lean module system and Lean Pool’s Dirichlet nonvanishing statement.
-/

module

public import LeanPool.OrdinaryChowla.ErdosGRH.Bridge.Defs
public import Mathlib.Analysis.Complex.HasPrimitives

/-!
# A holomorphic logarithm on a disc where `f ≠ 0`

`logDeriv f = f'/f` is holomorphic on the ball, so it has a primitive there (Morera on a disc,
Mathlib `DifferentiableOn.isExactOn_ball`); `f · exp(-g)` has zero derivative, hence is constant on
the (preconnected) ball. Pure complex analysis: no L-functions.
-/

@[expose] public noncomputable section

open Complex

namespace ErdosGRH

/-- A holomorphic logarithm of a nonvanishing holomorphic function on a disc, normalised at the
centre. If `R ≤ 0` the ball is empty and `g = 0` works. -/
theorem exists_log_of_ne_zero_on_ball {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball c R)) (hf0 : ∀ z ∈ Metric.ball c R, f z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball c R) ∧ g c = 0 ∧
      ∀ z ∈ Metric.ball c R, f z = f c * Complex.exp (g z) ∧ deriv g z = logDeriv f z := by
  rcases le_or_gt R 0 with hR | hR
  · refine ⟨0, ?_, rfl, ?_⟩
    · rw [Metric.ball_eq_empty.2 hR]
      exact differentiableOn_empty
    · intro z hz
      rw [Metric.ball_eq_empty.2 hR] at hz
      exact absurd hz (Set.notMem_empty z)
  set U := Metric.ball c R with hU_def
  have hU : IsOpen U := Metric.isOpen_ball
  have hcU : c ∈ U := Metric.mem_ball_self hR
  have hLD : DifferentiableOn ℂ (logDeriv f) U := by
    have hd : DifferentiableOn ℂ (deriv f) U := hf.deriv hU
    have h2 : DifferentiableOn ℂ (fun z ↦ deriv f z / f z) U := hd.div hf hf0
    exact h2.congr (fun z _ ↦ logDeriv_apply f z)
  obtain ⟨g, hgc, hg⟩ := hLD.isExactOn_ball.with_val_at c 0
  have hgd : DifferentiableOn ℂ g U :=
    fun z hz ↦ (hg z hz).differentiableAt.differentiableWithinAt
  have hFd : DifferentiableOn ℂ (fun z ↦ f z * Complex.exp (-g z)) U :=
    hf.mul hgd.neg.cexp
  have hF' : U.EqOn (deriv (fun z ↦ f z * Complex.exp (-g z))) 0 := by
    intro z hz
    have hfz : HasDerivAt f (deriv f z) z :=
      (hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt
    have hgz := hg z hz
    have hprod : HasDerivAt (fun y ↦ f y * Complex.exp (-g y))
        (deriv f z * Complex.exp (-g z) + f z * (Complex.exp (-g z) * -logDeriv f z)) z :=
      hfz.mul hgz.neg.cexp
    rw [hprod.deriv, logDeriv_apply, Pi.zero_apply]
    field_simp [hf0 z hz]
    ring
  have hconst : ∀ z ∈ U, f z * Complex.exp (-g z) = f c * Complex.exp (-g c) := fun z hz ↦
    hU.is_const_of_deriv_eq_zero (convex_ball c R).isPreconnected hFd hF' hz hcU
  refine ⟨g, hgd, hgc, fun z hz ↦ ⟨?_, (hg z hz).deriv⟩⟩
  have h := hconst z hz
  rw [hgc, neg_zero, Complex.exp_zero, mul_one] at h
  calc f z = f z * Complex.exp (-g z) * Complex.exp (g z) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = f c * Complex.exp (g z) := by rw [h]

end ErdosGRH
