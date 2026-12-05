/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Smooth bounded additive interactions -/

public section
open scoped ContDiff

namespace C187

private theorem deriv_eq_zero_of_bounded_of_deriv_const {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) {B c : ℝ} (hb : ∀ t, |f t| ≤ B)
    (hc : ∀ t, deriv f t = c) : c = 0 := by
  have ha (t : ℝ) : HasDerivAt (fun s : ℝ ↦ c * s + f 0) c t :=
    (hasDerivAt_const_mul c).add_const (f 0)
  have heq (t : ℝ) : f t = c * t + f 0 :=
    isOpen_univ.eqOn_of_deriv_eq isPreconnected_univ hf.differentiableOn
      (fun t _ ↦ (ha t).differentiableAt.differentiableWithinAt)
      (fun t _ ↦ (hc t).trans (ha t).deriv.symm)
      (Set.mem_univ 0) (by simp) (Set.mem_univ t)
  by_contra hne
  let t := (B + |f 0| + 1) / c
  have ht : c * t = B + |f 0| + 1 := by dsimp [t]; field_simp
  have hu := (le_abs_self (f t)).trans (hb t)
  rw [heq t, ht] at hu
  have hlo := neg_abs_le (f 0)
  linarith

private theorem iteratedDeriv_succ_eq_zero_of_bounded {f : ℝ → ℝ}
    (hf : ∀ n : ℕ, Differentiable ℝ (iteratedDeriv n f))
    (hb : ∀ n : ℕ, ∃ B : ℝ, ∀ t, |iteratedDeriv n f t| ≤ B)
    (n : ℕ) (hn : ∀ t, iteratedDeriv (n + 1) f t = 0) :
    ∀ t, deriv f t = 0 := by
  induction n with
  | zero => simpa using hn
  | succ n ih =>
    apply ih
    have hderiv (t : ℝ) : deriv (iteratedDeriv (n + 1) f) t = 0 := by
      rw [← iteratedDeriv_succ]
      exact hn t
    have hc (t : ℝ) := is_const_of_deriv_eq_zero (hf (n + 1)) hderiv t 0
    obtain ⟨B, hB⟩ := hb n
    have hc0 : iteratedDeriv (n + 1) f 0 = 0 :=
      deriv_eq_zero_of_bounded_of_deriv_const (hf n) hB (by
        intro t
        rw [← iteratedDeriv_succ]
        exact hc t)
    exact fun t ↦ (hc t).trans hc0

/-- The Pass B mixed derivative uses order two in the second coordinate, then order
`k` in the first coordinate. -/
@[expose]
noncomputable def passBMixedDeriv (k : ℕ) (w : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  iteratedDeriv k (fun u ↦ iteratedDeriv 2 (w u) y) x

/-- On bounded smooth slices with bounded relevant derivatives, vanishing of the Pass B
mixed derivative is equivalent to the exact fixed-axis decomposition. -/
theorem passBMixedDeriv_eq_zero_iff_additive (k : ℕ) (hk : 0 < k)
    (w : ℝ → ℝ → ℝ)
    (hy : ∀ x, ContDiff ℝ 2 (w x))
    (hx : ∀ y, ContDiff ℝ ∞ (fun u ↦ iteratedDeriv 2 (w u) y))
    (hw : ∃ B : ℝ, ∀ x y, |w x y| ≤ B)
    (hxy : ∀ y (n : ℕ), ∃ B : ℝ, ∀ x,
      |iteratedDeriv n (fun u ↦ iteratedDeriv 2 (w u) y) x| ≤ B) :
    (∀ x y, passBMixedDeriv k w x y = 0) ↔
      ∀ x y, w x y = w x 0 + w 0 y - w 0 0 := by
  constructor
  · intro hd
    have hslice (x y : ℝ) : iteratedDeriv 2 (w x) y = iteratedDeriv 2 (w 0) y := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      have hsmooth (m : ℕ) : Differentiable ℝ
          (iteratedDeriv m (fun u ↦ iteratedDeriv 2 (w u) y)) :=
        (hx y).differentiable_iteratedDeriv m (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m))
      exact is_const_of_deriv_eq_zero (by simpa using hsmooth 0)
        (iteratedDeriv_succ_eq_zero_of_bounded hsmooth (hxy y) n (fun t ↦ hd t y)) x 0
    intro x y
    let f (t : ℝ) := w x t - w 0 t
    have hf : ContDiff ℝ 2 f := (hy x).sub (hy 0)
    have hd2 (t : ℝ) : iteratedDeriv 2 f t = 0 := by
      rw [iteratedDeriv_fun_sub (hy x).contDiffAt (hy 0).contDiffAt, hslice, sub_self]
    have hfd : Differentiable ℝ (deriv f) := by
      simpa using hf.differentiable_iteratedDeriv' 1
    have hc : ∀ t, deriv f t = deriv f 0 :=
      fun t ↦ is_const_of_deriv_eq_zero hfd (by
        intro u
        simpa [iteratedDeriv_succ (n := 1)] using hd2 u) t 0
    obtain ⟨B, hB⟩ := hw
    have hfj : Differentiable ℝ f := hf.differentiable (by norm_num)
    have hc0 := deriv_eq_zero_of_bounded_of_deriv_const hfj
      (B := B + B)
      (fun t ↦ (abs_sub (w x t) (w 0 t)).trans (add_le_add (hB x t) (hB 0 t))) hc
    have h := is_const_of_deriv_eq_zero hfj (fun t ↦ (hc t).trans hc0) y 0
    dsimp [f] at h
    linarith
  · intro ha x y
    have heq (u : ℝ) : w u = fun t ↦ w 0 t + (w u 0 - w 0 0) := by
      funext t
      rw [ha u t]
      ring
    have hconst (u : ℝ) : iteratedDeriv 2 (w u) y = iteratedDeriv 2 (w 0) y := by
      conv_lhs => rw [heq u, iteratedDeriv_succ' (n := 1), deriv_add_const']
      rw [iteratedDeriv_succ' (n := 1)]
    unfold passBMixedDeriv
    simp only [hconst, iteratedDeriv_const, Nat.ne_of_gt hk, ite_false]

end C187
