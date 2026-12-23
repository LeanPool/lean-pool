/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import Mathlib.Algebra.CharP.Basic
public import LeanPool.SevenCosines.Bounds
public import Mathlib.Tactic.ClearExcept

/-! # The case of two H-type axes -/

@[expose] public section

namespace Sept.Binary
noncomputable section
open Polynomial
variable {E ι : Type} [Field E] [CharP E 2]

/-- The residue of the second Frobenius difference in normalized coordinates. -/
def D (r k p x g : E) := p * x ^ 4 + k ^ 2 * g ^ 2 + k * x ^ 2 * g + r * g

/-- The first- and second-difference constraints for normalized coordinates summing to one. -/
structure Normalized (u k l p q r s g h R S : E) : Prop where
  first : g + h = k * u ^ 2 + l * (1 + u) ^ 2 + u
  second : D R k p u g + D S l q (1 + u) h + (1 + u) * (k * u ^ 2 + g) = 0

/-- The polynomial expression for the sum of the two first-difference correction terms. -/
def P (u k l : E) := k * u ^ 2 + l * (1 + u) ^ 2 + u
/-- The right-hand side of the quadratic equation after eliminating one H-axis correction. -/
def G (u k l r s : E) := P u k l ^ 2 + (1 + u) ^ 2 * P u k l + r * u ^ 2 + s * (1 + u) ^ 2
/-- The sum of the two Artin–Schreier values of the normalized parameters. -/
def t (k l : E) := k ^ 2 + k + l ^ 2 + l

theorem eliminate {u k l r s g h : E} (h1 : g + h = P u k l)
    (hg : g ^ 2 = u ^ 2 * (g + r)) (hh : h ^ 2 = (1 + u) ^ 2 * (h + s)) : g = G u k l r s := by
  unfold G
  rw [← h1]
  linear_combination (norm := (clear * -; grind only)) hg + hh

omit [CharP E 2] in
theorem six (s : Finset ι) {x : ι → E} (hx : Function.Injective x) (a b c d e f g : E)
    (ha : a ≠ 0)
    (h : ∀ i ∈ s,
      a * x i ^ 6 + b * x i ^ 5 + c * x i ^ 4 + d * x i ^ 3 + e * x i ^ 2 + f * x i + g = 0) :
    s.card ≤ 6 := by
  by_contra! h7
  have H := vanishes s hx
    (C a * X ^ 6 + C b * X ^ 5 + C c * X ^ 4 + C d * X ^ 3 + C e * X ^ 2 + C f * X + C g)
    (by compute_degree) h7 (by simpa using h)
  apply ha
  simpa [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] using
    congrArg (fun p : E[X] ↦ p.coeff 6) H

theorem hh_bound (I : Finset ι) {x : ι → E} (hx : Function.Injective x)
    (k l p q r s : E)
    (H : ∀ i ∈ I, ∃ g h, Normalized (x i) k l p q r s g h r s ∧
       g ^ 2 = (x i) ^ 2 * (g + r) ∧ h ^ 2 = (1 + x i) ^ 2 * (h + s)) : I.card ≤ 6 := by
  by_cases ht : t k l = 0
  · apply six I hx 1 1 (k ^ 2 + k + r ^ 2 + r + s ^ 2 + s) 1 (l ^ 2 + l + r + s + 1) 0 (l ^ 4 +
    l ^ 2 + s ^ 2) one_ne_zero
    intro i hi
    obtain ⟨g, h, h0, h1, h2⟩ := H i hi
    have hg := eliminate (u := x i) (k := k) (l := l) h0.first h1 h2
    have h3 : g = G (x i) k l r s + t k l * (x i) ^ 4 := by simp [← hg, ht]
    rw [h3] at h1
    clear * - h1
    unfold G P t at h1
    linear_combination (norm := (clear * -; grind only)) h1
  · apply six I hx (t k l ^ 2) 0 (k ^ 3 + k ^ 2 * l ^ 2 + k ^ 2 * l + k ^ 2 + k * l ^ 2 + k *
    l + l ^ 4 + l ^ 3 + p + q + 1) (t k l)
      (k ^ 2 * l ^ 2 + k ^ 2 * l + k ^ 2 * r + k ^ 2 * s + k * l ^ 2 + k * l + k * r + k *
        s + l ^ 4 + l ^ 2 * r + l ^ 2 * s + l * r + l * s + l + r ^ 2 + s ^ 2)
      (l ^ 2 + l + r + s + 1) (l ^ 4 + l ^ 3 + l ^ 2 * r + l ^ 2 * s + l ^ 2 + l * r + l *
        s + l + q + r * s + s ^ 2 + s) (pow_ne_zero _ ht)
    intro i hi
    obtain ⟨g, h, h0, h1, h2⟩ := H i hi
    have hg := eliminate (u := x i) (k := k) (l := l) h0.first h1 h2
    have hh : h = G (x i) k l r s + P (x i) k l := by
      rw [← hg, show P (x i) k l = g + h from h0.first.symm]
      grind only
    have H3 := h0.second
    unfold D at H3
    rw [h1, h2, hg, hh] at H3
    clear * - H3
    unfold G P at H3
    unfold t
    linear_combination (norm := (clear * -; grind only)) H3
end
end Sept.Binary
