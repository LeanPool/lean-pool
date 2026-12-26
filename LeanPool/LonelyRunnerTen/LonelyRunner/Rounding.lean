/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith

/-!
# T6  Rounding lemma — abstract core only

STATUS: only the inner-product core of T6 is formalised here; the instantiation with the weighted
inner product `⟨x,y⟩ = Σ x_k y_k / q_k` on `ℝⁿ`, the trace identity `Σ h_k = dim L` and the rank
bound `Σ_{k∈F} h_k ≤ rank(V|_F)` are NOT formalised (see the README for the paper proof and the
numerical sanity check `audit/t6_sanity.py`).

Setting: `E` a real inner product space, `L` a subspace, `e : E`, and `p ∈ L` with `e - p ⊥ L`
(so `p = Π e`).  Then for every `y ∈ L`:

* `⟨y, e⟩ = ⟨y, p⟩`, hence `|⟨y, e⟩| ≤ ‖y‖ ‖p‖`              (`rounding_core`)
* `⟨p, e⟩ = ‖p‖²` and `‖p‖ ≤ ‖e‖`                             (`rounding_core`, `proj_norm_le`)

How this gives T6: take `e = e_k` (so `⟨x, e_k⟩ = x_k / q_k`, `‖e_k‖² = 1/q_k`), `p = Π e_k`,
`h_k = (Π e_k)_k = q_k ⟨Π e_k, e_k⟩ = q_k ‖Π e_k‖²`.  Then `0 ≤ h_k ≤ 1` by `proj_norm_le`, and for
`y' = y - τ* v ∈ L`:  `|y'_k| = q_k |⟨y', e_k⟩| ≤ q_k ρ ‖Π e_k‖ = ρ √(q_k h_k) = ρ √c_k`.
-/

@[expose] public section

namespace LonelyRunner

open scoped RealInnerProductSpace

/-- Core of the rounding lemma. -/
theorem rounding_core {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℝ E) (e p y : E) (hp : p ∈ L)
    (hperp : ∀ z ∈ L, inner ℝ z (e - p) = 0) (hy : y ∈ L) :
    inner ℝ y e = inner ℝ y p ∧ |inner ℝ y e| ≤ ‖y‖ * ‖p‖ ∧ inner ℝ p e = ‖p‖ ^ 2 := by
  have h1 : inner ℝ y e = inner ℝ y p := by
    have h := hperp y hy
    rw [inner_sub_right] at h
    linarith
  refine ⟨h1, ?_, ?_⟩
  · rw [h1]
    exact abs_real_inner_le_norm y p
  · have h := hperp p hp
    rw [inner_sub_right] at h
    have h2 : inner ℝ p p = ‖p‖ ^ 2 := real_inner_self_eq_norm_sq p
    linarith

/-- The projection does not increase the norm: `‖Π e‖ ≤ ‖e‖`. -/
theorem proj_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℝ E) (e p : E) (hp : p ∈ L) (hperp : ∀ z ∈ L, inner ℝ z (e - p) = 0) :
    ‖p‖ ≤ ‖e‖ := by
  have hpe : inner ℝ p e = ‖p‖ ^ 2 := (rounding_core L e p p hp hperp hp).2.2
  have h3 : ‖p‖ ^ 2 ≤ ‖p‖ * ‖e‖ := by
    rw [← hpe]
    exact real_inner_le_norm p e
  by_contra hlt
  push Not at hlt
  have hp0 : 0 < ‖p‖ := lt_of_le_of_lt (norm_nonneg e) hlt
  have h4 : ‖p‖ * ‖e‖ < ‖p‖ * ‖p‖ := mul_lt_mul_of_pos_left hlt hp0
  nlinarith [h3, h4]

end LonelyRunner
