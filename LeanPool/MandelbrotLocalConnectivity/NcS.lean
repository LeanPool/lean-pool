/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
meta import Mathlib.Tactic.FieldSimp
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.Positivity

/-!
# The squeeze: the numbers of `AL-proof.md`, 9.1-9.4

`notes-review/AL-blueprint-C.md`, S5. Finite sums only.

`X a` is the width of the arc `a`, `g a`, `d a` are the masses of its good and of its bad leaves,
`A x` the arcs of the inner star `x`, `NB x` those between neighbours, `O` the arcs of outer
stars. `β` is `δ₁`: the bad mass is at most
`β p K + c`. `pick` finds an inner star `x` and an arc `a` of it between neighbours with good mass
at least `K / 6`, such that the bad mass of the whole star is at most `100 b β K`.
-/

public section

open Finset

namespace MLC.Nc

theorem pick {ι σ : Type*} [Fintype ι] [DecidableEq ι] {p q₁ b : ℕ} {K β c c₀ c' : ℝ}
    {X g d : ι → ℝ} {I : Finset σ} {A NB : σ → Finset ι} {O : Finset ι} {T : σ → ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q₁) (hqb : q₁ ≤ b) (hβ : 0 < β) (hβb : 100 * b * β ≤ 1 / 50)
        (hc : 0 ≤ c) (hc' : 0 ≤ c') (g0 : ∀ a, 0 ≤ g a) (d0 : ∀ a, 0 ≤ d a) (hgX : ∀ a, g a ≤ X a)
        (hX : ∀ a, X a ≤ g a + d a)
    (hm : O.card ≤ 3 * p) (hI : I.card * q₁ = p) (tot : 6 / 25 * (p * K) - c₀ ≤ ∑ a, X a)
        (bad : ∑ a, d a ≤ β * (p * K) + c) (cov : ∀ a, 0 < g a → (∃ x ∈ I, a ∈ A x) ∨ a ∈ O)
    (dis : ∀ x ∈ I, ∀ y ∈ I, ∀ a, a ∈ A x → a ∈ A y → x = y) (out : ∀ a ∈ O, g a ≤ K / 150 + c)
        (star : ∀ x ∈ I, ∑ a ∈ A x, X a ≤ q₁ * K) (hNB : ∀ x ∈ I, NB x ⊆ A x) (cNB : ∀ x ∈ I,
        (NB x).card ≤ q₁)
    (hT : ∀ x ∈ I, ∑ a ∈ A x \ NB x, g a ≤ T x) (two : ∀ x ∈ I, ∑ a ∈ A x, g a + 2 * T x ≤ ∑ a ∈ A
        x, X a + c') (hK : 100 * (c₀ + c + 3 * p * c + c / (100 * β) + c') ≤ K) (hc₀ : 0 ≤ c₀)
        (hKp : 0 < K) :
    ∃ x ∈ I, ∃ a ∈ NB x, K / 6 ≤ g a ∧ ∑ a ∈ A x, d a ≤ 100 * b * β * K ∧ ∑ a ∈ A x,
        X a ≤ ∑ a ∈ A x, g a + 100 * b * β * K := by
  classical
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hq' : (1 : ℝ) ≤ q₁ := by exact_mod_cast hq
  have hqb' : (q₁ : ℝ) ≤ b := by exact_mod_cast hqb
  set C₁ : ℝ := c₀ + c + 3 * p * c + c / (100 * β) with hC₁
  have hdiv : 0 ≤ c / (100 * β) := by positivity
  have hC0 : 0 ≤ C₁ := by positivity
  have hK0 : 0 ≤ K := hKp.le
  have hβ1 : β ≤ 1 / 100 := by nlinarith
  -- the sum over the inner stars
  have s1 : ∑ a, g a ≤ ∑ x ∈ I, ∑ a ∈ A x, g a + ∑ a ∈ O, g a := by
    rw [← sum_biUnion fun x hx y hy hxy => disjoint_left.2 fun a h1 h2 => hxy (dis x hx y hy a h1
        h2)]
    refine le_trans ?_ (sum_union_inter (s₁ := I.biUnion A) (s₂ := O) (f := g)).le
    refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg fun a _ => g0 a))
    refine (sum_subset (subset_univ _) fun a _ ha => ?_).ge
    by_contra h
    rcases cov a (lt_of_le_of_ne (g0 a) (Ne.symm h)) with ⟨x, hx, hax⟩ | hO
    · exact ha (mem_union_left _ (mem_biUnion.2 ⟨x, hx, hax⟩))
    · exact ha (mem_union_right _ hO)
  have s2 : ∑ a ∈ O, g a ≤ 3 * p * (K / 150 + c) := by
    refine (sum_le_card_nsmul _ _ _ out).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
  have s3 : ∑ x ∈ I, ∑ a ∈ A x, d a ≤ ∑ a, d a := by
    rw [← sum_biUnion fun x hx y hy hxy => disjoint_left.2 fun a h1 h2 => hxy (dis x hx y hy a h1
        h2)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => d0 a
  have s4 : ∑ a, X a ≤ ∑ a, g a + ∑ a, d a := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun a _ => hX a
  have hIp : (I.card : ℝ) * q₁ = p := by exact_mod_cast hI
  have hIne : I.Nonempty := by
    rw [← card_pos]; by_contra h; have : I.card = 0 := by omega
    rw [this, zero_mul] at hI; omega
  -- the choice of the star
  obtain ⟨x, hx, h1⟩ : ∃ x ∈ I, q₁ * (1 / 5 * K - C₁) ≤ ∑ a ∈ A x, g a - 1 / (100 * β)
      * ∑ a ∈ A x, d a := by
    by_contra! h
    have h2 := sum_lt_sum_of_nonempty hIne h
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ← mul_assoc, hIp] at h2
    have h3 : 1 / (100 * β) * ∑ x ∈ I, ∑ a ∈ A x, d a ≤ 1 / (100 * β) * (β * (p * K) + c) :=
        mul_le_mul_of_nonneg_left (s3.trans bad) (by positivity)
    have h4 : 1 / (100 * β) * (β * (p * K) + c) = p * K / 100 + c / (100 * β) := by field_simp
    have h5 : β * (p * K) ≤ 1 / 100 * (p * K) := mul_le_mul_of_nonneg_right hβ1 (by positivity)
    have h6 : C₁ ≤ p * C₁ := le_mul_of_one_le_left hC0 hp'
    rw [h4] at h3
    nlinarith
  have h2 : ∑ a ∈ A x, g a ≤ q₁ * K := (sum_le_sum fun a _ => hgX a).trans (star x hx)
  have hCK : C₁ ≤ 1 / 5 * K := by linarith
  have h3 : ∑ a ∈ A x, d a ≤ 100 * b * β * K := by
    have h4 : 0 ≤ q₁ * (1 / 5 * K - C₁) := mul_nonneg (by linarith) (by linarith)
    have h5 : 1 / (100 * β) * ∑ a ∈ A x, d a ≤ b * K := (by linarith : _ ≤ q₁ * K).trans
        (mul_le_mul_of_nonneg_right hqb' hK0)
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at h5
    linarith
  have h4 : ∑ a ∈ A x, X a ≤ ∑ a ∈ A x, g a + 100 * b * β * K := by
    refine le_trans ?_ (add_le_add le_rfl h3); rw [← sum_add_distrib]; exact sum_le_sum fun a _ =>
        hX a
  have h5 : 0 ≤ ∑ a ∈ A x, d a := sum_nonneg fun a _ => d0 a
  have h6 : 0 ≤ 1 / (100 * β) * ∑ a ∈ A x, d a := mul_nonneg (by positivity) h5
  -- the arcs between neighbours
  have h7 : q₁ * (1 / 5 * K - C₁) - (K / 100 + c') ≤ ∑ a ∈ NB x, g a := by
    have e := sum_sdiff (f := g) (hNB x hx)
    have := hT x hx
    have := two x hx
    have := mul_le_mul_of_nonneg_right hβb hK0
    linarith
  have hKC : 100 * (C₁ + c') ≤ K := hK
  obtain ⟨a, ha, h8⟩ : ∃ a ∈ NB x, K / 6 ≤ g a := by
    by_contra! h
    have h9 : ∑ a ∈ NB x, g a ≤ q₁ * (K / 6) := by
      refine (sum_le_card_nsmul _ _ _ fun a ha => (h a ha).le).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast cNB x hx) (by positivity)
    have h10 : K / 100 + c' ≤ q₁ * (K / 100 + c') := le_mul_of_one_le_left (by positivity) hq'
    have h11 : q₁ * (1 / 5 * K - C₁ - K / 100 - c' - K / 6) ≤ 0 := by nlinarith
    exact absurd h11 (not_le.2 (mul_pos (by linarith) (by linarith)))
  exact ⟨x, hx, a, ha, h8, h3, h4⟩
end MLC.Nc
