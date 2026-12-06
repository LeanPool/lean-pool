/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Fine.Fill

/-!
# Reconstruction in fine-block comparison
-/

@[expose] public section

noncomputable section
open Finset Filter
open scoped Topology NNReal
namespace C185Fine
variable {X : Type*} [Fintype X]
variable (O : X → Prop) [DecidablePred O]

theorem mass_tends_one {s : ℕ → ℝ} {p : ℕ → X → ℝ} (hs : ∀ t, 0 < s t)
    (hs0 : Tendsto s atTop (𝓝 0)) (np : ∀ t, ∑ x, p t x = 1) {β : Rare O → ℝ≥0}
    (rates : ∀ i : Rare O, Tendsto (fun t => p t i / s t^4) atTop (𝓝 (β i : ℝ))) :
    Tendsto (fun t => mass O (p t)) atTop (𝓝 1) := by
  have ht (i : Rare O) : Tendsto (fun t => p t i) atTop (𝓝 0) := by
    have hh := (rates i).mul (hs0.pow 4)
    simpa [div_mul_cancel₀ _ (pow_ne_zero 4 (hs _).ne')] using hh
  have hh := tendsto_finsetSum univ fun i _ => ht i
  simp only [sum_const_zero] at hh
  have hsum (t) := Fintype.sum_subtype_add_sum_subtype O (p t)
  have h := (tendsto_const_nhds (x := (1:ℝ)) (f := atTop)).sub hh
  rw [sub_zero] at h
  apply h.congr'
  exact Eventually.of_forall fun t => by
    change 1-(∑ i : Rare O, p t i) = ∑ x : Ord O, p t x
    have he := hsum t; rw [np] at he; linarith

/-- Normalizing the reference within the ordinary bucket does not affect the
fourth-order little-o estimate, on an arbitrary fixed finite full alphabet. -/
theorem ordinary_hsq_vanishes {p q : ℕ → X → ℝ} {s : ℕ → ℝ}
    (hs : ∀ t, 0 < s t) (hs0 : Tendsto s atTop (𝓝 0))
    (hp : ∀ t x, 0 ≤ p t x) (hq : ∀ t x, 0 ≤ q t x)
    (hP : ∀ t, 0 < mass O (p t))
    (p1 : Tendsto (fun t => mass O (p t)) atTop (𝓝 1))
    (q1 : Tendsto (fun t => mass O (q t)) atTop (𝓝 1))
    (orders : ∀ x : Ord O, OrdinaryOrder s (fun t => p t x) (fun t => q t x)) :
    Tendsto (fun t => hsq (lifted O (p t) (q t)) (q t)/s t^4) atTop (𝓝 0) := by
  have hl := tendsto_finsetSum univ fun (x : Ord O) _ =>
    cell_cost_vanishes hs hs0 (fun t => hp t x) (fun t => hq t x) (orders x)
  simp only [sum_const_zero,← sum_div] at hl
  have hh := ((q1.div p1 (by norm_num)).sqrt).mul hl
  simp only [mul_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
  · intro t
    exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (pow_nonneg (hs t).le 4)
  · intro t
    dsimp only [Pi.div_apply]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (normalized_cost_le O (p t) (q t) (hp t) (hq t) (hP t))
      (pow_nonneg (hs t).le 4)

theorem fine_block_tv {p q : ℕ → X → ℝ} {s : ℕ → ℝ} {n : ℕ → ℕ} {A : ℝ}
    (hs : ∀ t, 0 < s t) (hs0 : Tendsto s atTop (𝓝 0))
    (hn : Tendsto (fun t => (n t : ℝ) * s t ^ 4) atTop (𝓝 A))
    (hp : ∀ t x, 0 ≤ p t x) (hq : ∀ t x, 0 ≤ q t x)
    (hP : ∀ t, 0 < mass O (p t)) (nq : ∀ t, ∑ x, q t x = 1)
    (p1 : Tendsto (fun t => mass O (p t)) atTop (𝓝 1))
    (q1 : Tendsto (fun t => mass O (q t)) atTop (𝓝 1))
    (orders : ∀ x : Ord O, OrdinaryOrder s (fun t => p t x) (fun t => q t x)) :
    Tendsto (fun t => C185Poisson.tv (word (n t) (lifted O (p t) (q t))) (word (n t) (q t)))
      atTop (𝓝 0) := by
  have hz := hn.mul (ordinary_hsq_vanishes O hs hs0 hp hq hP p1 q1 orders)
  simp only [mul_zero] at hz
  have hl : Tendsto (fun t => (n t : ℝ)*hsq (lifted O (p t) (q t)) (q t)) atTop (𝓝 0) := by
    refine hz.congr' (Eventually.of_forall fun t => ?_)
    field_simp [(hs t).ne']
  have hh := hl.sqrt
  rw [Real.sqrt_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
  · intro t; exact div_nonneg (tsum_nonneg fun _ => abs_nonneg _) (by norm_num)
  · intro t
    have hh' := lifted_law O (p t) (q t) (hp t) (hq t) (hP t) (nq t)
    exact Real.le_sqrt_of_sq_le (word_tv_sq_le (n t) _ _ hh'.1 (hq t) hh'.2 (nq t))

end C185Fine
