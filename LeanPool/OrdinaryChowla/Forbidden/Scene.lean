/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Forbidden.Native
public import LeanPool.OrdinaryChowla.MarkedGraph.Density
public import LeanPool.OrdinaryChowla.Terminal.Bands

/-! # Absorbing all forbidden-label costs on terminal scenes -/

@[expose] public section
noncomputable section
open Filter Finset Real OAI.Erdos3
open scoped TensorProduct
namespace Chowla.Forbidden
open Direct Terminal Lift MarkedGraph Ladder Levels

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {a b B C : ℝ} {j : ℕ} {D : Scene}

private lemma long_window {A : ℕ} {T Q h : ℝ}
    (hT : 1 ≤ T) (hq : 32 * Poly.interpolation A < Q) (hh : Q ^ 5 * T ≤ h) :
    (2 * Q) ^ 4 * max 1 (Poly.interpolation A * (2 * T)) < h := by
  have hi := Poly.interpolation_ge A
  have hq' : 0 < Q := by linarith
  have ht' : 0 < T := zero_lt_one.trans_le hT
  rw [max_eq_right (one_le_mul_of_one_le_of_one_le hi (by linarith : 1 ≤ 2 * T))]
  apply lt_of_lt_of_le _ hh
  linarith only [mul_lt_mul_of_pos_right hq (show 0 < Q ^ 4 * T by positivity)]

private lemma numerical {T T' N : ℝ} (d : ℕ) (hT : 32 ≤ T)
    (hN : T ^ (3 * d + 4) ≤ N) (hT' : T ^ (3 * d + 4) ≤ T') :
    32 * (labelBound d ⌊T⌋₊ : ℝ) ≤ 1 / T * N ∧
    16 * (formBound d ⌊T⌋₊ : ℝ) * T ≤ T' ∧ 1 / T' ≤ 1 / T / 2 := by
  have ht : 0 < T := by linarith
  have ht' := (pow_pos ht _).trans_le hT'
  have h₁ : 1 ≤ T := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [one_div, inv_mul_eq_div, le_div_iff₀ ht]
    calc
      _ ≤ T * T ^ (3 * d + 2) * T := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul hT
          (labelBound_le (by linarith) (Nat.floor_le ht.le)) (by positivity) ht.le) ht.le
      _ = T ^ (3 * d + 4) := by rw [pow_add, pow_add]; ring
      _ ≤ _ := hN
  · calc
      _ ≤ T * T ^ (3 * d) * T := mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith) (formBound_le (by linarith) (Nat.floor_le ht.le))
          (by positivity) ht.le) ht.le
      _ = T ^ (3 * d + 2) := by rw [pow_add]; ring
      _ ≤ _ := (pow_le_pow_right₀ h₁ (by omega : 3 * d + 2 ≤ 3 * d + 4)).trans hT'
  · have h₂ : 2 * T ≤ T' :=
      (show 2 * T ≤ T ^ 2 by nlinarith).trans
        ((pow_le_pow_right₀ h₁ (by omega : 2 ≤ 3 * d + 4)).trans hT')
    field_simp
    linarith

/-- The dimension and the polynomial degree are fixed. All label costs,
the number of forms, and the density loss fit in one additional rate step. -/
theorem parameters (hb : 0 < b) (k d A : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ D in scenes a b B C j,
      (2 * (D.Q : ℝ)) ^ 4 * max 1 (Poly.interpolation A * (2 * rate D.x k)) < D.h ∧
      32 * (labelBound d ⌊rate D.x k⌋₊ : ℝ) ≤ 1 / rate D.x k * D.U.card ∧
      16 * (formBound d ⌊rate D.x k⌋₊ : ℝ) * rate D.x k ≤ rate D.x (k + 1) ∧
      1 / rate D.x (k + 1) ≤ 1 / rate D.x k / 2 := by
  filter_upwards [Q_five_rate hb k, (Q_tendsto hb).eventually_gt_atTop
    (32 * Poly.interpolation A), (rate_tendsto hk).eventually_ge_atTop 32,
    rate_pow_card hb k (3 * d + 4), log_rad_tendsto.eventually_ge_atTop ((3 * d + 4 : ℕ) : ℝ)]
    with D hh hq ht hn hr
  exact ⟨long_window (by linarith) hq hh,
    numerical d ht hn (rate_nat_pow hr ((Nat.cast_nonneg _).trans hr) k)⟩

theorem eventually_native (hb : 0 < b) (s d k A : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ D in scenes a b B C j, ∀ {G : Geometry s d} {ι : Type*} [Fintype ι]
      {E : Edges ι} {z : ι → ℕ} {f : ι → Word} (T : ι → Nil G),
      Graph E z f D.U D.X D.h D.Q (1 / rate D.x k) →
      (∃ χ : G.L →ₗ[ℚ] ℚ, χ ≠ 0 ∧ Subdirect.Horizontal χ ∧
        (∀ i, rationalLogHeight (χ (G.model.basis i)) ≤ log (rate D.x k)) ∧
        ∃ V : Finset ι, D.Y ≤ rate D.x (k + 1) * V.card ∧
          ∀ i ∈ V, Horizontal.Approx χ (T i) A (z i) D.h (rate D.x k)) ∨
      (∃ E' : Edges ι, E' ≤ E ∧ Graph E' z f D.U D.X D.h D.Q (1 / rate D.x (k + 1)) ∧
        Safe E' z T A D.h (rate D.x k) D.Q) := by
  filter_upwards [parameters hb k d A hk] with D hpar
  intro G ι hι E z f T hg
  have ht := rate_pos D.x k
  rcases native hg (by positivity) T ht.le hpar.1 hpar.2.1 with
    ⟨χ, hχ, V, hv, hV⟩ | ⟨E', hs, hg', he⟩
  · obtain ⟨h₁, h₂, h₃⟩ := mem_forms.mp hχ
    refine .inl ⟨χ, h₁, h₂, fun i => Subdirect.logHeight_le (h₃ i)
      (by rw [Real.exp_log ht]; exact Nat.floor_le ht.le), V, ?_, hV⟩
    change 1 / rate D.x k * D.Y < _ at hv
    rw [one_div, inv_mul_eq_div, div_lt_iff₀ ht] at hv
    exact hv.le.trans (by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right hpar.2.2.1 (by positivity))
  exact .inr ⟨E', hs, graph_mono hg' hpar.2.2.2, he⟩

end Chowla.Forbidden
