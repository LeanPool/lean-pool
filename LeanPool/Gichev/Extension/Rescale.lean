/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.Gradient

/-!
# Rescaling the root equilibrium equations
-/

@[expose] public section

noncomputable section
namespace Niven
open Finset
variable {m k : ℕ} {t : ℝ} {x : Roots m}

/-- Convert a local root coordinate to its position on either side of the breakpoint. -/
def node (k : ℕ) (t : ℝ) (x : Roots m) (i : Fin m) :=
  if i.val < k then t * x i else t + (1 - t) * x i
/-- Length of the interval containing the selected block of roots. -/
def rate (k : ℕ) (t : ℝ) (i : Fin m) :=
  if i.val < k then t else 1 - t

theorem node_bounds (ht : t ∈ Set.Ioo (0 : ℝ) 1) (h : ∀ s, 0 < gaps k t x s) (i : Fin m) :
    0 < node k t x i ∧ node k t x i < 1 ∧ node k t x i ≠ t := by
  obtain ⟨hl, hr⟩ := interior h i
  have hh := ht.2
  have h0 := ht.1
  unfold node
  split
  · have hlt : t * x i < t := by nlinarith
    exact ⟨mul_pos h0 hl, hlt.trans hh, hlt.ne⟩
  · have he := mul_pos (sub_pos.mpr hh) hl
    have hu := mul_pos (sub_pos.mpr hh) (sub_pos.mpr hr)
    exact ⟨by linarith, by linarith, by linarith⟩

theorem sep_scaled (ht : t ∈ Set.Ioo (0 : ℝ) 1) (h : ∀ s, 0 < gaps k t x s)
    {i j : Fin m} (hij : i < j) :
    node k t x i < node k t x j ∧
    force k t x i j * (node k t x i - node k t x j) = rate k t i ∧
    force k t x j i * (node k t x j - node k t x i) = rate k t j := by
  have he : 0 < sep k t x i j := h (.inr (.inr (.inr (i, j))))
  have hn := not_lt.mpr hij.le
  simp only [force, dA, dB, hij, hn, ite_true, ite_false, zero_div, zero_add, add_zero]
  have hl := ht.1
  have hr := sub_pos.mpr ht.2
  by_cases ca : i.val < k
  · by_cases cb : j.val < k
    · simp only [sep, hij, ca, cb.not_ge, and_false, ite_true, ite_false, node, rate, cb] at he ⊢
      refine ⟨mul_lt_mul_of_pos_left (sub_pos.mp he) hl, ?_, ?_⟩ <;> field_simp; ring
    · simp only [sep, hij, ca, le_of_not_gt cb, and_self, ite_true, ite_false,
        node, rate, cb] at he ⊢
      refine ⟨by linarith, ?_, ?_⟩ <;> field_simp <;> ring
  · have cb : ¬ j.val < k := by omega
    simp only [sep, hij, ca, false_and, ite_true, ite_false, node, rate, cb] at he ⊢
    refine ⟨by linarith [mul_pos hr he], ?_, ?_⟩ <;> field_simp <;> ring

theorem scale_force (ht : t ∈ Set.Ioo (0 : ℝ) 1) (h : ∀ s, 0 < gaps k t x s)
    (i j : Fin m) :
    force k t x i j = rate k t i * (1 / (node k t x i - node k t x j)) := by
  rw [← mul_div_assoc, mul_one]
  rcases lt_trichotomy i j with hij|rfl|hji
  · obtain ⟨hh, e, _⟩ := sep_scaled ht h hij
    exact (eq_div_iff (sub_ne_zero.mpr hh.ne)).mpr e
  · simp [force, dA, dB]
  · obtain ⟨hh, _, e⟩ := sep_scaled ht h hji
    exact (eq_div_iff (sub_ne_zero.mpr hh.ne')).mpr e

theorem scale_boundary (ht : t ∈ Set.Ioo (0 : ℝ) 1) (h : ∀ s, 0 < gaps k t x s) (i : Fin m) :
    dL k t i / gapLow k t x i = rate k t i * (1 / node k t x i) ∧
    dM k i / gapMid k x i = rate k t i * (1 / (node k t x i - t)) ∧
    dR k t i / gapHigh k t x i = rate k t i * (1 / (node k t x i - 1)) := by
  obtain ⟨hl, hr, hne⟩ := node_bounds ht h i
  have h₁ : 0 < gapLow k t x i := h (.inl i)
  have h₂ : 0 < gapMid k x i := h (.inr (.inl i))
  have h₃ : 0 < gapHigh k t x i := h (.inr (.inr (.inl i)))
  have hn := sub_ne_zero.mpr hne
  have hn' := sub_ne_zero.mpr hr.ne
  refine ⟨?_, ?_, ?_⟩ <;> rw [← mul_div_assoc, mul_one] <;> apply (div_eq_div_iff _ _).mpr
  all_goals
    first
    | assumption
    | exact h₁.ne'
    | exact h₂.ne'
    | exact h₃.ne'
    | exact hl.ne'
    | simp only [dL, gapLow, dM, gapMid, dR, gapHigh, rate, node]; split_ifs <;> ring

theorem equilibrium {a b : ℕ} {ha : 0 < a} {hb : 0 < b} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (best : (system m k a b ha hb).Best t x) (i : Fin m) :
    (a : ℝ) / node k t x i + 1 / (node k t x i - t) + (b : ℝ) / (node k t x i - 1) +
      4 * (∑ j, 1 / (node k t x i - node k t x j)) = 0 := by
  have h : ∀ s, 0 < gaps k t x s := best.pos
  have hs := stat best i
  obtain ⟨l, u, r⟩ := scale_boundary ht h i
  rw [l, u, r] at hs
  simp only [scale_force ht h, ← mul_sum] at hs
  have hp : 0 < rate k t i := by
    unfold rate
    split
    · exact ht.1
    · exact sub_pos.mpr ht.2
  apply (mul_eq_zero.mp (show rate k t i * _ = 0 from ?_)).resolve_left hp.ne'
  linear_combination hs
end Niven
end
