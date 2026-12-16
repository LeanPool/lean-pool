/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Round
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From short derivative increments to adjacent intervals

A subdivision transports one increment estimate at a time across the interval.
Compactness supplies a uniform lower bound on increments of the cutoff length.
-/

public section

open Set

namespace FPPLattice

private theorem regDouble_iterate_left (b : ℝ → ℝ) (hm : Monotone b)
    {δ C U : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    (hshort : ∀ t, |t| ≤ 7 / 4 → ∀ u, 0 < u → u ≤ U →
      b t - b (t - δ * u) ≤ C * (b (t + u) - b t)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t u : ℝ, 0 < u → u ≤ U → -(3 / 2 : ℝ) ≤ t - u →
      t + u ≤ 3 / 2 → b t - b (t - u) ≤ B * (b (t + u) - b t) := by
  obtain ⟨m, hmδ⟩ := exists_nat_gt δ⁻¹
  have hmpos : 0 < (m : ℝ) := (inv_pos.mpr hδ).trans hmδ
  have hmδ' : 1 ≤ (m : ℝ) * δ := by
    exact ((inv_eq_one_div δ ▸ hmδ.le : 1 / δ ≤ (m : ℝ)) |> (div_le_iff₀ hδ).mp)
  refine ⟨(1 + C) ^ m, one_le_pow₀ (by linarith), fun t u hu huU hlo hhi => ?_⟩
  let v := u / m
  have hv : 0 < v := div_pos hu hmpos
  have hvm : (m : ℝ) * v = u := by
    dsimp [v]
    rw [mul_div_cancel₀ _ hmpos.ne']
  have hvδ : v ≤ δ * u := by
    rw [← hvm, ← mul_assoc]
    exact le_mul_of_one_le_left hv.le (by rwa [mul_comm])
  let x (k : ℕ) := t - (k : ℝ) * v
  have hx (k : ℕ) (hk : k ≤ m) : t - u ≤ x k ∧ x k ≤ t := by
    dsimp [x]
    have hkm : (k : ℝ) ≤ m := by exact_mod_cast hk
    have := mul_le_mul_of_nonneg_right hkm hv.le
    rw [hvm] at this
    exact ⟨by linarith, sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hv.le)⟩
  have hstep (k : ℕ) (hk : k < m) :
      b (t + u) - b (x (k + 1)) ≤ (1 + C) * (b (t + u) - b (x k)) := by
    have hxk := hx k hk.le
    have habs : |x k| ≤ 7 / 4 := abs_le.mpr ⟨by linarith [hxk.1], by linarith [hxk.2]⟩
    have hnext : x k - v = x (k + 1) := by dsimp [x]; push_cast; ring
    have hleft := hm (show x k - δ * u ≤ x (k + 1) by rw [← hnext]; linarith)
    have hright := hm (show x k + u ≤ t + u by linarith [hxk.2])
    have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hright (b (x k))) hC.le
    linarith only [hshort _ habs u hu huU, hleft, hmul]
  have hiter (k : ℕ) (hk : k ≤ m) :
      b (t + u) - b (x k) ≤ (1 + C) ^ k * (b (t + u) - b t) := by
    induction k with
    | zero => simp [x]
    | succ k ih =>
      calc
        _ ≤ (1 + C) * (b (t + u) - b (x k)) :=
          hstep k (Nat.lt_of_succ_le hk)
        _ ≤ _ := by
          rw [pow_succ', mul_assoc]
          exact mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) (by linarith)
  have he : x m = t - u := by dsimp [x]; rw [hvm]
  have h := hiter m le_rfl
  rw [he] at h
  exact (sub_le_sub_right (hm (le_add_of_nonneg_right hu.le)) _).trans h

private theorem regDouble_large_left (b : ℝ → ℝ) (hc : Continuous b) (hm : StrictMono b)
    {U : ℝ} (hU : 0 < U) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t u : ℝ, U ≤ u → -(3 / 2 : ℝ) ≤ t - u →
      t + u ≤ 3 / 2 → b t - b (t - u) ≤ B * (b (t + u) - b t) := by
  let f (t : ℝ) := b (t + U) - b t
  have hf : Continuous f := (hc.comp (continuous_id.add continuous_const)).sub hc
  obtain ⟨s, _, hs⟩ := (isCompact_Icc (a := -(3 / 2 : ℝ)) (b := 3 / 2)).exists_isMinOn
    (nonempty_Icc.mpr (by norm_num)) hf.continuousOn
  have hfs : 0 < f s := sub_pos.mpr (hm (lt_add_of_pos_right _ hU))
  let D := b (3 / 2) - b (-(3 / 2))
  refine ⟨max 1 (D / f s), le_max_left _ _, fun t u hu hlo hhi => ?_⟩
  have hup : 0 < u := hU.trans_le hu
  have ht : t ∈ Icc (-(3 / 2 : ℝ)) (3 / 2) := ⟨by linarith, by linarith⟩
  have hden : f s ≤ b (t + u) - b t :=
    (hs ht).trans (sub_le_sub_right (hm.monotone (add_le_add_right hu t)) _)
  calc
    b t - b (t - u) ≤ D := sub_le_sub (hm.monotone ht.2) (hm.monotone hlo)
    _ = D / f s * f s := (div_mul_cancel₀ _ hfs.ne').symm
    _ ≤ max 1 (D / f s) * (b (t + u) - b t) :=
      mul_le_mul (le_max_right _ _) hden hfs.le (zero_le_one.trans (le_max_left _ _))

private theorem regDouble_adjacent_left (b : ℝ → ℝ) (hc : Continuous b) (hm : StrictMono b)
    {δ C U : ℝ} (hδ : 0 < δ) (hC : 0 < C) (hU : 0 < U)
    (hshort : ∀ t, |t| ≤ 7 / 4 → ∀ u, 0 < u → u ≤ U →
      b t - b (t - δ * u) ≤ C * (b (t + u) - b t)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t u : ℝ, 0 < u → -(3 / 2 : ℝ) ≤ t - u →
      t + u ≤ 3 / 2 → b t - b (t - u) ≤ B * (b (t + u) - b t) := by
  obtain ⟨K, hK, hsmall⟩ := regDouble_iterate_left b hm.monotone hδ hC hshort
  obtain ⟨L, _, hlarge⟩ := regDouble_large_left b hc hm hU
  refine ⟨max K L, hK.trans (le_max_left _ _), fun t u hu hlo hhi => ?_⟩
  have hpos := sub_nonneg.mpr (hm.monotone (le_add_of_nonneg_right hu.le : t ≤ t + u))
  rcases le_total u U with h | h
  · exact (hsmall t u hu h hlo hhi).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos)
  · exact (hlarge t u h hlo hhi).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpos)

/-- A uniform short comparison and strict increase give full adjacent comparisons on the chart. -/
theorem regDouble_adjacent_of_short (b : ℝ → ℝ) (hc : Continuous b) (hm : StrictMono b)
    {δ C U : ℝ} (hδ : 0 < δ) (hC : 0 < C) (hU : 0 < U)
    (hshort : ∀ t, |t| ≤ 7 / 4 → ∀ u, 0 < u → u ≤ U →
      b t - b (t - δ * u) ≤ C * (b (t + u) - b t) ∧
      b (t + δ * u) - b t ≤ C * (b t - b (t - u))) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t u : ℝ, 0 < u → -(3 / 2 : ℝ) ≤ t - u → t + u ≤ 3 / 2 →
      0 < b t - b (t - u) ∧ 0 < b (t + u) - b t ∧
      b t - b (t - u) ≤ B * (b (t + u) - b t) ∧
      b (t + u) - b t ≤ B * (b t - b (t - u)) := by
  let f (t : ℝ) := -b (-t)
  have hf : Continuous f := (hc.comp continuous_neg).neg
  have hfmono : StrictMono f := fun _ _ h => neg_lt_neg (hm (neg_lt_neg h))
  obtain ⟨K, hK, hleft⟩ := regDouble_adjacent_left b hc hm hδ hC hU
    (fun t ht u hu hU' => (hshort t ht u hu hU').1)
  obtain ⟨L, _, hright⟩ := regDouble_adjacent_left f hf hfmono hδ hC hU (by
    intro t ht u hu hU'
    have h := (hshort (-t) (by rwa [abs_neg]) u hu hU').2
    dsimp [f]
    rw [show -(t - δ * u) = -t + δ * u by ring,
      show -(t + u) = -t - u by ring]
    linarith only [h])
  refine ⟨max K L, hK.trans (le_max_left _ _), fun t u hu hlo hhi => ?_⟩
  have hposl := sub_pos.mpr (hm (sub_lt_self t hu))
  have hposr := sub_pos.mpr (hm (lt_add_of_pos_right t hu))
  have hrev := hright (-t) u hu (by linarith) (by linarith)
  have hr : b (t + u) - b t ≤ L * (b t - b (t - u)) := by
    simpa only [f, neg_sub, neg_add_rev, sub_neg_eq_add, add_comm, neg_neg, neg_sub_neg,
      ← sub_eq_add_neg] using hrev
  exact ⟨hposl, hposr,
    (hleft t u hu hlo hhi).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hposr.le),
    hr.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hposl.le)⟩

end FPPLattice
