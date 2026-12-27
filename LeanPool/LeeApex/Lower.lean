/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Assignment
public import LeanPool.LeeApex.Centered
public import LeanPool.LeeApex.Deletion
public import LeanPool.LeeApex.Grouping
public import LeanPool.LeeApex.Parameters
public import LeanPool.LeeApex.Surjective
public import Mathlib.Algebra.Field.ZMod

/-! Simultaneous control of all triples of colours, followed by grouping. -/

@[expose] public section

noncomputable section
open Finset Module
open Thresholds Thresholds.Clean Thresholds.Colour Thresholds.Geo
namespace Apex

variable {n t q : ℕ}

open scoped Classical in
theorem good_colouring (K : Type) [Field K] [Fintype K] (hn : 3376 ≤ n)
    (hq : 27 * n ≤ (Fintype.card K) ^ 3) :
    ∃ χ : Colouring n K, n ^ 5 ≤ 200 * (clean χ).card := by
  have h6 : 6 ≤ Fintype.card K := by
    by_contra! h
    have := Nat.pow_le_pow_left (show Fintype.card K ≤ 5 by omega) 3
    omega
  obtain ⟨s⟩ := space_available (K := K) (n := n) (by omega)
  let : Finite (Space K) := Module.finite_of_finite K
  let : Fintype (Space K) := Fintype.ofFinite _
  suffices h : ∃ c, n ^ 5 ≤ 200 * (clean (tensor (samples s) c)).card from
    ⟨_, h.choose_spec⟩
  refine clean_exists (tensor (samples s)) hn hq ?_
  intro p
  have hsurj := restrict_surjective _ (independent s p.1) h6
  refine (prob_mono (bad_subset s p)).trans ?_
  rw [uniform_image _ hsurj]
  exact centered_failure K (s p.2)

open scoped Classical in
theorem field_lower {h : ℕ} (hp : q.Prime) (hn : 3376 ≤ n) (hq : 27 * n ≤ q ^ 3)
    (hh : h ≤ q) (ht : 3375 * h ^ 3 < t) :
    h * n ^ 5 ≤ 200 * q * extremal n t := by
  have : Fact q.Prime := ⟨hp⟩
  obtain ⟨χ, hχ⟩ := good_colouring (ZMod q) hn (by rwa [ZMod.card])
  have hgroup := group_bound χ (by rwa [ZMod.card] : h ≤ Fintype.card (ZMod q)) ht
  rw [ZMod.card] at hgroup
  calc
    _ ≤ h * (200 * (clean χ).card) := Nat.mul_le_mul_left _ hχ
    _ = 200 * (h * (clean χ).card) := by ring
    _ ≤ 200 * (q * extremal n t) := Nat.mul_le_mul_left _ hgroup
    _ = _ := by ring

open scoped Classical in
theorem lower (ht : 3376 ≤ t) (htn : t ≤ n) :
    (t : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (14 / 3 : ℝ) / 48000 ≤ (extremal n t : ℝ) := by
  have hn := ht.trans htn
  obtain ⟨q, hp, hq, hq'⟩ := prime_scale hn
  obtain ⟨h, _, hh, hc, hscale⟩ := palette_scale ht (by omega : t ≤ q ^ 3)
  have hb : (h : ℝ) * n ^ 5 ≤ 200 * (q : ℝ) * extremal n t :=
    by exact_mod_cast field_lower hp hn hq hh hc
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hn' (1 / 3))
  calc
    _ = (t : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ 5 / 48000 := by
      rw [div_mul_eq_mul_div, mul_assoc, ← Real.rpow_add hn',
        show (14 / 3 : ℝ) + 1 / 3 = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    _ ≤ 30 * h * (n : ℝ) ^ 5 / 48000 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hscale (by positivity))
        (by norm_num)
    _ = 30 * ((h : ℝ) * n ^ 5) / 48000 := by ring
    _ ≤ 30 * (200 * (8 * (n : ℝ) ^ (1 / 3 : ℝ)) * extremal n t) / 48000 := by
      have h := hb.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hq' (by norm_num : (0 : ℝ) ≤ 200)) (by positivity))
      gcongr
    _ = _ := by ring

end Apex
