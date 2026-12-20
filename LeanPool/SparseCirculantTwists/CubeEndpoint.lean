/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.CubeSlice

/-! Saturating the quarter-packing recurrence forbids a second far
coordinate at the first point outside a coordinate interval. -/

@[expose] public section

noncomputable section
namespace Twist.Slice
open Finset Lower
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem norm_val_ge {h : ℕ} (hn : n + 1 = 4 * h) (x : ZMod n) (hx : 1 / 4 < rho x) :
    h ≤ min x.val (n - x.val) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [rho, lt_div_iff₀ hn'] at hx
  have hh : (n : ℝ) < 4 * (min x.val (n - x.val): ℕ) := by linarith
  have : n < 4 * min x.val (n - x.val) := by exact_mod_cast hh
  omega

theorem close_residues {h : ℕ} (hn : n + 1 = 4 * h) {x y : ZMod n}
    (hx : x.val < h) (hy : y.val < h) : rho (x - y) ≤ 1 / 4 := by
  by_contra! hh
  rcases le_total y.val x.val with e|e
  · have := norm_val_ge hn (x - y) hh
    rw [ZMod.val_sub e] at this
    omega
  · rw [← rho_neg, neg_sub] at hh
    have := norm_val_ge hn (y - x) hh
    rw [ZMod.val_sub e] at this
    omega

omit [NeZero n] in
theorem card_lift {a u : ZMod n} (hu : u * a = 1) {I : Finset ℕ}
    (hI : ∀ i ∈ I, i < n) : (I.image (fun i : ℕ => (i: ZMod n) * u)).card = I.card := by
  apply card_image_of_injOn
  intro i hi j hj e
  have h := congrArg (· * a) e
  simp only [mul_assoc, hu, mul_one] at h
  have he := congrArg ZMod.val h
  simpa only [ZMod.val_natCast_of_lt (hI i hi), ZMod.val_natCast_of_lt (hI j hj)] using he

theorem point_outside {h : ℕ} (hn : n + 1 = 4 * h)
    {s : Finset (ZMod n)} (hs : Fits s univ) (hc : 3 * n = 2 * 4 ^ s.card + 1)
    {a u b : ZMod n} (ha : a ∈ s) (hu : u * a = 1) (hb : b ∈ s) (hne : b ≠ a) :
    rho (((h: ZMod n) * u) * b) ≤ 1 / 4 := by
  by_contra! hf
  let A := (range (h + 1)).image (fun i : ℕ => (i: ZMod n) * u)
  have hcA : A.card = h + 1 := by
    unfold A
    rw [card_lift hu (fun i hi => by have := mem_range.mp hi; omega),
      card_range]
  have hh : Fits (s.erase a) A := by
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    obtain ⟨c, hc', ht⟩ := hs _ (mem_univ _) _ (mem_univ _) hxy
    by_cases hca : c = a
    · subst c
      have hival := mem_range.mp hi
      have hjval := mem_range.mp hj
      rw [sub_mul, mul_assoc, hu, mul_one, mul_assoc, hu, mul_one] at ht
      have he : (i = h ∧ j = 0) ∨ (i = 0 ∧ j = h) := by
        rcases le_total j i with e|e
        · have hm := norm_val_ge hn _ ht
          rw [← Nat.cast_sub e, ZMod.val_natCast_of_lt (by omega)] at hm
          omega
        · rw [← rho_neg, neg_sub] at ht
          have hm := norm_val_ge hn _ ht
          rw [← Nat.cast_sub e, ZMod.val_natCast_of_lt (by omega)] at hm
          omega
      refine ⟨b, mem_erase.mpr ⟨hne, hb⟩, ?_⟩
      rcases he with ⟨rfl, rfl⟩|⟨rfl, rfl⟩
      · simpa using hf
      · simpa only [Nat.cast_zero, zero_mul, zero_sub, neg_mul, rho_neg] using hf
    exact ⟨c, mem_erase.mpr ⟨hca, hc'⟩, ht⟩
  have hsub := strict_packing hh
  rw [hcA] at hsub
  rw [← card_erase_add_one ha, pow_succ] at hc
  omega

end Twist.Slice
