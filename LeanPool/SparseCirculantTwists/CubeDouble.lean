/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.CubeEndpoint
public import LeanPool.SparseCirculantTwists.CubeGrid

/-! # Cube Double -/

@[expose] public section

noncomputable section
namespace Twist.Slice
open Finset Lower
variable {n : ℕ} [NeZero n]

theorem two_slices {h t : ℕ} (hn : n + 1 = 4 * h)
    {s : Finset (ZMod n)} (hs : Fits s univ) (hc : 3 * n = 2 * 4 ^ s.card + 1)
    {a u b : ZMod n} (ha : a ∈ s) (hu : u * a = 1) (hb : b ∈ s) (hne : b ≠ a)
    (ht : u * b = (t : ZMod n) ∨ u * b = -(t : ZMod n)) :
    ((range h).filter fun x => t * x % n < h).card ≤ (h + 1) / 4 := by
  let I := (range h).filter fun x => t * x % n < h
  let A := I.image (fun i : ℕ => (i: ZMod n) * u)
  have hI {i : ℕ} (hi : i ∈ I) : i < h ∧ t * i % n < h := by
    simpa only [I, mem_filter, mem_range] using hi
  have hcA : A.card = I.card := card_lift hu (fun i hi => by have := hI hi; omega)
  have hsub : Fits ((s.erase a).erase b) A := by
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    obtain ⟨c, hc', hg⟩ := hs _ (mem_univ _) _ (mem_univ _) hxy
    obtain ⟨hi₁, hi₂⟩ := hI hi
    obtain ⟨hj₁, hj₂⟩ := hI hj
    rw [sub_mul, mul_assoc, mul_assoc _ u c] at hg
    have hca : c ≠ a := by
      rintro rfl
      rw [hu, mul_one, mul_one] at hg
      exact not_le_of_gt hg (close_residues hn
        (by rw [ZMod.val_natCast_of_lt (by omega)]; exact hi₁)
        (by rw [ZMod.val_natCast_of_lt (by omega)]; exact hj₁))
    have hcb : c ≠ b := by
      rintro rfl
      have hval (l : ℕ) (hl : t * l % n < h) : ((l: ZMod n) * t).val < h := by
        rw [mul_comm, ← Nat.cast_mul, ZMod.val_natCast]
        exact hl
      have hcl := close_residues hn (hval i hi₂) (hval j hj₂)
      rcases ht with e|e
      · rw [e] at hg
        exact not_le_of_gt hg hcl
      · rw [e, mul_neg, mul_neg, ← neg_sub', rho_neg] at hg
        exact not_le_of_gt hg hcl
    refine ⟨c, mem_erase.mpr ⟨hcb, mem_erase.mpr ⟨hca, hc'⟩⟩, ?_⟩
    rwa [sub_mul, mul_assoc, mul_assoc _ u c]
  have he := strict_packing hsub
  rw [hcA] at he
  have hb' : b ∈ s.erase a := mem_erase.mpr ⟨hne, hb⟩
  rw [← card_erase_add_one ha, ← card_erase_add_one hb', pow_succ, pow_succ] at hc
  change I.card ≤ _
  omega

omit [NeZero n] in
theorem four_h {h : ℕ} (hn : n + 1 = 4 * h) : 4 * (h: ZMod n) = 1 := by
  have e := congrArg (Nat.cast : ℕ → ZMod n) hn
  push_cast at e
  rw [ZMod.natCast_self, zero_add] at e
  exact e.symm

theorem safe_distance {h : ℕ} (hn : n + 1 = 4 * h) (hh : h = 171 ∨ 683 ≤ h)
    {s : Finset (ZMod n)} (hs : Fits s univ) (hc : 3 * n = 2 * 4 ^ s.card + 1)
    {a u b : ZMod n} (ha : a ∈ s) (hu : u * a = 1) (hb : b ∈ s) (hne : b ≠ a) :
    let z := ((h: ZMod n) * u) * b
    min z.val (n - z.val) + 5 ≤ h := by
  intro z
  let r := min z.val (n - z.val)
  change r + 5 ≤ h
  have hl : r < h := by
    have he : rho z ≤ 1 / 4 := point_outside hn hs hc ha hu hb hne
    rw [rho, div_le_iff₀ (by exact_mod_cast NeZero.pos n : (0 : ℝ) < n)] at he
    have hn' : 4 * (r : ℝ) ≤ (n : ℝ) := by unfold r; linarith
    have : 4 * r ≤ n := by exact_mod_cast hn'
    omega
  by_contra! hbad
  let j := h - r
  have hj : 1 ≤ j := by omega
  have hj' : j ≤ 4 := by omega
  apply not_le_of_gt (many_small hn hh hj hj')
  apply two_slices hn hs hc ha hu hb hne
  have he : z = (r: ZMod n) ∨ z = -(r: ZMod n) := by
    unfold r
    rcases le_total z.val (n - z.val) with ht|ht
    · left
      rw [min_eq_left ht, ZMod.natCast_zmod_val]
    · right
      rw [min_eq_right ht, Nat.cast_sub (ZMod.val_lt z).le, ZMod.natCast_self,
        ZMod.natCast_zmod_val, zero_sub, neg_neg]
  have he' : 4 * z = u * b := by
    unfold z
    rw [← mul_assoc, ← mul_assoc, four_h hn, one_mul]
  rw [← he', Nat.cast_sub (show 1 ≤ 4 * j by omega), Nat.cast_mul, Nat.cast_one,
    Nat.cast_ofNat, show (j: ZMod n) = (h: ZMod n) - r from Nat.cast_sub hl.le]
  rcases he with e|e
  · right
    rw [e, mul_sub, four_h hn]
    ring
  · left
    rw [e, mul_sub, four_h hn]
    ring

end Twist.Slice
