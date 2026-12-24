/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.SevenCosines.Pairs

/-! # Sharpness of the seven-point bound -/

@[expose] public section

namespace Sept
noncomputable section
open Finset
variable {K ι : Type} [Field K] [CharZero K]

theorem gold_elim (p x : K) (hp : p ^ 2 = p + 1) (hx : x ≠ 0) (f : K ≃ₐ[ℚ] K)
    (hf : f p = 1 - p) (hy : f x = -T x)
    (h : f (p * (x - 1)) = T (p * (x - 1)) ∨ f (p * (x - 1)) = -T (p * (x - 1))) :
    x = p := by
  rw [map_mul, map_sub, map_one, hf, hy] at h
  unfold T at h
  rcases h with h | h
  · have A : x ^ 2 - (p + 1) * x + p - 1 = 0 := by
      linear_combination -(h + (x - 1) ^ 2 * hp) / 2
    have B := congrArg f A
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_zero, hf, hy, T] at B
    have H : 2 * (p + 1) * x = 0 := by
      linear_combination B - (p ^ 2 + x ^ 2 + x * (p + 1)) * A - (p * (x - 1) + x) * hp
    have h1 : p + 1 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp H).resolve_right hx)).resolve_left (by norm_num)
    have h2 : (1 : K) = 0 := by linear_combination hp - (p - 2) * h1
    exact (one_ne_zero h2).elim
  · have h1 : 2 * x * p * (x - p) = 0 := by
      linear_combination h - ((x - 1) ^ 2 + 2 * x) * hp
    have h2 : p ≠ 0 := by intro h0; simp [h0] at hp
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (mul_ne_zero
      (mul_ne_zero (by norm_num) hx) h2))

theorem gold_bound [Fintype ι] [IsAlgClosed K] [Normal ℚ K] {x y : ι → K}
    (p : K) (hp : p ^ 2 = p + 1)
    (L : Line x y (-p) p) (h0 : ∃ i, x i = 0) (h1 : ∃ i, x i = 1)
    (w z : ι → K) (n : ℕ) (hn : 0 < n)
    (hw : ∀ i, w i ^ (4 * n) = 1) (hz : ∀ i, z i ^ (4 * n) = 1)
    (hx : ∀ i, x i = tr (w i)) (hy : ∀ i, y i = tr (z i)) :
    Fintype.card ι ≤ 7 := by
  classical
  by_contra! h
  obtain ⟨f, e, d, he, hd⟩ := modes L (by omega) w z n hn hw hz hx hy
  obtain ⟨i, hi⟩ := h0
  obtain ⟨j, hj⟩ := h1
  have hp0 := L.slope
  have hf : (f p) ^ 2 = f p + 1 := by simpa using congrArg f hp
  have hfact : (f p - p) * (f p + p - 1) = 0 := by linear_combination hf - hp
  have hY : y i = -p := by simp [L.eq, hi]
  have hT : ∀ i, x i ≠ 0 → f (x i) = T (x i) ∨ f (x i) = -T (x i) := by
    cases e
    · exact he
    · change ∀ i, f (x i) ^ 2 = H (x i) at he
      have hh := he j
      rw [hj, map_one] at hh
      norm_num [H] at hh
  have hS : ∀ i, y i ≠ 0 → f (y i) = T (y i) ∨ f (y i) = -T (y i) := by
    cases d
    · exact hd
    · change ∀ i, f (y i) ^ 2 = H (y i) at hd
      have hh := hd i
      rw [hY, map_neg, neg_sq, H, neg_sq, hp, hf] at hh
      grind
  have hfp : f p = 1 - p := by
    have hh := hS i (by rw [hY]; exact neg_ne_zero.mpr hp0)
    rw [hY, map_neg, T, neg_sq, hp] at hh
    grind
  let s := univ.filter (fun k ↦ x k ≠ 0)
  let t := s.filter (fun k ↦ y k ≠ 0)
  have hs : Fintype.card ι ≤ s.card + 1 := by simpa [s] using away univ L.inj
  have ht : s.card ≤ t.card + 1 := away s L.injY
  let P (k) := f (x k) = T (x k)
  have hP (k) (hk : k ∈ t) : f (x k) = T (x k) ∨ f (x k) = -T (x k) :=
    hT k (mem_filter.mp (mem_filter.mp hk).1).2
  have eq (k) : y k = p * (x k - 1) := by rw [L.eq]; ring
  have hneg (k) (hk : k ∈ t.filter fun k ↦ ¬P k) : x k = p := by
    obtain ⟨hk, hne⟩ := mem_filter.mp hk
    have hh := hS k (mem_filter.mp hk).2
    rw [eq] at hh
    exact gold_elim p (x k) hp (mem_filter.mp (mem_filter.mp hk).1).2 f hfp
      ((hP k hk).resolve_left hne) hh
  have hN : (t.filter fun k ↦ ¬P k).card ≤ 1 :=
    card_le_one.mpr fun k hk l hl ↦ L.inj ((hneg k hk).trans (hneg l hl).symm)
  let r := t.filter P
  let Q (k) := f (y k) = T (y k)
  have small (u : Finset ι) (D : K) (hD : D ≠ 0)
      (hu : ∀ k ∈ u, f (x k) = T (x k) ∧ f (y k) = D * T (y k)) :
      u.card ≤ 2 := by
    by_contra! H
    have hh := quad u L.inj (D * p ^ 2 - f p) (-2 * D * p ^ 2) (D * (p ^ 2 - 2) + 3 * f p) H (by
      intro k hk
      obtain ⟨h1, h2⟩ := hu k hk
      rw [eq, map_mul, map_sub, map_one, h1] at h2
      unfold T at h2
      linear_combination -h2)
    exact mul_ne_zero (mul_ne_zero (by norm_num) hD) (pow_ne_zero _ hp0) hh.2.1
  have h2 := small (r.filter Q) 1 one_ne_zero (by
    intro k hk
    rw [one_mul]
    exact ⟨(mem_filter.mp (mem_filter.mp hk).1).2, (mem_filter.mp hk).2⟩)
  have h3 := small (r.filter fun k ↦ ¬Q k) (-1) (by norm_num) (by
    intro k hk
    rw [neg_one_mul]
    obtain ⟨hk, hq⟩ := mem_filter.mp hk
    exact ⟨(mem_filter.mp hk).2, (hS k (mem_filter.mp (mem_filter.mp hk).1).2).resolve_left hq⟩)
  have h4 : r.card + (t.filter fun k ↦ ¬P k).card = t.card := split_card t P
  have h5 := split_card r Q
  omega

end
end Sept
