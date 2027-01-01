/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.SevenCosines.Low

/-! # Relations between roots and polynomial coefficients -/

@[expose] public section

namespace Sept
noncomputable section
open Finset
variable {K ι : Type} [Field K] [CharZero K]
variable {x y : ι → K} {a b : K}

omit [CharZero K] in
theorem pairViete (A B C u v : K) (hB : B ≠ 0) (hne : u ≠ v)
    (hu : A * u ^ 2 + B * u + C = 0) (hv : A * v ^ 2 + B * v + C = 0) :
    A ≠ 0 ∧ A * (u + v) = -B ∧ A ^ 2 * (u ^ 2 + v ^ 2) = B ^ 2 - 2 * A * C := by
  have H : A * (u + v) = -B := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination hu - hv
  refine ⟨fun h ↦ hB (by rw [h] at H; simpa using H.symm), H, ?_⟩
  linear_combination A * hu + A * hv - B * H

theorem ttgroup (hy : Function.Injective y) (a b : K) (ha : a ≠ 0)
    (f : K ≃ₐ[ℚ] K) (D : K) (hD : D ≠ 0) (s : Finset ι)
    (h : ∀ i ∈ s, (f (y i) = T (y i) ∧
       T (y i) = f a + D * ((y i - a) ^ 2 - 2 * b ^ 2)) ∨
       (f (y i) = -T (y i) ∧ T (y i) = -f a + D * ((y i - a) ^ 2 - 2 * b ^ 2))) :
    s.card ≤ 4 ∧ (s.card = 4 → a ^ 2 - 2 * b ^ 2 + 2 + D * (a ^ 2 + 2 * b ^ 2 - 2) = 0) := by
  classical
  let A := 1 - D
  let B := 2 * D * a
  let C := -D * a ^ 2 + 2 * D * b ^ 2 - 2
  have hb : B ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hD) ha
  let p (i) := f (y i) = T (y i) ∧ T (y i) = f a + D * ((y i - a) ^ 2 - 2 * b ^ 2)
  let r := s.filter p
  let t := s.filter fun i ↦ ¬p i
  have hr (i) (hi : i ∈ r) : f (y i) = T (y i) ∧ A * y i ^ 2 + B * y i + (C - f a) = 0 := by
    obtain ⟨e, g⟩ := (mem_filter.mp hi).2
    refine ⟨e, ?_⟩
    unfold A B C; unfold T at g
    linear_combination g
  have ht (i) (hi : i ∈ t) : f (y i) = -T (y i) ∧ A * y i ^ 2 + B * y i + (C + f a) = 0 := by
    obtain ⟨hi, hp⟩ := mem_filter.mp hi
    obtain ⟨e, g⟩ := (h i hi).resolve_left hp
    refine ⟨e, ?_⟩
    unfold A B C; unfold T at g
    linear_combination g
  have h1 : r.card ≤ 2 := le_of_not_gt fun H ↦
    hb (quad r hy A B (C - f a) H (fun i hi ↦ (hr i hi).2)).2.1
  have h2 : t.card ≤ 2 := le_of_not_gt fun H ↦
    hb (quad t hy A B (C + f a) H (fun i hi ↦ (ht i hi).2)).2.1
  have hc : r.card + t.card = s.card := split_card s p
  refine ⟨by omega, fun h4 ↦ ?_⟩
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (show 1 < r.card by omega)
  obtain ⟨k, hk, l, hl, hkl⟩ := one_lt_card.mp (show 1 < t.card by omega)
  obtain ⟨hne, h3, h5⟩ := pairViete A B (C - f a) _ _ hb (hy.ne hij) (hr i hi).2 (hr j hj).2
  obtain ⟨-, h6, h7⟩ := pairViete A B (C + f a) _ _ hb (hy.ne hkl) (ht k hk).2 (ht l hl).2
  have HH := congrArg f (mul_left_cancel₀ hne (h3.trans h6.symm))
  rw [map_add, map_add, (hr i hi).1, (hr j hj).1, (ht k hk).1, (ht l hl).1] at HH
  unfold T at HH
  have H : 8 * A ^ 2 = 2 * B ^ 2 - 4 * A * C := by
    linear_combination h5 + h7 - A ^ 2 * HH
  unfold A B C at H
  apply mul_left_cancel₀ (show -4 * D ≠ 0 by exact mul_ne_zero (by norm_num) hD)
  linear_combination H

theorem TTbound [Fintype ι] (L : Line x y a b) (f : K ≃ₐ[ℚ] K)
    (hx : ∀ i, x i ≠ 0 → f (x i) = T (x i) ∨ f (x i) = -T (x i))
    (hy : ∀ i, y i ≠ 0 → f (y i) = T (y i) ∨ f (y i) = -T (y i)) :
    Fintype.card ι ≤ 9 := by
  classical
  let r := univ.filter (fun i ↦ x i ≠ 0)
  let t := r.filter (fun i ↦ y i ≠ 0)
  have hr : Fintype.card ι ≤ r.card + 1 := by simpa [r] using away univ L.inj
  have ht : r.card ≤ t.card + 1 := away r L.injY
  let D := f b / b ^ 2
  have hb := L.slope
  have hd : D ≠ 0 := div_ne_zero ((map_ne_zero_iff f f.injective).mpr hb) (pow_ne_zero _ hb)
  let G (d : K) (i : ι) := (f (y i) = T (y i) ∧
       T (y i) = f a + d * ((y i - a) ^ 2 - 2 * b ^ 2)) ∨
       (f (y i) = -T (y i) ∧ T (y i) = -f a + d * ((y i - a) ^ 2 - 2 * b ^ 2))
  have hg (i) (hi : i ∈ t) : G D i ∨ G (-D) i := by
    have H : f (y i) = f a + f b * f (x i) := by rw [L.eq, map_add, map_mul]
    have hD : D * ((y i - a) ^ 2 - 2 * b ^ 2) = f b * T (x i) := by
      unfold D T; rw [L.eq]; field_simp; ring
    unfold G
    rw [neg_mul, hD]
    rcases hx i (mem_filter.mp (mem_filter.mp hi).1).2 with h|h <;>
      rcases hy i (mem_filter.mp hi).2 with h'|h' <;> grind
  have h1 := ttgroup L.injY a b L.nz f D hd (t.filter (G D)) (fun _ hi ↦ (mem_filter.mp hi).2)
  have h2 := ttgroup L.injY a b L.nz f (-D) (neg_ne_zero.mpr hd) (t.filter fun i ↦ ¬G D i)
    (fun i hi ↦ (hg i (mem_filter.mp hi).1).resolve_left (mem_filter.mp hi).2)
  have hc := split_card t (G D)
  by_contra! h
  have H1 := h1.2 (by omega)
  have H2 := h2.2 (by omega)
  have H : a ^ 2 = 0 := by
    apply mul_left_cancel₀ hd
    linear_combination (D * (H1 + H2) + H1 - H2) / 4
  exact pow_ne_zero 2 L.nz H

theorem boundNine [Fintype ι] [IsAlgClosed K] [Normal ℚ K] (L : Line x y a b)
    (w z : ι → K) (n : ℕ) (hn : 0 < n)
    (hw : ∀ i, w i ^ (4 * n) = 1) (hz : ∀ i, z i ^ (4 * n) = 1)
    (hx : ∀ i, x i = tr (w i)) (hy : ∀ i, y i = tr (z i)) :
    Fintype.card ι ≤ 9 := by
  by_cases h : 6 < Fintype.card ι
  · obtain ⟨f, e, d, he, hd⟩ := modes L h w z n hn hw hz hx hy
    cases e <;> cases d
    · exact TTbound L f he hd
    · exact HTbound L.swap f hd he
    · exact HTbound L f he hd
    · exact (HHbound L f he hd).trans (by decide)
  · omega

end
end Sept
