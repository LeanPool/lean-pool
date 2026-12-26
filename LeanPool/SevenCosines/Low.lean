/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.SevenCosines.Descent
public import Mathlib.Algebra.Polynomial.Derivative

/-! # Bounds in the low-order cases -/

@[expose] public section

namespace Sept
noncomputable section
open Finset Polynomial
variable {K ι : Type} [Field K] [CharZero K] [Fintype ι]
variable {x y : ι → K} {a b : K}

/-- The signed trace polynomial for the conjugate of a T-type coordinate. -/
def T (t : K) := t ^ 2 - 2
/-- The polynomial for the squared conjugate of an H-type coordinate. -/
def H (t : K) := t ^ 2 * (4 - t ^ 2)
/-- The relation satisfied by a common cyclotomic automorphism for the specified axis type. -/
def Mode (f : K ≃ₐ[ℚ] K) (x : ι → K) (e : Bool) :=
  if e then ∀ i, f (x i) ^ 2 = H (x i)
  else ∀ i, x i ≠ 0 → f (x i) = T (x i) ∨ f (x i) = -T (x i)

omit [Fintype ι] in
theorem lowMode {m : ℕ} (hm : 0 < m) (w : ι → K) (e : Bool)
    (hw : ∀ i, w i ^ (4 * m) = 1) (hx : ∀ i, x i = tr (w i))
    (he : ∀ i, x i ≠ 0 → w i ^ (2 * m) = sign e)
    (f : K ≃ₐ[ℚ] K) (hf : ∀ z, z ^ (4 * m) = 1 → f z = z ^ (2 + m)) :
    Mode f x e := by
  have P (i) (hi : x i ≠ 0) : f (x i) ^ 2 = if e then H (x i) else T (x i) ^ 2 := by
    have hz := four_ne hm (hw i)
    have h1 : f (x i) = tr (w i ^ (2 + m)) := by simp [hx, tr, hf _ (hw i)]
    have h2 : tr ((w i) ^ 2) = T (x i) := by
      rw [hx]; unfold T tr; field_simp; ring
    have D (u : K) (hu : u ≠ 0) : tr u ^ 2 = tr (u ^ 2) + 2 := by
      unfold tr; field_simp; ring
    have eq := he i hi
    rw [h1, D _ (pow_ne_zero _ hz), ← pow_mul, show (2 + m) * 2 = 4 + 2 * m by omega, pow_add, eq]
    have h3 := D (w i ^ 2) (pow_ne_zero 2 hz)
    rw [h2, ← pow_mul] at h3
    cases e
    · simpa [sign] using h3.symm
    · have h4 : tr (w i ^ 4 * sign true) = -tr (w i ^ 4) := by simp [tr, sign]; ring
      rw [h4]
      simp only [H, T, ite_true] at h3 ⊢
      linear_combination h3
  cases e
  · intro i hi
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (P i hi)
  · intro i
    by_cases hi : x i = 0
    · simp [hi, H]
    · exact P i hi

theorem modes [IsAlgClosed K] [Normal ℚ K] (L : Line x y a b) (h : 6 < Fintype.card ι)
    (w z : ι → K) (n : ℕ) (hn : 0 < n)
    (hw : ∀ i, w i ^ (4 * n) = 1) (hz : ∀ i, z i ^ (4 * n) = 1)
    (hx : ∀ i, x i = tr (w i)) (hy : ∀ i, y i = tr (z i)) :
    ∃ (f : K ≃ₐ[ℚ] K) (e d : Bool), Mode f x e ∧ Mode f y d := by
  obtain ⟨m, ho, h1, h2⟩ := descent L h w z n hn hw hz hx hy
  have hm := ho.pos
  obtain ⟨e, d, he, hd⟩ := get_signs L h w z m hm h1 h2 hx hy
  have hc : (2 + m).Coprime (4 * m) := by
    rw [Nat.coprime_mul_iff_right, Nat.coprime_add_self_left]
    have h3 : (2 + m).Coprime 2 := Nat.coprime_two_right.mpr (by
      obtain ⟨k, hk⟩ := ho; exact ⟨k + 1, by omega⟩)
    exact ⟨h3.mul_right h3, Nat.coprime_two_left.mpr ho⟩
  obtain ⟨f, hf⟩ := powerAuto (K := K) (by omega) hc
  exact ⟨f, e, d, lowMode hm w e h1 hx he f hf, lowMode hm z d h2 hy hd f hf⟩

/-- The quartic polynomial giving the squared H-type conjugate-coordinate expression. -/
def HHp : K[X] := X ^ 2 * (C 4 - X ^ 2)
theorem noSquare (q : K[X]) (r : K) (hr : r ≠ 0)
    (h : q ^ 2 - C r * HHp = 0) : False := by
  have h2 := congrArg (fun p : K[X] ↦ p.eval 2) h
  have h3 := congrArg (fun p : K[X] ↦ (derivative p).eval 2) h
  have h4 : q.eval 2 = 0 := by norm_num [HHp] at h2; exact h2
  norm_num [HHp, derivative_pow, derivative_mul, h4] at h3
  apply hr
  exact h3

theorem HHbound (L : Line x y a b) (f : K ≃ₐ[ℚ] K)
    (hx : ∀ i, f (x i) ^ 2 = H (x i)) (hy : ∀ i, f (y i) ^ 2 = H (y i)) :
    Fintype.card ι ≤ 8 := by
  by_contra! h
  let c := f a
  let d := f b
  let Y : K[X] := C a + C b * X
  have hc : c ≠ 0 := (map_ne_zero_iff f f.injective).mpr L.nz
  have hd : d ≠ 0 := (map_ne_zero_iff f f.injective).mpr L.slope
  apply noSquare (Y ^ 2 * (C 4 - Y ^ 2) - C c ^ 2 - C d ^ 2 * HHp)
    (4 * c ^ 2 * d ^ 2) (by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hc)) (pow_ne_zero _ hd))
  apply vanishes univ L.inj _ (d := 8) (by unfold Y HHp; compute_degree) (by simpa)
  intro i _
  simp only [Y, HHp, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X, ← L.eq i]
  unfold H at hx hy
  rw [← hx i, ← hy i, L.eq, map_add, map_mul]
  unfold c d
  ring

theorem HTbound (L : Line x y a b) (f : K ≃ₐ[ℚ] K)
    (hx : ∀ i, f (x i) ^ 2 = H (x i))
    (hy : ∀ i, y i ≠ 0 → f (y i) = T (y i) ∨ f (y i) = -T (y i)) :
    Fintype.card ι ≤ 9 := by
  classical
  let s := univ.filter (fun i ↦ y i ≠ 0)
  have hs : Fintype.card ι ≤ s.card + 1 := by simpa [s] using away univ L.injY
  let p (i) := f (y i) = T (y i)
  have hbound (t : Finset ι) (e : K) (ht : ∀ i ∈ t, f (y i) = e * T (y i)) :
      t.card ≤ 4 := by
    by_contra! h
    have hd := (map_ne_zero_iff f f.injective).mpr L.slope
    apply noSquare (C e * ((C a + C b * X) ^ 2 - C 2) - C (f a)) ((f b) ^ 2) (pow_ne_zero _ hd)
    apply vanishes t L.inj _ (by unfold HHp; compute_degree) h
    intro i hi
    simp only [HHp, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X, ← L.eq i]
    unfold T at ht
    unfold H at hx
    rw [← hx, ← ht i hi, L.eq, map_add, map_mul]
    ring
  have hp := hbound (s.filter p) 1 (by intro i hi; rw [one_mul]; exact (mem_filter.mp hi).2)
  have hn := hbound (s.filter fun i ↦ ¬p i) (-1) (by
    intro i hi
    rw [neg_one_mul]
    exact (hy i (mem_filter.mp (mem_filter.mp hi).1).2).resolve_left (mem_filter.mp hi).2)
  have h := split_card s p
  omega
end
end Sept
