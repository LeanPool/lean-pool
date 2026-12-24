/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.SevenCosines.Signs
public import LeanPool.SevenCosines.Bounds

/-! # Descent to cyclotomic fields of odd conductor -/

@[expose] public section

namespace Sept
noncomputable section
open Finset
variable {K ι : Type} [Field K] [CharZero K] [Fintype ι]
variable {x y : ι → K} {a b : K}

theorem four_ne {z : K} {n : ℕ} (hn : 0 < n) (hz : z ^ (4 * n) = 1) : z ≠ 0 := by
  rintro rfl
  simp [zero_pow (show 4 * n ≠ 0 by omega)] at hz

theorem root_sq {z : K} {n : ℕ} {e : Bool} (hz : z ≠ 0) (h : z ^ (2 * n) = sign e) :
    tr (z ^ (1 + n)) ^ 2 = if e then 4 - tr z ^ 2 else tr z ^ 2 := by
  have H (w : K) (hw : w ≠ 0) : tr w ^ 2 = tr (w ^ 2) + 2 := by
    unfold tr
    field_simp
    ring
  rw [H _ (pow_ne_zero _ hz), H z hz, ← pow_mul,
      show (1 + n) * 2 = 2 + 2 * n by omega, pow_add, h]
  cases e <;> simp [sign, tr]; ring

theorem highBound (L : Line x y a b) (h : 6 < Fintype.card ι)
    (f : K ≃ₐ[ℚ] K) (d : Bool)
    (hx : ∀ i, x i ≠ 0 → f (x i) ^ 2 = 4 - x i ^ 2)
    (hy : ∀ i, y i ≠ 0 → f (y i) ^ 2 = if d then 4 - y i ^ 2 else y i ^ 2) : False := by
  classical
  let s := univ.filter (fun i ↦ x i ≠ 0)
  let t := s.filter (fun i ↦ y i ≠ 0)
  have hs : Fintype.card ι ≤ s.card + 1 := by simpa [s] using away univ L.inj
  have ht : s.card ≤ t.card + 1 := away s L.injY
  have hf := complement t L.inj a b (f a) (f b) ((map_ne_zero_iff f f.injective).mpr L.nz)
    ((map_ne_zero_iff f f.injective).mpr L.slope)
    (f ∘ x) (f ∘ y) (if d then 4 else 0) (sign d)
    (fun i hi ↦ hx i (mem_filter.mp (mem_filter.mp hi).1).2)
    (by
      intro i hi
      simp only [Function.comp_apply, hy i (mem_filter.mp hi).2, ← L.eq i]
      cases d <;> simp [sign]; ring)
    (by intro i _; simp [L.eq])
  omega

theorem cop_two {m : ℕ} (h : Even m) : (1 + m).Coprime (2 * m) := by
  rw [Nat.coprime_mul_iff_right, Nat.coprime_add_self_left, Nat.coprime_two_right]
  exact ⟨by obtain ⟨k, hk⟩ := h; exact ⟨k, by omega⟩, Nat.coprime_one_left _⟩

variable [IsAlgClosed K] [Normal ℚ K]

theorem get_signs (L : Line x y a b) (h : 6 < Fintype.card ι)
    (w z : ι → K) (n : ℕ) (hn : 0 < n)
    (hw : ∀ i, w i ^ (4 * n) = 1) (hz : ∀ i, z i ^ (4 * n) = 1)
    (hx : ∀ i, x i = tr (w i)) (hy : ∀ i, y i = tr (z i)) :
    ∃ e d : Bool, (∀ i, x i ≠ 0 → w i ^ (2 * n) = sign e) ∧
                  (∀ i, y i ≠ 0 → z i ^ (2 * n) = sign d) := by
  obtain ⟨f, hf⟩ := powerAuto (K := K) (N := 4 * n) (j := 1 + 2 * n) (by omega)
    (by rw [show 4 * n = 2 * (2 * n) by omega]; exact cop_two (even_two_mul n))
  choose u hu using fun i ↦ root_sign (hw i)
  choose v hv using fun i ↦ root_sign (hz i)
  have H (t : K) (a : Bool) (ht : t ^ (4 * n) = 1) (ha : t ^ (2 * n) = sign a) :
      f (tr t) = sign a * tr t := by
    rw [← root_pow ha]
    simp [tr, hf t ht]
  obtain ⟨e, d, he, hd⟩ := uniform L (by omega) f u v
    (fun i ↦ by rw [hx]; exact H _ _ (hw i) (hu i))
    (fun i ↦ by rw [hy]; exact H _ _ (hz i) (hv i))
  exact ⟨e, d, fun i hi ↦ (hu i).trans (congrArg sign (he i hi)),
    fun i hi ↦ (hv i).trans (congrArg sign (hd i hi))⟩

omit [CharZero K] [IsAlgClosed K] [Normal ℚ K] in
theorem zero_pow {t : K} (ht : t ≠ 0) (h : tr t = 0) (k : ℕ) : t ^ (4 * k) = 1 := by
  have h2 : t ^ 2 = -1 := by
    unfold tr at h
    field_simp at h
    linear_combination h
  rw [pow_mul, show t ^ 4 = (t ^ 2) ^ 2 by ring, h2]
  simp

theorem descent (L : Line x y a b) (h : 6 < Fintype.card ι)
    (w z : ι → K) (n : ℕ) (hn : 0 < n)
    (hw : ∀ i, w i ^ (4 * n) = 1) (hz : ∀ i, z i ^ (4 * n) = 1)
    (hx : ∀ i, x i = tr (w i)) (hy : ∀ i, y i = tr (z i)) :
    ∃ m : ℕ, Odd m ∧ (∀ i, w i ^ (4 * m) = 1) ∧ (∀ i, z i ^ (4 * m) = 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ho
    · obtain ⟨e, d, he, hd⟩ := get_signs L h w z _ hn hw hz hx hy
      obtain ⟨f, hf⟩ := powerAuto (K := K) (N := 4 * (k + k)) (j := 1 + (k + k)) (by omega)
        (by
          rw [show 4 * (k + k) = 2 * (2 * (k + k)) by omega, Nat.coprime_mul_iff_right]
          have c := cop_two (show Even (k + k) from ⟨k, rfl⟩)
          exact ⟨(Nat.coprime_mul_iff_right.mp c).1, c⟩)
      have H (t : K) (a : Bool) (ht : t ^ (4 * (k + k)) = 1)
          (ha : t ^ (2 * (k + k)) = sign a) :
          f (tr t) ^ 2 = if a then 4 - tr t ^ 2 else tr t ^ 2 := by
        have h1 : f (tr t) = tr (t ^ (1 + (k + k))) := by simp [tr, hf t ht]
        rw [h1, root_sq (four_ne hn ht) ha]
      have h1 (i) (hi : x i ≠ 0) : f (x i) ^ 2 = if e then 4 - x i ^ 2 else x i ^ 2 :=
        by rw [hx]; exact H _ _ (hw i) (he i hi)
      have h2 (i) (hi : y i ≠ 0) : f (y i) ^ 2 = if d then 4 - y i ^ 2 else y i ^ 2 :=
        by rw [hy]; exact H _ _ (hz i) (hd i hi)
      cases e
      · cases d
        · apply ih k (by omega) (by omega)
          · intro i
            by_cases hi : x i = 0
            · exact zero_pow (four_ne hn (hw i)) ((hx i).symm.trans hi) k
            · rw [show 4 * k = 2 * (k + k) by omega]; exact he i hi
          · intro i
            by_cases hi : y i = 0
            · exact zero_pow (four_ne hn (hz i)) ((hy i).symm.trans hi) k
            · rw [show 4 * k = 2 * (k + k) by omega]; exact hd i hi
        · exact (highBound L.swap h f false h2 h1).elim
      · exact (highBound L h f d h1 h2).elim
    · exact ⟨n, ho, hw, hz⟩

end
end Sept
