/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Data.Int.Interval
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Algebra.Order.Group
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Helpers for `thin_rectangle_count` (`thin_rectangle_chains`')

A rectangle of side lengths `ℓ F²` and `ℓ` in the coordinates `w = E⁻¹ pos k` is cut into the `F²`
squares
`[n ℓ, (n+1) ℓ) × [j ℓ, (j+1) ℓ)`, `n` an integer in a window of length `F²`. Two sites of the
translate
`pos k = c + S k` in one such square satisfy `S (k - k') = E (w - w')`, hence `|k_i - k'_i| ≤ 2 B ℓ
/ S`
where `B` bounds the entries of `E` (`exists_entry_bound`, `diff_le`). So each square holds at most
`(2 ⌈2 B ℓ / S⌉ + 1)²` sites (`fiber_finite_ncard_le`), and the rectangle at most `F²` times that
(`rect_finite_ncard_le`). No measure theory is needed.
-/

@[expose] public section

open Set Matrix

namespace AhlbergHoffman.Strict.Improvement.ThinRectangleCountAux

/-- The position `c + S k` of the site `k ∈ ℤ²` of a translate of `S ℤ²`. -/
def pos (c : Fin 2 → ℝ) (S : ℝ) (k : ℤ × ℤ) : Fin 2 → ℝ :=
  ![c 0 + S * (k.1 : ℝ), c 1 + S * (k.2 : ℝ)]

/-- The sites of the translate lying in the square `[n ℓ, (n+1) ℓ) × [j ℓ, (j+1) ℓ)` of the
coordinates
`E⁻¹ z`, for `j = (n, j)`. -/
def fiber (E : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ) (S ℓ : ℝ) (j : ℤ × ℤ) : Set (ℤ × ℤ) :=
  {k | ⌊(E⁻¹ *ᵥ pos c S k) 0 / ℓ⌋ = j.1 ∧ ⌊(E⁻¹ *ᵥ pos c S k) 1 / ℓ⌋ = j.2}

/-- The entries of the matrices of a compact set are uniformly bounded. -/
theorem exists_entry_bound (𝓔 : Set (Matrix (Fin 2) (Fin 2) ℝ)) (h𝓔 : IsCompact 𝓔) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ E ∈ 𝓔, ∀ i j, |E i j| ≤ B := by
  have hcont : Continuous fun E : Matrix (Fin 2) (Fin 2) ℝ => ∑ i, ∑ j, |E i j| :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_id.matrix_elem i j).abs
  obtain ⟨B, hB⟩ := h𝓔.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun E hE i j => ?_⟩
  have h1 := hB E hE
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => abs_nonneg (E i j))] at h1
  have h2 : |E i j| ≤ ∑ i, ∑ j, |E i j| :=
    (Finset.single_le_sum (fun j _ => abs_nonneg (E i j)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, |E i j|)
        (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg (E i j)) (Finset.mem_univ i))
  exact h2.trans (h1.trans (le_max_left _ _))

/-- `pos k - pos k' = S (k - k')` is recovered from the difference of the coordinates `E⁻¹ pos`. -/
theorem mulVec_diff (E : Matrix (Fin 2) (Fin 2) ℝ) (hE : E.det ≠ 0) (c : Fin 2 → ℝ) (S : ℝ)
    (k k' : ℤ × ℤ) (i : Fin 2) :
    (pos c S k - pos c S k') i =
      E i 0 * (E⁻¹ *ᵥ pos c S k - E⁻¹ *ᵥ pos c S k') 0 +
        E i 1 * (E⁻¹ *ᵥ pos c S k - E⁻¹ *ᵥ pos c S k') 1 := by
  have hu : IsUnit E.det := isUnit_iff_ne_zero.2 hE
  have h1 : E *ᵥ (E⁻¹ *ᵥ (pos c S k - pos c S k')) = pos c S k - pos c S k' := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  rw [Matrix.mulVec_sub] at h1
  conv_lhs => rw [← h1]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Two sites in one square of the coordinates `E⁻¹ z` differ by at most `2 B ℓ / S` in each lattice
coordinate. -/
theorem diff_le (E : Matrix (Fin 2) (Fin 2) ℝ) (hE : E.det ≠ 0) {B : ℝ} (hB : ∀ i j, |E i j| ≤ B)
    {S ℓ : ℝ} (hS : 0 < S) (c : Fin 2 → ℝ) (k k' : ℤ × ℤ)
    (h0 : |(E⁻¹ *ᵥ pos c S k) 0 - (E⁻¹ *ᵥ pos c S k') 0| ≤ ℓ)
    (h1 : |(E⁻¹ *ᵥ pos c S k) 1 - (E⁻¹ *ᵥ pos c S k') 1| ≤ ℓ) :
    |(k.1 : ℝ) - k'.1| ≤ 2 * B * ℓ / S ∧ |(k.2 : ℝ) - k'.2| ≤ 2 * B * ℓ / S := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  have hℓ0 : 0 ≤ ℓ := (abs_nonneg _).trans h0
  have key : ∀ i : Fin 2, |(pos c S k - pos c S k') i| ≤ 2 * B * ℓ := by
    intro i
    rw [mulVec_diff E hE c S k k' i]
    simp only [Pi.sub_apply] at h0 h1 ⊢
    calc |E i 0 * ((E⁻¹ *ᵥ pos c S k) 0 - (E⁻¹ *ᵥ pos c S k') 0) +
          E i 1 * ((E⁻¹ *ᵥ pos c S k) 1 - (E⁻¹ *ᵥ pos c S k') 1)|
        ≤ |E i 0 * ((E⁻¹ *ᵥ pos c S k) 0 - (E⁻¹ *ᵥ pos c S k') 0)| +
          |E i 1 * ((E⁻¹ *ᵥ pos c S k) 1 - (E⁻¹ *ᵥ pos c S k') 1)| := abs_add_le _ _
      _ ≤ B * ℓ + B * ℓ := by
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul (hB i 0) h0 (abs_nonneg _) hB0)
            (mul_le_mul (hB i 1) h1 (abs_nonneg _) hB0)
      _ = 2 * B * ℓ := by ring
  have hk0 := key 0
  have hk1 := key 1
  simp only [pos, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hk0 hk1
  constructor
  · rw [le_div_iff₀ hS]
    have : (c 0 + S * (k.1 : ℝ)) - (c 0 + S * (k'.1 : ℝ)) = S * ((k.1 : ℝ) - k'.1) := by ring
    rw [this, abs_mul, abs_of_pos hS] at hk0
    linarith
  · rw [le_div_iff₀ hS]
    have : (c 1 + S * (k.2 : ℝ)) - (c 1 + S * (k'.2 : ℝ)) = S * ((k.2 : ℝ) - k'.2) := by ring
    rw [this, abs_mul, abs_of_pos hS] at hk1
    linarith

/-- A square `[n ℓ, (n+1) ℓ) × [j ℓ, (j+1) ℓ)` of the coordinates `E⁻¹ z` holds at most
`(2 ⌈2 B ℓ / S⌉ + 1)²` sites. -/
theorem fiber_finite_ncard_le (E : Matrix (Fin 2) (Fin 2) ℝ) (hE : E.det ≠ 0) {B : ℝ}
    (hB : ∀ i j, |E i j| ≤ B) {S ℓ : ℝ} (hS : 0 < S) (hℓ : 0 < ℓ) (c : Fin 2 → ℝ) (j : ℤ × ℤ) :
    (fiber E c S ℓ j).Finite ∧
      (fiber E c S ℓ j).ncard ≤ (2 * ⌈2 * B * ℓ / S⌉₊ + 1) ^ 2 := by
  rcases (fiber E c S ℓ j).eq_empty_or_nonempty with h | ⟨k₀, hk₀⟩
  · rw [h]; exact ⟨Set.finite_empty, by simp⟩
  · set m : ℤ := ((⌈2 * B * ℓ / S⌉₊ : ℕ) : ℤ) with hm
    have hsub : fiber E c S ℓ j ⊆
        ↑(Finset.Icc (k₀.1 - m) (k₀.1 + m) ×ˢ Finset.Icc (k₀.2 - m) (k₀.2 + m)) := by
      intro k hk
      have hd : ∀ x y : ℝ, ⌊x / ℓ⌋ = ⌊y / ℓ⌋ → |x - y| ≤ ℓ := by
        intro x y hxy
        have := Int.abs_sub_lt_one_of_floor_eq_floor hxy
        rw [← sub_div, abs_div, abs_of_pos hℓ, div_lt_one hℓ] at this
        exact this.le
      obtain ⟨hk1, hk2⟩ := hk
      obtain ⟨hk01, hk02⟩ := hk₀
      obtain ⟨d1, d2⟩ := diff_le E hE hB hS c k k₀ (hd _ _ (hk1.trans hk01.symm))
        (hd _ _ (hk2.trans hk02.symm))
      have e1 : |(k.1 : ℝ) - k₀.1| ≤ m := d1.trans (by rw [hm]; exact_mod_cast Nat.le_ceil _)
      have e2 : |(k.2 : ℝ) - k₀.2| ≤ m := d2.trans (by rw [hm]; exact_mod_cast Nat.le_ceil _)
      rw [abs_le] at e1 e2
      simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · have : (k₀.1 : ℝ) - m ≤ k.1 := by linarith [e1.1]
        exact_mod_cast this
      · have : (k.1 : ℝ) ≤ k₀.1 + m := by linarith [e1.2]
        exact_mod_cast this
      · have : (k₀.2 : ℝ) - m ≤ k.2 := by linarith [e2.1]
        exact_mod_cast this
      · have : (k.2 : ℝ) ≤ k₀.2 + m := by linarith [e2.2]
        exact_mod_cast this
    refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
    calc (fiber E c S ℓ j).ncard
        ≤ (↑(Finset.Icc (k₀.1 - m) (k₀.1 + m) ×ˢ Finset.Icc (k₀.2 - m) (k₀.2 + m)) :
            Set (ℤ × ℤ)).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (Finset.Icc (k₀.1 - m) (k₀.1 + m) ×ˢ Finset.Icc (k₀.2 - m) (k₀.2 + m)).card :=
          Set.ncard_coe_finset _
      _ = (2 * ⌈2 * B * ℓ / S⌉₊ + 1) ^ 2 := by
          rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
          have : (k₀.1 + m + 1 - (k₀.1 - m)).toNat = 2 * ⌈2 * B * ℓ / S⌉₊ + 1 := by
            rw [hm]; omega
          have h' : (k₀.2 + m + 1 - (k₀.2 - m)).toNat = 2 * ⌈2 * B * ℓ / S⌉₊ + 1 := by
            rw [hm]; omega
          rw [this, h']
          ring

/-- A rectangle of side lengths `ℓ F²` and `ℓ` (`ℓ = H + 2`) in the coordinates `E⁻¹ z` holds
finitely
many sites, at most `(2 ⌈2 B ℓ / S⌉ + 1)² F²` of them. -/
theorem rect_finite_ncard_le (E : Matrix (Fin 2) (Fin 2) ℝ) (hE : E.det ≠ 0) {B : ℝ}
    (hB : ∀ i j, |E i j| ≤ B) {S H : ℝ} (hS : 0 < S) (hH : 0 ≤ H) (c : Fin 2 → ℝ) (F : ℕ)
    (hF : 1 ≤ F) (idx : ℤ × ℤ) :
    {k : ℤ × ℤ | (⌊(E⁻¹ *ᵥ pos c S k) 0 / ((H + 2) * (F : ℝ) ^ 2)⌋,
        ⌊(E⁻¹ *ᵥ pos c S k) 1 / (H + 2)⌋) = idx}.Finite ∧
      {k : ℤ × ℤ | (⌊(E⁻¹ *ᵥ pos c S k) 0 / ((H + 2) * (F : ℝ) ^ 2)⌋,
        ⌊(E⁻¹ *ᵥ pos c S k) 1 / (H + 2)⌋) = idx}.ncard ≤
          (2 * ⌈2 * B * (H + 2) / S⌉₊ + 1) ^ 2 * F ^ 2 := by
  have hℓ : 0 < H + 2 := by linarith
  have hF0 : (0 : ℝ) < (F : ℝ) ^ 2 := by
    have : (0 : ℝ) < F := by exact_mod_cast hF
    positivity
  set R : Set (ℤ × ℤ) := {k : ℤ × ℤ | (⌊(E⁻¹ *ᵥ pos c S k) 0 / ((H + 2) * (F : ℝ) ^ 2)⌋,
        ⌊(E⁻¹ *ᵥ pos c S k) 1 / (H + 2)⌋) = idx} with hR
  set I : Finset ℤ := Finset.Ico (idx.1 * (F : ℤ) ^ 2) ((idx.1 + 1) * (F : ℤ) ^ 2) with hI
  have hsub : R ⊆ ⋃ n ∈ I, fiber E c S (H + 2) (n, idx.2) := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Prod.ext_iff.1 hk
    simp only at hk1 hk2
    simp only [Set.mem_iUnion]
    refine ⟨⌊(E⁻¹ *ᵥ pos c S k) 0 / (H + 2)⌋, ?_, rfl, hk2⟩
    set x := (E⁻¹ *ᵥ pos c S k) 0 with hx
    have a1 : (idx.1 : ℝ) ≤ x / ((H + 2) * (F : ℝ) ^ 2) := by
      rw [← hk1]; exact Int.floor_le _
    have a2 : x / ((H + 2) * (F : ℝ) ^ 2) < idx.1 + 1 := by
      rw [← hk1]; exact Int.lt_floor_add_one _
    rw [le_div_iff₀ (by positivity)] at a1
    rw [div_lt_iff₀ (by positivity)] at a2
    rw [hI, Finset.mem_Ico]
    constructor
    · apply Int.le_floor.2
      rw [le_div_iff₀ hℓ]
      push_cast
      nlinarith
    · have h3 : (⌊x / (H + 2)⌋ : ℝ) ≤ x / (H + 2) := Int.floor_le _
      have h4 : x / (H + 2) < ((idx.1 : ℝ) + 1) * (F : ℝ) ^ 2 := by
        rw [div_lt_iff₀ hℓ]; nlinarith
      have h5 : (⌊x / (H + 2)⌋ : ℝ) < (((idx.1 + 1) * (F : ℤ) ^ 2 : ℤ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast h5
  have hfin : (⋃ n ∈ I, fiber E c S (H + 2) (n, idx.2)).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet I)
      fun n _ => (fiber_finite_ncard_le E hE hB hS hℓ c (n, idx.2)).1
  refine ⟨hfin.subset hsub, ?_⟩
  calc R.ncard ≤ (⋃ n ∈ I, fiber E c S (H + 2) (n, idx.2)).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ ∑ n ∈ I, (fiber E c S (H + 2) (n, idx.2)).ncard := Finset.set_ncard_biUnion_le _ _
    _ ≤ ∑ _n ∈ I, (2 * ⌈2 * B * (H + 2) / S⌉₊ + 1) ^ 2 :=
        Finset.sum_le_sum fun n _ => (fiber_finite_ncard_le E hE hB hS hℓ c (n, idx.2)).2
    _ = (2 * ⌈2 * B * (H + 2) / S⌉₊ + 1) ^ 2 * F ^ 2 := by
        rw [Finset.sum_const, hI, Int.card_Ico, smul_eq_mul]
        have : ((idx.1 + 1) * (F : ℤ) ^ 2 - idx.1 * (F : ℤ) ^ 2).toNat = F ^ 2 := by
          have : (idx.1 + 1) * (F : ℤ) ^ 2 - idx.1 * (F : ℤ) ^ 2 = ((F ^ 2 : ℕ) : ℤ) := by
            push_cast; ring
          rw [this, Int.toNat_natCast]
        rw [this, mul_comm]

end AhlbergHoffman.Strict.Improvement.ThinRectangleCountAux
