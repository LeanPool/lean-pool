/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.SevenCosines.Nonunit

/-! # Bounds when at least one axis has H type -/

@[expose] public section

namespace Sept
noncomputable section
open Finset Binary
variable {K E ι : Type} [Field K] [CharZero K] [Field E] [CharP E 2]
variable {m : ℕ} {f : Ints K →+* E} {σ : K ≃ₐ[ℚ] K}
variable {x y : ι → K} {u v : ι → E} {a b : K} {A B k l p q : E}

theorem Axis.signed (hs : Squares σ m) (h : Axis f m false a A) :
    ∃ i : Bool, Jet f σ (sign i * a) A 1 0 ∧ σ a = sign i * (a ^ 2 - 2) := by
  obtain ⟨z, t, hz, ht, hzt, rfl, ha⟩ := h
  have H := (Jet.base_root f σ hzt (hs _ hz)).add
    (Jet.base_root f σ (hzt.inv ht) (hs _ (by rw [inv_pow, hz, inv_one])))
  have H' : Jet f σ (tr z) (t + t⁻¹) 1 0 := by simpa [tr, mul_inv_cancel₀ ht] using H
  have he : σ (tr z) = (tr z) ^ 2 - 2 := by
    have hn := hzt.nz ht
    unfold tr
    rw [map_add, map_inv₀, hs _ hz]; field_simp; ring
  rcases ha with rfl | rfl
  · exact ⟨false, by simpa [sign] using H', by simpa [sign] using he⟩
  · exact ⟨true, by simpa [sign] using H', by simp [sign, he]⟩

theorem Factor.signed {j : Bool} (h : Factor f σ b B k p)
    (hj : Jet f σ (sign j * a) A 1 0) :
    atTwo f (delta σ (b * a)) ((k + bit j) * (B * A) ^ 2 + B ^ 2) := by
  cases j
  · simpa [sign, bit] using (h.scale hj).first
  · simpa [sign, bit] using (h.neg.scale hj).first

theorem small_axes (L : Line x y a b) (σ : K ≃ₐ[ℚ] K)
    (s : Finset ι) (i j : Bool) (hx : ∀ t ∈ s, σ (x t) = sign i * (x t ^ 2 - 2))
    (hy : ∀ t ∈ s, σ (y t) = sign j * (y t ^ 2 - 2)) : s.card ≤ 2 := by
  by_contra! h
  have H := quad s L.inj (sign j * b ^ 2 - σ b * sign i) (2 * sign j * a * b)
    (sign j * (a ^ 2 - 2) - σ a + 2 * σ b * sign i) h (by
      intro t ht
      have hh := hy t ht
      rw [L.eq, map_add, map_mul, hx t ht] at hh
      linear_combination -hh)
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (sign_ne j)) L.nz) L.slope) H.2.1

variable [Fintype ι]

theorem Prepared.nonunitTT (h : Prepared f σ m x y a b u v false false 0 B) :
    Fintype.card ι ≤ 6 := by
  classical
  obtain ⟨k, q, t, hk, hr, he⟩ := h.nonunitData
  let Z := univ.filter (fun i ↦ u i = 0)
  let W := univ.filter (fun i ↦ u i ≠ 0)
  have hc : Z.card + W.card = Fintype.card ι := (split_card _ (fun i ↦ u i = 0)).trans card_univ
  have HZ : Z.card ≤ 2 := by
    have S (i) (hi : i ∈ Z) : (x i = 0 ∨ x i = 2 ∨ x i = -2) ∧ (y i = 0 ∨ y i = 2 ∨ y i = -2) := by
      have hu := (mem_filter.mp hi).2
      have hv : v i = 0 := by rw [h.rel, hu, mul_zero, add_zero]
      constructor
      · rcases h.left i with g | ⟨-, g, -⟩
        · rw [hu] at g; exact Or.inr (g.zero_red h.odd)
        · exact Or.inl g
      · rcases h.right i with g | ⟨-, g, -⟩
        · rw [hv] at g; exact Or.inr (g.zero_red h.odd)
        · exact Or.inl g
    by_contra! h3
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (show 1 < Z.card by omega)
    have Hk : ∃ k ∈ Z, k ≠ i ∧ k ≠ j := by
      by_contra! hn
      have hsub : Z ⊆ {i, j} := by
        intro k hk
        simp only [mem_insert, mem_singleton]
        exact or_iff_not_imp_left.mpr (hn k hk)
      exact h3.not_ge ((card_le_card hsub).trans (card_le_two ..))
    obtain ⟨k, hh, hki, hkj⟩ := Hk
    have Sum (g : ι → K) (hg : Function.Injective g)
        (hs : ∀ t ∈ Z, g t = 0 ∨ g t = 2 ∨ g t = -2) : g i + g j + g k = 0 := by
      have h1 := hg.ne hij
      have h2 := hg.ne hki
      have h3 := hg.ne hkj
      have H1 := hs i hi; have H2 := hs j hj; have H3 := hs k hh
      clear * - h1 h2 h3 H1 H2 H3
      grind
    have hx := Sum x h.inj (fun _ ha ↦ (S _ ha).1)
    have hy := Sum y h.toLine.injY (fun _ ha ↦ (S _ ha).2)
    rw [h.eq, h.eq, h.eq] at hy
    exact h.nz (by linear_combination (hy - b * hx) / 3)
  let T := {i : ι // u i ≠ 0}
  have hw : Fintype.card T = W.card := Fintype.card_subtype _
  have hx (i : T) : Axis f m false (x i.val) (u i.val) :=
    (h.left i.val).resolve_right (fun HH ↦ i.prop HH.2.2)
  have hy (i : T) : Axis f m false (y i.val) (v i.val) := by
    apply (h.right i.val).resolve_right
    intro H
    exact i.prop (by rw [← hr, H.2.2, mul_zero])
  have hu : Function.Injective (fun i : T ↦ u i.val) :=
    fun i j he ↦ Subtype.ext (h.injOn (hx i) (hx j) (hy i) (hy j) he)
  choose F hF h1 using fun i ↦ (hx i).signed h.sq
  choose G hG h2 using fun i ↦ (hy i).signed h.sq
  have eq (i : T) : (k + bit (F i) + bit (G i)) * (u i.val) ^ 2 = t + 1 + B⁻¹ ^ 2 := by
    have H0 : Factor f σ 1 1 0 0 := ⟨one_ne_zero, by simpa using Jet.one f σ⟩
    have ha := H0.signed (hF i)
    simp only [one_mul, one_pow, zero_add] at ha
    have hb := hk.signed (hG i)
    rw [hr] at hb
    have hh := he i.val _ _ ha hb
    linear_combination (norm := (clear * -; grind only)) hh
  have counter (i j : Bool) : (part univ F G i j).card ≤ 2 := by
    have L : Line (fun i : T ↦ x i.val) (fun i : T ↦ y i.val) a b :=
      ⟨h.inj.comp Subtype.val_injective, h.nz, h.slope, fun i ↦ h.eq i.val⟩
    apply small_axes L σ _ i j
    · intro k hk; rw [← (mem_filter.mp (mem_filter.mp hk).1).2]; exact h1 k
    · intro k hk; rw [← (mem_filter.mp hk).2]; exact h2 k
  have H4 : Fintype.card T ≤ 4 := by
    have ca := part_count univ F G
    rw [card_univ] at ca
    have W0 (i j : Bool) (hn : k + bit i + bit j ≠ 0) : (part univ F G i j).card ≤ 1 := by
      apply card_le_one.mpr
      intro α ha β hb
      have hA := eq α; have hB := eq β
      rw [(mem_filter.mp (mem_filter.mp ha).1).2, (mem_filter.mp ha).2] at hA
      rw [(mem_filter.mp (mem_filter.mp hb).1).2, (mem_filter.mp hb).2] at hB
      have ht := mul_left_cancel₀ hn (hA.trans hB.symm)
      apply hu
      change u α.val = u β.val
      grind only
    by_cases H : t + 1 + B⁻¹ ^ 2 = 0
    · have W1 (i j : Bool) (hn : k + bit i + bit j ≠ 0) : (part univ F G i j).card = 0 := by
        apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
        intro α ha
        have hA := eq α
        rw [(mem_filter.mp (mem_filter.mp ha).1).2, (mem_filter.mp ha).2, H] at hA
        exact mul_ne_zero hn (pow_ne_zero _ α.prop) hA
      by_cases h0 : k = 0
      · have hb := W1 false true (by simp [bit, h0])
        have hd := W1 true false (by simp [bit, h0])
        have he := counter false false; have hf := counter true true; omega
      · have hb := W1 false false (by simpa [bit] using h0)
        have hd := W1 true true (by simp [bit]; grind only)
        have he := counter false true; have hf := counter true false; omega
    · have W2 (i j : Bool) : (part univ F G i j).card ≤ 1 := by
        by_cases hn : k + bit i + bit j = 0
        · apply card_le_one.mpr
          intro α ha _ _
          have hA := eq α
          rw [(mem_filter.mp (mem_filter.mp ha).1).2, (mem_filter.mp ha).2, hn, zero_mul] at hA
          exact (H hA.symm).elim
        · exact W0 i j hn
      have ha := W2 false false; have hb := W2 false true
      have hd := W2 true true; have he := W2 true false; omega
  omega
end
end Sept
