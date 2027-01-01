/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.SevenCosines.Gold

/-! # Counting the exceptional affine lines -/

@[expose] public section

namespace Sept
noncomputable section

/-- Choose the golden ratio or its reciprocal according to the Boolean tag. -/
def size (e : Bool) : ℝ := if e then phi⁻¹ else phi
/-- Attach a sign to an intercept magnitude according to the Boolean tag. -/
def signed (e : Bool) (x : ℝ) : ℝ := if e then -x else x
/-- The pair of doubled absolute intercepts specified by the magnitude and axis tags. -/
def dims (v : Bool × Bool) : ℝ × ℝ :=
  if v.1 then (size v.2, 1) else (1, size v.2)
/-- The Boolean tags specifying magnitude, axis order and the two intercept signs. -/
abbrev Tags := (Bool × Bool) × Bool × Bool
/-- The two signed doubled intercepts corresponding to a tag. -/
def intercepts (v : Tags) :=
  (signed v.2.1 (dims v.1).1, signed v.2.2 (dims v.1).2)
/-- The affine intercept and slope associated with the pair of signed doubled intercepts. -/
def line (v : Tags) := ((intercepts v).1 / 2, (intercepts v).1 / (intercepts v).2)

theorem sizes (e : Bool) : 0 < size e ∧ size e ≠ 1 := by
  have H := phi_gt
  have h0 : 0 < phi := by linarith
  cases e
  · exact ⟨h0, H.ne'⟩
  · exact ⟨inv_pos.mpr h0, by simp [size, H.ne']⟩

theorem dims_pos (v : Bool × Bool) : 0 < (dims v).1 ∧ 0 < (dims v).2 := by
  rcases v with ⟨a, b⟩
  cases a <;> simp [dims, (sizes b).1]

theorem dims_inj : Function.Injective dims := by
  have hs : Function.Injective size := by
    intro i j h
    have H := phi_gt
    cases i <;> cases j <;> simp [size, phi_inv] at *; linarith
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  cases a <;> cases c
  · simp only [dims, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and] at h ⊢
    exact hs h
  · simp only [dims, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, Ne.symm (sizes d).2,
      (sizes b).2, and_self] at h ⊢
  · simp only [dims, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq, (sizes b).2,
      Ne.symm (sizes d).2, and_self] at h ⊢
  · simp only [dims, ↓reduceIte, Prod.mk.injEq, and_true, true_and] at h ⊢
    exact hs h

theorem signed_abs (e : Bool) {x : ℝ} (h : 0 < x) : |signed e x| = x := by
  cases e <;> simp [signed, abs_of_pos h]

theorem ic_abs (v : Tags) :
    |(intercepts v).1| = (dims v.1).1 ∧ |(intercepts v).2| = (dims v.1).2 :=
  ⟨signed_abs _ (dims_pos _).1, signed_abs _ (dims_pos _).2⟩

theorem ic_ne (v : Tags) : (intercepts v).1 ≠ 0 ∧ (intercepts v).2 ≠ 0 :=
  ⟨abs_pos.mp ((ic_abs v).1.symm ▸ (dims_pos v.1).1),
    abs_pos.mp ((ic_abs v).2.symm ▸ (dims_pos v.1).2)⟩

theorem ic_inj : Function.Injective intercepts := by
  rintro ⟨v, a, b⟩ ⟨w, c, d⟩ h
  have H := ic_abs (v, a, b)
  rw [h] at H
  have J := ic_abs (w, c, d)
  have he : v = w := dims_inj (Prod.ext (H.1.symm.trans J.1) (H.2.symm.trans J.2))
  subst w
  have S (x : ℝ) (hx : 0 < x) (m n : Bool) (h : signed m x = signed n x) : m = n := by
    cases m <;> cases n <;> simp [signed] at * <;> linarith
  have HH := Prod.mk.inj h
  have ha := S _ (dims_pos v).1 a c HH.1
  have hb := S _ (dims_pos v).2 b d HH.2
  rw [ha, hb]

theorem line_ne (v : Tags) : (line v).1 * (line v).2 ≠ 0 :=
  mul_ne_zero (div_ne_zero (ic_ne v).1 (by norm_num)) (div_ne_zero (ic_ne v).1 (ic_ne v).2)

theorem recover (v : Tags) :
    (2 * (line v).1, 2 * ((line v).1 / (line v).2)) = intercepts v := by
  have h1 := (ic_ne v).1
  have h2 := (ic_ne v).2
  apply Prod.ext <;> simp only [line] <;> field_simp

theorem line_inj : Function.Injective line := by
  intro v w h
  apply ic_inj
  rw [← recover v, h, recover]

theorem special_iff_range (a b : ℝ) :
    a * b ≠ 0 ∧ Special a b ↔ (a, b) ∈ Set.range line := by
  constructor
  · rintro ⟨hab, h⟩
    have ha := left_ne_zero_of_mul hab
    have hb := right_ne_zero_of_mul hab
    have H : ∃ e : Bool, ({2 *|a|, 2 *|a / b|} : Set ℝ) = {1, size e} := by
      rcases h with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    obtain ⟨e, he⟩ := H
    have hh := Set.ext_iff.mp he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hh
    have h1 := (hh 1).mpr (Or.inl rfl)
    have h2 := (hh (size e)).mpr (Or.inr rfl)
    have hn := (sizes e).2
    have Hd : ∃ v, dims v = (|2 * a|, |2 * (a / b)|) := by
      simp only [abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
      rcases h1 with h1|h1
      · exact ⟨(false, e), by simp [dims, h1, (h2.resolve_left (by grind))]⟩
      · exact ⟨(true, e), by simp [dims, h1, (h2.resolve_right (by grind))]⟩
    obtain ⟨v, hv⟩ := Hd
    have hs (x : ℝ) : ∃ e, signed e |x| = x := by
      rcases le_total 0 x with h|h
      · exact ⟨false, abs_of_nonneg h⟩
      · exact ⟨true, by simp [signed, abs_of_nonpos h]⟩
    obtain ⟨i, hi⟩ := hs (2 * a)
    obtain ⟨j, hj⟩ := hs (2 * (a / b))
    have hic : intercepts (v, i, j) = (2 * a, 2 * (a / b)) := by simp only [intercepts, hv, hi, hj]
    refine ⟨(v, i, j), ?_⟩
    simp only [line, hic, Prod.mk.injEq]
    constructor <;> field_simp
  · rintro ⟨v, hv⟩
    have H := recover v
    rw [hv] at H
    have he := ic_abs v
    rw [← H] at he
    simp only [abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at he
    have hne := line_ne v
    rw [hv] at hne
    refine ⟨hne, ?_⟩
    unfold Special
    rw [he.1, he.2]
    rcases v with ⟨⟨d, e⟩, i, j⟩
    cases d <;> cases e <;> simp [dims, size, Set.pair_comm]

theorem sixteen : {p : ℝ × ℝ | p.1 * p.2 ≠ 0 ∧ Special p.1 p.2}.encard = 16 := by
  have H : {p : ℝ × ℝ | p.1 * p.2 ≠ 0 ∧ Special p.1 p.2} = line '' Set.univ := by
    rw [Set.image_univ]
    ext p
    exact special_iff_range _ _
  rw [H, line_inj.injOn.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card]
  norm_num [Tags]
end
end Sept
