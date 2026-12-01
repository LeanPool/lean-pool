/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149QEIntervalGeometry

/-!
Sign-type realization and transfer across paired Cohen–Hörmander cells.
The ray statements derive their tails from the polynomial; endpoint data alone
then determines the whole ordered sign refinement once derivative direction is fixed.
-/

@[expose] public section


open Set Filter Polynomial

namespace C149.QEIntervalGeometry

variable {f : ℝ → ℝ} {S : Set ℝ} {a b c d : ℝ}

theorem exists_sign_iff_of_lower_open_range (v : ℝ)
    (hrange : ∀ y, (∃ x ∈ S, f x = y) ↔ v < y) (s : SignType) :
    (∃ x ∈ S, SignType.sign (f x) = s) ↔
      match s with
      | .zero => v < 0
      | .neg => v < 0
      | .pos => True := by
  cases s with
  | zero => simpa using hrange 0
  | neg =>
    simp only [SignType.neg_eq_neg_one, sign_eq_neg_one_iff]
    constructor
    · rintro ⟨x, hx, hfx⟩
      exact ((hrange (f x)).1 ⟨x, hx, rfl⟩).trans hfx
    · intro hv
      obtain ⟨y, hvy, hy0⟩ := exists_between hv
      obtain ⟨x, hx, hfx⟩ := (hrange y).2 hvy
      exact ⟨x, hx, hfx.symm ▸ hy0⟩
  | pos =>
    simp only [SignType.pos_eq_one, sign_eq_one_iff, iff_true]
    obtain ⟨x, hx, hfx⟩ := (hrange (max v 0 + 1)).2 (by linarith [le_max_left v 0])
    exact ⟨x, hx, hfx.symm ▸ (by linarith [le_max_right v 0])⟩

theorem exists_sign_iff_of_upper_open_range (v : ℝ)
    (hrange : ∀ y, (∃ x ∈ S, f x = y) ↔ y < v) (s : SignType) :
    (∃ x ∈ S, SignType.sign (f x) = s) ↔
      match s with
      | .zero => 0 < v
      | .neg => True
      | .pos => 0 < v := by
  cases s with
  | zero => simpa using hrange 0
  | neg =>
    simp only [SignType.neg_eq_neg_one, sign_eq_neg_one_iff, iff_true]
    obtain ⟨x, hx, hfx⟩ := (hrange (min v 0 - 1)).2 (by linarith [min_le_left v 0])
    exact ⟨x, hx, hfx.symm ▸ (by linarith [min_le_right v 0])⟩
  | pos =>
    simp only [SignType.pos_eq_one, sign_eq_one_iff]
    constructor
    · rintro ⟨x, hx, hfx⟩
      exact hfx.trans ((hrange (f x)).1 ⟨x, hx, rfl⟩)
    · intro hv
      obtain ⟨y, h0y, hyv⟩ := exists_between hv
      obtain ⟨x, hx, hfx⟩ := (hrange y).2 hyv
      exact ⟨x, hx, hfx.symm ▸ h0y⟩

variable (p q : ℝ[X])

theorem exists_Ioi_sign_iff_of_derivative_pos
    (hd : ∀ x ∈ Ioi a, 0 < p.derivative.eval x) (s : SignType) :
    (∃ x ∈ Ioi a, SignType.sign (p.eval x) = s) ↔
      match s with
      | .zero => p.eval a < 0
      | .neg => p.eval a < 0
      | .pos => True :=
  exists_sign_iff_of_lower_open_range (p.eval a)
    (fun _ => exists_Ioi_eq_iff_of_derivative_pos p hd) s

theorem exists_Ioi_sign_iff_of_derivative_neg
    (hd : ∀ x ∈ Ioi a, p.derivative.eval x < 0) (s : SignType) :
    (∃ x ∈ Ioi a, SignType.sign (p.eval x) = s) ↔
      match s with
      | .zero => 0 < p.eval a
      | .neg => True
      | .pos => 0 < p.eval a :=
  exists_sign_iff_of_upper_open_range (p.eval a)
    (fun _ => exists_Ioi_eq_iff_of_derivative_neg p hd) s

theorem exists_Iio_sign_iff_of_derivative_pos
    (hd : ∀ x ∈ Iio b, 0 < p.derivative.eval x) (s : SignType) :
    (∃ x ∈ Iio b, SignType.sign (p.eval x) = s) ↔
      match s with
      | .zero => 0 < p.eval b
      | .neg => True
      | .pos => 0 < p.eval b :=
  exists_sign_iff_of_upper_open_range (p.eval b)
    (fun _ => exists_Iio_eq_iff_of_derivative_pos p hd) s

theorem exists_Iio_sign_iff_of_derivative_neg
    (hd : ∀ x ∈ Iio b, p.derivative.eval x < 0) (s : SignType) :
    (∃ x ∈ Iio b, SignType.sign (p.eval x) = s) ↔
      match s with
      | .zero => p.eval b < 0
      | .neg => p.eval b < 0
      | .pos => True :=
  exists_sign_iff_of_lower_open_range (p.eval b)
    (fun _ => exists_Iio_eq_iff_of_derivative_neg p hd) s

theorem negative_iff_of_sign_eq {u v : ℝ}
    (h : SignType.sign u = SignType.sign v) : u < 0 ↔ v < 0 := by
  rw [← sign_eq_neg_one_iff, ← sign_eq_neg_one_iff, h]

theorem positive_iff_of_sign_eq {u v : ℝ}
    (h : SignType.sign u = SignType.sign v) : 0 < u ↔ 0 < v := by
  rw [← sign_eq_one_iff, ← sign_eq_one_iff, h]

theorem exists_Ioo_sign_iff_of_matching_positive_data
    (hab : a < b) (hcd : c < d)
    (hp : ∀ x ∈ Ioo a b, 0 < p.derivative.eval x)
    (hq : ∀ x ∈ Ioo c d, 0 < q.derivative.eval x)
    (ha : SignType.sign (p.eval a) = SignType.sign (q.eval c))
    (hb : SignType.sign (p.eval b) = SignType.sign (q.eval d)) (s : SignType) :
    (∃ x ∈ Ioo a b, SignType.sign (p.eval x) = s) ↔
      ∃ y ∈ Ioo c d, SignType.sign (q.eval y) = s := by
  rw [exists_Ioo_sign_iff_of_derivative_pos p hab hp,
    exists_Ioo_sign_iff_of_derivative_pos q hcd hq]
  cases s <;> simp only [negative_iff_of_sign_eq ha, positive_iff_of_sign_eq hb]

theorem exists_Ioo_sign_iff_of_matching_negative_data
    (hab : a < b) (hcd : c < d)
    (hp : ∀ x ∈ Ioo a b, p.derivative.eval x < 0)
    (hq : ∀ x ∈ Ioo c d, q.derivative.eval x < 0)
    (ha : SignType.sign (p.eval a) = SignType.sign (q.eval c))
    (hb : SignType.sign (p.eval b) = SignType.sign (q.eval d)) (s : SignType) :
    (∃ x ∈ Ioo a b, SignType.sign (p.eval x) = s) ↔
      ∃ y ∈ Ioo c d, SignType.sign (q.eval y) = s := by
  rw [exists_Ioo_sign_iff_of_derivative_neg p hab hp,
    exists_Ioo_sign_iff_of_derivative_neg q hcd hq]
  cases s <;> simp only [negative_iff_of_sign_eq hb, positive_iff_of_sign_eq ha]

theorem exists_Ioi_sign_iff_of_matching_positive_data
    (hp : ∀ x ∈ Ioi a, 0 < p.derivative.eval x)
    (hq : ∀ x ∈ Ioi c, 0 < q.derivative.eval x)
    (ha : SignType.sign (p.eval a) = SignType.sign (q.eval c)) (s : SignType) :
    (∃ x ∈ Ioi a, SignType.sign (p.eval x) = s) ↔
      ∃ y ∈ Ioi c, SignType.sign (q.eval y) = s := by
  rw [exists_Ioi_sign_iff_of_derivative_pos p hp,
    exists_Ioi_sign_iff_of_derivative_pos q hq]
  cases s <;> simp only [negative_iff_of_sign_eq ha]

theorem exists_Ioi_sign_iff_of_matching_negative_data
    (hp : ∀ x ∈ Ioi a, p.derivative.eval x < 0)
    (hq : ∀ x ∈ Ioi c, q.derivative.eval x < 0)
    (ha : SignType.sign (p.eval a) = SignType.sign (q.eval c)) (s : SignType) :
    (∃ x ∈ Ioi a, SignType.sign (p.eval x) = s) ↔
      ∃ y ∈ Ioi c, SignType.sign (q.eval y) = s := by
  rw [exists_Ioi_sign_iff_of_derivative_neg p hp,
    exists_Ioi_sign_iff_of_derivative_neg q hq]
  cases s <;> simp only [positive_iff_of_sign_eq ha]

theorem exists_Iio_sign_iff_of_matching_positive_data
    (hp : ∀ x ∈ Iio b, 0 < p.derivative.eval x)
    (hq : ∀ x ∈ Iio d, 0 < q.derivative.eval x)
    (hb : SignType.sign (p.eval b) = SignType.sign (q.eval d)) (s : SignType) :
    (∃ x ∈ Iio b, SignType.sign (p.eval x) = s) ↔
      ∃ y ∈ Iio d, SignType.sign (q.eval y) = s := by
  rw [exists_Iio_sign_iff_of_derivative_pos p hp,
    exists_Iio_sign_iff_of_derivative_pos q hq]
  cases s <;> simp only [positive_iff_of_sign_eq hb]

theorem exists_Iio_sign_iff_of_matching_negative_data
    (hp : ∀ x ∈ Iio b, p.derivative.eval x < 0)
    (hq : ∀ x ∈ Iio d, q.derivative.eval x < 0)
    (hb : SignType.sign (p.eval b) = SignType.sign (q.eval d)) (s : SignType) :
    (∃ x ∈ Iio b, SignType.sign (p.eval x) = s) ↔
      ∃ y ∈ Iio d, SignType.sign (q.eval y) = s := by
  rw [exists_Iio_sign_iff_of_derivative_neg p hp,
    exists_Iio_sign_iff_of_derivative_neg q hq]
  cases s <;> simp only [negative_iff_of_sign_eq hb]

theorem exists_sign_of_surjective {g : ℝ → ℝ} (hg : Function.Surjective g)
    (s : SignType) : ∃ x, SignType.sign (g x) = s := by
  cases s with
  | zero => obtain ⟨x, hx⟩ := hg 0; exact ⟨x, by simp [hx]⟩
  | neg => obtain ⟨x, hx⟩ := hg (-1); exact ⟨x, by simp [hx, sign_neg]⟩
  | pos => obtain ⟨x, hx⟩ := hg 1; exact ⟨x, by simp [hx, sign_pos]⟩

theorem exists_sign_of_derivative_pos
    (hd : ∀ x, 0 < p.derivative.eval x) (s : SignType) :
    ∃ x, SignType.sign (p.eval x) = s :=
  exists_sign_of_surjective (surjective_eval_of_derivative_pos p hd) s

theorem exists_sign_of_derivative_neg
    (hd : ∀ x, p.derivative.eval x < 0) (s : SignType) :
    ∃ x, SignType.sign (p.eval x) = s :=
  exists_sign_of_surjective (surjective_eval_of_derivative_neg p hd) s

theorem exists_mem_sign_iff_of_derivative_eq_zero
    (hd : p.derivative = 0) {S : Set ℝ} (hS : S.Nonempty) (s : SignType) :
    (∃ x ∈ S, SignType.sign (p.eval x) = s) ↔ SignType.sign (p.coeff 0) = s := by
  simp only [eval_eq_coeff_zero_of_derivative_eq_zero p hd]
  exact ⟨fun h => h.choose_spec.2, fun h => ⟨hS.choose, hS.choose_spec, h⟩⟩

end C149.QEIntervalGeometry
