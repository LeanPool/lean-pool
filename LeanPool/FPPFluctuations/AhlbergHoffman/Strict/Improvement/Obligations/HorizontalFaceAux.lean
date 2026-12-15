/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Field.Basic

/-!
# Helpers for `horizontal_face`

The deterministic core of the directional part of Lemma 7.3 (`access:selected-cuts`).

* `exists_cell_le`, `exists_cell_lt`, `iota_mono`: the fine cuts `ι 0 < … < ι s` cut the line into
cells, every point
  between `ι 0` and `ι s` lies in one.
* `cone_sum`: a sum of increments in the cone `{z₁ ≥ 0, |z₂| ≤ κ z₁}` lies in the cone.
* `face_arith`: the real arithmetic of `(access:horizontal-submotion)`, which forces `Δ₁ = ‖Δ‖`,
`|Δ₂| < ‖Δ‖`.
* `horizontal_face_core`: the statement of `horizontal_face`.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement.HorizontalFaceAux

/-! ### Cells of the fine cuts -/

/-- A point at or after the first cut and before cut `n` lies in a cell `[ι a, ι (a+1))` with `a <
n`.
-/
theorem exists_cell_le (ι : ℕ → ℕ) (x : ℕ) (h0 : ι 0 ≤ x) :
    ∀ n, x < ι n → ∃ a, a < n ∧ ι a ≤ x ∧ x < ι (a + 1) := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (not_lt.2 h0)
  | succ n ih =>
    intro h
    by_cases hn : x < ι n
    · obtain ⟨a, ha, h1, h2⟩ := ih hn
      exact ⟨a, Nat.lt_succ_of_lt ha, h1, h2⟩
    · exact ⟨n, Nat.lt_succ_self n, not_lt.1 hn, h⟩

/-- A point after the first cut and at or before cut `n` lies in a cell `(ι a, ι (a+1)]` with `a <
n`.
-/
theorem exists_cell_lt (ι : ℕ → ℕ) (x : ℕ) (h0 : ι 0 < x) :
    ∀ n, x ≤ ι n → ∃ a, a < n ∧ ι a < x ∧ x ≤ ι (a + 1) := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (not_le.2 h0)
  | succ n ih =>
    intro h
    by_cases hn : x ≤ ι n
    · obtain ⟨a, ha, h1, h2⟩ := ih hn
      exact ⟨a, Nat.lt_succ_of_lt ha, h1, h2⟩
    · exact ⟨n, Nat.lt_succ_self n, not_le.1 hn, h⟩

/-- The fine cuts are monotone on `[0, s]`. -/
theorem iota_mono (ι : ℕ → ℕ) (s : ℕ) (hι : ∀ a, a < s → ι a < ι (a + 1)) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ s) : ι a ≤ ι b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact (ih (Nat.le_of_succ_le hb)).trans (hι b hb).le

/-! ### Sums of increments in the cone -/

/-- A sum of increments in `{z₁ ≥ 0, |z₂| ≤ κ z₁}` lies in the cone. -/
theorem cone_sum (f : ℕ → Fin 2 → ℝ) (κ : ℝ) {p : ℕ} :
    ∀ q, p ≤ q → (∀ a, p ≤ a → a < q →
      0 ≤ f (a + 1) 0 - f a 0 ∧ |f (a + 1) 1 - f a 1| ≤ κ * (f (a + 1) 0 - f a 0)) →
      0 ≤ f q 0 - f p 0 ∧ |f q 1 - f p 1| ≤ κ * (f q 0 - f p 0) := by
  intro q hpq
  induction q, hpq using Nat.le_induction with
  | base => intro _; simp
  | succ q hpq ih =>
    intro h
    obtain ⟨h1, h2⟩ := ih fun a ha haq => h a ha (Nat.lt_succ_of_lt haq)
    obtain ⟨h3, h4⟩ := h q hpq (Nat.lt_succ_self q)
    refine ⟨by linarith, ?_⟩
    have : f (q + 1) 1 - f p 1 = (f q 1 - f p 1) + (f (q + 1) 1 - f q 1) := by ring
    rw [this]
    calc _ ≤ |f q 1 - f p 1| + |f (q + 1) 1 - f q 1| := abs_add_le _ _
      _ ≤ κ * (f q 0 - f p 0) + κ * (f (q + 1) 0 - f q 0) := add_le_add h2 h4
      _ = κ * (f (q + 1) 0 - f p 0) := by ring

/-! ### Norm of a vector in the plane -/

theorem abs_le_norm (v : Fin 2 → ℝ) (i : Fin 2) : |v i| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using norm_le_pi_norm v i

theorem norm_le_max_abs (v : Fin 2 → ℝ) : ‖v‖ ≤ max |v 0| |v 1| := by
  rw [pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))]
  intro i
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

/-! ### The arithmetic of the submotion bounds -/

/-- From `Δ₁ ≥ -2δ`, `|Δ₂| ≤ κ Δ₁ + 2 (1 + κ) δ` and `H ≤ ‖Δ‖` with `2 (1 + κ) δ < H (1 - κ)`, the
maximum norm is attained at the first coordinate with positive sign, and only there. -/
theorem face_arith (x y N κ δ H : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hδ : 0 ≤ δ)
    (hH : 2 * (1 + κ) * δ < H * (1 - κ)) (hHN : H ≤ N) (hx : |x| ≤ N)
    (hmax : N ≤ max |x| |y|) (hx2 : -(2 * δ) ≤ x) (hy2 : |y| ≤ κ * x + 2 * (1 + κ) * δ) :
    x = N ∧ |y| < N := by
  have hH2 : 2 * δ < H := by
    have h1 : 2 * (1 - κ) * δ ≤ 2 * (1 + κ) * δ := by nlinarith
    have h2 : 2 * δ * (1 - κ) < H * (1 - κ) := by nlinarith
    exact lt_of_mul_lt_mul_right h2 (by linarith)
  have hyN : |y| < N := by
    by_contra hcon
    have hyN : N ≤ |y| := not_lt.1 hcon
    have h1 : κ * x ≤ κ * N := mul_le_mul_of_nonneg_left (le_trans (le_abs_self x) hx) hκ0
    have h2 : H * (1 - κ) ≤ N * (1 - κ) := mul_le_mul_of_nonneg_right hHN (by linarith)
    nlinarith
  refine ⟨?_, hyN⟩
  have hxN : |x| = N := by
    rcases le_max_iff.1 hmax with h | h
    · exact le_antisymm hx h
    · exact absurd (lt_of_lt_of_le hyN h) (lt_irrefl _)
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, h'⟩
  · linarith
  · exfalso
    linarith

/-! ### The deterministic core -/

/-- The statement of `horizontal_face`. -/
theorem horizontal_face_core (ξ : ℕ → Fin 2 → ℝ) (κ δf H : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hδf : 0 ≤
δf)
    (hH : 2 * (1 + κ) * δf < H * (1 - κ))
    (ι : ℕ → ℕ) (s : ℕ) (hι : ∀ a, a < s → ι a < ι (a + 1)) (e m : ℕ) (hem : e ≤ m)
    (hcover : ι 0 ≤ e ∧ m ≤ ι s)
    (hfine : ∀ a, a < s → e ≤ ι (a + 1) → ι a ≤ m →
      (∀ k k', ι a ≤ k → k ≤ ι (a + 1) → ι a ≤ k' → k' ≤ ι (a + 1) → ‖ξ k - ξ k'‖ ≤ δf) ∧
      0 ≤ ξ (ι (a + 1)) 0 - ξ (ι a) 0 ∧
      |ξ (ι (a + 1)) 1 - ξ (ι a) 1| ≤ κ * (ξ (ι (a + 1)) 0 - ξ (ι a) 0))
    (hmax : H ≤ ‖ξ m - ξ e‖) :
    ξ m 0 - ξ e 0 = ‖ξ m - ξ e‖ ∧ |ξ m 1 - ξ e 1| < ‖ξ m - ξ e‖ := by
  have hH2 : 2 * δf < H := by
    have h1 : 2 * (1 - κ) * δf ≤ 2 * (1 + κ) * δf := by nlinarith
    have h2 : 2 * δf * (1 - κ) < H * (1 - κ) := by nlinarith
    exact lt_of_mul_lt_mul_right h2 (by linarith)
  have hem' : e < m := by
    rcases hem.lt_or_eq with h | h
    · exact h
    · subst h
      simp at hmax
      linarith
  -- the cells containing `e` and `m`
  obtain ⟨a₀, ha₀s, ha₀e, ha₀e'⟩ := exists_cell_le ι e hcover.1 s
    (lt_of_lt_of_le hem' hcover.2)
  obtain ⟨a₁, ha₁s, ha₁m, ha₁m'⟩ := exists_cell_lt ι m (lt_of_le_of_lt hcover.1 hem') s hcover.2
  have hmono : ∀ {a b : ℕ}, a ≤ b → b ≤ s → ι a ≤ ι b := fun hab hb => iota_mono ι s hι hab hb
  have hlt : a₀ < a₁ := by
    by_contra hcon
    have hle : a₁ ≤ a₀ := not_lt.1 hcon
    rcases hle.lt_or_eq with h | h
    · have := hmono (a := a₁ + 1) h ha₀s.le
      omega
    · subst h
      obtain ⟨hd, -⟩ := hfine a₁ ha₁s (by omega) (by omega)
      have := hd m e (by omega) (by omega) (by omega) (by omega)
      linarith
  -- the two end pieces and the middle sum
  have hfirst : ‖ξ (ι (a₀ + 1)) - ξ e‖ ≤ δf :=
    (hfine a₀ ha₀s ha₀e'.le (by omega)).1 _ _ (by omega) le_rfl (by omega) (by omega)
  have hlast : ‖ξ m - ξ (ι a₁)‖ ≤ δf :=
    (hfine a₁ ha₁s (by omega) ha₁m.le).1 _ _ (by omega) ha₁m' (by omega) (by omega)
  have hmid := cone_sum (fun a => ξ (ι a)) κ (p := a₀ + 1) a₁ hlt
    (fun a ha haq => by
      have h1 : ι (a₀ + 1) ≤ ι a := hmono ha (by omega)
      have h2 : ι a ≤ ι a₁ := hmono haq.le ha₁s.le
      have h3 : ι (a₀ + 1) ≤ ι (a + 1) := hmono (by omega) (by omega)
      exact (fun h => ⟨h.2.1, h.2.2⟩) (hfine a (by omega) (by omega) (by omega)))
  obtain ⟨hm1, hm2⟩ := hmid
  have c1 := abs_le_norm (ξ (ι (a₀ + 1)) - ξ e) 0
  have c2 := abs_le_norm (ξ (ι (a₀ + 1)) - ξ e) 1
  have c3 := abs_le_norm (ξ m - ξ (ι a₁)) 0
  have c4 := abs_le_norm (ξ m - ξ (ι a₁)) 1
  simp only [Pi.sub_apply] at c1 c2 c3 c4
  have hx2 : -(2 * δf) ≤ ξ m 0 - ξ e 0 := by
    have := (abs_le.1 (c1.trans hfirst)).1
    have := (abs_le.1 (c3.trans hlast)).1
    linarith
  have hy2 : |ξ m 1 - ξ e 1| ≤ κ * (ξ m 0 - ξ e 0) + 2 * (1 + κ) * δf := by
    have e1 : ξ m 1 - ξ e 1 = (ξ (ι (a₀ + 1)) 1 - ξ e 1) + (ξ (ι a₁) 1 - ξ (ι (a₀ + 1)) 1) +
        (ξ m 1 - ξ (ι a₁) 1) := by ring
    have f1 := abs_le.1 (c1.trans hfirst)
    have f3 := abs_le.1 (c3.trans hlast)
    have f2 := abs_le.1 (c2.trans hfirst)
    have f4 := abs_le.1 (c4.trans hlast)
    have g1 := abs_le.1 hm2
    have e0 : ξ m 0 - ξ e 0 = (ξ (ι (a₀ + 1)) 0 - ξ e 0) +
        (ξ (ι a₁) 0 - ξ (ι (a₀ + 1)) 0) + (ξ m 0 - ξ (ι a₁) 0) := by ring
    have hM0 : ξ (ι a₁) 0 - ξ (ι (a₀ + 1)) 0 ≤ (ξ m 0 - ξ e 0) + 2 * δf := by
      have := (abs_le.1 (c1.trans hfirst)).1
      have := (abs_le.1 (c3.trans hlast)).1
      linarith
    have hκM := mul_le_mul_of_nonneg_left hM0 hκ0
    rw [e1, abs_le]
    constructor <;> linarith
  exact face_arith _ _ _ κ δf H hκ0 hκ1 hδf hH hmax (abs_le_norm (ξ m - ξ e) 0)
    (norm_le_max_abs (ξ m - ξ e)) hx2 hy2

end AhlbergHoffman.Strict.Improvement.HorizontalFaceAux
