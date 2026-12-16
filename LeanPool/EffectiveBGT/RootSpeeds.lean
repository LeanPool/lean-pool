/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RootDescent

/-! Doubling the active speed up to the desired length. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Spectral Equiv Finset Gap

variable {ι G : Type} [Fintype ι] [DecidableEq ι] {u i : ℕ} {σ : G → Perm ι}
    {X : Finset G} {H T : Finset (Perm ι)} {f v : ι → ℝ} {a b c : ℝ}

theorem speed_double (u i : ℕ) : (speed u (i + 1) : ℝ) / 2 = (speed u i : ℝ) := by
  rw [speed, speed, pow_succ 2 i, ← mul_assoc, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem starting (h : Size u)
    (act : ∀ s ∈ H, len (jump v s) ≤ ρ u ^ 1710) (base : ∀ s ∈ T, len (jump v s) ≤ ρ u ^ 1710) :
    Feasible v (speed u 0) ((u : ℝ) ^ 1700) H T v (level u 0) := by
  intro s hs t ht
  simp only [sub_self, len_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_add, speed, pow_zero, mul_one, Nat.cast_pow, level, Nat.cast_zero, zero_mul, add_zero]
  have x := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (len_nn _) (act s hs) 2)
    (sq_nonneg ((u : ℝ) ^ 1700))
  have y := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (len_nn _) (base t ht) 2)
    (sq_nonneg ((u : ℝ) ^ 1700))
  linarith only [x, y, h.start_budget]

theorem boost (h : Size u) (unit : len v = 1) (ne : X.Nonempty) (ta : Alphabet T)
    (N : Net v (letters σ X T) T (ρ u ^ 20) ((u : ℝ) ^ 100))
    (act : ∀ s ∈ letters σ X T, len (jump v s) ≤ ρ u ^ 1710)
    (base : ∀ s ∈ T, len (jump v s) ≤ ρ u ^ 1710) (hi : i ≤ u) :
    ∃ Y ⊆ X, X.card ≤ 2 ^ (u ^ 1320 * u ^ 312 * i) * Y.card ∧
      ∃ g, Feasible v (speed u i) ((u : ℝ) ^ 1700) (letters σ Y T) T g (level u i) := by
  induction i with
  | zero => exact ⟨X, Subset.rfl, by simp, v, starting h act base⟩
  | succ i ih =>
    obtain ⟨Y, yx, sz, f, hf⟩ := ih (by omega)
    have cap : 4 * level u i ≤ 8 * ρ u ^ 10 := by linarith only [h.cap (show i ≤ u by omega)]
    have fuel : 4 * level u i ≤ ((u ^ 312 : ℕ) : ℝ) * ρ u ^ 312 := by
      rw [Nat.cast_pow, h.time]
      linarith only [cap, h.cheap, pow_nonneg h.rp.le 315]
    obtain ⟨Z, zy, sz', g, hg⟩ := descend h (Size.speed_lo (i + 1)) (Size.speed_mono hi)
      unit (dense_ne ne sz) ta (N.restrict (letters_mono σ yx T) Subset.rfl)
      (m := f) (d := level u i) (by rwa [speed_double])
      (by have := h.rp; unfold level; positivity)
      (f := f) (by apply Feasible.double; rwa [speed_double]) cap fuel
    rw [Size.level_next]
    refine ⟨Z, zy.trans yx,?_, g, hg⟩
    rw [Nat.mul_succ, pow_add, mul_assoc]
    exact sz.trans (Nat.mul_le_mul_left _ sz')

theorem Feasible.parts (h : Feasible v a b H T f c) {s t : Perm ι} (hs : s ∈ H)
    (ht : t ∈ T) :
    len (f - v) ^ 2 ≤ c ∧ (a * len (jump f s)) ^ 2 ≤ c ∧ (b * len (jump f t)) ^ 2 ≤ c := by
  have p := h _ hs _ ht
  rw [← mul_pow, ← mul_pow] at p
  constructor
  · linarith only [p, sq_nonneg (a * len (jump f s)), sq_nonneg (b * len (jump f t))]
  constructor
  · linarith only [p, sq_nonneg (len (f - v)), sq_nonneg (b * len (jump f t))]
  linarith only [p, sq_nonneg (len (f - v)), sq_nonneg (a * len (jump f s))]

/-- At the final speed the same trial vector works for the long
active steps and for all the original conjugators. -/
structure Smooth (v : ι → ℝ) (H T : Finset (Perm ι)) (u : ℕ) where
  /-- The vector used for the smoothed displacement model. -/
  vec : ι → ℝ
  close : len (vec - v) ≤ 3 * ρ u ^ 5
  act : ∀ s ∈ H, (speed u u : ℝ) * len (jump vec s) ≤ 1
  base : ∀ s ∈ T, (u : ℝ) ^ 1700 * len (jump vec s) ≤ 1

theorem smooth (h : Size u) (unit : len v = 1) (ne : X.Nonempty) (ta : Alphabet T)
    (N : Net v (letters σ X T) T (ρ u ^ 20) ((u : ℝ) ^ 100))
    (act : ∀ s ∈ letters σ X T, len (jump v s) ≤ ρ u ^ 1710)
    (base : ∀ s ∈ T, len (jump v s) ≤ ρ u ^ 1710) :
    ∃ Y ⊆ X, X.card ≤ 2 ^ (u ^ 1650) * Y.card ∧ Nonempty (Smooth v (letters σ Y T) T u) := by
  obtain ⟨Y, sub, sz, g, hg⟩ := boost h unit ne ta N act base le_rfl
  have count : u ^ 1320 * u ^ 312 * u ≤ u ^ 1650 := by
    rw [← pow_add, ← pow_succ]
    exact h.pow (by decide)
  have ys := letters_alpha σ (dense_ne ne sz) ta
  have rp := h.rp
  have cap := h.cap (i := u) le_rfl
  have cheap : level u u ≤ 1 ^ 2 := by
    linarith only [cap, h.cheap, pow_nonneg rp.le 315, pow_nonneg rp.le 10]
  refine ⟨Y, sub, sz.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) count)),
    ⟨g,?_,?_,?_⟩⟩
  · apply le_of_sq_le_sq _ (by positivity)
    linarith only [(hg.parts ys.unit ta.unit).1, cap, pow_nonneg rp.le 10]
  · exact fun _ hs => le_of_sq_le_sq (((hg.parts hs ta.unit).2.1).trans cheap) zero_le_one
  exact fun _ ht => le_of_sq_le_sq (((hg.parts ys.unit ht).2.2).trans cheap) zero_le_one

end BGT.Root
