/-
Copyright (c) 2026 Eric Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Li
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.RationalSlopeExponents.SampleCost

/-!
# Longer independent inputs reduce the loss per interpolation pass

The multiplier has degree below d. A row now has b inputs with b
arbitrarily large and b+d outputs. Thus each recursive cost is multiplied
by 1+d/b, instead of two.
-/

@[expose] public section

open Finset
noncomputable section
namespace Slopes.Interpolation
open Dilates Slopes.Dilation Slopes.Strips
variable {b n m d w c M : ℕ} {f : ℚ → ℚ} {r : ℚ} {A : Finset ℚ} {K : ℝ}

open Classical in
lemma read_long (hf : Low d f) (hb : 0 < b) {u : Fin (b + d) → ℚ}
    (hu : Function.Injective u)
    (hn : n + 1 ≤ b) (hm : m + 1 ≤ b + d)
    (x y : ℕ → ℚ)
    (he : ∀ i, poly (u i - r) (m + 1) y = f (u i) * poly (u i - r) (n + 1) x) :
    y 0 = f r * x 0 := by
  have hh := sample (low_series y r hm (by omega))
    (show Low (b + d) (fun t ↦ f t *
      poly (t - r) (n +
        1) x) from by rw [Nat.add_comm]; exact hf.mul (low_series x r hn hb)) hu he r
  simpa [poly_succ] using hh

open Classical in
lemma decode_long (hf : Low d f) (hb : 0 < b) {u : Fin (b + d) → ℚ}
    (hu : Function.Injective u) (hr : ∀ i, u i ≠ r)
    (hn : n ≤ b) (hm : n ≤ m) (hl : m ≤ b + d)
    (x y : ℕ → ℚ)
    (he : ∀ i, poly (u i - r) m y = f (u i) * poly (u i - r) n x)
    (hxy : ∀ i < n, y i = f r * x i → x i = 0 ∧ y i = 0) :
    (∀ i < n, x i = 0) ∧ (∀ i < m, y i = 0) := by
  induction n generalizing x y m with
  | zero =>
    have hz : Low (b + d) (fun _ ↦ (0 : ℚ)) :=
      ⟨0, by simp only [Polynomial.natDegree_zero]; omega, by simp⟩
    have hpoly := sample (low_series y r hl (by omega)) hz hu
      (fun i ↦ by simpa [poly] using he i)
    refine ⟨by simp, ?_⟩
    intro i hi
    by_contra hne
    obtain ⟨c, hc, ht⟩ := grows y ⟨i, hi, hne⟩
    obtain ⟨t, h⟩ := ht.exists
    have hv := hpoly (t + r)
    rw [add_sub_cancel_right] at hv
    rw [hv, abs_zero] at h
    exact (not_lt_of_ge h) hc
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨hx, hy⟩ := hxy 0 (by omega) (read_long hf hb hu hn hl x y he)
      have hh (i : Fin (b + d)) :
          poly (u i - r) m (fun j ↦ y (j + 1)) =
            f (u i) * poly (u i - r) n (fun j ↦ x (j + 1)) := by
        have ht := he i
        rw [poly_succ, poly_succ, hx, hy, add_zero, add_zero, mul_left_comm (f _)] at ht
        exact mul_left_cancel₀ (sub_ne_zero.mpr (hr i)) ht
      obtain ⟨h1, h2⟩ := ih (m := m) (by omega) (by omega) (by omega)
        (fun j ↦ x (j + 1)) (fun j ↦ y (j + 1)) hh (fun i hi ↦ hxy (i + 1) (by omega))
      constructor
      · intro i hi
        cases i with
        | zero => exact hx
        | succ i => exact h1 i (by omega)
      · intro i hi
        cases i with
        | zero => exact hy
        | succ i => exact h2 i (by omega)

open Classical in
/-- A difference of polynomial-value layers of lengths b+d and b at the sampling node. -/
def longRow (A : Finset ℚ) (f : ℚ → ℚ) (d b : ℕ) (r t : ℚ) :=
  minus (layer (t - r) (b + d) A) (scale (f t) (layer (t - r) b A))

open Classical in
lemma long_upper {r t : ℚ} (hA : A.Nonempty) (hk : 1 ≤ K) (h1 : Good A 1 K)
    (hu : Good A (t - r) (K ^ c)) (hv : Good A (f t) (K ^ w)) :
    ((longRow A f d b r t).card : ℝ) ≤ K ^ (w + (b + d + b) * (c + 3)) * A.card := by
  have h := Width.product hA hk (width_layer hA hk h1 hu (b + d))
    (Width.multiply hA hk (width_layer hA hk h1 hu b) hv)
  rwa [show (b + d) * (c + 3) + (w + b * (c + 3)) = w + (b + d + b) * (c + 3) by ring] at h

open Classical in
lemma long_lower (A : Finset ℚ) {r : ℚ} (hb : 0 < b) (hf : Low d f)
    {u : Fin (b + d) → ℚ} (hu : Function.Injective u) (hr : ∀ i, u i ≠ r) :
    (minus A (scale (f r) A)).card ^ b * A.card ^ d ≤ ∏ i, (longRow A f d b r (u i)).card := by
  let D := minus A (scale (f r) A)
  have hw (d : ↥D) : ∃ x y : ↥A, y.val - f r * x.val = d.val := by
    obtain ⟨y, hy, z, hz, h⟩ := minus_iff.mp d.property
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩, h⟩
  choose x y he using hw
  let Z := (Fin b → ↥D) × (Fin d → ↥A)
  let X (z : Z) : Fin b → ↥A := fun j ↦ x (z.1 j)
  let Y (z : Z) : Fin (b + d) → ↥A := Fin.addCases (fun j ↦ y (z.1 j)) z.2
  let W (z : Z) : ∀ i, ↥(longRow A f d b r (u i)) := fun i ↦
    ⟨poly (u i - r) (b + d) (digit (Y z)) - f (u i) * poly (u i - r) b (digit (X z)),
      minus_iff.mpr ⟨_, mem_image_of_mem _ (mem_univ (Y z)), _,
        mem_image_of_mem _ (mem_image_of_mem _ (mem_univ (X z))), rfl⟩⟩
  have inj : Function.Injective W := by
    intro z v h
    let a (i : ℕ) := digit (X z) i - digit (X v) i
    let delta (i : ℕ) := digit (Y z) i - digit (Y v) i
    have hpoly (i : Fin (b + d)) : poly (u i - r) (b + d) delta = f (u i) * poly (u i - r) b a := by
      have hh := congrArg Subtype.val (congrFun h i)
      simp only [W] at hh
      unfold a delta
      rw [poly_sub, poly_sub, mul_sub]
      linarith
    have ha (j : Fin b) : a j.val = (x (z.1 j)).val - (x (v.1 j)).val := by
      simp only [a, digit, dite_eq_left j.isLt, X]
    have hd (j : Fin b) : delta j.val = (y (z.1 j)).val - (y (v.1 j)).val := by
      change digit (Y z) (j.castAdd d).val - digit (Y v) (j.castAdd d).val = _
      rw [digit_fin, digit_fin]
      simp only [Y, Fin.addCases_left]
    have hj (j : Fin b) (heq : delta j.val = f r * a j.val) : z.1 j = v.1 j := by
      apply Subtype.ext
      rw [← he, ← he]
      rw [ha, hd] at heq
      linarith
    have hz : ∀ i < b, delta i = f r * a i → a i = 0 ∧ delta i = 0 := by
      intro i hi eqn
      let j : Fin b := ⟨i, hi⟩
      change a j.val = 0 ∧ delta j.val = 0
      rw [ha, hd, hj j eqn, sub_self, sub_self]
      exact ⟨rfl, rfl⟩
    obtain ⟨h1, h2⟩ := decode_long hf hb hu hr le_rfl (Nat.le_add_right ..) le_rfl a delta hpoly hz
    apply Prod.ext
    · funext j
      exact hj j (by rw [h1 _ j.isLt, h2 _ (by omega), mul_zero])
    · funext j
      have hx := h2 _ (Fin.natAdd b j).isLt
      apply Subtype.ext
      unfold delta at hx
      rw [digit_fin, digit_fin] at hx
      simpa only [Y, Fin.addCases_right, sub_eq_zero] using hx
  simpa only [Z, D, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    Fintype.card_pi] using Fintype.card_le_of_injective _ inj

open Classical in
theorem interpolate_long {r : ℚ} (hA : A.Nonempty) (hk : 1 ≤ K) (h1 : Good A 1 K)
    (hb : 0 < b) (hf : Low d f)
    {u : Fin (b + d) → ℚ} (hu : Function.Injective u) (hr : ∀ i, u i ≠ r)
    (hnode : ∀ i, Good A (u i - r) (K ^ c)) (hval : ∀ i, Good A (f (u i)) (K ^ w)) :
    (w + (b + d + b) * (c + 3)) * (b + d) ≤ M * b → Good A (f r) (K ^ M) := by
  intro hcost
  have hp : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr hA
  have hn : 0 ≤ K := by linarith
  unfold Good
  apply le_of_pow_le_pow_left₀ hb.ne' (by positivity)
  apply le_of_mul_le_mul_right _ (pow_pos hp d)
  calc
    _ ≤ ∏ i, ((longRow A f d b r (u i)).card : ℝ) := by exact_mod_cast long_lower A hb hf hu hr
    _ ≤ ∏ _ : Fin (b + d), K ^ (w + (b + d + b) * (c + 3)) * (A.card : ℝ) :=
      prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun i _ ↦
        long_upper hA hk h1 (hnode i) (hval i))
    _ = K ^ ((w + (b + d + b) * (c + 3)) * (b + d)) * A.card ^ (b + d) := by
      rw [prod_const, card_univ, Fintype.card_fin, mul_pow, ← pow_mul]
    _ ≤ K ^ (M * b) * A.card ^ (b + d) := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk hcost) (by positivity)
    _ = _ := by rw [mul_pow, ← pow_mul, pow_add]; ring

end Slopes.Interpolation
