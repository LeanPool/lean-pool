/-
Copyright (c) 2026 Eric Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Li
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.RationalSlopeExponents.Width
public import LeanPool.RationalSlopeExponents.Recover

/-!
# A scalar interpolation inequality with no interpolation cost

The two rows of evaluation at each node are bounded by Horner's rule
on sets of independent inputs. The multiplier f(u) is paid once per
node by a Ruzsa triangle estimate. The 2b samples need only determine the
polynomial, so the cost of computing its coefficients never enters.
-/

@[expose] public section

open Finset
noncomputable section
namespace Slopes.Interpolation
open Dilates Slopes.Dilation Slopes.Strips
variable {A : Finset ℚ} {f : ℚ → ℚ} {b n c w : ℕ} {K r : ℝ}

open Classical in
lemma poly_sub (t : ℚ) (n : ℕ) (x y : ℕ → ℚ) :
    poly t n (fun i ↦ x i - y i) = poly t n x - poly t n y := by
  simp only [poly, mul_sub, sum_sub_distrib]

open Classical in
/-- The difference of polynomial-value layers used for one interpolation sample. -/
def row (A : Finset ℚ) (f : ℚ → ℚ) (b : ℕ) (r t : ℚ) :=
  minus (layer (t - r) (b + b) A) (scale (f t) (layer (t - r) b A))

open Classical in
lemma row_upper {r t : ℚ} (hA : A.Nonempty) (hk : 1 ≤ K) (h1 : Good A 1 K)
    (hu : Good A (t - r) (K ^ c)) (hv : Good A (f t) (K ^ w)) :
    ((row A f b r t).card : ℝ) ≤ K ^ (w + 3 * b * (c + 3)) * A.card := by
  have h := Width.product hA hk (width_layer hA hk h1 hu (b + b))
    (Width.multiply hA hk (width_layer hA hk h1 hu b) hv)
  rwa [show (b + b) * (c + 3) + (w + b * (c + 3)) = w + 3 * b * (c + 3) by ring] at h

open Classical in
lemma digit_fin {k : ℕ} (a : Fin k → ↥A) (j : Fin k) :
    digit a j.val = (a j).val := by simp only [digit, dite_eq_left j.isLt]

open Classical in
lemma row_lower (A : Finset ℚ) {r : ℚ} (hb : 0 < b) (hf : Low b f)
    {u : Fin (b + b) → ℚ} (hu : Function.Injective u) (hr : ∀ i, u i ≠ r) :
    (minus A (scale (f r) A)).card ^ b * A.card ^ b ≤ ∏ i, (row A f b r (u i)).card := by
  let D := minus A (scale (f r) A)
  have hw (d : ↥D) : ∃ x y : ↥A, y.val - f r * x.val = d.val := by
    obtain ⟨y, hy, z, hz, h⟩ := minus_iff.mp d.property
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩, h⟩
  choose x y he using hw
  let Z := (Fin b → ↥D) × (Fin b → ↥A)
  let X (z : Z) : Fin b → ↥A := fun j ↦ x (z.1 j)
  let Y (z : Z) : Fin (b + b) → ↥A := Fin.addCases (fun j ↦ y (z.1 j)) z.2
  let W (z : Z) : ∀ i, ↥(row A f b r (u i)) := fun i ↦
    ⟨poly (u i - r) (b + b) (digit (Y z)) - f (u i) * poly (u i - r) b (digit (X z)),
      minus_iff.mpr ⟨_, mem_image_of_mem _ (mem_univ (Y z)), _,
        mem_image_of_mem _ (mem_image_of_mem _ (mem_univ (X z))), rfl⟩⟩
  have inj : Function.Injective W := by
    intro z v h
    let a (i : ℕ) := digit (X z) i - digit (X v) i
    let d (i : ℕ) := digit (Y z) i - digit (Y v) i
    have hpoly (i : Fin (b + b)) : poly (u i - r) (b + b) d = f (u i) * poly (u i - r) b a := by
      have hh := congrArg Subtype.val (congrFun h i)
      simp only [W] at hh
      unfold a d
      rw [poly_sub, poly_sub, mul_sub]
      linarith
    have ha (j : Fin b) : a j.val = (x (z.1 j)).val - (x (v.1 j)).val := by
      simp only [a, digit, dite_eq_left j.isLt, X]
    have hd (j : Fin b) : d j.val = (y (z.1 j)).val - (y (v.1 j)).val := by
      change digit (Y z) (j.castAdd b).val - digit (Y v) (j.castAdd b).val = _
      rw [digit_fin, digit_fin]
      simp only [Y, Fin.addCases_left]
    have hj (j : Fin b) (heq : d j.val = f r * a j.val) : z.1 j = v.1 j := by
      apply Subtype.ext
      rw [← he, ← he]
      rw [ha, hd] at heq
      linarith
    have hz : ∀ i < b, d i = f r * a i → a i = 0 ∧ d i = 0 := by
      intro i hi eqn
      let j : Fin b := ⟨i, hi⟩
      change a j.val = 0 ∧ d j.val = 0
      rw [ha, hd, hj j eqn, sub_self, sub_self]
      exact ⟨rfl, rfl⟩
    obtain ⟨h1, h2⟩ := decode hf hb hu hr le_rfl (Nat.le_add_right ..) le_rfl a d hpoly hz
    apply Prod.ext
    · funext j
      exact hj j (by rw [h1 _ j.isLt, h2 _ (by omega), mul_zero])
    · funext j
      have hx := h2 _ (Fin.natAdd b j).isLt
      apply Subtype.ext
      unfold d at hx
      rw [digit_fin, digit_fin] at hx
      simpa only [Y, Fin.addCases_right, sub_eq_zero] using hx
  simpa only [Z, D, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    Fintype.card_pi] using Fintype.card_le_of_injective _ inj

open Classical in
theorem interpolate {r : ℚ} (hA : A.Nonempty) (hk : 1 ≤ K) (h1 : Good A 1 K)
    (hb : 0 < b) (hf : Low b f)
    {u : Fin (b + b) → ℚ} (hu : Function.Injective u) (hr : ∀ i, u i ≠ r)
    (hnode : ∀ i, Good A (u i - r) (K ^ c)) (hval : ∀ i, Good A (f (u i)) (K ^ w)) :
    Good A (f r) (K ^ (2 * (w + 3 * b * (c + 3)))) := by
  have hp : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr hA
  have hn : 0 ≤ K := by linarith
  unfold Good
  apply le_of_pow_le_pow_left₀ hb.ne' (by positivity)
  apply le_of_mul_le_mul_right _ (pow_pos hp b)
  calc
    _ ≤ ∏ i, ((row A f b r (u i)).card : ℝ) := by exact_mod_cast row_lower A hb hf hu hr
    _ ≤ ∏ _ : Fin (b + b), K ^ (w + 3 * b * (c + 3)) * (A.card : ℝ) :=
      prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun i _ ↦
        row_upper hA hk h1 (hnode i) (hval i))
    _ = _ := by
      rw [prod_const, card_univ, Fintype.card_fin, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
        show (w + 3 * b * (c + 3)) * (b + b) = 2 * (w + 3 * b * (c + 3)) * b by ring,
          pow_add (A.card : ℝ)]
      ring

end Slopes.Interpolation
