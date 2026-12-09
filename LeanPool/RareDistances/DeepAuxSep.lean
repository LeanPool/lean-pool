/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.Chains
public import LeanPool.RareDistances.Separation
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
Lemma 4.4 (Deep vertices), auxiliary file 3: rotation angles, the use of the separation
lemma, and the bound on short sub-chains.
-/

@[expose] public section

open Finset

namespace RareDistances.DeepAux

/-! ### Arcs of rotation angles -/

open scoped Classical in
/-- The index of the arc of angular size `0.01` containing the direction of `a`. -/
noncomputable def bucket (a : ℂ) : ℕ := ⌊(Complex.arg a + Real.pi) / 0.01⌋₊

open scoped Classical in
theorem bucket_lt (a : ℂ) : bucket a < 630 := by
  unfold bucket
  have h1 := Complex.arg_le_pi a
  have h2 := Complex.neg_pi_lt_arg a
  have h3 := Real.pi_lt_d2
  have h0 : (0 : ℝ) ≤ (Complex.arg a + Real.pi) / 0.01 := div_nonneg (by linarith) (by norm_num)
  rw [Nat.floor_lt h0, div_lt_iff₀ (by norm_num)]
  push_cast
  linarith

open scoped Classical in
private theorem abs_sub_le_one_of_floor_eq {s s' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s')
    (h : ⌊s⌋₊ = ⌊s'⌋₊) : |s' - s| ≤ 1 := by
  have h1 := Nat.floor_le hs
  have h1' := Nat.floor_le hs'
  have h2 := Nat.lt_floor_add_one s
  have h2' := Nat.lt_floor_add_one s'
  have hc : (⌊s⌋₊ : ℝ) = ⌊s'⌋₊ := by exact_mod_cast h
  rw [abs_le]
  constructor <;> linarith

open scoped Classical in
/-- Two unit complex numbers in the same arc differ by a rotation of angle at most `0.01`. -/
theorem exists_angle_of_bucket_eq {a a' : ℂ} (ha : ‖a‖ = 1) (ha' : ‖a'‖ = 1)
    (h : bucket a = bucket a') :
    ∃ θ : ℝ, |θ| ≤ 0.01 ∧ a' = Complex.exp (θ * Complex.I) * a := by
  refine ⟨Complex.arg a' - Complex.arg a, ?_, ?_⟩
  · unfold bucket at h
    have hs : (0 : ℝ) ≤ (Complex.arg a + Real.pi) / 0.01 :=
      div_nonneg (by linarith [Complex.neg_pi_lt_arg a]) (by norm_num)
    have hs' : (0 : ℝ) ≤ (Complex.arg a' + Real.pi) / 0.01 :=
      div_nonneg (by linarith [Complex.neg_pi_lt_arg a']) (by norm_num)
    have key := abs_sub_le_one_of_floor_eq hs hs' h
    have e : (Complex.arg a' + Real.pi) / 0.01 - (Complex.arg a + Real.pi) / 0.01 =
        100 * (Complex.arg a' - Complex.arg a) := by ring
    rw [e, abs_le] at key
    rw [abs_le]
    constructor <;> linarith
  · have e := Complex.norm_mul_exp_arg_mul_I a
    have e' := Complex.norm_mul_exp_arg_mul_I a'
    rw [ha, Complex.ofReal_one, one_mul] at e
    rw [ha', Complex.ofReal_one, one_mul] at e'
    calc a' = Complex.exp (Complex.arg a' * Complex.I) := e'.symm
      _ = Complex.exp (((Complex.arg a' - Complex.arg a : ℝ) : ℂ) * Complex.I) *
            Complex.exp (Complex.arg a * Complex.I) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
      _ = Complex.exp (((Complex.arg a' - Complex.arg a : ℝ) : ℂ) * Complex.I) * a := by
          rw [e]

/-! ### Separation of two copies -/

open scoped Classical in
/-- Lemma 4.3 for two congruent copies `z ↦ a z + b` and `z ↦ a' z + b'` of a triple
`P, X, Y` whose rotation parts differ by an angle at most `0.01`. -/
theorem sep_apply {P X Y a b a' b' : ℂ} {d θ : ℝ} (ha : ‖a‖ = 1) (hθ : |θ| ≤ 0.01)
    (haa' : a' = Complex.exp (θ * Complex.I) * a)
    (hne : a * P + b ≠ a' * P + b')
    (hx : dist (a * P + b) (a * X + b) = d) (hy : dist (a * P + b) (a * Y + b) = d)
    (h1 : dist (a' * P + b') (a * X + b) < d) (h2 : dist (a * P + b) (a' * X + b') < d)
    (h3 : dist (a' * P + b') (a * Y + b) < d) (h4 : dist (a * P + b) (a' * Y + b') < d) :
    0.4 * dist X Y ≤ dist (a' * X + b') (a * X + b) := by
  have e : ∀ Z : ℂ, Complex.exp (θ * Complex.I) * (a * Z + b) +
      (b' - Complex.exp (θ * Complex.I) * b) = a' * Z + b' := by
    intro Z
    rw [haa']
    ring
  have hg : Complex.exp (θ * Complex.I) ≠ 1 ∨ b' - Complex.exp (θ * Complex.I) * b ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    obtain ⟨hc1, hc2⟩ := hcon
    have := e P
    rw [hc2, hc1, one_mul, add_zero] at this
    exact hne this
  have key := separation' (p := a * P + b) (x := a * X + b) (y := a * Y + b)
    (a := Complex.exp (θ * Complex.I)) (b := b' - Complex.exp (θ * Complex.I) * b)
    (r := d) (θ := θ)
    (by rw [dist_comm]; exact hx) (by rw [dist_comm]; exact hy) rfl hθ hg
    (by rw [e, dist_comm]; exact h1) (by rw [e, dist_comm]; exact h2)
    (by rw [e, dist_comm]; exact h3) (by rw [e, dist_comm]; exact h4)
  rw [e] at key
  have hXY : dist (a * X + b) (a * Y + b) = dist X Y := by
    rw [dist_eq_norm, dist_eq_norm]
    have : a * X + b - (a * Y + b) = a * (X - Y) := by ring
    rw [this, norm_mul, ha, one_mul]
  rwa [hXY] at key

/-! ### Short sub-chains -/

open scoped Classical in
/-- If consecutive points of a sequence are at least `0.4 ℓ` apart, a stretch of length
at most `ℓ` has at most three points. -/
theorem chain_card_le {m : ℕ} {xs : ℕ → ℂ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hsep : ∀ i, i + 1 < m → 0.4 * ℓ ≤ dist (xs i) (xs (i + 1))) :
    ∀ i k, i ≤ k → k < m → chainLength xs i k ≤ ℓ → k - i + 1 ≤ 3 := by
  intro i k hik hk hlen
  have h1 : ((k - i : ℕ) : ℝ) * (0.4 * ℓ) ≤ chainLength xs i k := by
    unfold chainLength
    have := Finset.card_nsmul_le_sum (Finset.Ico i k) (fun t => dist (xs t) (xs (t + 1)))
      (0.4 * ℓ) (fun t ht => hsep t (by have := Finset.mem_Ico.1 ht; omega))
    rwa [Nat.card_Ico, nsmul_eq_mul] at this
  by_contra hcon
  have h3 : (3 : ℝ) ≤ ((k - i : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ k - i)
  nlinarith

end RareDistances.DeepAux
