/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Reznick.Inverse
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Reznick.Kellogg
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Nonnegativity of Reznick's inverse form

Let `p` be a form of degree `d` in `n = |ι| ≥ 1` variables with `p ≥ λ > 0` on the unit sphere,
and `F` Reznick's inverse form of `p` for `r` (`SoS.Reznick.invForm`). Then `F ≥ 0` everywhere:

* `SoS.Reznick.eval_invForm_nonneg`: if `p ≤ Λ` on the unit sphere and
  `n d (d - 1) Λ ≤ 2 log 2 · λ (n + 2r + d)`;
* `SoS.Reznick.eval_invForm_nonneg_of_coeffNorm1`: if `d (d - 1) ‖p‖₁ ≤ 2 log 2 · λ (n + 2r + d)`.

**Proof.** If `|Δ^ℓ p| ≤ c^ℓ (d)_{2ℓ} K` on the unit sphere (`c = n`, `K = Λ` by Kellogg's
inequality, `SoS.Reznick.abs_eval_lap_pow_le`; `c = 1`, `K = ‖p‖₁` by
`SoS.Reznick.coeffNorm1_lap_pow_le`), then on the sphere, with `x = c d (d - 1)/(2 (n + 2r + d))`,
`(d)_{2ℓ} ≤ (d (d - 1))^ℓ` and `(n/2 + r + d - 1)_ℓ ≥ ((n + 2r + d)/2)^ℓ` for `ℓ ≤ d/2`,
`F ≥ p - K ∑_{ℓ ≥ 1} x^ℓ/ℓ! ≥ λ - K (e^x - 1) ≥ λ - K (2^ε - 1) ≥ 0`, `ε = λ/K ≤ 1`, by
`x ≤ ε log 2` and `2^ε ≤ 1 + ε`. Off the sphere, `F(y) = |y|^d F(y/|y|)`.
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

namespace Reznick

/-- The unit sphere is not empty: a unit coordinate vector lies on it. -/
theorem exists_sum_sq_eq_one {ι : Type*} [Fintype ι] [Nonempty ι] :
    ∃ u : ι → ℝ, ∑ i, u i ^ 2 = 1 := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨Pi.single i 1, ?_⟩
  rw [Fintype.sum_eq_single i fun j hj ↦ by simp [hj]]
  simp

namespace Positivity

open scoped Nat

variable {ι : Type*} [Fintype ι]

/-- Every `y` is `s u` for some `s ≥ 0` and `u` on the unit sphere. -/
private theorem exists_eq_smul_sphere [Nonempty ι] (y : ι → ℝ) :
    ∃ s : ℝ, 0 ≤ s ∧ ∃ u : ι → ℝ, ∑ i, u i ^ 2 = 1 ∧ y = s • u := by
  have hy : 0 ≤ ∑ i, y i ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg _
  rcases (Real.sqrt_nonneg (∑ i, y i ^ 2)).eq_or_lt with h | h
  · obtain ⟨u, hu⟩ := exists_sum_sq_eq_one (ι := ι)
    refine ⟨0, le_rfl, u, hu, ?_⟩
    have h0 := (sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (y i)).1
      (Real.sqrt_eq_zero hy |>.1 h.symm)
    ext i
    simpa using h0 i (mem_univ i)
  · refine ⟨_, h.le, (√(∑ i, y i ^ 2))⁻¹ • y, ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum, inv_pow, Real.sq_sqrt hy]
      exact inv_mul_cancel₀ (Real.sqrt_pos.1 h).ne'
    · rw [smul_smul, mul_inv_cancel₀ h.ne', one_smul]

/-- A form that is `≥ 0` on the unit sphere is `≥ 0` everywhere. -/
private theorem eval_nonneg_of_sphere [Nonempty ι] {F : MvPolynomial ι ℝ} {d : ℕ}
    (hF : F.IsHomogeneous d) (h : ∀ u : ι → ℝ, ∑ i, u i ^ 2 = 1 → 0 ≤ eval u F) (y : ι → ℝ) :
    0 ≤ eval y F := by
  obtain ⟨s, hs, u, hu, rfl⟩ := exists_eq_smul_sphere y
  rw [hF.eval_smul]
  exact mul_nonneg (pow_nonneg hs d) (h u hu)

/-- On the unit sphere, `F = ∑_{ℓ ≤ d/2} (-1)^ℓ Δ^ℓ p / (4^ℓ ℓ! (n/2 + r + d - 1)_ℓ)`. -/
private theorem eval_invForm_of_sphere (p : MvPolynomial ι ℝ) (d r : ℕ) {u : ι → ℝ}
    (hu : ∑ i, u i ^ 2 = 1) :
    eval u (invForm p d r) = ∑ l ∈ range (d / 2 + 1),
      (-1) ^ l / (4 ^ l * l ! * invDenom (Fintype.card ι) r d l) * eval u ((lap ^ l) p) := by
  have h : eval u (normSq : MvPolynomial ι ℝ) = 1 := by simp [normSq, hu]
  simp only [invForm, map_sum, smul_eval, eval_mul, eval_pow, h, one_pow, one_mul]

/-- `(d)_{2m} ≤ (d (d - 1))^m`. -/
private theorem descFactorial_two_mul_le (d m : ℕ) :
    d.descFactorial (2 * m) ≤ (d * (d - 1)) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.descFactorial_succ, Nat.descFactorial_succ,
      pow_succ']
    calc (d - (2 * m + 1)) * ((d - 2 * m) * d.descFactorial (2 * m))
        = (d - 2 * m) * (d - (2 * m + 1)) * d.descFactorial (2 * m) := by ring
      _ ≤ d * (d - 1) * (d * (d - 1)) ^ m :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) ih

/-- `((n + 2r + d)/2)^m ≤ (n/2 + r + d - 1)_m` for `m ≤ d/2`. -/
private theorem pow_le_invDenom (n r d : ℕ) {m : ℕ} (hm : m ≤ d / 2) :
    (((n : ℝ) + 2 * r + d) / 2) ^ m ≤ invDenom n r d m := by
  rw [← card_range m, ← prod_const, invDenom, card_range]
  refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun k hk ↦ ?_
  have hk' : 2 * (k + 1) ≤ d := by rw [mem_range] at hk; omega
  have : 2 * ((k : ℝ) + 1) ≤ d := by exact_mod_cast hk'
  linarith

/-- A term of `F` on the unit sphere: if `|e| ≤ c^m (d)_{2m} K` and `m ≤ d/2`, then
`|(-1)^m e / (4^m m! (n/2 + r + d - 1)_m)| ≤ K x^m/m!`, `x = c d (d - 1)/(2 (n + 2r + d))`. -/
private theorem abs_term_le {n r d m : ℕ} (hm : m ≤ d / 2) {c K e : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K)
    (he : |e| ≤ c ^ m * d.descFactorial (2 * m) * K) (hN : 0 < (n : ℝ) + 2 * r + d) :
    |(-1) ^ m / (4 ^ m * m ! * invDenom n r d m) * e| ≤
      K * ((c * ((d * (d - 1) : ℕ) : ℝ) / (2 * (n + 2 * r + d))) ^ m / m !) := by
  have hD0 : 0 < invDenom n r d m := invDenom_pos n r d hm
  have h4 : (2 * ((n : ℝ) + 2 * r + d)) ^ m * m ! ≤ 4 ^ m * m ! * invDenom n r d m := by
    rw [mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (2 * ((n : ℝ) + 2 * r + d)) ^ m = 4 ^ m * (((n : ℝ) + 2 * r + d) / 2) ^ m := by
          rw [← mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_invDenom n r d hm) (by positivity)
  have hdf : (d.descFactorial (2 * m) : ℝ) ≤ ((d * (d - 1) : ℕ) : ℝ) ^ m := by
    exact_mod_cast descFactorial_two_mul_le d m
  have he' : |e| ≤ c ^ m * ((d * (d - 1) : ℕ) : ℝ) ^ m * K := he.trans (by gcongr)
  rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
  calc 1 / (4 ^ m * m ! * invDenom n r d m) * |e|
      ≤ 1 / ((2 * ((n : ℝ) + 2 * r + d)) ^ m * m !) *
          (c ^ m * ((d * (d - 1) : ℕ) : ℝ) ^ m * K) :=
        mul_le_mul (one_div_le_one_div_of_le (by positivity) h4) he' (abs_nonneg _)
          (by positivity)
    _ = _ := by rw [div_pow, mul_pow]; field_simp; ring

/-- On the unit sphere, `F ≥ 0` when `|Δ^ℓ p| ≤ c^ℓ (d)_{2ℓ} K` there for every `ℓ` and
`c d (d - 1) K ≤ 2 log 2 · λ (n + 2r + d)`. -/
private theorem eval_invForm_nonneg_of_sphere [Nonempty ι] {p : MvPolynomial ι ℝ} {d : ℕ}
    {lam : ℝ} (hlam : 0 < lam) (hlo : ∀ u : ι → ℝ, ∑ i, u i ^ 2 = 1 → lam ≤ eval u p)
    {c K : ℝ} (hc : 0 ≤ c) (hK : ∀ (l : ℕ) (u : ι → ℝ), ∑ i, u i ^ 2 = 1 →
      |eval u ((lap ^ l) p)| ≤ c ^ l * d.descFactorial (2 * l) * K) {r : ℕ}
    (hr : c * ((d * (d - 1) : ℕ) : ℝ) * K ≤
      2 * Real.log 2 * lam * (Fintype.card ι + 2 * r + d))
    {u : ι → ℝ} (hu : ∑ i, u i ^ 2 = 1) : 0 ≤ eval u (invForm p d r) := by
  have hN : 0 < (Fintype.card ι : ℝ) + 2 * r + d :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (Nat.cast_pos.2 Fintype.card_pos)
      (by positivity)) (by positivity)
  obtain ⟨u0, hu0⟩ := exists_sum_sq_eq_one (ι := ι)
  have hlK : lam ≤ K := by
    have h := hK 0 u0 hu0
    simp only [pow_zero, one_apply_eq_self, mul_zero, Nat.descFactorial_zero, Nat.cast_one,
      one_mul] at h
    exact (hlo u0 hu0).trans ((le_abs_self _).trans h)
  have hK0 : 0 < K := hlam.trans_le hlK
  set x := c * ((d * (d - 1) : ℕ) : ℝ) / (2 * ((Fintype.card ι : ℝ) + 2 * r + d)) with hx_def
  have hx0 : 0 ≤ x := by positivity
  have hx : x ≤ Real.log 2 * (lam / K) := by
    rw [mul_div_assoc', le_div_iff₀ hK0, hx_def, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hexp : Real.exp x ≤ 1 + lam / K := by
    have h2 := rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num)
      (div_nonneg hlam.le hK0.le) ((div_le_one hK0).2 hlK)
    rw [one_add_one_eq_two, mul_one, Real.rpow_def_of_pos two_pos] at h2
    exact (Real.exp_le_exp.2 hx).trans h2
  have hsum : ∑ l ∈ range (d / 2), K * (x ^ (l + 1) / (l + 1)!) ≤ K * (Real.exp x - 1) := by
    have h := Real.sum_le_exp_of_nonneg hx0 (d / 2 + 1)
    rw [sum_range_succ'] at h
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (by linarith) hK0.le
  have hKe : K * (Real.exp x - 1) ≤ lam :=
    calc K * (Real.exp x - 1) ≤ K * (lam / K) := mul_le_mul_of_nonneg_left (by linarith) hK0.le
      _ = lam := mul_div_cancel₀ lam hK0.ne'
  have hterm := sum_le_sum fun l (hl : l ∈ range (d / 2)) ↦ neg_le_of_abs_le
    (abs_term_le (n := Fintype.card ι) (r := r) (show l + 1 ≤ d / 2 by rw [mem_range] at hl; omega)
      hc hK0.le (hK (l + 1) u hu) hN)
  rw [sum_neg_distrib, ← hx_def] at hterm
  have hD : invDenom (Fintype.card ι) r d 0 = 1 := prod_range_zero _
  rw [eval_invForm_of_sphere p d r hu, sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, hD, div_one,
    one_apply_eq_self, one_mul]
  linarith [hlo u hu]

end Positivity

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Reznick's inverse form is nonnegative when `λ ≤ p ≤ Λ` on the unit sphere and
`n d (d - 1) Λ ≤ 2 log 2 · λ (n + 2r + d)`. -/
theorem eval_invForm_nonneg {p : MvPolynomial ι ℝ} {d : ℕ} (hp : p.IsHomogeneous d) {lam Lam : ℝ}
    (hlam : 0 < lam) (hlo : ∀ u : ι → ℝ, ∑ i, u i ^ 2 = 1 → lam ≤ eval u p)
    (hhi : ∀ u : ι → ℝ, ∑ i, u i ^ 2 = 1 → eval u p ≤ Lam) {r : ℕ}
    (hr : (Fintype.card ι : ℝ) * ((d * (d - 1) : ℕ) : ℝ) * Lam ≤
      2 * Real.log 2 * lam * (Fintype.card ι + 2 * r + d)) (y : ι → ℝ) :
    0 ≤ eval y (invForm p d r) := by
  refine Positivity.eval_nonneg_of_sphere (invForm_isHomogeneous hp r) (fun u hu ↦ ?_) y
  have hM : ∀ u : ι → ℝ, ∑ i, u i ^ 2 = 1 → |eval u p| ≤ Lam := fun u hu ↦
    (abs_of_pos (hlam.trans_le (hlo u hu))).trans_le (hhi u hu)
  exact Positivity.eval_invForm_nonneg_of_sphere hlam hlo (Nat.cast_nonneg _)
    (fun l v hv ↦ abs_eval_lap_pow_le hp hM l hv) hr hu

/-- Reznick's inverse form is nonnegative when `λ ≤ p` on the unit sphere and
`d (d - 1) ‖p‖₁ ≤ 2 log 2 · λ (n + 2r + d)`. -/
theorem eval_invForm_nonneg_of_coeffNorm1 {p : MvPolynomial ι ℝ} {d : ℕ}
    (hp : p.IsHomogeneous d) {lam : ℝ} (hlam : 0 < lam)
    (hlo : ∀ u : ι → ℝ, ∑ i, u i ^ 2 = 1 → lam ≤ eval u p) {r : ℕ}
    (hr : ((d * (d - 1) : ℕ) : ℝ) * coeffNorm1 p ≤
      2 * Real.log 2 * lam * (Fintype.card ι + 2 * r + d)) (y : ι → ℝ) :
    0 ≤ eval y (invForm p d r) := by
  refine Positivity.eval_nonneg_of_sphere (invForm_isHomogeneous hp r) (fun u hu ↦ ?_) y
  refine Positivity.eval_invForm_nonneg_of_sphere hlam hlo zero_le_one (fun l v hv ↦ ?_)
    (by rwa [one_mul]) hu
  have hb : ∀ i, |v i| ≤ 1 := fun i ↦ (sq_le_one_iff_abs_le_one _).1
    (hv ▸ single_le_sum (fun j _ ↦ sq_nonneg (v j)) (mem_univ i))
  calc |eval v ((lap ^ l) p)| ≤ coeffNorm1 ((lap ^ l) p) * 1 ^ (d - 2 * l) :=
        abs_eval_le_of_isHomogeneous (isHomogeneous_lap_pow hp l) hb
    _ ≤ _ := by rw [one_pow, mul_one, one_pow, one_mul]; exact coeffNorm1_lap_pow_le hp l

end Reznick

end SoS
