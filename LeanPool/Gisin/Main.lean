/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/

/- Lean Pool changed this file to use its module paths and pinned Mathlib. -/
module

public import LeanPool.Gisin.Embed
public import LeanPool.Gisin.Schmidt

/-!
# Gisin's theorem


* `abs_chsh_le_of_isProduct`: a unit product vector satisfies the CHSH inequality,
  `|S| ≤ 2`, for all `±1`-valued observables.
* `exists_chsh_gt_two_of_not_isProduct`: a unit vector that is not a product violates it.
* `gisin`: the two together.

For the violation, split off two Schmidt terms, `Ψ = U D Vᵀ + R` with `D = diag(σ₀, σ₁)`
(`isProduct_or_exists_two_schmidt`). Put `N = σ₀² + σ₁²`, `C = 2σ₀σ₁ > 0`, `r = √(N² + C²)`,
`c = N / r`, `t = C / r`. Alice measures `Z` and `X` on the span of `u₀, u₁`, Bob measures
`cZ + tX` and `cZ - tX` on the span of `v₀, v₁`, and both act as the identity on the orthogonal
complements. The remainder `R` then contributes `2‖R‖² = 2(1 - N)`, and the two Schmidt terms
contribute `2(cN + tC) = 2r`, so `S = 2 + 2(r - N) > 2`.
-/

@[expose] public section

open Matrix

namespace Gisin

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [Fintype m] [DecidableEq m] in
lemma re_star_dotProduct_self [Fintype m] (w : m → ℂ) :
    (star w ⬝ᵥ w).re = ∑ i, ‖w i‖ ^ 2 := by
  rw [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

/-- **The CHSH inequality for product vectors.** -/
theorem abs_chsh_le_of_isProduct (ψ : m × n → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (hp : IsProduct ψ)
    {A₀ A₁ : Matrix m m ℂ} {B₀ B₁ : Matrix n n ℂ} (hA₀ : IsObservable A₀)
    (hA₁ : IsObservable A₁) (hB₀ : IsObservable B₀) (hB₁ : IsObservable B₁) :
    |chsh ψ A₀ A₁ B₀ B₁| ≤ 2 := by
  obtain ⟨a, b, hab⟩ := hp
  have hψ' : ψ = fun p => a p.1 * b p.2 := funext fun p => hab p.1 p.2
  have hαβ : (star a ⬝ᵥ a).re * (star b ⬝ᵥ b).re = 1 := by
    rw [re_star_dotProduct_self, re_star_dotProduct_self, Finset.sum_mul_sum, ← hψ,
      Fintype.sum_prod_type, hψ']
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [norm_mul, mul_pow]
  rw [hψ']
  simp only [chsh, corr_product, Complex.add_re, Complex.sub_re, Complex.mul_re,
    im_of_isObservable hA₀, im_of_isObservable hA₁, im_of_isObservable hB₀,
    im_of_isObservable hB₁, mul_zero, sub_zero]
  have := chsh_real_bound (star_dotProduct_self_re_nonneg a)
    (abs_re_le_of_isObservable hA₀ a) (abs_re_le_of_isObservable hA₁ a)
    (abs_re_le_of_isObservable hB₀ b) (abs_re_le_of_isObservable hB₁ b)
  rwa [hαβ, mul_one] at this

/-- The Pauli matrix `Z`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The Pauli matrix `X`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- `cZ + tX`, an observable when `c² + t² = 1`. -/
noncomputable def rot (c t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![(c : ℂ), t; t, -c]

lemma rot_isHermitian (c t : ℝ) : (rot c t).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot, Complex.conj_ofReal]

lemma rot_mul_self {c t : ℝ} (h : c ^ 2 + t ^ 2 = 1) : rot c t * rot c t = 1 := by
  have h' : (c : ℂ) ^ 2 + (t : ℂ) ^ 2 = 1 := by exact_mod_cast h
  obtain ⟨h00, h01, h10, h11⟩ := Matrix.two_mul_expl (rot c t) (rot c t)
  ext i j
  fin_cases i <;> fin_cases j
  · change (rot c t * rot c t) 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0
    rw [h00, Matrix.one_apply_eq]
    change (c : ℂ) * c + (t : ℂ) * t = 1
    linear_combination h'
  · change (rot c t * rot c t) 0 1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1
    rw [h01, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 from Fin.zero_ne_one)]
    change (c : ℂ) * t + (t : ℂ) * -(c : ℂ) = 0
    ring
  · change (rot c t * rot c t) 1 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0
    rw [h10, Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 from Fin.zero_ne_one.symm)]
    change (t : ℂ) * c + -(c : ℂ) * t = 0
    ring
  · change (rot c t * rot c t) 1 1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1
    rw [h11, Matrix.one_apply_eq]
    change (t : ℂ) * t + -(c : ℂ) * -(c : ℂ) = 1
    linear_combination h'

lemma trace_diagonal (σ : Fin 2 → ℝ) (W W' : Matrix (Fin 2) (Fin 2) ℂ) :
    trace ((diagonal fun k => (σ k : ℂ))ᴴ * (W * diagonal (fun k => (σ k : ℂ)) * W'ᵀ)) =
      ∑ k, ∑ l, (σ k : ℂ) * σ l * W k l * W' k l := by
  simp only [trace, diag_apply, diagonal_conjTranspose, diagonal_mul, Pi.star_apply,
    Complex.star_def, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_diagonal, transpose_apply]
  ring

omit [Fintype m] in
lemma embed_one (U : Matrix m (Fin 2) ℂ) : embed U 1 = 1 := by
  simp [embed]

/-- **Gisin's theorem, the violation.** A unit vector that is not a product violates the CHSH
inequality. -/
theorem exists_chsh_gt_two_of_not_isProduct (ψ : m × n → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (hp : ¬ IsProduct ψ) :
    ∃ A₀ A₁ B₀ B₁, IsObservable A₀ ∧ IsObservable A₁ ∧ IsObservable B₀ ∧ IsObservable B₁ ∧
      2 < chsh ψ A₀ A₁ B₀ B₁ := by
  obtain ⟨U, V, σ, R, hU, hV, hσ, hΨ, hUR, hRV⟩ :=
    (isProduct_or_exists_two_schmidt ψ).resolve_left hp
  set N := σ 0 ^ 2 + σ 1 ^ 2 with hN
  set C := 2 * σ 0 * σ 1 with hC
  have hNpos : 0 < N := by have := hσ 0; positivity
  have hCpos : 0 < C := by have := hσ 0; have := hσ 1; positivity
  set r := Real.sqrt (N ^ 2 + C ^ 2) with hr
  have hrpos : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = N ^ 2 + C ^ 2 := Real.sq_sqrt (by positivity)
  have hrN : N < r := by
    rw [hr]
    calc N = Real.sqrt (N ^ 2) := (Real.sqrt_sq hNpos.le).symm
      _ < Real.sqrt (N ^ 2 + C ^ 2) := Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  set c := N / r
  set t := C / r
  have hct : c ^ 2 + t ^ 2 = 1 := by
    simp only [c, t, div_pow]; rw [← add_div, ← hr2, div_self (by positivity)]
  have hcN : c * N + t * C = r := by
    simp only [c, t]; field_simp; nlinarith [hr2]
  have hZ := rot_isHermitian 1 0
  have hX := rot_isHermitian 0 1
  refine ⟨embed U (rot 1 0), embed U (rot 0 1), embed V (rot c t), embed V (rot c (-t)),
    embed_isObservable hU hZ (rot_mul_self (by norm_num)),
    embed_isObservable hU hX (rot_mul_self (by norm_num)),
    embed_isObservable hV (rot_isHermitian _ _) (rot_mul_self hct),
    embed_isObservable hV (rot_isHermitian _ _) (rot_mul_self (by rw [neg_sq]; exact hct)), ?_⟩
  -- the remainder: `‖R‖² = 1 - N`
  have hT : trace (Rᴴ * R) = ((1 - N : ℝ) : ℂ) := by
    have h1 := corr_embed hU hV hΨ hUR hRV 1 1
    rw [embed_one, embed_one, trace_diagonal, corr_eq_trace] at h1
    simp only [Matrix.one_mul, transpose_one, Matrix.mul_one] at h1
    rw [trace_conjTranspose_mul_self, hψ] at h1
    simp only [Fin.sum_univ_two, one_apply_eq, one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), mul_one, mul_zero, add_zero] at h1
    rw [hN]; push_cast at h1 ⊢
    linear_combination -h1
  have hS : corr ψ (embed U (rot 1 0)) (embed V (rot c t)) +
      corr ψ (embed U (rot 1 0)) (embed V (rot c (-t))) +
      corr ψ (embed U (rot 0 1)) (embed V (rot c t)) -
      corr ψ (embed U (rot 0 1)) (embed V (rot c (-t))) =
      ((2 * (c * N + t * C) + 2 * (1 - N) : ℝ) : ℂ) := by
    simp only [corr_embed hU hV hΨ hUR hRV, trace_diagonal, hT, Fin.sum_univ_two, rot]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
      Fin.isValue]
    simp only [hN, hC]
    push_cast
    ring
  rw [chsh, hS, Complex.ofReal_re, hcN]
  linarith

/-- **Gisin's theorem.** A unit vector of two finite-dimensional systems violates the CHSH
inequality, for some choice of `±1`-valued observables, if and only if it is not a product
vector. -/
theorem gisin (ψ : m × n → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    ¬ IsProduct ψ ↔ ∃ A₀ A₁ B₀ B₁, IsObservable A₀ ∧ IsObservable A₁ ∧ IsObservable B₀ ∧
      IsObservable B₁ ∧ 2 < chsh ψ A₀ A₁ B₀ B₁ := by
  refine ⟨exists_chsh_gt_two_of_not_isProduct ψ hψ, ?_⟩
  rintro ⟨A₀, A₁, B₀, B₁, hA₀, hA₁, hB₀, hB₁, h⟩ hp
  have := abs_chsh_le_of_isProduct ψ hψ hp hA₀ hA₁ hB₀ hB₁
  linarith [le_abs_self (chsh ψ A₀ A₁ B₀ B₁)]

end Gisin
