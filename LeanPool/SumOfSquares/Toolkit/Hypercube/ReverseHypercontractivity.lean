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

public import LeanPool.SumOfSquares.Toolkit.Hypercube.Cube
public import LeanPool.SumOfSquares.Toolkit.Hypercube.ReverseHypercontractivity.Forms
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Reverse hypercontractivity on the hypercube

Points `x, y` of the cube `ι → Bool` are `ρ`-correlated (`SoS.Cube.corrWeight`) when the pairs
`(xᵢ, yᵢ)` are independent pairs of uniform bits, equal with probability `(1 + ρ)/2`. For truth
tables `f(x) = X (inl x)`, `g(y) = X (inr y)`, and `E` the average over the `2^n` points, `n = |ι|`:

* **Reverse hypercontractivity** (`SoS.Derives.reverse_hypercontractive`): for `k, l ≥ 1` and
  `4kl ρ² ≤ (2k - 1)(2l - 1)` (so `|ρ| < 1`; `ρ` may be negative),
  `E[f(x)^{2k} g(y)^{2l}] ≥ E[f]^{2k} E[g]^{2l}`, from no hypotheses (`q = 0`), in degree
  `2k + 2l` and size `2`. The threshold is sharp: if `4kl ρ² > (2k - 1)(2l - 1)`, then
  `f = 1 + ε (-1)^{x₁}` and `g = 1 - cε (-1)^{y₁}` with `c = 2kρ/(2l - 1)` violate the inequality
  for small `ε`, as the difference is `ε² k ((2k - 1)(2l - 1) - 4kl ρ²)/(2l - 1) + O(ε³)`.

**Proof.** By induction on the coordinates. Splitting off a coordinate, the correlated average is
a combination, with weights `(1 ± ρ)/4`, of the four correlated averages of the restrictions
`fₐ, g_b` (`a, b ∈ {0, 1}`) to the other coordinates. The induction hypothesis bounds them by
`E[fₐ]^{2k} E[g_b]^{2l}`, and the two-point inequality at `Fₐ = E[fₐ]`, `G_b = E[g_b]` finishes,
since `E[f] = (E[f₀] + E[f₁])/2`.

The two-point inequality (the case `n = 1`, with any polynomials `F₀, F₁, G₀, G₁` as the values)
holds for `|ρ| ≤ θ = σ_k σ_l`, `σ_m = √(1 - 1/(2m))`. Its difference `T_ρ(F, G)` is affine in
`ρ`, and `T_{-ρ}(F, G) = T_ρ(F, (G₁, G₀))`, so at `ρ = λθ`, `|λ| ≤ 1`, it is
`(1 + λ)/2 · T_θ(F, G) + (1 - λ)/2 · T_θ(F, (G₁, G₀))`. For `m ≥ 1` and `p± = (1 ± σ_m)/2` there
are forms `Uᵣ, Vᵣ` with `∑ᵣ Uᵣ² = p₊ F₀^{2m} + p₋ F₁^{2m}`, `∑ᵣ Vᵣ² = p₋ F₀^{2m} + p₊ F₁^{2m}`, and
`∑ᵣ Uᵣ Vᵣ = E[F]^{2m}` (`SoS.Cube.ReverseHC.exists_forms`, from a factorization of polynomial
matrices). With these forms `Uᵣ, Vᵣ` for `F` and `m = k`, and `U'ₛ, V'ₛ` for `G` and `m = l`,

  `2 T_θ = ∑_{r,s} (Uᵣ U'ₛ - Vᵣ V'ₛ)²`,

as `p₊ p'₊ + p₋ p'₋ = (1 + θ)/2` and `p₊ p'₋ + p₋ p'₊ = (1 - θ)/2`.

## References

* [M. Kauers, R. O'Donnell, L.-Y. Tan, and Y. Zhou, *Hypercontractive inequalities via SOS, and the
  Frankl–Rödl graph*][KOTZ16]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

namespace Cube

/-- The probability of the pair `(x, y)` under `ρ`-correlated sampling:
`∏ᵢ (1 + ρ (-1)^{xᵢ} (-1)^{yᵢ}) / 4`. -/
noncomputable def corrWeight {ι : Type*} [Fintype ι] (ρ : ℝ) (x y : ι → Bool) : ℝ :=
  ∏ i, (1 + ρ * sgn (x i) * sgn (y i)) / 4

/-- The weights of `ρ`-correlated sampling are nonnegative for `|ρ| ≤ 1`. -/
theorem corrWeight_nonneg {ι : Type*} [Fintype ι] {ρ : ℝ} (hρ : |ρ| ≤ 1) (x y : ι → Bool) :
    0 ≤ corrWeight ρ x y := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hρ
  exact prod_nonneg fun i _ ↦ div_nonneg (by cases x i <;> cases y i <;> simp [sgn] <;> linarith)
    (by norm_num)

/-- The weights of `ρ`-correlated sampling sum to `1`. -/
theorem sum_sum_corrWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : ℝ) :
    ∑ x : ι → Bool, ∑ y : ι → Bool, corrWeight ρ x y = 1 := by
  have h : ∀ x : ι → Bool, ∑ y, corrWeight ρ x y =
      ∏ i, ∑ b : Bool, (1 + ρ * sgn (x i) * sgn b) / 4 := fun x ↦ by
    rw [Fintype.prod_sum]
    rfl
  simp_rw [h]
  rw [← Fintype.prod_sum (fun _ (a : Bool) ↦ ∑ b : Bool, (1 + ρ * sgn a * sgn b) / 4)]
  refine prod_eq_one fun i _ ↦ ?_
  simp [sgn]
  ring

end Cube

variable {κ : Type*}

/-! ### The two-point inequality -/

/-- `E[F(x)^{2k} G(y)^{2l}] - E[F]^{2k} E[G]^{2l}` for `ρ`-correlated bits `(x, y)` (equal with
probability `(1 + ρ)/2`) and functions `F = (F₀, F₁)`, `G = (G₀, G₁)` of one bit. -/
private noncomputable def twoPoint (k l : ℕ) (ρ : ℝ) (F₀ F₁ G₀ G₁ : MvPolynomial κ ℝ) :
    MvPolynomial κ ℝ :=
  C ((1 + ρ) / 4) * (F₀ ^ (2 * k) * G₀ ^ (2 * l) + F₁ ^ (2 * k) * G₁ ^ (2 * l)) +
    C ((1 - ρ) / 4) * (F₀ ^ (2 * k) * G₁ ^ (2 * l) + F₁ ^ (2 * k) * G₀ ^ (2 * l)) -
    (C (1 / 2) * (F₀ + F₁)) ^ (2 * k) * (C (1 / 2) * (G₀ + G₁)) ^ (2 * l)

/-- `∑_{r,s} (aᵣ bₛ - cᵣ dₛ)² = (∑ a²)(∑ b²) + (∑ c²)(∑ d²) - 2 (∑ a c)(∑ b d)`. -/
private theorem sum_sum_sub_sq {α β : Type*} [Fintype α] [Fintype β] (a c : α → MvPolynomial κ ℝ)
    (b d : β → MvPolynomial κ ℝ) :
    ∑ r, ∑ s, (a r * b s - c r * d s) ^ 2 = (∑ r, a r ^ 2) * (∑ s, b s ^ 2) +
      (∑ r, c r ^ 2) * (∑ s, d s ^ 2) - 2 * ((∑ r, a r * c r) * ∑ s, b s * d s) := by
  rw [sum_mul_sum, sum_mul_sum, sum_mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun s _ ↦ by ring

/-- The forms at `x = (P - Q)/2`, `y = (P + Q)/2`: `y + x = P` and `y - x = Q`. -/
private theorem aeval_half (P Q : MvPolynomial κ ℝ) (c c' : ℝ) (n : ℕ) :
    aeval (R := ℝ) ![C (1 / 2) * (P - Q), C (1 / 2) * (P + Q)]
      (C c * (X 1 + X 0) ^ n + C c' * (X 1 - X 0) ^ n : MvPolynomial (Fin 2) ℝ) =
        C c * P ^ n + C c' * Q ^ n := by
  have h2 : (C (1 / 2 : ℝ) : MvPolynomial κ ℝ) * 2 = 1 := C_half_mul_two
  have e₁ : C (1 / 2) * (P + Q) + C (1 / 2) * (P - Q) = P := by linear_combination P * h2
  have e₂ : C (1 / 2) * (P + Q) - C (1 / 2) * (P - Q) = Q := by linear_combination Q * h2
  simp only [map_add, map_mul, map_pow, map_sub, aeval_C, aeval_X, MvPolynomial.algebraMap_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, e₁, e₂]

/-- **The two-point inequality at `ρ = λστ`**, for `σ² = 1 - 1/(2k)`, `τ² = 1 - 1/(2l)`, and
`|λ| ≤ 1`: with the forms `Uᵣ, Vᵣ` of `SoS.Cube.ReverseHC.exists_forms` for `F` and `U'ₛ, V'ₛ`
for `G`, the difference is `(1 + λ)/4 ∑_{r,s} (Uᵣ U'ₛ - Vᵣ V'ₛ)²` plus the same with `G₀ ↔ G₁`
and weight `(1 - λ)/4`. -/
private theorem isSumSq_twoPoint_mul {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {σ τ lam : ℝ}
    (hσ : σ ^ 2 = 1 - 1 / (2 * k)) (hτ : τ ^ 2 = 1 - 1 / (2 * l)) (hlam : |lam| ≤ 1)
    (F₀ F₁ G₀ G₁ : MvPolynomial κ ℝ) : IsSumSq (twoPoint k l (lam * σ * τ) F₀ F₁ G₀ G₁) := by
  obtain ⟨U, V, -, -, hUU, hVV, hUV⟩ := Cube.ReverseHC.exists_forms hk hσ
  obtain ⟨U', V', -, -, hUU', hVV', hUV'⟩ := Cube.ReverseHC.exists_forms hl hτ
  set e₁ := aeval (R := ℝ) ![C (1 / 2) * (F₀ - F₁), C (1 / 2) * (F₀ + F₁)]
  set e₂ := aeval (R := ℝ) ![C (1 / 2) * (G₀ - G₁), C (1 / 2) * (G₀ + G₁)]
  set e₃ := aeval (R := ℝ) ![C (1 / 2) * (G₁ - G₀), C (1 / 2) * (G₁ + G₀)]
  have hsq : ∀ (e : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial κ ℝ) (W : Fin 3 × Bool → _),
      ∑ r, e (W r) ^ 2 = e (∑ r, W r ^ 2) := fun e W ↦ by simp only [map_sum, map_pow]
  have hmul : ∀ (e : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial κ ℝ) (W W' : Fin 3 × Bool → _),
      ∑ r, e (W r) * e (W' r) = e (∑ r, W r * W' r) := fun e W W' ↦ by simp only [map_sum, map_mul]
  have ha := (hsq e₁ U).trans ((congrArg e₁ hUU).trans (aeval_half F₀ F₁ _ _ _))
  have hc := (hsq e₁ V).trans ((congrArg e₁ hVV).trans (aeval_half F₀ F₁ _ _ _))
  have hb := (hsq e₂ U').trans ((congrArg e₂ hUU').trans (aeval_half G₀ G₁ _ _ _))
  have hd := (hsq e₂ V').trans ((congrArg e₂ hVV').trans (aeval_half G₀ G₁ _ _ _))
  have hb' := (hsq e₃ U').trans ((congrArg e₃ hUU').trans (aeval_half G₁ G₀ _ _ _))
  have hd' := (hsq e₃ V').trans ((congrArg e₃ hVV').trans (aeval_half G₁ G₀ _ _ _))
  have hac : ∑ r, e₁ (U r) * e₁ (V r) = (C (1 / 2) * (F₀ + F₁)) ^ (2 * k) := by
    rw [hmul, hUV, map_pow, aeval_X]
    rfl
  have hbd : ∑ s, e₂ (U' s) * e₂ (V' s) = (C (1 / 2) * (G₀ + G₁)) ^ (2 * l) := by
    rw [hmul, hUV', map_pow, aeval_X]
    rfl
  have hbd' : ∑ s, e₃ (U' s) * e₃ (V' s) = (C (1 / 2) * (G₀ + G₁)) ^ (2 * l) := by
    rw [hmul, hUV', map_pow, aeval_X, add_comm G₀]
    rfl
  have hc₁ : (C ((1 + lam * σ * τ) / 4) : MvPolynomial κ ℝ) =
      C ((1 + lam) / 4) * (C ((1 + σ) / 2) * C ((1 + τ) / 2) + C ((1 - σ) / 2) * C ((1 - τ) / 2)) +
        C ((1 - lam) / 4) * (C ((1 + σ) / 2) * C ((1 - τ) / 2) +
          C ((1 - σ) / 2) * C ((1 + τ) / 2)) := by
    simp only [← C_mul, ← C_add]
    congr 1
    ring
  have hc₂ : (C ((1 - lam * σ * τ) / 4) : MvPolynomial κ ℝ) =
      C ((1 + lam) / 4) * (C ((1 + σ) / 2) * C ((1 - τ) / 2) + C ((1 - σ) / 2) * C ((1 + τ) / 2)) +
        C ((1 - lam) / 4) * (C ((1 + σ) / 2) * C ((1 + τ) / 2) +
          C ((1 - σ) / 2) * C ((1 - τ) / 2)) := by
    simp only [← C_mul, ← C_add]
    congr 1
    ring
  have hc₃ : (1 : MvPolynomial κ ℝ) = 2 * (C ((1 + lam) / 4) + C ((1 - lam) / 4)) := by
    rw [← C_add, ← C_1, ← map_ofNat C 2, ← C_mul]
    congr 1
    ring
  have key : twoPoint k l (lam * σ * τ) F₀ F₁ G₀ G₁ =
      C ((1 + lam) / 4) * ∑ r, ∑ s, (e₁ (U r) * e₂ (U' s) - e₁ (V r) * e₂ (V' s)) ^ 2 +
        C ((1 - lam) / 4) * ∑ r, ∑ s, (e₁ (U r) * e₃ (U' s) - e₁ (V r) * e₃ (V' s)) ^ 2 := by
    rw [sum_sum_sub_sq, sum_sum_sub_sq, ha, hc, hac, hb, hd, hbd, hb', hd', hbd', twoPoint]
    linear_combination (F₀ ^ (2 * k) * G₀ ^ (2 * l) + F₁ ^ (2 * k) * G₁ ^ (2 * l)) * hc₁ +
      (F₀ ^ (2 * k) * G₁ ^ (2 * l) + F₁ ^ (2 * k) * G₀ ^ (2 * l)) * hc₂ -
      (C (1 / 2) * (F₀ + F₁)) ^ (2 * k) * (C (1 / 2) * (G₀ + G₁)) ^ (2 * l) * hc₃
  obtain ⟨h₁, h₂⟩ := abs_le.1 hlam
  rw [key]
  exact ((isSumSq_C (by linarith)).mul (IsSumSq.sum fun r _ ↦ IsSumSq.sum_sq _ _)).add
    ((isSumSq_C (by linarith)).mul (IsSumSq.sum fun r _ ↦ IsSumSq.sum_sq _ _))

/-- `|ρ| ≤ 1` when `4kl ρ² ≤ (2k - 1)(2l - 1)`. -/
private theorem abs_le_one_of_le {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {ρ : ℝ}
    (hρ : 4 * k * l * ρ ^ 2 ≤ (2 * k - 1 : ℝ) * (2 * l - 1)) : |ρ| ≤ 1 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have h : (4 * k * l) * ρ ^ 2 ≤ (4 * k * l) * 1 ^ 2 := by nlinarith
  exact abs_le_of_sq_le_sq (le_of_mul_le_mul_left h (by positivity)) zero_le_one

/-- **The two-point inequality** for `4kl ρ² ≤ (2k - 1)(2l - 1)`: `ρ = λστ` for
`σ = √(1 - 1/(2k))`, `τ = √(1 - 1/(2l))`, and `|λ| ≤ 1`. -/
private theorem isSumSq_twoPoint {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {ρ : ℝ}
    (hρ : 4 * k * l * ρ ^ 2 ≤ (2 * k - 1 : ℝ) * (2 * l - 1)) (F₀ F₁ G₀ G₁ : MvPolynomial κ ℝ) :
    IsSumSq (twoPoint k l ρ F₀ F₁ G₀ G₁) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hσ0 : 0 < 1 - 1 / (2 * (k : ℝ)) := by
    rw [sub_pos, div_lt_one (by positivity)]
    linarith
  have hτ0 : 0 < 1 - 1 / (2 * (l : ℝ)) := by
    rw [sub_pos, div_lt_one (by positivity)]
    linarith
  set σ := Real.sqrt (1 - 1 / (2 * (k : ℝ)))
  set τ := Real.sqrt (1 - 1 / (2 * (l : ℝ)))
  have hσ : σ ^ 2 = 1 - 1 / (2 * k) := Real.sq_sqrt hσ0.le
  have hτ : τ ^ 2 = 1 - 1 / (2 * l) := Real.sq_sqrt hτ0.le
  have hστ : 0 < σ * τ := mul_pos (Real.sqrt_pos.2 hσ0) (Real.sqrt_pos.2 hτ0)
  have hsq : ρ ^ 2 ≤ (σ * τ) ^ 2 := by
    rw [mul_pow, hσ, hτ, show (1 - 1 / (2 * (k : ℝ))) * (1 - 1 / (2 * l)) =
      (2 * k - 1) * (2 * l - 1) / (4 * k * l) by field_simp; ring, le_div_iff₀ (by positivity)]
    linarith
  have hlam : |ρ / (σ * τ)| ≤ 1 := by
    rw [abs_div, abs_of_pos hστ, div_le_one hστ]
    exact abs_le_of_sq_le_sq hsq hστ.le
  have h := isSumSq_twoPoint_mul hk hl hσ hτ hlam F₀ F₁ G₀ G₁
  rwa [mul_assoc, div_mul_cancel₀ ρ hστ.ne'] at h

/-! ### The induction on coordinates -/

section Induction

variable {ι : Type*} [DecidableEq ι]

/-- The weight of a pair of points `(U, V)` of the cube over `s` under `ρ`-correlated sampling,
with points encoded as subsets of `s` (`xᵢ = true` for `i ∈ U`). -/
private noncomputable def wt (ρ : ℝ) (s U V : Finset ι) : ℝ :=
  ∏ i ∈ s, (1 + ρ * Cube.sgn (decide (i ∈ U)) * Cube.sgn (decide (i ∈ V))) / 4

private theorem wt_insert {ρ : ℝ} {e : ι} {s : Finset ι} (he : e ∉ s) (U V : Finset ι) :
    wt ρ (insert e s) U V =
      (1 + ρ * Cube.sgn (decide (e ∈ U)) * Cube.sgn (decide (e ∈ V))) / 4 * wt ρ s U V := by
  rw [wt, prod_insert he, wt]

private theorem wt_insert_left {ρ : ℝ} {e : ι} {s : Finset ι} (he : e ∉ s) (U V : Finset ι) :
    wt ρ s (insert e U) V = wt ρ s U V :=
  prod_congr rfl fun i hi ↦ by
    have hie : i ≠ e := fun h ↦ he (h ▸ hi)
    simp [hie]

private theorem wt_insert_right {ρ : ℝ} {e : ι} {s : Finset ι} (he : e ∉ s) (U V : Finset ι) :
    wt ρ s U (insert e V) = wt ρ s U V :=
  prod_congr rfl fun i hi ↦ by
    have hie : i ≠ e := fun h ↦ he (h ▸ hi)
    simp [hie]

/-- **Reverse hypercontractivity over the subsets of `s`**, for arbitrary polynomial values
`f(U)`, `g(V)`, by induction on `s`, from the two-point inequality `h2`. -/
private theorem isSumSq_powerset {k l : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (h2 : ∀ F₀ F₁ G₀ G₁ : MvPolynomial κ ℝ, IsSumSq (twoPoint k l ρ F₀ F₁ G₀ G₁))
    (s : Finset ι) : ∀ f g : Finset ι → MvPolynomial κ ℝ,
      IsSumSq (∑ U ∈ s.powerset, ∑ V ∈ s.powerset, C (wt ρ s U V) * f U ^ (2 * k) * g V ^ (2 * l) -
        (C ((2 ^ s.card : ℝ)⁻¹) * ∑ U ∈ s.powerset, f U) ^ (2 * k) *
          (C ((2 ^ s.card : ℝ)⁻¹) * ∑ V ∈ s.powerset, g V) ^ (2 * l)) := by
  induction s using Finset.induction_on with
  | empty =>
    intro f g
    simp [wt]
  | insert e s he ih =>
    intro f g
    set S : (Finset ι → MvPolynomial κ ℝ) → (Finset ι → MvPolynomial κ ℝ) → MvPolynomial κ ℝ :=
      fun f g ↦ ∑ U ∈ s.powerset, ∑ V ∈ s.powerset, C (wt ρ s U V) * f U ^ (2 * k) *
        g V ^ (2 * l)
    set Av : (Finset ι → MvPolynomial κ ℝ) → MvPolynomial κ ℝ :=
      fun f ↦ C ((2 ^ s.card : ℝ)⁻¹) * ∑ U ∈ s.powerset, f U
    set f₁ : Finset ι → MvPolynomial κ ℝ := fun U ↦ f (insert e U)
    set g₁ : Finset ι → MvPolynomial κ ℝ := fun V ↦ g (insert e V)
    have hS : ∑ U ∈ (insert e s).powerset, ∑ V ∈ (insert e s).powerset,
        C (wt ρ (insert e s) U V) * f U ^ (2 * k) * g V ^ (2 * l) =
          C ((1 + ρ) / 4) * (S f g + S f₁ g₁) + C ((1 - ρ) / 4) * (S f g₁ + S f₁ g) := by
      simp only [sum_powerset_insert he]
      simp only [S, mul_add, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun U hU ↦ sum_congr rfl fun V hV ↦ ?_
      have heU : e ∉ U := fun h ↦ he (mem_powerset.1 hU h)
      have heV : e ∉ V := fun h ↦ he (mem_powerset.1 hV h)
      have h₁ : Cube.sgn true = -1 := rfl
      have h₀ : Cube.sgn false = 1 := rfl
      simp only [wt_insert he, wt_insert_left he, wt_insert_right he, mem_insert_self, heU, heV,
        decide_true, decide_false, h₀, h₁, C_mul, f₁, g₁]
      ring_nf
    have hAv : ∀ h : Finset ι → MvPolynomial κ ℝ,
        C ((2 ^ (insert e s).card : ℝ)⁻¹) * ∑ U ∈ (insert e s).powerset, h U =
          C (1 / 2) * (Av h + Av fun U ↦ h (insert e U)) := fun h ↦ by
      rw [sum_powerset_insert he, card_insert_of_notMem he, pow_succ, mul_inv, mul_comm, C_mul,
        one_div]
      simp only [Av]
      ring
    rw [hS, hAv f, hAv g]
    have h₂ := h2 (Av f) (Av f₁) (Av g) (Av g₁)
    rw [twoPoint] at h₂
    have e : C ((1 + ρ) / 4) * (S f g + S f₁ g₁) + C ((1 - ρ) / 4) * (S f g₁ + S f₁ g) -
        (C (1 / 2) * (Av f + Av f₁)) ^ (2 * k) * (C (1 / 2) * (Av g + Av g₁)) ^ (2 * l) =
        C ((1 + ρ) / 4) * ((S f g - Av f ^ (2 * k) * Av g ^ (2 * l)) +
          (S f₁ g₁ - Av f₁ ^ (2 * k) * Av g₁ ^ (2 * l))) +
        C ((1 - ρ) / 4) * ((S f g₁ - Av f ^ (2 * k) * Av g₁ ^ (2 * l)) +
          (S f₁ g - Av f₁ ^ (2 * k) * Av g ^ (2 * l))) +
        (C ((1 + ρ) / 4) * (Av f ^ (2 * k) * Av g ^ (2 * l) + Av f₁ ^ (2 * k) * Av g₁ ^ (2 * l)) +
          C ((1 - ρ) / 4) * (Av f ^ (2 * k) * Av g₁ ^ (2 * l) + Av f₁ ^ (2 * k) * Av g ^ (2 * l)) -
          (C (1 / 2) * (Av f + Av f₁)) ^ (2 * k) * (C (1 / 2) * (Av g + Av g₁)) ^ (2 * l)) := by
      ring
    obtain ⟨hρ₁, hρ₂⟩ := abs_le.1 hρ
    rw [e]
    exact (((isSumSq_C (by linarith)).mul ((ih f g).add (ih f₁ g₁))).add
      ((isSumSq_C (by linarith)).mul ((ih f g₁).add (ih f₁ g)))).add h₂

end Induction

namespace Derives

/-- **Reverse hypercontractivity on the hypercube** `E[f(x)^{2k} g(y)^{2l}] ≥ E[f]^{2k} E[g]^{2l}`,
for `k, l ≥ 1`, truth tables `f(x) = X (inl x)`, `g(y) = X (inr y)` on the cube `ι → Bool`,
`ρ`-correlated points `(x, y)` (`SoS.Cube.corrWeight`) with `4kl ρ² ≤ (2k - 1)(2l - 1)`, and `E`
the average over the `2^n` points, `n = |ι|`: from no hypotheses, in degree `2k + 2l` and
size `2`.

Extends [KOTZ16, Theorem 4.1] (equal exponents, `ρ ≥ 0`): unequal exponents and negative `ρ`. -/
theorem reverse_hypercontractive {ι : Type*} [Fintype ι] [DecidableEq ι] {k l : ℕ} (hk : 1 ≤ k)
    (hl : 1 ≤ l) {ρ : ℝ} (hρ : 4 * k * l * ρ ^ 2 ≤ (2 * k - 1 : ℝ) * (2 * l - 1)) :
    Derives (∅ : System ((ι → Bool) ⊕ (ι → Bool))) (2 * k + 2 * l) 0 2
      (∑ x : ι → Bool, ∑ y : ι → Bool,
          C (Cube.corrWeight ρ x y) * X (Sum.inl x) ^ (2 * k) * X (Sum.inr y) ^ (2 * l) -
        (C ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ x, X (Sum.inl x)) ^ (2 * k) *
          (C ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ y, X (Sum.inr y)) ^ (2 * l)) := by
  set R := MvPolynomial ((ι → Bool) ⊕ (ι → Bool)) ℝ
  set e := (Cube.equivFinset (ι := ι)).symm
  have hρ1 := abs_le_one_of_le hk hl hρ
  have h := isSumSq_powerset (κ := (ι → Bool) ⊕ (ι → Bool)) hρ1 (isSumSq_twoPoint hk hl hρ)
    (univ : Finset ι) (fun U ↦ X (Sum.inl (e U))) (fun V ↦ X (Sum.inr (e V)))
  rw [card_univ, powerset_univ] at h
  have hsum : ∀ Φ : (ι → Bool) → R, ∑ x, Φ x = ∑ U : Finset ι, Φ (e U) := fun Φ ↦
    (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
  have hw : ∑ x : ι → Bool, ∑ y : ι → Bool,
      C (Cube.corrWeight ρ x y) * X (Sum.inl x) ^ (2 * k) * X (Sum.inr y) ^ (2 * l) =
        ∑ U : Finset ι, ∑ V : Finset ι, C (wt ρ univ U V) * X (Sum.inl (e U)) ^ (2 * k) *
          X (Sum.inr (e V)) ^ (2 * l) := by
    refine (Fintype.sum_equiv e _ _ fun U ↦ ?_).symm
    exact Fintype.sum_equiv e _ _ fun V ↦ rfl
  refine of_isSumSq ∅ (by rwa [hw, hsum fun x ↦ X (Sum.inl x), hsum fun y ↦ X (Sum.inr y)]) ?_ ?_
  · -- The degree.
    have hX : ∀ v : (ι → Bool) → (ι → Bool) ⊕ (ι → Bool),
        (C ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ x, X (v x) : R).totalDegree ≤ 1 := fun v ↦
      (totalDegree_C_mul_le _ _).trans (totalDegree_finsetSum_le fun x _ ↦ (totalDegree_X _).le)
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine totalDegree_finsetSum_le fun x _ ↦ totalDegree_finsetSum_le fun y _ ↦ ?_
      rw [mul_assoc]
      exact (totalDegree_C_mul_le _ _).trans ((totalDegree_mul_le_of_le
        (totalDegree_X_pow _ _).le (totalDegree_X_pow _ _).le).trans le_rfl)
    · exact (totalDegree_mul_le_of_le (totalDegree_pow_le_of_le (2 * k) (hX Sum.inl))
        (totalDegree_pow_le_of_le (2 * l) (hX Sum.inr))).trans (by omega)
  · -- The size: `1` for each of the two terms.
    have hX : ∀ v : (ι → Bool) → (ι → Bool) ⊕ (ι → Bool),
        coeffNorm1 (C ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ x, X (v x) : R) ≤ 1 := fun v ↦ by
      rw [coeffNorm1_C_mul, abs_of_nonneg (by positivity)]
      calc (2 ^ Fintype.card ι : ℝ)⁻¹ * coeffNorm1 (∑ x, X (v x) : R)
          ≤ (2 ^ Fintype.card ι : ℝ)⁻¹ * ((univ : Finset (ι → Bool)).card * 1) :=
            mul_le_mul_of_nonneg_left
              (coeffNorm1_sum_le_card_mul _ _ fun x _ ↦ (coeffNorm1_X _).le) (by positivity)
        _ = 1 := by
            rw [card_univ, Fintype.card_fun, Fintype.card_bool, mul_one, Nat.cast_pow,
              Nat.cast_ofNat, inv_mul_cancel₀ (by positivity)]
    have h₁ : coeffNorm1 (∑ x : ι → Bool, ∑ y : ι → Bool,
        C (Cube.corrWeight ρ x y) * X (Sum.inl x) ^ (2 * k) * X (Sum.inr y) ^ (2 * l) : R) ≤ 1 := by
      refine (coeffNorm1_sum_le _ _).trans ?_
      calc ∑ x, coeffNorm1 (∑ y : ι → Bool,
            C (Cube.corrWeight ρ x y) * X (Sum.inl x) ^ (2 * k) * X (Sum.inr y) ^ (2 * l) : R)
          ≤ ∑ x : ι → Bool, ∑ y : ι → Bool, Cube.corrWeight ρ x y :=
            sum_le_sum fun x _ ↦ (coeffNorm1_sum_le _ _).trans (sum_le_sum fun y _ ↦ by
              have hw := Cube.corrWeight_nonneg hρ1 x y
              rw [mul_assoc, coeffNorm1_C_mul, abs_of_nonneg hw]
              exact mul_le_of_le_one_right hw
                ((coeffNorm1_mul_le_of_le (coeffNorm1_X_pow _ _).le
                  (coeffNorm1_X_pow _ _).le).trans_eq (one_mul 1)))
        _ = 1 := Cube.sum_sum_corrWeight ρ
    have h₂ : coeffNorm1 ((C ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ x, X (Sum.inl x)) ^ (2 * k) *
        (C ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ y, X (Sum.inr y)) ^ (2 * l) : R) ≤ 1 :=
      (coeffNorm1_mul_le_of_le (coeffNorm1_pow_le_of_le (hX Sum.inl) _)
        (coeffNorm1_pow_le_of_le (hX Sum.inr) _)).trans_eq (by rw [one_pow, one_pow, one_mul])
    exact (coeffNorm1_sub_le_of_le h₁ h₂).trans_eq one_add_one_eq_two

end Derives

end SoS
