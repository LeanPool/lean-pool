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

public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.NonnegativeCoefficients
public import Mathlib.Algebra.MvPolynomial.Coeff

/-!
# Pólya's theorem

Let `p` be a form of degree `d` in `n = |ι| ≥ 1` variables with `p ≥ λ > 0` on the simplex,
written `p = ∑_{|α| = d} a_α (d!/α!) x^α` with `a_α ≤ L`, and let `N ≥ d (d - 1) L / (2λ) - d` (the
bound of de Klerk, Laurent, and Parrilo, which refines the bound of Powers and Reznick, with
`|a_α| ≤ L`).

* **Pólya's theorem** (`SoS.Derives.polya`): `(∑ᵢ xᵢ)^N p` has nonnegative coefficients, so
  `{xᵢ ≥ 0} ⊢ (∑ᵢ xᵢ)^N p ≥ 0`, in degree `N + d`, with at most `min(n, N + d)` hypotheses in each
  term of the proof, and size `n^N ‖p‖₁`.
* **On the simplex** (`SoS.Derives.polya_simplex`): `{xᵢ ≥ 0, ∑ᵢ xᵢ = 1} ⊢ p ≥ 0`, in degree
  `N + d`, with at most `min(n, N + d)` hypotheses in each term of the proof, and size
  `(N + 1) (n + 1)^N ‖p‖₁`.

**Proof.** Let `|β| = M = N + d` and write `(m)_k = m (m - 1) ⋯ (m - k + 1)`. By the multinomial
theorem, with `c_α = [x^α] p = a_α d!/α!`,

  `[x^β] (∑ᵢ xᵢ)^N p = (N!/β!) ∑_α c_α ∏ᵢ (βᵢ)_{αᵢ}`.

For `p = (∑ᵢ xᵢ)^d` this gives `∑_α (d!/α!) ∏ᵢ (βᵢ)_{αᵢ} = (M)_d`, next to
`∑_α (d!/α!) ∏ᵢ βᵢ^{αᵢ} = M^d`. Since `∑_α c_α ∏ᵢ βᵢ^{αᵢ} = p(β) = M^d p(β/M) ≥ λ M^d`,
`0 ≤ ∏ᵢ (βᵢ)_{αᵢ} ≤ ∏ᵢ βᵢ^{αᵢ}`, and `a_α ≤ L`,

  `∑_α c_α ∏ᵢ (βᵢ)_{αᵢ} ≥ λ M^d - L (M^d - (M)_d) ≥ M^{d-1} (λ M - L d (d - 1) / 2) ≥ 0`,

by `2 M (M^d - (M)_d) ≤ d (d - 1) M^d`, by induction on `d`, and `L ≥ 0` for `d ≥ 1` (the bound at
`α = 0`, a monomial of degree `0 ≠ d`). On the simplex,
`p = (∑ᵢ xᵢ)^N p - (∑ᵢ xᵢ - 1) p ∑_{k < N} (∑ᵢ xᵢ)^k`, a multiple of the equality of size at most
`N (n + 1)^N ‖p‖₁`.

## References

* [G. Pólya, *Über positive Darstellung von Polynomen*][Pol28]
* [V. Powers and B. Reznick, *A new bound for Pólya's theorem with applications to polynomials
  positive on polyhedra*][PR01]
* [E. de Klerk, M. Laurent, and P. A. Parrilo, *A PTAS for the minimization of polynomials of fixed
  degree over the simplex*][KLP06]
* [B. Reznick, *On the absence of uniform denominators in Hilbert's 17th problem*][Rez05]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

open scoped Nat

namespace Polya

variable {ι : Type*} [Fintype ι]

/-- `∑ᵢ xᵢ` is a form of degree `1`. -/
private theorem isHomogeneous_sum_X : (∑ i, X i : MvPolynomial ι ℝ).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_X ℝ i

/-- `‖∑ᵢ xᵢ‖₁ ≤ n`. -/
private theorem coeffNorm1_sum_X_le :
    coeffNorm1 (∑ i, X i : MvPolynomial ι ℝ) ≤ Fintype.card ι := by
  simpa using coeffNorm1_sum_le_card_mul univ (fun i ↦ (X i : MvPolynomial ι ℝ)) (b := 1)
    fun i _ ↦ (coeffNorm1_X i).le

/-- `L ≥ 0` for `d ≠ 0`, from the bound at `α = 0`, a monomial that `p` does not have. -/
private theorem bound_nonneg {p : MvPolynomial ι ℝ} {d : ℕ} (hp : p.IsHomogeneous d) (hd : d ≠ 0)
    {L : ℝ} (hL : ∀ α : ι →₀ ℕ, p.coeff α * ∏ i, ((α i)! : ℝ) ≤ L * d !) : 0 ≤ L := by
  have h := hL 0
  rw [hp.coeff_eq_zero (by simpa using hd.symm), zero_mul] at h
  exact nonneg_of_mul_nonneg_left h (by positivity)

/-! ### Coefficients of `(∑ᵢ xᵢ)^N p` -/

/-- `[x^γ] (∑ᵢ xᵢ)^n · γ! = n!` if `|γ| = n`, and `0` otherwise. -/
private theorem coeff_sum_X_pow_mul_prod (γ : ι →₀ ℕ) (n : ℕ) :
    ((∑ i, X i : MvPolynomial ι ℝ) ^ n).coeff γ * ∏ i, ((γ i)! : ℝ) =
      if ∑ i, γ i = n then (n ! : ℝ) else 0 := by
  rw [coeff_sum_X_pow_of_fintype, Finsupp.sum_fintype _ _ fun _ ↦ rfl]
  split_ifs with h
  · rw [Finsupp.multinomial_eq_of_support_subset (subset_univ _), mul_comm]
    have := Nat.multinomial_spec univ γ
    rw [h] at this
    exact_mod_cast this
  · rw [Nat.cast_zero, zero_mul]

/-- `[x^β] (∑ᵢ xᵢ)^N x^α · β! = N! ∏ᵢ βᵢ(βᵢ - 1)⋯(βᵢ - αᵢ + 1)` when `|β| = N + |α|`. -/
private theorem coeff_sum_X_pow_mul_monomial (N : ℕ) {α β : ι →₀ ℕ}
    (h : ∑ i, β i = N + ∑ i, α i) :
    ((∑ i, X i : MvPolynomial ι ℝ) ^ N * monomial α 1).coeff β * ∏ i, ((β i)! : ℝ) =
      N ! * ∏ i, ((β i).descFactorial (α i) : ℝ) := by
  rw [coeff_mul_monomial', mul_one]
  split_ifs with hαβ
  · have e : ∏ i, ((β i)! : ℝ) =
        (∏ i, (((β - α) i)! : ℝ)) * ∏ i, ((β i).descFactorial (α i) : ℝ) := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun i _ ↦ ?_
      rw [Finsupp.tsub_apply]
      exact_mod_cast (Nat.factorial_mul_descFactorial (hαβ i)).symm
    have hs : ∑ i, (β - α) i + ∑ i, α i = ∑ i, β i := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ ↦ by rw [Finsupp.tsub_apply, Nat.sub_add_cancel (hαβ i)]
    rw [e, ← mul_assoc, coeff_sum_X_pow_mul_prod, ite_eq_left (by omega)]
  · obtain ⟨i, hi⟩ : ∃ i, β i < α i := by simpa [Finsupp.le_def] using hαβ
    have h0 : ((β i).descFactorial (α i) : ℝ) = 0 := by
      exact_mod_cast Nat.descFactorial_eq_zero_iff_lt.2 hi
    rw [zero_mul, prod_eq_zero (mem_univ i) h0, mul_zero]

/-- For a form `p` of degree `d` and `|β| = N + d`,
`[x^β] (∑ᵢ xᵢ)^N p · β! = N! ∑_α [x^α] p ∏ᵢ βᵢ(βᵢ - 1)⋯(βᵢ - αᵢ + 1)`. -/
private theorem coeff_sum_X_pow_mul {p : MvPolynomial ι ℝ} {d : ℕ} (hp : p.IsHomogeneous d)
    (N : ℕ) {β : ι →₀ ℕ} (hβ : ∑ i, β i = N + d) :
    ((∑ i, X i) ^ N * p).coeff β * ∏ i, ((β i)! : ℝ) =
      N ! * ∑ α ∈ p.support, p.coeff α * ∏ i, ((β i).descFactorial (α i) : ℝ) := by
  conv_lhs => rw [p.as_sum]
  rw [mul_sum, coeff_sum, sum_mul, mul_sum]
  refine sum_congr rfl fun α hα ↦ ?_
  have hα : ∑ i, α i = d := by
    rw [← Finsupp.degree_eq_sum]
    by_contra h
    exact mem_support_iff.1 hα (hp.coeff_eq_zero h)
  rw [← mul_one (p.coeff α), ← C_mul_monomial, mul_left_comm, coeff_C_mul, mul_assoc,
    coeff_sum_X_pow_mul_monomial N (by rw [hα, hβ])]
  ring

/-! ### Positivity of the coefficients -/

/-- `[x^α] p ≤ L [x^α] (∑ᵢ xᵢ)^d`, that is, `a_α ≤ L` for `p = ∑_α a_α (d!/α!) x^α`. -/
private theorem coeff_le {p : MvPolynomial ι ℝ} {d : ℕ} (hp : p.IsHomogeneous d) {L : ℝ}
    (hL : ∀ α : ι →₀ ℕ, p.coeff α * ∏ i, ((α i)! : ℝ) ≤ L * d !) (α : ι →₀ ℕ) :
    p.coeff α ≤ L * ((∑ i, X i : MvPolynomial ι ℝ) ^ d).coeff α := by
  have h := coeff_sum_X_pow_mul_prod α d
  have hα : 0 < ∏ i, ((α i)! : ℝ) := prod_pos fun i _ ↦ by positivity
  split_ifs at h with hd
  · refine le_of_mul_le_mul_right ?_ hα
    rw [mul_assoc, h]
    exact hL α
  · have h0 : ((∑ i, X i : MvPolynomial ι ℝ) ^ d).coeff α = 0 := by
      simpa [hα.ne'] using h
    rw [hp.coeff_eq_zero (by rwa [Finsupp.degree_eq_sum]), h0, mul_zero]

/-- With `D_α = ∏ᵢ βᵢ(βᵢ - 1)⋯(βᵢ - αᵢ + 1)` and `|β| = M = N + d`:
`∑_α [x^α] p D_α ≥ p(β) - L (M^d - M(M - 1)⋯(M - d + 1))`. -/
private theorem eval_sub_le {p : MvPolynomial ι ℝ} {d : ℕ} (hp : p.IsHomogeneous d) {L : ℝ}
    (hL : ∀ α : ι →₀ ℕ, p.coeff α * ∏ i, ((α i)! : ℝ) ≤ L * d !) (N : ℕ) {β : ι →₀ ℕ}
    (hβ : ∑ i, β i = N + d) :
    eval (fun i ↦ (β i : ℝ)) p - L * (((N + d : ℕ) : ℝ) ^ d - (N + d).descFactorial d) ≤
      ∑ α ∈ p.support, p.coeff α * ∏ i, ((β i).descFactorial (α i) : ℝ) := by
  set P : MvPolynomial ι ℝ := (∑ i, X i) ^ d with hP_def
  set W : (ι →₀ ℕ) → ℝ := fun α ↦ ∏ i, (β i : ℝ) ^ α i
  set D : (ι →₀ ℕ) → ℝ := fun α ↦ ∏ i, ((β i).descFactorial (α i) : ℝ)
  have hP : P.IsHomogeneous d := by simpa using isHomogeneous_sum_X.pow d
  have hc := coeff_le hp hL
  have hsub : p.support ⊆ P.support := fun α hα ↦ by
    rw [mem_support_iff] at hα ⊢
    intro h0
    refine hα (hp.coeff_eq_zero fun hd ↦ ?_)
    have h := coeff_sum_X_pow_mul_prod α d
    rw [← Finsupp.degree_eq_sum, ite_eq_left hd, h0, zero_mul] at h
    exact (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d)) h.symm
  -- `∑_α [x^α] (∑ᵢ xᵢ)^d D_α = M(M - 1)⋯(M - d + 1)`, from `(∑ᵢ xᵢ)^N (∑ᵢ xᵢ)^d = (∑ᵢ xᵢ)^M`
  have hEP : ∑ α ∈ P.support, P.coeff α * D α = (N + d).descFactorial d := by
    have h1 := coeff_sum_X_pow_mul hP N hβ
    rw [hP_def, ← pow_add, coeff_sum_X_pow_mul_prod, ite_eq_left hβ] at h1
    have h2 : ((N + d)! : ℝ) = N ! * (N + d).descFactorial d := by
      have := Nat.factorial_mul_descFactorial (Nat.le_add_left d N)
      rw [Nat.add_sub_cancel] at this
      exact_mod_cast this.symm
    exact mul_left_cancel₀ (by positivity) (h1.symm.trans h2)
  have hVP : ∑ α ∈ P.support, P.coeff α * W α = ((N + d : ℕ) : ℝ) ^ d := by
    rw [← eval_eq', hP_def, eval_pow, map_sum]
    simp only [eval_X]
    exact_mod_cast congrArg (· ^ d) hβ
  have hVp : eval (fun i ↦ (β i : ℝ)) p = ∑ α ∈ P.support, p.coeff α * W α := by
    rw [eval_eq']
    exact sum_subset hsub fun α _ h ↦ by rw [notMem_support_iff.1 h, zero_mul]
  have hEp : ∑ α ∈ p.support, p.coeff α * D α = ∑ α ∈ P.support, p.coeff α * D α :=
    sum_subset hsub fun α _ h ↦ by rw [notMem_support_iff.1 h, zero_mul]
  have key : ∑ α ∈ P.support, p.coeff α * (W α - D α) ≤
      L * ∑ α ∈ P.support, P.coeff α * (W α - D α) := by
    rw [mul_sum]
    refine sum_le_sum fun α _ ↦ ?_
    have hWD : 0 ≤ W α - D α := sub_nonneg.2 (prod_le_prod₀ (fun i _ ↦ by positivity)
      fun i _ ↦ by exact_mod_cast Nat.descFactorial_le_pow _ _)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hc α) hWD
  simp only [mul_sub, sum_sub_distrib] at key
  rw [hVp, hEp, ← hVP, ← hEP]
  linarith

/-- `2 M (M^d - M(M - 1)⋯(M - d + 1)) ≤ d (d - 1) M^d` for `d ≤ M`. -/
private theorem two_mul_pow_sub_descFactorial_le {M d : ℕ} (h : d ≤ M) :
    2 * M * ((M : ℝ) ^ d - M.descFactorial d) ≤ d * (d - 1) * M ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have ih := ih (by omega)
    have hD : (M.descFactorial d : ℝ) ≤ M ^ d := by exact_mod_cast Nat.descFactorial_le_pow M d
    have h1 := mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
    have h2 := mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ 2 * d * M)
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega), pow_succ]
    push_cast
    linear_combination h1 + h2

/-- The final estimate: `λ M^d ≤ V`, `V - L (M^d - M(M - 1)⋯(M - d + 1)) ≤ E`,
`d (d - 1) L ≤ 2 λ M`, and `λ ≥ 0` give `E ≥ 0`, if `L ≥ 0` or `d = 0`. -/
private theorem nonneg_of_bounds {M d : ℕ} (hd : d ≤ M) (hM : (0 : ℝ) < M) {lam L V E : ℝ}
    (hlam : 0 ≤ lam) (hL : d ≠ 0 → 0 ≤ L) (hN : ((d * (d - 1) : ℕ) : ℝ) * L ≤ 2 * lam * M)
    (hV : lam * M ^ d ≤ V) (hE : V - L * ((M : ℝ) ^ d - M.descFactorial d) ≤ E) : 0 ≤ E := by
  rcases eq_or_ne d 0 with rfl | hd0
  · rw [pow_zero, mul_one] at hV
    rw [pow_zero, Nat.descFactorial_zero, Nat.cast_one, sub_self, mul_zero, sub_zero] at hE
    linarith
  have hK : ((d * (d - 1) : ℕ) : ℝ) = d * (d - 1) := by
    rcases d with _ | d
    · simp
    · push_cast [Nat.add_sub_cancel]
      ring
  rw [hK] at hN
  have h1 := mul_le_mul_of_nonneg_left (two_mul_pow_sub_descFactorial_le hd) (hL hd0)
  have h2 := mul_le_mul_of_nonneg_right hN (pow_nonneg hM.le d)
  have h3 : L * ((M : ℝ) ^ d - M.descFactorial d) ≤ lam * M ^ d := by
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * M)
    linear_combination h1 + h2
  linarith

/-- A form `p` of degree `0` with `p ≥ λ` on the simplex has constant term at least `λ`. -/
private theorem le_coeff_zero [Nonempty ι] {p : MvPolynomial ι ℝ} (hp : p.IsHomogeneous 0)
    {lam : ℝ} (hpos : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 → lam ≤ eval x p) :
    lam ≤ p.coeff 0 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hC : p = C (p.coeff 0) := totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hp.totalDegree_le)
  have h := hpos (Pi.single i₀ 1) (fun i ↦ by by_cases h : i = i₀ <;> simp [h]) (by simp)
  rwa [hC, eval_C] at h

/-- The coefficients of `(∑ᵢ xᵢ)^N p` are nonnegative. -/
private theorem coeff_nonneg [Nonempty ι] {p : MvPolynomial ι ℝ} {d : ℕ} (hp : p.IsHomogeneous d)
    {lam L : ℝ} (hlam : 0 < lam)
    (hpos : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 → lam ≤ eval x p)
    (hL : ∀ α : ι →₀ ℕ, p.coeff α * ∏ i, ((α i)! : ℝ) ≤ L * d !)
    {N : ℕ} (hN : ((d * (d - 1) : ℕ) : ℝ) * L ≤ 2 * lam * (N + d)) (β : ι →₀ ℕ) :
    0 ≤ ((∑ i, X i) ^ N * p).coeff β := by
  by_cases hβ : ∑ i, β i = N + d
  swap
  · rw [((isHomogeneous_sum_X.pow N).mul hp).coeff_eq_zero
      (by rwa [Finsupp.degree_eq_sum, one_mul])]
  rcases Nat.eq_zero_or_pos (N + d) with h0 | hpos0
  · -- `N = d = 0`: the constant `p ≥ λ > 0`.
    obtain ⟨rfl, rfl⟩ : N = 0 ∧ d = 0 := by omega
    have hβ0 : β = 0 := by
      ext i
      have := (sum_eq_zero_iff.1 (hβ.trans (by simp))) i (mem_univ i)
      simpa using this
    rw [hβ0, pow_zero, one_mul]
    exact hlam.le.trans (le_coeff_zero hp hpos)
  have hL0 : d ≠ 0 → 0 ≤ L := fun hd ↦ bound_nonneg hp hd hL
  have hM : (0 : ℝ) < ((N + d : ℕ) : ℝ) := Nat.cast_pos.2 hpos0
  have hV : lam * ((N + d : ℕ) : ℝ) ^ d ≤ eval (fun i ↦ (β i : ℝ)) p := by
    have hβM : ∑ i, (β i : ℝ) = ((N + d : ℕ) : ℝ) := by exact_mod_cast hβ
    have h := hpos (fun i ↦ β i / ((N + d : ℕ) : ℝ)) (fun i ↦ by positivity)
      (by rw [← sum_div, hβM, div_self hM.ne'])
    have e : (fun i ↦ (β i : ℝ)) = ((N + d : ℕ) : ℝ) • fun i ↦ β i / ((N + d : ℕ) : ℝ) := by
      ext i
      rw [Pi.smul_apply, smul_eq_mul, mul_div_cancel₀ _ hM.ne']
    rw [e, hp.eval_smul, mul_comm lam]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hE := nonneg_of_bounds (Nat.le_add_left d N) hM hlam.le hL0 (by rw [Nat.cast_add]; exact hN)
    hV (eval_sub_le hp hL N hβ)
  refine nonneg_of_mul_nonneg_left (b := ∏ i, ((β i)! : ℝ)) ?_ (prod_pos fun i _ ↦ by positivity)
  rw [coeff_sum_X_pow_mul hp N hβ]
  exact mul_nonneg (by positivity) hE

/-! ### The multiple of `∑ᵢ xᵢ - 1` -/

/-- `deg (p ∑_{k < N} (∑ᵢ xᵢ)^k) + deg (∑ᵢ xᵢ - 1) ≤ N + d` for `N + d > 0`. -/
private theorem totalDegree_mul_geom_sum_add_le {p : MvPolynomial ι ℝ} {d : ℕ}
    (hp : p.IsHomogeneous d) {N : ℕ} (hM : 0 < N + d) :
    (p * ∑ k ∈ range N, (∑ i, X i) ^ k).totalDegree +
      (∑ i, X i - 1 : MvPolynomial ι ℝ).totalDegree ≤ N + d := by
  have h1 : (∑ i, X i - 1 : MvPolynomial ι ℝ).totalDegree ≤ 1 := by
    simpa using totalDegree_sub_le_of_le isHomogeneous_sum_X.totalDegree_le
      (totalDegree_one (σ := ι) (R := ℝ)).le
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [range_zero, sum_empty, mul_zero, totalDegree_zero]
    omega
  · have hg : (∑ k ∈ range N, (∑ i, X i : MvPolynomial ι ℝ) ^ k).totalDegree ≤ N - 1 :=
      totalDegree_finsetSum_le fun k hk ↦
        (totalDegree_pow_le_of_le k isHomogeneous_sum_X.totalDegree_le).trans
          (by rw [mem_range] at hk; omega)
    have := totalDegree_mul_le_of_le hp.totalDegree_le hg
    omega

/-- `‖∑_{k < N} (∑ᵢ xᵢ)^k‖₁ (n + 1) ≤ N (n + 1)^N`. -/
private theorem coeffNorm1_geom_sum_mul_le (N : ℕ) :
    coeffNorm1 (∑ k ∈ range N, (∑ i, X i : MvPolynomial ι ℝ) ^ k) * (Fintype.card ι + 1) ≤
      N * ((Fintype.card ι : ℝ) + 1) ^ N := by
  set n := Fintype.card ι
  have hn : coeffNorm1 (∑ i, X i : MvPolynomial ι ℝ) ≤ n + 1 :=
    coeffNorm1_sum_X_le.trans (by linarith)
  calc coeffNorm1 (∑ k ∈ range N, (∑ i, X i : MvPolynomial ι ℝ) ^ k) * (n + 1)
      ≤ (∑ k ∈ range N, coeffNorm1 ((∑ i, X i : MvPolynomial ι ℝ) ^ k)) * (n + 1) :=
        mul_le_mul_of_nonneg_right (coeffNorm1_sum_le _ _) (by positivity)
    _ = ∑ k ∈ range N, coeffNorm1 ((∑ i, X i : MvPolynomial ι ℝ) ^ k) * (n + 1) := sum_mul _ _ _
    _ ≤ ∑ _k ∈ range N, ((n : ℝ) + 1) ^ N := sum_le_sum fun k hk ↦ by
        calc coeffNorm1 ((∑ i, X i : MvPolynomial ι ℝ) ^ k) * (n + 1)
            ≤ ((n : ℝ) + 1) ^ k * (n + 1) :=
              mul_le_mul_of_nonneg_right (coeffNorm1_pow_le_of_le hn k) (by positivity)
          _ = (n + 1) ^ (k + 1) := (pow_succ _ _).symm
          _ ≤ (n + 1) ^ N := pow_le_pow_right₀ (by linarith) (by rw [mem_range] at hk; omega)
    _ = N * ((n : ℝ) + 1) ^ N := by rw [sum_const, card_range, nsmul_eq_mul]

/-- The size of the multiple of `∑ᵢ xᵢ - 1`:
`‖p ∑_{k < N} (∑ᵢ xᵢ)^k‖₁ ‖∑ᵢ xᵢ - 1‖₁ ≤ N (n + 1)^N ‖p‖₁`. -/
private theorem coeffNorm1_mul_geom_sum_mul_le (p : MvPolynomial ι ℝ) (N : ℕ) :
    coeffNorm1 (p * ∑ k ∈ range N, (∑ i, X i) ^ k) *
        coeffNorm1 (∑ i, X i - 1 : MvPolynomial ι ℝ) ≤
      N * ((Fintype.card ι : ℝ) + 1) ^ N * coeffNorm1 p := by
  have hs1 : coeffNorm1 (∑ i, X i - 1 : MvPolynomial ι ℝ) ≤ Fintype.card ι + 1 :=
    coeffNorm1_sub_le_of_le coeffNorm1_sum_X_le coeffNorm1_one.le
  calc coeffNorm1 (p * ∑ k ∈ range N, (∑ i, X i) ^ k) * coeffNorm1 (∑ i, X i - 1)
      ≤ (coeffNorm1 p * coeffNorm1 (∑ k ∈ range N, (∑ i, X i : MvPolynomial ι ℝ) ^ k)) *
          (Fintype.card ι + 1) :=
        mul_le_mul (coeffNorm1_mul_le _ _) hs1 (coeffNorm1_nonneg _) (by positivity)
    _ = coeffNorm1 p * (coeffNorm1 (∑ k ∈ range N, (∑ i, X i : MvPolynomial ι ℝ) ^ k) *
          (Fintype.card ι + 1)) := mul_assoc _ _ _
    _ ≤ coeffNorm1 p * (N * ((Fintype.card ι : ℝ) + 1) ^ N) :=
        mul_le_mul_of_nonneg_left (coeffNorm1_geom_sum_mul_le N) (coeffNorm1_nonneg _)
    _ = N * ((Fintype.card ι : ℝ) + 1) ^ N * coeffNorm1 p := mul_comm _ _

end Polya

namespace Derives

variable {ι : Type*} [Fintype ι]

/-- **Pólya's theorem** with the degree bound of de Klerk, Laurent, and Parrilo: let `p` be a form
of degree `d` in `n = |ι| ≥ 1` variables with `p ≥ λ > 0` on the simplex, and write
`p = ∑_{|α| = d} a_α (d!/α!) x^α` with `a_α ≤ L`. If `d (d - 1) L ≤ 2λ (N + d)`, that is
`N ≥ d (d - 1) L / (2λ) - d`, then `(∑ᵢ xᵢ)^N p` has nonnegative coefficients, so it is `≥ 0` from
the hypotheses `xᵢ ≥ 0`, in degree `N + d`, with at most `min(n, N + d)` hypotheses in each term of
the proof,
and size `n^N ‖p‖₁`.

Known; from Pólya's theorem [Pol28, p. 141] (see [Rez05, §2]) with the bound of [KLP06, Theorem
1.1], which refines [PR01, Theorem 1]. -/
theorem polya [Nonempty ι] {p : MvPolynomial ι ℝ} {d : ℕ} (hp : p.IsHomogeneous d) {lam L : ℝ}
    (hlam : 0 < lam) (hpos : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 → lam ≤ eval x p)
    (hL : ∀ α : ι →₀ ℕ, p.coeff α * ∏ i, ((α i).factorial : ℝ) ≤ L * d.factorial)
    {N : ℕ} (hN : ((d * (d - 1) : ℕ) : ℝ) * L ≤ 2 * lam * (N + d)) :
    Derives (System.ineqs (Set.range X)) (N + d) (min (Fintype.card ι) (N + d))
      ((Fintype.card ι : ℝ) ^ N * coeffNorm1 p) ((∑ i, X i) ^ N * p) := by
  refine (of_coeff_nonneg (Polya.coeff_nonneg hp hlam hpos hL hN) ?_).mono_size
    (coeffNorm1_mul_le_of_le (coeffNorm1_pow_le_of_le Polya.coeffNorm1_sum_X_le N) le_rfl)
  simpa using ((Polya.isHomogeneous_sum_X.pow N).mul hp).totalDegree_le

/-- **Pólya's theorem on the simplex**: under the hypotheses of `SoS.Derives.polya`, `p ≥ 0` from
`xᵢ ≥ 0` and `∑ᵢ xᵢ = 1`, in degree `N + d`, with at most `min(n, N + d)` hypotheses in each
term of the proof, and size `(N + 1) (n + 1)^N ‖p‖₁`.

Known; from Pólya's theorem [Pol28, p. 141] (see [Rez05, §2]) with the bound of [KLP06, Theorem
1.1], which refines [PR01, Theorem 1]. -/
theorem polya_simplex [Nonempty ι] {p : MvPolynomial ι ℝ} {d : ℕ} (hp : p.IsHomogeneous d)
    {lam L : ℝ} (hlam : 0 < lam)
    (hpos : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 → lam ≤ eval x p)
    (hL : ∀ α : ι →₀ ℕ, p.coeff α * ∏ i, ((α i).factorial : ℝ) ≤ L * d.factorial)
    {N : ℕ} (hN : ((d * (d - 1) : ℕ) : ℝ) * L ≤ 2 * lam * (N + d)) :
    Derives (System.ineqs (Set.range X) ∪ System.eqs {∑ i, X i - 1}) (N + d)
      (min (Fintype.card ι) (N + d))
      ((N + 1) * (Fintype.card ι + 1 : ℝ) ^ N * coeffNorm1 p) p := by
  -- `p = (∑ᵢ xᵢ)^N p + r (∑ᵢ xᵢ - 1)` for `r = -p ∑_{k < N} (∑ᵢ xᵢ)^k`
  have h₁ := (polya hp hlam hpos hL hN).of_subset
    (B := System.ineqs (Set.range X) ∪ System.eqs {∑ i, X i - 1}) System.subset_union_left
  rcases Nat.eq_zero_or_pos N with rfl | hN0
  · refine (h₁.mono_size ?_).congr (by rw [pow_zero, one_mul])
    simp
  have hM : 0 < N + d := by omega
  have h₂ := Derives.ideal (A := System.ineqs (Set.range X) ∪ System.eqs {∑ i, X i - 1})
    (h := ∑ i, X i - 1) (k := N + d) (q := min (Fintype.card ι) (N + d)) (by simp)
    (-(p * ∑ k ∈ range N, (∑ i, X i) ^ k))
    (by rw [totalDegree_neg]; exact Polya.totalDegree_mul_geom_sum_add_le hp hM)
  refine ((h₁.add h₂).mono_size ?_).congr ?_
  · rw [coeffNorm1_neg]
    have h3 := Polya.coeffNorm1_mul_geom_sum_mul_le p N
    have h4 : (Fintype.card ι : ℝ) ^ N * coeffNorm1 p ≤
        (Fintype.card ι + 1 : ℝ) ^ N * coeffNorm1 p :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) N)
        (coeffNorm1_nonneg _)
    linear_combination h3 + h4
  · rw [neg_mul, mul_assoc, geom_sum_mul]
    ring

end Derives

end SoS
