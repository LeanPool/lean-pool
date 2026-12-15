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

public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.OneVariable
public import LeanPool.SumOfSquares.Polynomial
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Nonnegative univariate polynomials

For a polynomial `p` of degree `d` in one indeterminate `x = X 0` (on `Fin 1`):

* **On `ℝ`**: `p ≥ 0` on `ℝ` makes `p` a sum of two squares (`SoS.exists_sq_add_sq_of_nonneg`). So
  `p ≥ 0` from no hypotheses, in degree `d` and size `‖p‖₁` (`SoS.Derives.univariate`).
* **On `[0, ∞)`**: `p ≥ 0` there gives `p = s₀ + x s₁` (`SoS.exists_isSumSq_of_nonneg_Ici`). So
  `{x ≥ 0} ⊢ p ≥ 0`, in degree `d` and size `2 · 8^d ‖p‖₁` (`SoS.Derives.univariate_Ici`).
* **On `[0, 1]`**, in every degree `D ≥ d`, with size `(2D + 1) 8^D ‖p‖₁`:
  - for even `D`, `p = s₀ + x (1 - x) s₁` (`SoS.exists_isSumSq_of_nonneg_Icc_even`), so
    `{x (1 - x) ≥ 0} ⊢ p ≥ 0` (`SoS.Derives.univariate_Icc_even`);
  - for odd `D`, `p = x s₀ + (1 - x) s₁` (`SoS.exists_isSumSq_of_nonneg_Icc_odd`), so
    `{x ≥ 0, 1 - x ≥ 0} ⊢ p ≥ 0` with at most one hypothesis in each term of the proof
    (`SoS.Derives.univariate_Icc_odd`).

The `sᵢ` are sums of squares, and every term has degree at most `d` (or `D`). With real
coefficients the proofs are exact, with no `ε`. Other half-lines and intervals are affine
substitutions (`SoS.Derives.apply`); on `[-1, 1]` the even form is `{1 - x² ≥ 0} ⊢ p ≥ 0`.

The forms on `[0, 1]` are sharp, because a nonzero sum of squares has even degree (the leading
coefficients of two squares do not cancel, `Polynomial.natDegree_sq_add_sq`). In odd degree `D`,
every term `σ₀` or `x (1 - x) σ₁` has degree at most `D - 1`, so `x (1 - x) ≥ 0` alone does not
suffice. In even degree `D ≥ 2`, `x^{D-1} (1 - x)` is not `σ₀ + x σ₁ + (1 - x) σ₂` with every
term of degree at most `D`: only `σ₀` reaches degree `D`, with a nonnegative leading coefficient,
so the product is needed.

**Proof**, by induction on the degree, of a certificate `p = ∑ᵢ Lᵢ sᵢ` for the generators `Lᵢ`
(`1, x` on `[0, ∞)`; `1, x, 1 - x, x (1 - x)` on `[0, 1]`), with multipliers `sᵢ ≥ 0` on `ℝ` and
every term of degree at most `deg p`. A nonconstant `p` has a complex root `z`.
* A non-real `z` gives a factor `(x - Re z)² + (Im z)² > 0`, and the quotient is nonnegative where
  `p` is. On `ℝ`, `(u² + v²)(a² + b²) = (u a - v b)² + (u b + v a)²` keeps two squares.
* A real root `r` inside the set is a minimum of `p`, so `p'(r) = 0` and `p = (x - r)² q`, with
  `q ≥ 0` (away from `r`, and at `r` by continuity).
* A real root `r` outside the set, or at an endpoint, gives `p = (x - r) q`, where `±(x - r)` is
  `x + |r|`, or `(r - 1) + (1 - x)`. Multiplying a certificate by `x` or `1 - x` gives one again,
  since `x²` and `(1 - x)²` are squares.

On `[0, 1]` this gives `p = s₀ + x s₁ + (1 - x) s₂ + x (1 - x) s₃`, and the `sᵢ` have even degree,
so the terms regroup within degree `D`: `x s₁ = x² s₁ + x (1 - x) s₁` for even `D`, and
`s₀ = x s₀ + (1 - x) s₀`, `x (1 - x) = x (1 - x)² + (1 - x) x²` for odd `D`.

**Sizes.** On `[0, 1]` every term of the certificate takes values in `[0, p]`, and `|p| ≤ ‖p‖₁`
there. So each term has `‖·‖₁ ≤ 8^D ‖p‖₁`, by interpolation (`SoS.coeffNorm1_le_of_abs_eval_le`).
The multipliers of `1 - x` cost another factor `D` (`SoS.coeffNorm1_le_mul_one_sub_X`).

## References

* [D. Hilbert, *Ueber die Darstellung definiter Formen als Summe von Formenquadraten*][Hil88]
* [G. Pólya and G. Szegő, *Aufgaben und Lehrsätze aus der Analysis, Band II*][PS25]
* [F. Lukács, *Verschärfung des ersten Mittelwertsatzes der Integralrechnung für rationale
  Polynome*][Luk18]
* [M. Laurent, *Sums of squares, moment matrices and optimization over polynomials*][Lau09]
* [R. O'Donnell and Y. Zhou, *Approximability and proof complexity*][OZ13]
-/

@[expose] public section

namespace SoS

open Polynomial

/-! ### Roots -/

/-- Nonnegativity on an open set, except at one point, extends to its closure. -/
private theorem nonneg_closure {q : ℝ[X]} {U : Set ℝ} (hU : IsOpen U) (r : ℝ)
    (h : ∀ x ∈ U, x ≠ r → 0 ≤ q.eval x) : ∀ x ∈ closure U, 0 ≤ q.eval x := by
  have hcl : IsClosed {y : ℝ | 0 ≤ q.eval y} := isClosed_le continuous_const q.continuous
  have h₁ : U ∩ {r}ᶜ ⊆ {y : ℝ | 0 ≤ q.eval y} := fun y hy ↦ h y hy.1 hy.2
  have h₂ : U ⊆ closure (U ∩ {r}ᶜ) := (dense_compl_singleton r).open_subset_closure_inter hU
  exact fun x hx ↦ closure_minimal (h₂.trans (closure_minimal h₁ hcl)) hcl hx

/-- A root `r` in an open set `U` where `p ≥ 0` is a double root, and the quotient is nonnegative
on the closure of `U`. -/
private theorem double_root {p : ℝ[X]} {r : ℝ} {U : Set ℝ} (hU : IsOpen U) (hrU : r ∈ U)
    (hp : ∀ x ∈ U, 0 ≤ p.eval x) (hr : p.eval r = 0) :
    ∃ q, p = (X - C r) ^ 2 * q ∧ ∀ x ∈ closure U, 0 ≤ q.eval x := by
  have hmin : IsLocalMin (fun x ↦ p.eval x) r :=
    Filter.mem_of_superset (hU.mem_nhds hrU) fun x hx ↦ by
      simp only [Set.mem_ofPred_eq, hr]
      exact hp x hx
  have hd : p.derivative.eval r = 0 := by
    rw [← Polynomial.deriv]
    exact hmin.deriv_eq_zero
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 hr
  have hqr : q.eval r = 0 := by
    have e := congrArg (fun f ↦ f.derivative.eval r) hq
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at e
    rw [← e, hd]
  obtain ⟨q₂, hq₂⟩ := dvd_iff_isRoot.2 hqr
  have hp' : p = (X - C r) ^ 2 * q₂ := by
    rw [hq, hq₂]
    ring
  refine ⟨q₂, hp', nonneg_closure hU r fun x hx hxr ↦ ?_⟩
  have h := hp x hx
  rw [hp', eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h
  exact (mul_nonneg_iff_of_pos_left
    (lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (sub_ne_zero.2 hxr)).symm)).1 h

/-- A nonconstant real polynomial has a real root, or a factor `(x - a)² + b²` with `b ≠ 0`. -/
private theorem root_or_quadratic {p : ℝ[X]} (hp : 0 < p.natDegree) :
    (∃ r, p.eval r = 0) ∨ ∃ a b q, b ≠ 0 ∧ p = ((X - C a) ^ 2 + C b ^ 2) * q := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp
  obtain ⟨z, hz⟩ : ∃ z : ℂ, aeval z p = 0 := IsAlgClosed.exists_aeval_eq_zero ℂ p
    (natDegree_pos_iff_degree_pos.1 hp).ne'
  by_cases him : z.im = 0
  · refine Or.inl ⟨z.re, ?_⟩
    have e := aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) z.re p
    have hzr : algebraMap ℝ ℂ z.re = z := Complex.ext (by simp) (by simp [him])
    rw [hzr, hz] at e
    simpa using e.symm
  · obtain ⟨q, hq⟩ := quadratic_dvd_of_aeval_eq_zero_im_ne_zero p hz him
    refine Or.inr ⟨z.re, z.im, q, him, ?_⟩
    rw [hq, Complex.sq_norm, Complex.normSq_apply, map_add, map_mul, map_mul, map_mul,
      show (C 2 : ℝ[X]) = 2 from rfl]
    ring

private theorem eval_quadratic_pos {a b : ℝ} (hb : b ≠ 0) (x : ℝ) :
    0 < eval x ((X - C a) ^ 2 + C b ^ 2) := by
  simp only [eval_add, eval_pow, eval_sub, eval_X, eval_C]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _)
    (lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hb).symm)

private theorem natDegree_quadratic (a b : ℝ) : ((X - C a) ^ 2 + C b ^ 2 : ℝ[X]).natDegree = 2 := by
  have h2 : ((X - C a) ^ 2 : ℝ[X]).natDegree = 2 := by
    rw [natDegree_pow, natDegree_X_sub_C]
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [h2, ← C_pow, natDegree_C]; norm_num), h2]

/-- Degrees of the factors, for `p = f * q` with `p ≠ 0`. -/
private theorem natDegree_eq_of_mul {p f q : ℝ[X]} (hp : p ≠ 0) (h : p = f * q) :
    p.natDegree = f.natDegree + q.natDegree := by
  have hf : f ≠ 0 := by rintro rfl; rw [zero_mul] at h; exact hp h
  have hq : q ≠ 0 := by rintro rfl; rw [mul_zero] at h; exact hp h
  rw [h, natDegree_mul hf hq]

/-! ### The real line -/

/-- **A nonnegative univariate polynomial is a sum of two squares**: if `p(x) ≥ 0` for every
real `x`, then `p = a² + b²` for real polynomials `a` and `b`. -/
theorem exists_sq_add_sq_of_nonneg {p : ℝ[X]} (hp : ∀ x, 0 ≤ p.eval x) :
    ∃ a b : ℝ[X], p = a ^ 2 + b ^ 2 := by
  obtain ⟨n, hn⟩ : ∃ n, p.natDegree = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing p with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 hn
    have hc : 0 ≤ c := by simpa using hp 0
    exact ⟨C (Real.sqrt c), 0, by rw [← C_pow, Real.sq_sqrt hc]; simp⟩
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hn
    omega
  rcases root_or_quadratic (hn ▸ hpos) with ⟨r, hr⟩ | ⟨a, b, q, hb, hq⟩
  · -- A real root is a double root.
    obtain ⟨q, hq, hqnn⟩ := double_root isOpen_univ (Set.mem_univ r) (fun x _ ↦ hp x) hr
    have hd := natDegree_eq_of_mul hp0 hq
    rw [natDegree_pow, natDegree_X_sub_C] at hd
    obtain ⟨c, e, hce⟩ := ih q.natDegree (by omega) (fun x ↦ hqnn x (by simp)) rfl
    exact ⟨(X - C r) * c, (X - C r) * e, by rw [hq, hce]; ring⟩
  · -- A non-real root gives a positive quadratic factor, and
    -- `(u² + v²)(c² + e²) = (u c - v e)² + (u e + v c)²`.
    have hqnn : ∀ x, 0 ≤ q.eval x := fun x ↦ by
      have h := hp x
      rw [hq, eval_mul] at h
      exact (mul_nonneg_iff_of_pos_left (eval_quadratic_pos hb x)).1 h
    have hd := natDegree_eq_of_mul hp0 hq
    rw [natDegree_quadratic] at hd
    obtain ⟨c, e, hce⟩ := ih q.natDegree (by omega) hqnn rfl
    exact ⟨(X - C a) * c - C b * e, (X - C a) * e + C b * c, by rw [hq, hce]; ring⟩

/-- A polynomial nonnegative on `ℝ` is a sum of squares. -/
private theorem isSumSq_of_nonneg {s : ℝ[X]} (h : ∀ x, 0 ≤ s.eval x) : IsSumSq s := by
  obtain ⟨a, b, hab⟩ := exists_sq_add_sq_of_nonneg h
  rw [hab, sq, sq]
  exact (IsSumSq.mul_self a).add (IsSumSq.mul_self b)

/-- A polynomial nonnegative on `ℝ` has even degree. -/
private theorem even_natDegree_of_nonneg {s : ℝ[X]} (h : ∀ x, 0 ≤ s.eval x) :
    Even s.natDegree := by
  obtain ⟨a, b, rfl⟩ := exists_sq_add_sq_of_nonneg h
  rw [natDegree_sq_add_sq]
  exact even_two_mul _

/-! ### Certificates -/

/-- A certificate `p = ∑ᵢ Lᵢ sᵢ` for the generators `L`: multipliers `sᵢ ≥ 0` on `ℝ`, and every
term of degree at most `n`. -/
private def Cert {m : ℕ} (L : Fin m → ℝ[X]) (n : ℕ) (p : ℝ[X]) : Prop :=
  ∃ s : Fin m → ℝ[X], (∀ i x, 0 ≤ (s i).eval x) ∧ (∀ i, (L i * s i).natDegree ≤ n) ∧
    p = ∑ i, L i * s i

private theorem Cert.mono {m : ℕ} {L : Fin m → ℝ[X]} {n n' : ℕ} {p : ℝ[X]} (h : Cert L n p)
    (hn : n ≤ n') : Cert L n' p := by
  obtain ⟨s, hs, hd, he⟩ := h
  exact ⟨s, hs, fun i ↦ (hd i).trans hn, he⟩

/-- A nonnegative constant, for generators with `L₀ = 1`. -/
private theorem Cert.const {m : ℕ} {L : Fin (m + 1) → ℝ[X]} (hL : L 0 = 1) {c : ℝ} (hc : 0 ≤ c) :
    Cert L 0 (C c) := by
  classical
  refine ⟨Pi.single 0 (C c), fun i x ↦ ?_, fun i ↦ ?_, ?_⟩
  · rcases eq_or_ne i 0 with rfl | h <;> simp [*]
  · rcases eq_or_ne i 0 with rfl | h <;> simp [*]
  · rw [Fintype.sum_eq_single 0 fun i h ↦ by simp [h], hL, Pi.single_eq_same, one_mul]

/-- **The closure step**: multiplying by a polynomial `Q ≥ 0` on `ℝ` of degree at most `e`. -/
private theorem Cert.mul_left {m : ℕ} {L : Fin m → ℝ[X]} {n e : ℕ} {p Q : ℝ[X]} (h : Cert L n p)
    (hQ : ∀ x, 0 ≤ Q.eval x) (hQd : Q.natDegree ≤ e) : Cert L (e + n) (Q * p) := by
  obtain ⟨s, hs, hd, rfl⟩ := h
  refine ⟨fun i ↦ Q * s i, fun i x ↦ ?_, fun i ↦ ?_, ?_⟩
  · rw [eval_mul]
    exact mul_nonneg (hQ x) (hs i x)
  · rw [mul_left_comm]
    exact natDegree_mul_le_of_le hQd (hd i)
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

private theorem eval_X_sub_C_sq_nonneg (r x : ℝ) : 0 ≤ eval x ((X - C r) ^ 2) := by
  rw [eval_pow]
  positivity

private theorem natDegree_X_sub_C_sq_le (r : ℝ) : ((X - C r) ^ 2).natDegree ≤ 2 :=
  natDegree_pow_le.trans (by rw [natDegree_X_sub_C])

/-! ### The half-line `[0, ∞)` -/

/-- Multiplying a certificate for `[0, ∞)` by `x + a`, `a ≥ 0`: `x · x s₁ = x² s₁`. -/
private theorem Cert.X_add_C_mul_Ici {n : ℕ} {q : ℝ[X]} (h : Cert ![1, X] n q) {a : ℝ}
    (ha : 0 ≤ a) : Cert ![1, X] (n + 1) ((X + C a) * q) := by
  obtain ⟨s, hs, hd, rfl⟩ := h
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at hs hd
  refine ⟨![C a * s 0 + X ^ 2 * s 1, s 0 + C a * s 1], ?_, ?_, ?_⟩
  · simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩ <;>
    · have := hs.1 x
      have := hs.2 x
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
      positivity
  · simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    constructor
    · rw [show C a * s 0 + X ^ 2 * s 1 = C a * s 0 + X * (X * s 1) by ring]
      exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (by omega))
        ((natDegree_mul_le_of_le natDegree_X_le hd.2).trans (by omega))
    · rw [show X * (s 0 + C a * s 1) = X * s 0 + C a * (X * s 1) by ring]
      exact natDegree_add_le_of_degree_le
        ((natDegree_mul_le_of_le natDegree_X_le hd.1).trans (by omega))
        ((natDegree_C_mul_le _ _).trans (by omega))
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- The certificate for `[0, ∞)`, by induction on the degree. -/
private theorem Ici_aux (n : ℕ) {p : ℝ[X]} (hn : p.natDegree = n)
    (hp : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ p.eval x) : Cert ![1, X] n p := by
  induction n using Nat.strong_induction_on generalizing p with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 hn
    exact Cert.const rfl (by simpa using hp 0 (Set.mem_Ici.2 le_rfl))
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hn
    omega
  rcases root_or_quadratic (hn ▸ hpos) with ⟨r, hr⟩ | ⟨a, b, q, hb, hq⟩
  · rcases lt_or_ge 0 r with hr0 | hr0
    · -- An interior root: a double root.
      obtain ⟨q, hq, hqnn⟩ := double_root isOpen_Ioi (Set.mem_Ioi.2 hr0)
        (fun x hx ↦ hp x (Set.mem_Ici_of_Ioi hx)) hr
      rw [closure_Ioi] at hqnn
      have hd := natDegree_eq_of_mul hp0 hq
      rw [natDegree_pow, natDegree_X_sub_C] at hd
      rw [hq]
      exact ((ih _ (by omega) rfl hqnn).mul_left (eval_X_sub_C_sq_nonneg r)
        (natDegree_X_sub_C_sq_le r)).mono (by omega)
    · -- A root `r ≤ 0`: `x - r = x + (-r)` with `-r ≥ 0`.
      obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 hr
      have hqnn : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ q.eval x := by
        rw [← closure_Ioi]
        refine nonneg_closure isOpen_Ioi r fun x hx _ ↦ ?_
        have h := hp x (Set.mem_Ici_of_Ioi hx)
        rw [hq, eval_mul, eval_sub, eval_X, eval_C] at h
        exact (mul_nonneg_iff_of_pos_left (by linarith [Set.mem_Ioi.1 hx])).1 h
      have hd := natDegree_eq_of_mul hp0 hq
      rw [natDegree_X_sub_C] at hd
      rw [hq, sub_eq_add_neg, ← C_neg]
      exact ((ih _ (by omega) rfl hqnn).X_add_C_mul_Ici (by linarith)).mono (by omega)
  · -- A non-real root: a positive quadratic factor.
    have hqnn : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ q.eval x := fun x hx ↦ by
      have h := hp x hx
      rw [hq, eval_mul] at h
      exact (mul_nonneg_iff_of_pos_left (eval_quadratic_pos hb x)).1 h
    have hd := natDegree_eq_of_mul hp0 hq
    rw [natDegree_quadratic] at hd
    rw [hq]
    exact ((ih _ (by omega) rfl hqnn).mul_left (fun x ↦ (eval_quadratic_pos hb x).le)
      (natDegree_quadratic a b).le).mono (by omega)

/-- **A polynomial nonnegative on `[0, ∞)`** is `s₀ + x s₁` for sums of squares `s₀` and `s₁`,
with `deg s₀ ≤ deg p` and `deg (x s₁) ≤ deg p`. -/
theorem exists_isSumSq_of_nonneg_Ici {p : ℝ[X]} (hp : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ p.eval x) :
    ∃ s₀ s₁ : ℝ[X], IsSumSq s₀ ∧ IsSumSq s₁ ∧ p = s₀ + X * s₁ ∧
      s₀.natDegree ≤ p.natDegree ∧ (X * s₁).natDegree ≤ p.natDegree := by
  obtain ⟨s, hs, hd, he⟩ := Ici_aux _ rfl hp
  have hd₀ := hd 0
  have hd₁ := hd 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at hd₀ hd₁
  refine ⟨s 0, s 1, isSumSq_of_nonneg (hs 0), isSumSq_of_nonneg (hs 1), ?_, hd₀, hd₁⟩
  simpa [Fin.sum_univ_two] using he

/-! ### The interval `[0, 1]` -/

private theorem natDegree_cases {L s : ℝ[X]} (hL : L ≠ 0) {d : ℕ} (h : (L * s).natDegree ≤ d) :
    s = 0 ∨ s.natDegree + L.natDegree ≤ d := by
  by_cases hs : s = 0
  · exact Or.inl hs
  · right
    rw [natDegree_mul hL hs] at h
    omega

private theorem natDegree_mul_le_of_cases {L s : ℝ[X]} {e d : ℕ} (hL : L.natDegree ≤ e)
    (h : s = 0 ∨ s.natDegree + e ≤ d) : (L * s).natDegree ≤ d := by
  rcases h with rfl | h
  · simp
  · exact (natDegree_mul_le_of_le hL le_rfl).trans (by omega)

private theorem natDegree_one_sub_X : ((1 : ℝ[X]) - X).natDegree = 1 := by
  rw [← neg_sub, natDegree_neg, ← map_one C, natDegree_X_sub_C]

private theorem one_sub_X_ne_zero : (1 : ℝ[X]) - X ≠ 0 := fun h ↦ by
  have := natDegree_one_sub_X
  rw [h, natDegree_zero] at this
  omega

private theorem natDegree_X_mul_one_sub_X : ((X : ℝ[X]) * (1 - X)).natDegree = 2 := by
  rw [natDegree_mul X_ne_zero one_sub_X_ne_zero, natDegree_X, natDegree_one_sub_X]

/-- The generators `1, x, 1 - x, x (1 - x)` for `[0, 1]`. -/
private noncomputable abbrev gensIcc : Fin 4 → ℝ[X] := ![1, X, 1 - X, X * (1 - X)]

/-- Multiplying a certificate for `[0, 1]` by `x + a`, `a ≥ 0`: `x · x s₁ = x² s₁` and
`x · x (1 - x) s₃ = (1 - x) x² s₃`. -/
private theorem Cert.X_add_C_mul_Icc {n : ℕ} {q : ℝ[X]} (h : Cert gensIcc n q) {a : ℝ}
    (ha : 0 ≤ a) : Cert gensIcc (n + 1) ((X + C a) * q) := by
  obtain ⟨s, hs, hd, rfl⟩ := h
  have hd₀ := hd 0
  have hd₁ := hd 1
  have hd₂ := hd 2
  have hd₃ := hd 3
  simp only [gensIcc, Matrix.cons_val, one_mul] at hd₀ hd₁ hd₂ hd₃
  refine ⟨![C a * s 0 + X ^ 2 * s 1, C a * s 1 + s 0, C a * s 2 + X ^ 2 * s 3, C a * s 3 + s 2],
    fun i x ↦ ?_, fun i ↦ ?_, ?_⟩
  · have := hs 0 x
    have := hs 1 x
    have := hs 2 x
    have := hs 3 x
    fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, eval_add, eval_mul,
        eval_C, eval_pow, eval_X]
      positivity
  · fin_cases i <;> simp only [gensIcc, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      one_mul]
    · rw [show C a * s 0 + X ^ 2 * s 1 = C a * s 0 + X * (X * s 1) by ring]
      exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (by omega))
        ((natDegree_mul_le_of_le natDegree_X_le hd₁).trans (by omega))
    · rw [show X * (C a * s 1 + s 0) = C a * (X * s 1) + X * s 0 by ring]
      exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (by omega))
        ((natDegree_mul_le_of_le natDegree_X_le hd₀).trans (by omega))
    · rw [show (1 - X) * (C a * s 2 + X ^ 2 * s 3) =
          C a * ((1 - X) * s 2) + X * (X * (1 - X) * s 3) by ring]
      exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (by omega))
        ((natDegree_mul_le_of_le natDegree_X_le hd₃).trans (by omega))
    · rw [show X * (1 - X) * (C a * s 3 + s 2) =
          C a * (X * (1 - X) * s 3) + X * ((1 - X) * s 2) by ring]
      exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (by omega))
        ((natDegree_mul_le_of_le natDegree_X_le hd₂).trans (by omega))
  · simp only [gensIcc, Fin.sum_univ_four, Matrix.cons_val]
    ring

/-- Multiplying a certificate for `[0, 1]` by `(1 - x) + a`, `a ≥ 0`: `(1 - x) · (1 - x) s₂ =
(1 - x)² s₂` and `(1 - x) · x (1 - x) s₃ = x (1 - x)² s₃`. -/
private theorem Cert.one_sub_X_add_C_mul_Icc {n : ℕ} {q : ℝ[X]} (h : Cert gensIcc n q) {a : ℝ}
    (ha : 0 ≤ a) : Cert gensIcc (n + 1) ((1 - X + C a) * q) := by
  obtain ⟨s, hs, hd, rfl⟩ := h
  have hd₀ := hd 0
  have hd₁ := hd 1
  have hd₂ := hd 2
  have hd₃ := hd 3
  simp only [gensIcc, Matrix.cons_val, one_mul] at hd₀ hd₁ hd₂ hd₃
  refine ⟨![C a * s 0 + (1 - X) ^ 2 * s 2, C a * s 1 + (1 - X) ^ 2 * s 3, C a * s 2 + s 0,
    C a * s 3 + s 1], fun i x ↦ ?_, fun i ↦ ?_, ?_⟩
  · have := hs 0 x
    have := hs 1 x
    have := hs 2 x
    have := hs 3 x
    fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, eval_add, eval_mul,
        eval_C, eval_pow]
      positivity
  · fin_cases i <;> simp only [gensIcc, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      one_mul]
    · rw [show C a * s 0 + (1 - X) ^ 2 * s 2 = C a * s 0 + (1 - X) * ((1 - X) * s 2) by ring]
      exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (by omega))
        ((natDegree_mul_le_of_le natDegree_one_sub_X.le hd₂).trans (by omega))
    · rw [show X * (C a * s 1 + (1 - X) ^ 2 * s 3) =
          C a * (X * s 1) + (1 - X) * (X * (1 - X) * s 3) by ring]
      exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (by omega))
        ((natDegree_mul_le_of_le natDegree_one_sub_X.le hd₃).trans (by omega))
    · rw [show (1 - X) * (C a * s 2 + s 0) = C a * ((1 - X) * s 2) + (1 - X) * s 0 by ring]
      exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (by omega))
        ((natDegree_mul_le_of_le natDegree_one_sub_X.le hd₀).trans (by omega))
    · rw [show X * (1 - X) * (C a * s 3 + s 1) =
          C a * (X * (1 - X) * s 3) + (1 - X) * (X * s 1) by ring]
      exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (by omega))
        ((natDegree_mul_le_of_le natDegree_one_sub_X.le hd₁).trans (by omega))
  · simp only [gensIcc, Fin.sum_univ_four, Matrix.cons_val]
    ring

/-- The certificate for `[0, 1]`, by induction on the degree. -/
private theorem Icc_aux (n : ℕ) {p : ℝ[X]} (hn : p.natDegree = n)
    (hp : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p.eval x) : Cert gensIcc n p := by
  induction n using Nat.strong_induction_on generalizing p with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 hn
    exact Cert.const rfl (by simpa using hp 0 ⟨le_rfl, zero_le_one⟩)
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hn
    omega
  have hIoo : ∀ x ∈ Set.Ioo (0 : ℝ) 1, x ∈ Set.Icc (0 : ℝ) 1 :=
    fun x hx ↦ Set.Ioo_subset_Icc_self hx
  have hcl : closure (Set.Ioo (0 : ℝ) 1) = Set.Icc 0 1 := closure_Ioo zero_ne_one
  rcases root_or_quadratic (hn ▸ hpos) with ⟨r, hr⟩ | ⟨a, b, q, hb, hq⟩
  · by_cases hr01 : r ∈ Set.Ioo (0 : ℝ) 1
    · -- An interior root: a double root.
      obtain ⟨q, hq, hqnn⟩ := double_root isOpen_Ioo hr01 (fun x hx ↦ hp x (hIoo x hx)) hr
      rw [hcl] at hqnn
      have hd := natDegree_eq_of_mul hp0 hq
      rw [natDegree_pow, natDegree_X_sub_C] at hd
      rw [hq]
      exact ((ih _ (by omega) rfl hqnn).mul_left (eval_X_sub_C_sq_nonneg r)
        (natDegree_X_sub_C_sq_le r)).mono (by omega)
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 hr
    have hd := natDegree_eq_of_mul hp0 hq
    rw [natDegree_X_sub_C] at hd
    rcases le_or_gt r 0 with hr0 | hr0
    · -- A root `r ≤ 0`: `x - r = x + (-r)` with `-r ≥ 0`.
      have hqnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ q.eval x := by
        rw [← hcl]
        refine nonneg_closure isOpen_Ioo r fun x hx _ ↦ ?_
        have h := hp x (hIoo x hx)
        rw [hq, eval_mul, eval_sub, eval_X, eval_C] at h
        exact (mul_nonneg_iff_of_pos_left (by linarith [hx.1])).1 h
      rw [hq, sub_eq_add_neg, ← C_neg]
      exact ((ih _ (by omega) rfl hqnn).X_add_C_mul_Icc (by linarith)).mono (by omega)
    · -- A root `r ≥ 1`: `x - r = -((1 - x) + (r - 1))` with `r - 1 ≥ 0`, and `-q ≥ 0` on `[0, 1]`.
      have hr1 : 1 ≤ r := by
        by_contra h
        exact hr01 ⟨hr0, lt_of_not_ge h⟩
      have hqnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (-q).eval x := by
        rw [← hcl]
        refine nonneg_closure isOpen_Ioo r fun x hx _ ↦ ?_
        have h := hp x (hIoo x hx)
        rw [hq, eval_mul, eval_sub, eval_X, eval_C,
          show (x - r) * q.eval x = (r - x) * (-q).eval x by rw [eval_neg]; ring] at h
        exact (mul_nonneg_iff_of_pos_left (by linarith [hx.2])).1 h
      rw [hq, show (X - C r) * q = (1 - X + C (r - 1)) * -q by rw [map_sub, map_one]; ring]
      exact ((ih _ (by omega) (natDegree_neg q) hqnn).one_sub_X_add_C_mul_Icc
        (by linarith)).mono (by omega)
  · -- A non-real root: a positive quadratic factor.
    have hqnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ q.eval x := fun x hx ↦ by
      have h := hp x hx
      rw [hq, eval_mul] at h
      exact (mul_nonneg_iff_of_pos_left (eval_quadratic_pos hb x)).1 h
    have hd := natDegree_eq_of_mul hp0 hq
    rw [natDegree_quadratic] at hd
    rw [hq]
    exact ((ih _ (by omega) rfl hqnn).mul_left (fun x ↦ (eval_quadratic_pos hb x).le)
      (natDegree_quadratic a b).le).mono (by omega)

/-! ### Sharp forms on `[0, 1]`, by parity -/

/-- The four-term certificate, with the degrees of the multipliers. -/
private theorem Icc_cases {p : ℝ[X]} {D : ℕ} (hD : p.natDegree ≤ D)
    (hp : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p.eval x) :
    ∃ s₀ s₁ s₂ s₃ : ℝ[X], (∀ x, 0 ≤ s₀.eval x) ∧ (∀ x, 0 ≤ s₁.eval x) ∧
      (∀ x, 0 ≤ s₂.eval x) ∧ (∀ x, 0 ≤ s₃.eval x) ∧
      p = s₀ + X * s₁ + (1 - X) * s₂ + X * (1 - X) * s₃ ∧ s₀.natDegree ≤ D ∧
      (s₁ = 0 ∨ s₁.natDegree + 1 ≤ D) ∧ (s₂ = 0 ∨ s₂.natDegree + 1 ≤ D) ∧
      (s₃ = 0 ∨ s₃.natDegree + 2 ≤ D) := by
  obtain ⟨s, hs, hd, he⟩ := Icc_aux _ rfl hp
  have hd₀ := hd 0
  have hd₁ := hd 1
  have hd₂ := hd 2
  have hd₃ := hd 3
  simp only [gensIcc, Matrix.cons_val, one_mul] at hd₀ hd₁ hd₂ hd₃
  simp only [gensIcc, Fin.sum_univ_four, Matrix.cons_val, one_mul] at he
  refine ⟨s 0, s 1, s 2, s 3, hs 0, hs 1, hs 2, hs 3, he, hd₀.trans hD, ?_, ?_, ?_⟩
  · exact (natDegree_cases X_ne_zero hd₁).imp_right fun h ↦ by rw [natDegree_X] at h; omega
  · exact (natDegree_cases one_sub_X_ne_zero hd₂).imp_right fun h ↦ by
      rw [natDegree_one_sub_X] at h; omega
  · exact (natDegree_cases (mul_ne_zero X_ne_zero one_sub_X_ne_zero) hd₃).imp_right fun h ↦ by
      rw [natDegree_X_mul_one_sub_X] at h; omega

/-- **A polynomial nonnegative on `[0, 1]`, in even degree**: for every even `D ≥ deg p`,
`p = s₀ + x (1 - x) s₁` for sums of squares `s₀` and `s₁`, with both terms of degree at most
`D`. -/
theorem exists_isSumSq_of_nonneg_Icc_even {p : ℝ[X]} {D : ℕ} (hD : p.natDegree ≤ D)
    (hDe : Even D) (hp : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p.eval x) :
    ∃ s₀ s₁ : ℝ[X], IsSumSq s₀ ∧ IsSumSq s₁ ∧ p = s₀ + X * (1 - X) * s₁ ∧
      s₀.natDegree ≤ D ∧ (X * (1 - X) * s₁).natDegree ≤ D := by
  obtain ⟨s₀, s₁, s₂, s₃, h₀, h₁, h₂, h₃, he, hd₀, c₁, c₂, c₃⟩ := Icc_cases hD hp
  obtain ⟨j, hj⟩ := hDe
  obtain ⟨k₁, hk₁⟩ := even_natDegree_of_nonneg h₁
  obtain ⟨k₂, hk₂⟩ := even_natDegree_of_nonneg h₂
  rcases Nat.eq_zero_or_pos D with hD0 | hD0
  · -- In degree `0` there is only `s₀`.
    have e₁ : s₁ = 0 := c₁.resolve_right (by omega)
    have e₂ : s₂ = 0 := c₂.resolve_right (by omega)
    have e₃ : s₃ = 0 := c₃.resolve_right (by omega)
    exact ⟨s₀, 0, isSumSq_of_nonneg h₀, IsSumSq.zero, by rw [he, e₁, e₂, e₃]; ring, hd₀,
      by simp⟩
  -- The multipliers of `x` and `1 - x` have even degree at most `D - 2`.
  have c₁' : s₁ = 0 ∨ s₁.natDegree + 2 ≤ D := c₁.imp_right fun h ↦ by omega
  have c₂' : s₂ = 0 ∨ s₂.natDegree + 2 ≤ D := c₂.imp_right fun h ↦ by omega
  have hsq : ∀ L : ℝ[X], L.natDegree ≤ 1 → (L ^ 2).natDegree ≤ 2 := fun L hL ↦
    natDegree_pow_le.trans (by omega)
  have hle : ∀ s : ℝ[X], (s = 0 ∨ s.natDegree + 2 ≤ D) → s.natDegree ≤ D - 2 := by
    rintro s (rfl | h)
    · simp
    · omega
  refine ⟨s₀ + X ^ 2 * s₁ + (1 - X) ^ 2 * s₂, s₁ + s₂ + s₃, ?_, ?_, by rw [he]; ring, ?_, ?_⟩
  · exact ((isSumSq_of_nonneg h₀).add ((IsSumSq.sq _).mul (isSumSq_of_nonneg h₁))).add
      ((IsSumSq.sq _).mul (isSumSq_of_nonneg h₂))
  · exact ((isSumSq_of_nonneg h₁).add (isSumSq_of_nonneg h₂)).add (isSumSq_of_nonneg h₃)
  · exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le hd₀
      (natDegree_mul_le_of_cases (hsq _ natDegree_X_le) c₁'))
      (natDegree_mul_le_of_cases (hsq _ natDegree_one_sub_X.le) c₂')
  · exact (natDegree_mul_le_of_le natDegree_X_mul_one_sub_X.le (natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le (hle _ c₁') (hle _ c₂')) (hle _ c₃))).trans (by omega)

/-- **A polynomial nonnegative on `[0, 1]`, in odd degree**: for every odd `D ≥ deg p`,
`p = x s₀ + (1 - x) s₁` for sums of squares `s₀` and `s₁`, with both terms of degree at most
`D`. -/
theorem exists_isSumSq_of_nonneg_Icc_odd {p : ℝ[X]} {D : ℕ} (hD : p.natDegree ≤ D)
    (hDo : Odd D) (hp : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p.eval x) :
    ∃ s₀ s₁ : ℝ[X], IsSumSq s₀ ∧ IsSumSq s₁ ∧ p = X * s₀ + (1 - X) * s₁ ∧
      (X * s₀).natDegree ≤ D ∧ ((1 - X) * s₁).natDegree ≤ D := by
  obtain ⟨s₀, s₁, s₂, s₃, h₀, h₁, h₂, h₃, he, hd₀, c₁, c₂, c₃⟩ := Icc_cases hD hp
  obtain ⟨j, hj⟩ := hDo
  obtain ⟨k₀, hk₀⟩ := even_natDegree_of_nonneg h₀
  obtain ⟨k₃, hk₃⟩ := even_natDegree_of_nonneg h₃
  -- `s₀` has even degree at most `D - 1`, and `s₃` at most `D - 3`.
  have hle : ∀ (s : ℝ[X]) (e : ℕ), (s = 0 ∨ s.natDegree + e ≤ D) → s.natDegree ≤ D - e := by
    rintro s e (rfl | h)
    · simp
    · omega
  have c₃' : s₃ = 0 ∨ s₃.natDegree + 3 ≤ D := c₃.imp_right fun h ↦ by omega
  have hsq : ∀ L : ℝ[X], L.natDegree ≤ 1 → (L ^ 2 * s₃).natDegree ≤ D - 1 := fun L hL ↦
    natDegree_mul_le_of_cases (e := 2) (natDegree_pow_le.trans (by omega))
      (c₃'.imp_right fun h ↦ by omega)
  refine ⟨s₀ + s₁ + (1 - X) ^ 2 * s₃, s₀ + s₂ + X ^ 2 * s₃, ?_, ?_, by rw [he]; ring, ?_, ?_⟩
  · exact ((isSumSq_of_nonneg h₀).add (isSumSq_of_nonneg h₁)).add
      ((IsSumSq.sq _).mul (isSumSq_of_nonneg h₃))
  · exact ((isSumSq_of_nonneg h₀).add (isSumSq_of_nonneg h₂)).add
      ((IsSumSq.sq _).mul (isSumSq_of_nonneg h₃))
  · have := natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (n := D - 1)
      (show s₀.natDegree ≤ D - 1 by omega) (hle _ _ c₁)) (hsq _ natDegree_one_sub_X.le)
    exact (natDegree_mul_le_of_le natDegree_X_le this).trans (by omega)
  · have := natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (n := D - 1)
      (show s₀.natDegree ≤ D - 1 by omega) (hle _ _ c₂)) (hsq _ natDegree_X_le)
    exact (natDegree_mul_le_of_le natDegree_one_sub_X.le this).trans (by omega)

/-! ### Toolkit facts -/

/-- A univariate polynomial as a polynomial in `X 0` on `Fin 1`. -/
local notation "ofPoly" => AlgEquiv.symm (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1))

/-- A polynomial in `X 0` on `Fin 1` as a univariate polynomial. -/
local notation "toPoly" => MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)

private theorem eval_nonneg_of_isSumSq {s : ℝ[X]} (hs : IsSumSq s) (x : ℝ) : 0 ≤ s.eval x :=
  (hs.map (evalRingHom x)).nonneg

private theorem ofPoly_X : ofPoly X = MvPolynomial.X 0 := by
  simp

/-- One term `s f` of a certificate, for a sum of squares `s`. -/
private theorem term {A : System (Fin 1)} {f : MvPolynomial (Fin 1) ℝ} {e q : ℕ} {Z : ℝ}
    (hf : Derives A e q Z f) {s : ℝ[X]} (hs : IsSumSq s) {d : ℕ}
    (hd : s = 0 ∨ s.natDegree + e ≤ d) :
    Derives A d q (coeffNorm1 (ofPoly s) * Z) (ofPoly s * f) := by
  rcases hd with rfl | hd
  · simpa using Derives.zero A d q le_rfl
  · exact (hf.mul_left (hs.map ofPoly)).mono_degree
      (by have := MvPolynomial.totalDegree_uniqueAlgEquiv_symm_le (σ := Fin 1) s; omega)

/-- A term `T` with values in `[0, g]` on `[0, 1]` has `‖T‖₁ ≤ 8^d ‖g‖₁`. -/
private theorem coeffNorm1_le_of_le {g : MvPolynomial (Fin 1) ℝ} {T : ℝ[X]} {d : ℕ}
    (hT : T.natDegree ≤ d)
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ T.eval x ∧ T.eval x ≤ (toPoly g).eval x) :
    coeffNorm1 (ofPoly T) ≤ 8 ^ d * coeffNorm1 g := by
  refine coeffNorm1_le_of_abs_eval_le
    ((MvPolynomial.totalDegree_uniqueAlgEquiv_symm_le T).trans hT) fun x h0 h1 ↦ ?_
  obtain ⟨ha, hb⟩ := h (x 0) ⟨h0, h1⟩
  have e₁ : MvPolynomial.eval x (ofPoly T) = T.eval (x 0) := MvPolynomial.eval₂_uniqueAlgEquiv_symm
  have e₂ : (toPoly g).eval (x 0) = MvPolynomial.eval x g := MvPolynomial.eval₂_uniqueAlgEquiv
  rw [e₁, abs_of_nonneg ha]
  refine (hb.trans_eq e₂).trans ((le_abs_self _).trans ?_)
  simpa using abs_eval_le (p := g) (le_refl (1 : ℝ)) fun i ↦ by
    rw [Fin.fin_one_eq_zero i]
    exact abs_le.2 ⟨by linarith, h1⟩

namespace Derives

/-- **Nonnegative on the real line**: if `g(x) ≥ 0` for every real `x`, for `g` in one
indeterminate `X 0`, then `g ≥ 0` from no hypotheses, in degree `deg g` and size `‖g‖₁`.

Known; classical (for definite binary forms in [Hil88, p. 342]), in SoS form in [OZ13, Fact 3.1];
see [Lau09, Lemma 3.5]. -/
theorem univariate {g : MvPolynomial (Fin 1) ℝ}
    (hg : ∀ x : Fin 1 → ℝ, 0 ≤ MvPolynomial.eval x g) :
    Derives (∅ : System (Fin 1)) g.totalDegree 0 (coeffNorm1 g) g := by
  refine of_isSumSq ∅ ?_ le_rfl le_rfl
  rw [← AlgEquiv.symm_apply_apply toPoly g]
  exact (isSumSq_of_nonneg fun x ↦
    (hg fun _ ↦ x).trans_eq MvPolynomial.eval₂_const_uniqueAlgEquiv.symm).map ofPoly

/-- **Nonnegative on a half-line**: if `g(x) ≥ 0` for every `x ≥ 0`, for `g` in one indeterminate
`x = X 0`, then `{x ≥ 0} ⊢ g ≥ 0`, in degree `d = deg g`, with at most one hypothesis in each
term of the proof, and size `2 · 8^d ‖g‖₁`.

Known; classical [PS25, Problem VI.45], see [Lau09, Theorem 3.21]. -/
theorem univariate_Ici {g : MvPolynomial (Fin 1) ℝ}
    (hg : ∀ x : Fin 1 → ℝ, 0 ≤ x 0 → 0 ≤ MvPolynomial.eval x g) :
    Derives (System.ineqs {MvPolynomial.X 0}) g.totalDegree 1
      (2 * 8 ^ g.totalDegree * coeffNorm1 g) g := by
  obtain ⟨s₀, s₁, h₀, h₁, he, hd₀, hd₁⟩ := exists_isSumSq_of_nonneg_Ici (p := toPoly g)
    fun x hx ↦ (hg (fun _ ↦ x) hx).trans_eq MvPolynomial.eval₂_const_uniqueAlgEquiv.symm
  have hn := MvPolynomial.natDegree_uniqueAlgEquiv_le g
  have hgx : ∀ x, (toPoly g).eval x = s₀.eval x + x * s₁.eval x := fun x ↦ by
    rw [he, eval_add, eval_mul, eval_X]
  have hX : Derives (System.ineqs {MvPolynomial.X 0}) 1 1 1
      (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) :=
    (of_mem (Set.mem_singleton _) (MvPolynomial.totalDegree_X _).le).mono_size
      (coeffNorm1_X _).le
  have t₀ := term (one (System.ineqs {MvPolynomial.X 0})) h₀ (d := g.totalDegree)
    (Or.inr (by omega))
  have t₁ := term hX h₁ (d := g.totalDegree)
    ((natDegree_cases X_ne_zero hd₁).imp_right fun h ↦ by rw [natDegree_X] at h; omega)
  have hg' : ofPoly s₀ * 1 + ofPoly s₁ * MvPolynomial.X 0 = g := by
    conv_rhs => rw [← AlgEquiv.symm_apply_apply toPoly g, he]
    rw [map_add, map_mul, ofPoly_X]
    ring
  refine ((t₀.mono_width zero_le_one).add t₁ |>.mono_size ?_).congr hg'
  have b₀ : coeffNorm1 (ofPoly s₀) ≤ 8 ^ g.totalDegree * coeffNorm1 g :=
    coeffNorm1_le_of_le (hd₀.trans hn) fun x hx ↦ by
      rw [hgx]
      exact ⟨eval_nonneg_of_isSumSq h₀ x,
        le_add_of_nonneg_right (mul_nonneg hx.1 (eval_nonneg_of_isSumSq h₁ x))⟩
  have b₁ : coeffNorm1 (ofPoly s₁) ≤ 8 ^ g.totalDegree * coeffNorm1 g := by
    rw [← coeffNorm1_X_mul 0, ← ofPoly_X, ← map_mul]
    refine coeffNorm1_le_of_le (hd₁.trans hn) fun x hx ↦ ?_
    rw [hgx, eval_mul, eval_X]
    exact ⟨mul_nonneg hx.1 (eval_nonneg_of_isSumSq h₁ x),
      le_add_of_nonneg_left (eval_nonneg_of_isSumSq h₀ x)⟩
  linarith

/-- **Nonnegative on an interval, in even degree**: if `g(x) ≥ 0` for every `x ∈ [0, 1]`, for `g`
in one indeterminate `x = X 0`, then `{x (1 - x) ≥ 0} ⊢ g ≥ 0`, in every even degree `D ≥ deg g`,
with at most one hypothesis in each term of the proof and size `(2D + 1) 8^D ‖g‖₁`.

Known; classical (Fekete, Markov, and Lukács, announced in [Luk18, p. 296]), see [Lau09, Theorem
3.23], and in SoS form in [OZ13, Fact 3.2]. -/
theorem univariate_Icc_even {g : MvPolynomial (Fin 1) ℝ} {D : ℕ} (hD : g.totalDegree ≤ D)
    (hDe : Even D) (hg : ∀ x : Fin 1 → ℝ, 0 ≤ x 0 → x 0 ≤ 1 → 0 ≤ MvPolynomial.eval x g) :
    Derives (System.ineqs {MvPolynomial.X 0 * (1 - MvPolynomial.X 0)}) D 1
      ((2 * D + 1) * 8 ^ D * coeffNorm1 g) g := by
  set A : System (Fin 1) := System.ineqs {MvPolynomial.X 0 * (1 - MvPolynomial.X 0)}
  obtain ⟨σ₀, σ₁, h₀, h₁, he, hd₀, hd₁⟩ := exists_isSumSq_of_nonneg_Icc_even
    ((MvPolynomial.natDegree_uniqueAlgEquiv_le g).trans hD) hDe fun x hx ↦
      (hg (fun _ ↦ x) hx.1 hx.2).trans_eq MvPolynomial.eval₂_const_uniqueAlgEquiv.symm
  have c₁ : σ₁ = 0 ∨ σ₁.natDegree + 2 ≤ D :=
    (natDegree_cases (mul_ne_zero X_ne_zero one_sub_X_ne_zero) hd₁).imp_right fun h ↦ by
      rwa [natDegree_X_mul_one_sub_X] at h
  have hgx : ∀ x, (toPoly g).eval x = σ₀.eval x + x * (1 - x) * σ₁.eval x := fun x ↦ by
    rw [he]
    simp only [eval_add, eval_mul, eval_sub, eval_one, eval_X]
  have hQ : Derives A 2 1 2 (MvPolynomial.X 0 * (1 - MvPolynomial.X 0)) := by
    refine (of_mem (Set.mem_singleton _) ?_).mono_size ?_
    · have h1 : (1 - MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_sub _ _).trans (by simp)
      exact MvPolynomial.totalDegree_mul_le_of_le (MvPolynomial.totalDegree_X 0).le h1
    · exact (coeffNorm1_mul_le_of_le (coeffNorm1_X _).le (coeffNorm1_one_sub_X_le _)).trans_eq
        (one_mul 2)
  have t₀ := (term (one A) h₀ (d := D) (Or.inr (by omega))).mono_width zero_le_one
  have t₁ := term hQ h₁ c₁
  have hg' : ofPoly σ₀ * 1 + ofPoly σ₁ * (MvPolynomial.X 0 * (1 - MvPolynomial.X 0)) = g := by
    conv_rhs => rw [← AlgEquiv.symm_apply_apply toPoly g, he]
    rw [map_add, map_mul, map_mul, map_sub, map_one, ofPoly_X]
    ring
  refine ((t₀.add t₁).mono_size ?_).congr hg'
  have hv : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ σ₀.eval x ∧ 0 ≤ x * (1 - x) * σ₁.eval x :=
    fun x hx ↦ ⟨eval_nonneg_of_isSumSq h₀ x,
      mul_nonneg (mul_nonneg hx.1 (by linarith [hx.2])) (eval_nonneg_of_isSumSq h₁ x)⟩
  have b₀ : coeffNorm1 (ofPoly σ₀) ≤ 8 ^ D * coeffNorm1 g :=
    coeffNorm1_le_of_le hd₀ fun x hx ↦ by
      obtain ⟨v₀, v₁⟩ := hv x hx
      rw [hgx]
      exact ⟨v₀, by linarith⟩
  have b₁ : coeffNorm1 (ofPoly (X * (1 - X) * σ₁)) ≤ 8 ^ D * coeffNorm1 g := by
    refine coeffNorm1_le_of_le hd₁ fun x hx ↦ ?_
    obtain ⟨v₀, v₁⟩ := hv x hx
    rw [hgx, eval_mul, eval_mul, eval_sub, eval_one, eval_X]
    exact ⟨v₁, by linarith⟩
  -- Dividing by `1 - x` costs a factor `D`.
  have b₁' : coeffNorm1 (ofPoly σ₁) ≤ D * (8 ^ D * coeffNorm1 g) := by
    rcases c₁ with h | h
    · rw [h, map_zero, coeffNorm1_zero]
      positivity
    refine (coeffNorm1_le_mul_one_sub_X (d := D)
      ((MvPolynomial.totalDegree_uniqueAlgEquiv_symm_le σ₁).trans_lt (by omega))).trans ?_
    rw [← coeffNorm1_X_mul 0, ← mul_assoc, ← ofPoly_X, ← map_one ofPoly, ← map_sub, ← map_mul,
      ← map_mul]
    exact mul_le_mul_of_nonneg_left b₁ (Nat.cast_nonneg _)
  linarith

/-- **Nonnegative on an interval, in odd degree**: if `g(x) ≥ 0` for every `x ∈ [0, 1]`, for `g` in
one indeterminate `x = X 0`, then `{x ≥ 0, 1 - x ≥ 0} ⊢ g ≥ 0`, in every odd degree `D ≥ deg g`,
with at most one hypothesis in each term of the proof and size `(2D + 1) 8^D ‖g‖₁`.

Known; classical (Fekete, Markov, and Lukács, announced in [Luk18, p. 296]), see [Lau09, Theorem
3.23], and in SoS form in [OZ13, Fact 3.2]; here also, from `x ≥ 0` and `1 - x ≥ 0`, for even
`deg g` in degree `deg g + 1`. -/
theorem univariate_Icc_odd {g : MvPolynomial (Fin 1) ℝ} {D : ℕ} (hD : g.totalDegree ≤ D)
    (hDo : Odd D) (hg : ∀ x : Fin 1 → ℝ, 0 ≤ x 0 → x 0 ≤ 1 → 0 ≤ MvPolynomial.eval x g) :
    Derives (System.ineqs {MvPolynomial.X 0, 1 - MvPolynomial.X 0}) D 1
      ((2 * D + 1) * 8 ^ D * coeffNorm1 g) g := by
  set A : System (Fin 1) := System.ineqs {MvPolynomial.X 0, 1 - MvPolynomial.X 0}
  obtain ⟨σ₀, σ₁, h₀, h₁, he, hd₀, hd₁⟩ := exists_isSumSq_of_nonneg_Icc_odd
    ((MvPolynomial.natDegree_uniqueAlgEquiv_le g).trans hD) hDo fun x hx ↦
      (hg (fun _ ↦ x) hx.1 hx.2).trans_eq MvPolynomial.eval₂_const_uniqueAlgEquiv.symm
  have c₀ : σ₀ = 0 ∨ σ₀.natDegree + 1 ≤ D :=
    (natDegree_cases X_ne_zero hd₀).imp_right fun h ↦ by rwa [natDegree_X] at h
  have c₁ : σ₁ = 0 ∨ σ₁.natDegree + 1 ≤ D :=
    (natDegree_cases one_sub_X_ne_zero hd₁).imp_right fun h ↦ by rwa [natDegree_one_sub_X] at h
  have hgx : ∀ x, (toPoly g).eval x = x * σ₀.eval x + (1 - x) * σ₁.eval x := fun x ↦ by
    rw [he]
    simp only [eval_add, eval_mul, eval_sub, eval_one, eval_X]
  have hX : Derives A 1 1 1 (MvPolynomial.X 0) :=
    (of_mem (by simp [A]) (MvPolynomial.totalDegree_X _).le).mono_size (coeffNorm1_X _).le
  have h1X : Derives A 1 1 2 (1 - MvPolynomial.X 0) :=
    (of_mem (by simp [A]) ((MvPolynomial.totalDegree_sub _ _).trans (by simp))).mono_size
      (coeffNorm1_one_sub_X_le _)
  have t₀ := term hX h₀ c₀
  have t₁ := term h1X h₁ c₁
  have hg' : ofPoly σ₀ * MvPolynomial.X 0 + ofPoly σ₁ * (1 - MvPolynomial.X 0) = g := by
    conv_rhs => rw [← AlgEquiv.symm_apply_apply toPoly g, he]
    rw [map_add, map_mul, map_mul, map_sub, map_one, ofPoly_X]
    ring
  refine ((t₀.add t₁).mono_size ?_).congr hg'
  have hv : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ x * σ₀.eval x ∧ 0 ≤ (1 - x) * σ₁.eval x :=
    fun x hx ↦ ⟨mul_nonneg hx.1 (eval_nonneg_of_isSumSq h₀ x),
      mul_nonneg (by linarith [hx.2]) (eval_nonneg_of_isSumSq h₁ x)⟩
  have b₀ : coeffNorm1 (ofPoly σ₀) ≤ 8 ^ D * coeffNorm1 g := by
    rw [← coeffNorm1_X_mul 0, ← ofPoly_X, ← map_mul]
    refine coeffNorm1_le_of_le hd₀ fun x hx ↦ ?_
    obtain ⟨v₀, v₁⟩ := hv x hx
    rw [hgx, eval_mul, eval_X]
    exact ⟨v₀, by linarith⟩
  have b₁ : coeffNorm1 (ofPoly ((1 - X) * σ₁)) ≤ 8 ^ D * coeffNorm1 g := by
    refine coeffNorm1_le_of_le hd₁ fun x hx ↦ ?_
    obtain ⟨v₀, v₁⟩ := hv x hx
    rw [hgx, eval_mul, eval_sub, eval_one, eval_X]
    exact ⟨v₁, by linarith⟩
  -- Dividing by `1 - x` costs a factor `D`.
  have b₁' : coeffNorm1 (ofPoly σ₁) ≤ D * (8 ^ D * coeffNorm1 g) := by
    rcases c₁ with h | h
    · rw [h, map_zero, coeffNorm1_zero]
      positivity
    refine (coeffNorm1_le_mul_one_sub_X (d := D)
      ((MvPolynomial.totalDegree_uniqueAlgEquiv_symm_le σ₁).trans_lt (by omega))).trans ?_
    rw [← ofPoly_X, ← map_one ofPoly, ← map_sub, ← map_mul]
    exact mul_le_mul_of_nonneg_left b₁ (Nat.cast_nonneg _)
  linarith

end Derives

end SoS
