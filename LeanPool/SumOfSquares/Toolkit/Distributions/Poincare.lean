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

public import LeanPool.SumOfSquares.Toolkit.Distributions.Positive

/-!
# Moments of Poincaré distributions

Let `X = (Xᵢ)_{i ∈ ι}` be a centered random vector, given by its moments `E[X^β] = M β`
(`SoS.momentExpect`), that satisfies the Poincaré inequality with constant `c` for polynomials of
degree at most `t`: `E[f²] - E[f]² ≤ c ∑ᵢ E[(∂ᵢ f)²]`.

* **Moments of Poincaré distributions** (`SoS.Derives.moment_le_of_poincare`):
  `E⟨a, X⟩^{2t} ≤ ∏_{j=1}^t (1 + j²) c^t ‖a‖^{2t}` for indeterminates `a`, from no hypotheses,
  in degree `2t` and size `∏_{j=1}^t (1 + j²) c^t (n^t + n^{2t})`, `n = |ι|`. The constant is at
  most `3.7 (t!)² c^t`, since `∏_j (1 + 1/j²) = sinh π/π`. A standard Gaussian vector has `c = 1`,
  and an isotropic log-concave vector has `c = O(1)` by the Kannan–Lovász–Simonovits theorem, which
  makes the bound dimension-free.
* **The Poincaré gap at polynomial coefficients** (`SoS.isSumSq_poincareGap`): for `F` of degree
  at most `t` in `x` with coefficients in `ℝ[a]`, `c ∑ᵢ E[(∂ᵢ F)²] - E[F²] + E[F]²` is a sum of
  squares in `a`.

**Proof.** With `m_k = E⟨a, X⟩^k` (`SoS.pairing`), a polynomial in `a`, by induction on `t`:
`D_t = C_t c^t ‖a‖^{2t} - m_{2t}` is
`c (1 + t²) ‖a‖² D_{t-1} + (c t² ‖a‖² m_{2t-2} - m_{2t} + m_t²) + (m_2 m_{2t-2} - m_t²)
+ (c ‖a‖² - m_2) m_{2t-2}`. The second term is the Poincaré gap of
`f = ⟨a, x⟩^t`, whose gradient is `t ⟨a, x⟩^{t-1} a`; the third is Cauchy–Schwarz for the positive
form `(p, q) ↦ E[p q]`; the last is the Poincaré gap of `⟨a, x⟩` (as `m_1 = 0`) times
`m_{2t-2} = E[(⟨a, x⟩^{t-1})²]`. Each is a sum of squares in `a`: the Poincaré gap and the
form `E[p q]` are positive semidefinite quadratic forms in the real coefficients of `f`, `p`, `q`,
so they are sums of squares when the coefficients are polynomials in `a` (`SoS.isSumSq_kernel`;
for `E[p q]`, `SoS.isSumSq_momentExpect_sq` and `SoS.isSumSq_momentExpect_mul_sub_sq`).

**Size.** By the multinomial theorem, `m_{2t} = ∑_{|γ| = |δ| = t} M(γ + δ) t!/γ! t!/δ! a^{γ+δ}`,
and `|M(γ + δ)| ≤ (M(2γ) + M(2δ)) / 2` by positivity on `(x^γ ± x^δ)²`. So
`‖m_{2t}‖₁ ≤ n^t E[‖x‖^{2t}] ≤ n^{2t-1} ∑ᵢ E[xᵢ^{2t}]` by the power mean
(`SoS.coeffNorm1_momentExpect_pairing_pow_le`), and `E[xᵢ^{2t}] = m_{2t}(eᵢ) ≤ C_t c^t` since
`D_t` is a sum of squares.

## References

* [P. K. Kothari and J. Steinhardt, *Better agnostic clustering via relaxed tensor norms*][KS17b]
* [A. Storozhenko, *On the SoS certifiability of log-concave distributions*][Sto26]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

/-! ### The Poincaré gap at polynomial coefficients -/

section PoincareGap

variable {ι σ κ : Type*} [Fintype ι] {M : (ι →₀ ℕ) → ℝ}

section Expansion

variable {R : Type*} [CommRing R] [Algebra ℝ R] (M)

omit [Fintype ι] in
/-- `E[∑ₐ uₐ fₐ] = ∑ₐ E[fₐ] uₐ` for real `fₐ`. -/
private theorem momentExpect_sum_C_mul [Fintype κ] (f : κ → MvPolynomial ι ℝ) (u : κ → R) :
    momentExpect M (∑ a, C (u a) * (f a).map (algebraMap ℝ R)) =
      ∑ a, algebraMap ℝ R (momentExpect M (f a)) * u a := by
  rw [momentExpect_sum]
  exact sum_congr rfl fun a _ ↦ by rw [momentExpect_C_mul, momentExpect_map, mul_comm]

omit [Fintype ι] in
private theorem pderiv_sum_C_mul [Fintype κ] (i : ι) (f : κ → MvPolynomial ι ℝ) (u : κ → R) :
    pderiv i (∑ a, C (u a) * (f a).map (algebraMap ℝ R)) =
      ∑ a, C (u a) * (pderiv i (f a)).map (algebraMap ℝ R) := by
  rw [map_sum]
  exact sum_congr rfl fun a _ ↦ by rw [pderiv_C_mul, pderiv_map]

/-- The kernel of the Poincaré gap of `∑ₐ uₐ fₐ`:
`c ∑ᵢ E[∂ᵢfₐ ∂ᵢf_b] - E[fₐ f_b] + E[fₐ] E[f_b]`. -/
private noncomputable def poincareKernel (c : ℝ) (f : κ → MvPolynomial ι ℝ) (a b : κ) : ℝ :=
  c * ∑ i, momentExpect M (pderiv i (f a) * pderiv i (f b)) - momentExpect M (f a * f b) +
    momentExpect M (f a) * momentExpect M (f b)

/-- The Poincaré gap `c ∑ᵢ E[(∂ᵢ F)²] - E[F²] + E[F]²` of `F = ∑ₐ uₐ fₐ` is the quadratic form of
`poincareKernel` in the coefficients `uₐ`. -/
private theorem poincareGap_sum_C_mul [Fintype κ] (c : ℝ) (f : κ → MvPolynomial ι ℝ)
    (u : κ → R) :
    algebraMap ℝ R c *
        ∑ i, momentExpect M (pderiv i (∑ a, C (u a) * (f a).map (algebraMap ℝ R)) ^ 2) -
      momentExpect M ((∑ a, C (u a) * (f a).map (algebraMap ℝ R)) ^ 2) +
      momentExpect M (∑ a, C (u a) * (f a).map (algebraMap ℝ R)) ^ 2 =
      ∑ a, ∑ b, algebraMap ℝ R (poincareKernel M c f a b) * (u a * u b) := by
  have h1 : ∑ i, momentExpect M (pderiv i (∑ a, C (u a) * (f a).map (algebraMap ℝ R)) ^ 2) =
      ∑ a, ∑ b, algebraMap ℝ R (∑ i, momentExpect M (pderiv i (f a) * pderiv i (f b))) *
        (u a * u b) := by
    simp only [sq, pderiv_sum_C_mul, momentExpect_sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [sum_comm]
    exact sum_congr rfl fun b _ ↦ by rw [map_sum, sum_mul]
  have h3 : momentExpect M (∑ a, C (u a) * (f a).map (algebraMap ℝ R)) ^ 2 =
      ∑ a, ∑ b, algebraMap ℝ R (momentExpect M (f a) * momentExpect M (f b)) * (u a * u b) := by
    rw [momentExpect_sum_C_mul, sq, sum_mul_sum]
    exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by rw [map_mul]; ring
  rw [h1, sq, momentExpect_sum_mul_sum, h3, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun b _ ↦ ?_
  simp only [poincareKernel, map_add, map_sub, map_mul]
  ring

end Expansion

/-- The Poincaré gap of a real combination of monomials of degree at most `D` is nonnegative. -/
private theorem sum_poincareKernel_nonneg {D : ℕ} {c : ℝ}
    (hpoinc : ∀ f : MvPolynomial ι ℝ, f.totalDegree ≤ D →
      momentExpect M (f ^ 2) - momentExpect M f ^ 2 ≤ c * ∑ i, momentExpect M (pderiv i f ^ 2))
    {S : Finset (ι →₀ ℕ)} (hS : ∀ β ∈ S, β.degree ≤ D) (x : S → ℝ) :
    0 ≤ ∑ a : S, ∑ b : S, poincareKernel M c (fun β : S ↦ monomial (β : ι →₀ ℕ) (1 : ℝ)) a b *
      (x a * x b) := by
  have e := poincareGap_sum_C_mul M c (fun β : S ↦ monomial (β : ι →₀ ℕ) (1 : ℝ)) x
  simp only [Algebra.algebraMap_self, map_id, RingHom.id_apply] at e
  rw [← e]
  have := hpoinc _ (totalDegree_sum_C_mul_monomial_le hS x)
  linarith

/-- **The Poincaré gap at polynomial coefficients**: for `F` of degree at most `D` in `x` with
coefficients in `ℝ[a]`, `c ∑ᵢ E[(∂ᵢ F)²] - E[F²] + E[F]²` is a sum of squares in `a`. -/
theorem isSumSq_poincareGap {D : ℕ} {c : ℝ}
    (hpoinc : ∀ f : MvPolynomial ι ℝ, f.totalDegree ≤ D →
      momentExpect M (f ^ 2) - momentExpect M f ^ 2 ≤ c * ∑ i, momentExpect M (pderiv i f ^ 2))
    {F : MvPolynomial ι (MvPolynomial σ ℝ)} (hF : F.totalDegree ≤ D) :
    IsSumSq (C c * ∑ i, momentExpect M (pderiv i F ^ 2) - momentExpect M (F ^ 2) +
      momentExpect M F ^ 2) := by
  classical
  have hK : ∀ a b, poincareKernel M c (fun β : F.support ↦ monomial (β : ι →₀ ℕ) (1 : ℝ)) a b =
      poincareKernel M c (fun β : F.support ↦ monomial (β : ι →₀ ℕ) (1 : ℝ)) b a :=
    fun a b ↦ by simp only [poincareKernel, mul_comm]
  have hN := sum_poincareKernel_nonneg hpoinc (S := F.support)
    fun _ hβ ↦ (le_totalDegree hβ).trans hF
  have e := poincareGap_sum_C_mul M c (fun β : F.support ↦ monomial (β : ι →₀ ℕ) (1 : ℝ))
    fun β ↦ F.coeff β
  rw [← eq_sum_C_coeff_mul_map_monomial (R := ℝ) subset_rfl, algebraMap_eq] at e
  rw [e]
  exact isSumSq_kernel hK hN _

end PoincareGap

namespace PoincareMoment

variable {ι : Type*} {M : (ι →₀ ℕ) → ℝ} {t : ℕ} [Fintype ι]

/-! ### The moments of `⟨a, x⟩` -/

/-- `m₁ = E⟨a, X⟩ = 0` for a centered `X`. -/
private theorem momentExpect_pairing (hcenter : ∀ i, M (Finsupp.single i 1) = 0) :
    momentExpect M (pairing : MvPolynomial ι (MvPolynomial ι ℝ)) = 0 := by
  rw [pairing, momentExpect_sum]
  refine sum_eq_zero fun i _ ↦ ?_
  rw [momentExpect_C_mul, show (X i : MvPolynomial ι (MvPolynomial ι ℝ)) =
    monomial (Finsupp.single i 1) 1 from rfl, momentExpect_monomial, hcenter, zero_smul, mul_zero]

/-- `m_{2s} = E[(⟨a, x⟩^s)²]` is a sum of squares in `a`, for `s ≤ t`. -/
private theorem isSumSq_mom
    (hpos : ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ t → 0 ≤ momentExpect M (p ^ 2))
    {s : ℕ} (hs : s ≤ t) : IsSumSq (momentExpect M (pairing ^ (2 * s))) := by
  have h := (totalDegree_pairing_pow_le (ι := ι) s).trans hs
  have := isSumSq_momentExpect_sq hpos h
  rwa [← pow_mul, mul_comm] at this

/-- **Cauchy–Schwarz**: `m₂ m_{2s} - m_{s+1}²` is a sum of squares in `a`, for `s + 1 ≤ t`. -/
private theorem isSumSq_mom_cauchy_schwarz
    (hpos : ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ t → 0 ≤ momentExpect M (p ^ 2))
    {s : ℕ} (hs : s + 1 ≤ t) :
    IsSumSq (momentExpect M (pairing ^ 2) * momentExpect M (pairing ^ (2 * s)) -
      momentExpect M (pairing ^ (s + 1)) ^ 2) := by
  have := isSumSq_momentExpect_mul_sub_sq hpos (totalDegree_pairing_le.trans (by omega))
    ((totalDegree_pairing_pow_le s).trans (by omega))
  rwa [← pow_mul, ← pow_succ', mul_comm s 2] at this

/-- **The Poincaré gap of `⟨a, x⟩^{s+1}`**, whose gradient is `(s + 1) ⟨a, x⟩^s a`:
`c (s + 1)² ‖a‖² m_{2s} - m_{2s+2} + m_{s+1}²` is a sum of squares in `a`, for `s + 1 ≤ t`. -/
private theorem isSumSq_mom_gap {c : ℝ}
    (hpoinc : ∀ f : MvPolynomial ι ℝ, f.totalDegree ≤ t →
      momentExpect M (f ^ 2) - momentExpect M f ^ 2 ≤ c * ∑ i, momentExpect M (pderiv i f ^ 2))
    {s : ℕ} (hs : s + 1 ≤ t) :
    IsSumSq (C (c * ((s : ℝ) + 1) ^ 2) * (∑ i, X i ^ 2) * momentExpect M (pairing ^ (2 * s)) -
      momentExpect M (pairing ^ (2 * s + 2)) + momentExpect M (pairing ^ (s + 1)) ^ 2) := by
  have h := isSumSq_poincareGap hpoinc ((totalDegree_pairing_pow_le (s + 1)).trans hs)
  have hd : ∀ i, momentExpect M (pderiv i (pairing ^ (s + 1)) ^ 2) =
      C (((s : ℝ) + 1) ^ 2) * X i ^ 2 * momentExpect M (pairing ^ (2 * s)) := fun i ↦ by
    have e : (((s + 1 : ℕ) : MvPolynomial ι (MvPolynomial ι ℝ)) * pairing ^ (s + 1 - 1) *
        C (X i)) ^ 2 = C (C (((s : ℝ) + 1) ^ 2) * X i ^ 2) * pairing ^ (2 * s) := by
      simp only [map_mul, map_pow, map_add, map_one, map_natCast, Nat.add_sub_cancel]
      push_cast
      ring
    rw [pderiv_pow, pderiv_pairing, e, momentExpect_C_mul]
  rw [sum_congr rfl fun i _ ↦ hd i, ← sum_mul, ← mul_sum, ← pow_mul,
    show (s + 1) * 2 = 2 * s + 2 by ring] at h
  convert h using 3
  rw [map_mul]
  ring

/-- **The variance bound** `c ‖a‖² - m₂`, the Poincaré gap of `⟨a, x⟩` (as `m₁ = 0`), is a sum of
squares in `a`, for `t ≥ 1`. -/
private theorem isSumSq_variance {c : ℝ} (hone : M 0 = 1)
    (hcenter : ∀ i, M (Finsupp.single i 1) = 0)
    (hpoinc : ∀ f : MvPolynomial ι ℝ, f.totalDegree ≤ t →
      momentExpect M (f ^ 2) - momentExpect M f ^ 2 ≤ c * ∑ i, momentExpect M (pderiv i f ^ 2))
    (ht : 1 ≤ t) : IsSumSq (C c * ∑ i, X i ^ 2 - momentExpect M (pairing ^ 2)) := by
  have h := isSumSq_mom_gap hpoinc (s := 0) (by omega)
  simpa [momentExpect_one, hone, momentExpect_pairing hcenter] using h

/-- `D_s = ∏_{j=1}^s (1 + j²) c^s ‖a‖^{2s} - m_{2s}` is a sum of squares in `a`, for `s ≤ t`, by
induction: `D_{s+1} = c (1 + (s+1)²) ‖a‖² D_s + (Poincaré gap of ⟨a, x⟩^{s+1})
+ (Cauchy–Schwarz) + (c ‖a‖² - m₂) m_{2s}`. -/
private theorem isSumSq_sub_mom {c : ℝ} (hone : M 0 = 1)
    (hcenter : ∀ i, M (Finsupp.single i 1) = 0)
    (hpos : ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ t → 0 ≤ momentExpect M (p ^ 2))
    (hpoinc : ∀ f : MvPolynomial ι ℝ, f.totalDegree ≤ t →
      momentExpect M (f ^ 2) - momentExpect M f ^ 2 ≤ c * ∑ i, momentExpect M (pderiv i f ^ 2)) :
    ∀ s ≤ t, IsSumSq (C ((∏ j ∈ Icc 1 s, (1 + (j : ℝ) ^ 2)) * c ^ s) * (∑ i, X i ^ 2) ^ s -
      momentExpect M (pairing ^ (2 * s))) := by
  intro s
  induction s with
  | zero => intro _; simp [momentExpect_one, hone]
  | succ s ih =>
    intro hs
    have hV := isSumSq_variance hone hcenter hpoinc (by omega)
    have hcn : IsSumSq (C c * ∑ i, X i ^ 2 : MvPolynomial ι ℝ) := by
      have := hV.add (isSumSq_mom hpos (s := 1) (by omega))
      rwa [mul_one, sub_add_cancel] at this
    have e : C ((∏ j ∈ Icc 1 (s + 1), (1 + (j : ℝ) ^ 2)) * c ^ (s + 1)) *
        (∑ i, X i ^ 2) ^ (s + 1) - momentExpect M (pairing ^ (2 * (s + 1))) =
        C (1 + ((s : ℝ) + 1) ^ 2) * (C c * ∑ i, X i ^ 2) *
          (C ((∏ j ∈ Icc 1 s, (1 + (j : ℝ) ^ 2)) * c ^ s) * (∑ i, X i ^ 2) ^ s -
            momentExpect M (pairing ^ (2 * s))) +
        (C (c * ((s : ℝ) + 1) ^ 2) * (∑ i, X i ^ 2) * momentExpect M (pairing ^ (2 * s)) -
          momentExpect M (pairing ^ (2 * s + 2)) + momentExpect M (pairing ^ (s + 1)) ^ 2) +
        (momentExpect M (pairing ^ 2) * momentExpect M (pairing ^ (2 * s)) -
          momentExpect M (pairing ^ (s + 1)) ^ 2) +
        (C c * ∑ i, X i ^ 2 - momentExpect M (pairing ^ 2)) *
          momentExpect M (pairing ^ (2 * s)) := by
      rw [prod_Icc_succ_top (by omega : 1 ≤ s + 1), show 2 * (s + 1) = 2 * s + 2 by ring]
      simp only [map_mul, map_add, map_pow, map_one, Nat.cast_add, Nat.cast_one]
      ring
    rw [e]
    exact ((((isSumSq_C (by positivity)).mul hcn).mul (ih (by omega))).add
      (isSumSq_mom_gap hpoinc hs)).add (isSumSq_mom_cauchy_schwarz hpos hs) |>.add
      (hV.mul (isSumSq_mom hpos (by omega)))

/-- `E[xᵢ^{2t}] = m_{2t}(eᵢ) ≤ K` when `K ‖a‖^{2t} - m_{2t}` is a sum of squares. -/
private theorem moment_single_le {K : ℝ}
    (hD : IsSumSq (C K * (∑ i, X i ^ 2) ^ t - momentExpect M (pairing ^ (2 * t)))) (i : ι) :
    M (Finsupp.single i (2 * t)) ≤ K := by
  classical
  have h := (hD.map (aeval (Pi.single i (1 : ℝ)) : MvPolynomial ι ℝ →ₐ[ℝ] ℝ)).nonneg
  have hl : (pairing : MvPolynomial ι (MvPolynomial ι ℝ)).map
      ((aeval (Pi.single i (1 : ℝ)) : MvPolynomial ι ℝ →ₐ[ℝ] ℝ) : MvPolynomial ι ℝ →+* ℝ) =
      X i := by
    simp [pairing, Pi.single_apply]
  rw [map_sub, ← momentExpect_map_algHom, map_pow, hl, X_pow_eq_monomial, momentExpect_monomial,
    smul_eq_mul, mul_one] at h
  have hs : aeval (Pi.single i (1 : ℝ)) (C K * (∑ j, X j ^ 2) ^ t : MvPolynomial ι ℝ) = K := by
    simp [Pi.single_apply]
  linarith

end PoincareMoment

namespace Derives

variable {ι : Type*} [Fintype ι]

/-- **Moments of Poincaré distributions**: for a centered random vector `X` with moments
`E[X^β] = M β` that satisfies the Poincaré inequality `E[f²] - E[f]² ≤ c ∑ᵢ E[(∂ᵢ f)²]` for
polynomials `f` of degree at most `t`, `E⟨a, X⟩^{2t} ≤ ∏_{j=1}^t (1 + j²) c^t ‖a‖^{2t}` for
indeterminates `aᵢ = X i`, from no hypotheses, in degree `2t` and size
`∏_{j=1}^t (1 + j²) c^t (n^t + n^{2t})`, `n = |ι|`.

Extends, for the second bound, the population statement of [KS17b, Theorem 4.1] (an unspecified
`Cₜ`, assuming the Poincaré inequality for all functions): the constant `∏ⱼ (1 + j²)`, assuming it
only for polynomials of degree at most `t`. For the fourth moment of an isotropic `X`, [Sto26, §1.4]
gives an SoS proof of `𝔼⟨a, X⟩⁴ ≤ (4P + 1) ‖a‖⁴`, for the Poincaré constant `P`. -/
theorem moment_le_of_poincare {M : (ι →₀ ℕ) → ℝ} {c : ℝ} (t : ℕ) (hone : M 0 = 1)
    (hcenter : ∀ i, M (Finsupp.single i 1) = 0)
    (hpos : ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ t → 0 ≤ momentExpect M (p ^ 2))
    (hpoinc : ∀ f : MvPolynomial ι ℝ, f.totalDegree ≤ t →
      momentExpect M (f ^ 2) - momentExpect M f ^ 2 ≤ c * ∑ i, momentExpect M (pderiv i f ^ 2)) :
    Derives (∅ : System ι) (2 * t) 0
      ((∏ s ∈ Icc 1 t, (1 + (s : ℝ) ^ 2)) * c ^ t *
        ((Fintype.card ι : ℝ) ^ t + (Fintype.card ι : ℝ) ^ (2 * t)))
      (C ((∏ s ∈ Icc 1 t, (1 + (s : ℝ) ^ 2)) * c ^ t) * (∑ i, X i ^ 2) ^ t -
        momentExpect M ((∑ i, C (X i) * X i) ^ (2 * t))) := by
  classical
  obtain rfl | ht := Nat.eq_zero_or_pos t
  · have e : (C ((∏ s ∈ Icc 1 (0 : ℕ), (1 + (s : ℝ) ^ 2)) * c ^ 0) * (∑ i, X i ^ 2) ^ 0 -
        momentExpect M ((∑ i, C (X i) * X i : MvPolynomial ι (MvPolynomial ι ℝ)) ^ (2 * 0)) :
          MvPolynomial ι ℝ) = 0 := by
      simp [momentExpect_one, hone]
    rw [e]
    exact zero ∅ 0 0 (by norm_num)
  have hD := PoincareMoment.isSumSq_sub_mom hone hcenter hpos hpoinc t le_rfl
  have hMK := PoincareMoment.moment_single_le hD
  refine of_isSumSq ∅ hD ?_ ?_
  · refine (totalDegree_sub_le_of_le ((totalDegree_C_mul_le _ _).trans
      (totalDegree_pow_le_of_le t (totalDegree_finsetSum_le fun i _ ↦ (totalDegree_X_pow i 2).le)))
      (totalDegree_momentExpect_pairing_pow_le M (2 * t))).trans ?_
    rw [mul_comm t 2, max_self]
  · set K := (∏ s ∈ Icc 1 t, (1 + (s : ℝ) ^ 2)) * c ^ t
    have h1 : coeffNorm1 (C K * (∑ i, X i ^ 2 : MvPolynomial ι ℝ) ^ t) ≤
        K * (Fintype.card ι : ℝ) ^ t := by
      refine (coeffNorm1_mul_le_of_le (coeffNorm1_C K).le
        (coeffNorm1_pow_le_of_le coeffNorm1_sum_X_sq.le t)).trans_eq ?_
      rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
      · simp [Fintype.card_eq_zero, zero_pow ht.ne']
      · have h0 := hpos (X i ^ t) (totalDegree_X_pow i t).le
        rw [← pow_mul, mul_comm, X_pow_eq_monomial, momentExpect_monomial, smul_eq_mul,
          mul_one] at h0
        rw [abs_of_nonneg (h0.trans (hMK i))]
    refine (coeffNorm1_sub_le_of_le h1
      (coeffNorm1_momentExpect_pairing_pow_le hpos ht hMK)).trans_eq ?_
    ring

end Derives

end SoS
