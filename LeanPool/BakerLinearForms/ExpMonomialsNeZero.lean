/-
Copyright (c) 2026 Carlo Perassi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carlo Perassi
-/
module

public import Mathlib.Analysis.Complex.TaylorSeries
public import TauCeti.Analysis.Complex.ExpPolynomial.LinearIndependence

/-!
# Non-vanishing of exponential polynomials in several variables

Let `F(z) = Σ_l p_l z_{k₀}^{l₁} e^{⟨ω_{l₂}, z⟩}` with frequencies `ω_t = Σ tᵢ xᵢ`. If `p ≠ 0`, some
derivative of `F` at `0` is non-zero. The frequencies are pairwise distinct by the
`ℚ`-independence of the `xᵢ` (`freq_injective`), so the exponential monomials of `F` are linearly
independent over `ℂ` (Tau Ceti's `TauCeti.eq_zero_of_sum_mul_prod_pow_mul_cexp_eq_zero`), and
`F` is not identically zero. An entire function whose derivatives at `0` all vanish is zero: on
the line `a ↦ a • z` its Taylor series at `0` has the coefficients
`iteratedFDeriv ℂ n F 0 (z, …, z)` (`eq_zero_of_forall_iteratedFDeriv_eq_zero`).

The source proof restricts `F` to a line along which the frequencies stay distinct and applies
the one-variable `expPoly_ne_zero`; Tau Ceti's multivariate linear independence replaces both.

From `Diaz/Mirror/exp_monomials_ne_zero.lean` of
[diaz-modulus-lean](https://github.com/carlok/diaz-modulus-lean) at `ab0da60`, where it mirrors the
proof accepted on Prove2Me as `Transcendence.exp_monomials_ne_zero`.
-/

@[expose] public section
namespace BakerLinearForms.Transcendence

namespace ExpMonomialsNeZero

/-- The frequencies `t ↦ Σᵢ tᵢ xᵢ` are injective when the `xᵢ` are `ℚ`-independent. -/
theorem freq_injective {ι : Type*} {d₁ T₁ : ℕ} (x : Fin d₁ → ι → ℂ)
    (hx : LinearIndependent ℚ x) :
    Function.Injective (fun (t : Fin d₁ → Fin (T₁ + 1)) (ν : ι) =>
      ∑ i, ((t i : ℕ) : ℂ) * x i ν) := by
  intro t t' h
  have h0 : ∑ i, (((t i : ℕ) : ℚ) - ((t' i : ℕ) : ℚ)) • x i = 0 := by
    funext ν
    have hν := congrFun h ν
    simp only [Finset.sum_apply, Pi.smul_apply, Rat.smul_def, Pi.zero_apply, Rat.cast_sub,
      Rat.cast_natCast, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hν
  have h1 := Fintype.linearIndependent_iff.mp hx _ h0
  funext i
  apply Fin.ext
  exact_mod_cast sub_eq_zero.mp (h1 i)

/-- The `n`-th derivative at `0` of `a ↦ F (a • u)` is `iteratedFDeriv ℂ n F 0 (u, …, u)`. -/
theorem exp_monomials_ne_zero_iteratedDeriv_line {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E]
    {F : E → ℂ} (u : E) (n : ℕ) (hF : ContDiff ℂ n F) :
    iteratedDeriv n (fun a : ℂ => F (a • u)) 0 = iteratedFDeriv ℂ n F 0 (fun _ => u) := by
  have hcomp : (fun a : ℂ => F (a • u)) = F ∘ ContinuousLinearMap.toSpanSingleton ℂ u := by
    funext a
    simp [ContinuousLinearMap.toSpanSingleton_apply]
  rw [hcomp, iteratedDeriv_eq_iteratedFDeriv,
    ContinuousLinearMap.iteratedFDeriv_comp_right _ hF _ le_rfl]
  simp

/-- An entire function on `E` whose derivatives at `0` all vanish is zero. -/
theorem eq_zero_of_forall_iteratedFDeriv_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {F : E → ℂ} (hFc : ∀ n : ℕ, ContDiff ℂ n F) (hFd : Differentiable ℂ F)
    (h0 : ∀ n, iteratedFDeriv ℂ n F 0 = 0) (z : E) : F z = 0 := by
  have hg : Differentiable ℂ (fun a : ℂ => F (a • z)) :=
    hFd.comp (differentiable_id.smul_const z)
  have hd : ∀ n, iteratedDeriv n (fun a : ℂ => F (a • z)) 0 = 0 := fun n => by
    rw [exp_monomials_ne_zero_iteratedDeriv_line z n (hFc n), h0 n]
    rfl
  have h := Complex.taylorSeries_eq_of_entire' (c := 0) (z := 1) hg
  simp only [one_smul] at h
  rw [← h]
  simp [hd]

end ExpMonomialsNeZero

theorem exp_monomials_ne_zero {ι : Type*} [Fintype ι] {d₁ : ℕ} (x : Fin d₁ → ι → ℂ)
    (hx : LinearIndependent ℚ x) (k₀ : ι) {T₀ T₁ : ℕ}
    (p : Fin (T₀ + 1) × (Fin d₁ → Fin (T₁ + 1)) → ℂ) (hp : p ≠ 0) :
    ∃ k : ℕ, iteratedFDeriv ℂ k (fun z : ι → ℂ => ∑ l, p l * (z k₀ ^ (l.1 : ℕ) *
      Complex.exp (∑ ν, (∑ i, ((l.2 i : ℕ) : ℂ) * x i ν) * z ν))) 0 ≠ 0 := by
  classical
  set F : (ι → ℂ) → ℂ := fun z => ∑ l, p l * (z k₀ ^ (l.1 : ℕ) *
      Complex.exp (∑ ν, (∑ i, ((l.2 i : ℕ) : ℂ) * x i ν) * z ν)) with hFdef
  by_contra! h0
  have hFc : ∀ n : ℕ, ContDiff ℂ n F := fun n => by
    rw [hFdef]
    fun_prop
  have hFd : Differentiable ℂ F := by
    rw [hFdef]
    fun_prop
  have hF0 := ExpMonomialsNeZero.eq_zero_of_forall_iteratedFDeriv_eq_zero hFc hFd h0
  -- the pairs (exponent, frequency) are pairwise distinct
  have hinj : Set.InjOn (fun l : Fin (T₀ + 1) × (Fin d₁ → Fin (T₁ + 1)) =>
      ((Pi.single k₀ (l.1 : ℕ) : ι → ℕ), fun ν => ∑ i, ((l.2 i : ℕ) : ℂ) * x i ν))
      ↑(Finset.univ : Finset (Fin (T₀ + 1) × (Fin d₁ → Fin (T₁ + 1)))) := by
    rintro ⟨a, t⟩ - ⟨a', t'⟩ - h
    simp only [Prod.mk.injEq] at h
    refine Prod.ext (Fin.ext ?_) (ExpMonomialsNeZero.freq_injective x hx h.2)
    simpa using congrFun h.1 k₀
  have hc := TauCeti.eq_zero_of_sum_mul_prod_pow_mul_cexp_eq_zero hinj (c := p) fun z => by
    rw [← hF0 z, hFdef]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.prod_eq_single k₀ (fun ν _ hν => by simp [hν]) (by simp)]
    simp
  exact hp (funext fun l => hc l (Finset.mem_univ l))

end BakerLinearForms.Transcendence
