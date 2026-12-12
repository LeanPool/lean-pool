/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.PoissonBennett
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Transport inequalities for Poisson laws and Poisson random measures

With Mathlib's `klFun y = y log y + 1 - y`, so that `klFun (1 + u) = (1 + u) log (1 + u) - u`,
The single-observable form of Ma, Shen, Wang, and Wu's Proposition 2.8, equation (2.5),
states that for the Poisson law `Po(r)`, every `1`-Lipschitz
`g : ℕ → ℝ` (`|g (k + 1) - g k| ≤ 1`) and every probability measure `ν` on `ℕ`,
`r klFun (1 + |∫ g dν - ∫ g dPo(r)| / r) ≤ KL(ν ‖ Po(r))`.
It is the dual, through Donsker–Varadhan and the Legendre transform
`sup_t (t x - r (eᵗ - t - 1)) = r klFun (1 + x / r)`, of Bennett's inequality
`log E exp (t (g - E g)) ≤ r (eᵗ - t - 1)` for `t ≥ 0`
(`ProbabilityTheory.mgf_sub_integral_poissonMeasure_le`).

The passage from a Bennett bound to the transport inequality holds on any probability space
(`InformationTheory.mul_klFun_le_toReal_klDiv_of_mgf_le`): Donsker–Varadhan (Tau Ceti's
`TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv`) at `t = log (1 + x / R)`, with the
integrability of `f` under `ν` from `KL(ν ‖ P) < ∞` and `e^{±f} ∈ L¹(P)`
(`InformationTheory.integrable_of_klDiv_ne_top_of_integrable_exp`). It gives the inequality for
`Po(r)`, for `⊗ᵢ Po(rᵢ)` and functions `F : ℕ^ι → ℝ` with `|F (x + eᵢ) - F x| ≤ 1`, and for a
Poisson random measure of finite intensity `Λ` and functionals `ξ ↦ F (ξ(A₁), …, ξ(Aₙ))` of the
counts on finitely many disjoint cells.

## Main results

* `InformationTheory.isGreatest_mul_sub_mul_exp_sub_sub_one`: the Legendre transform.
* `InformationTheory.mul_klFun_le_toReal_klDiv_of_mgf_le`: from a Bennett bound to the transport
  inequality, on any probability space.
* `InformationTheory.mul_klFun_le_toReal_klDiv_poissonMeasure`: the transport inequality for
  `Po(r)`.
* `InformationTheory.mul_klFun_le_toReal_klDiv_pi_poissonMeasure`: the transport inequality
  for `⊗ᵢ Po(rᵢ)`.
* `InformationTheory.mul_klFun_le_toReal_klDiv_poissonLaw`: the transport inequality for a
  Poisson random measure, for functionals of finitely many disjoint cell counts.

## References

* Y. Ma, S. Shen, X. Wang, and L. Wu, *Transportation inequalities: From Poisson to Gibbs
  measures*, Bernoulli 17 (2011), 155–169, doi:10.3150/00-BEJ268, Proposition 2.8.
  Equation (2.4) gives the product and cell-count versions by testing a single observable.
* L. Wu, *A new modified logarithmic Sobolev inequality for Poisson point processes and several
  applications*, Probab. Theory Related Fields 118 (2000), 427–438, doi:10.1007/PL00008749,
  Proposition 3.1, equation (3.5) for the moment bound.
* S. G. Bobkov and M. Ledoux, *On modified logarithmic Sobolev inequalities for Bernoulli and
  Poisson measures*, J. Funct. Anal. 156 (1998), 347–365, doi:10.1006/jfan.1997.3187.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Finset
open scoped ENNReal NNReal

namespace InformationTheory

/-- `r klFun (1 + x / r) = (r + x) log (1 + x / r) - x`. -/
theorem mul_klFun_one_add_div {r : ℝ} (hr : r ≠ 0) (x : ℝ) :
    r * klFun (1 + x / r) = (r + x) * log (1 + x / r) - x := by
  rw [klFun_apply]
  field_simp
  ring

/-- **Legendre transform of the Poisson cumulant**: for `r > 0` and `x > -r`,
`sup_t (t x - r (eᵗ - t - 1)) = r klFun (1 + x / r)`, attained at `t = log (1 + x / r)`. -/
theorem isGreatest_mul_sub_mul_exp_sub_sub_one {r x : ℝ} (hr : 0 < r) (hx : -r < x) :
    IsGreatest (Set.range fun t ↦ t * x - r * (exp t - t - 1)) (r * klFun (1 + x / r)) := by
  have h1 : 0 < 1 + x / r := by
    have : -1 < x / r := by rw [lt_div_iff₀ hr]; linarith
    linarith
  set s := log (1 + x / r)
  have hs : exp s = 1 + x / r := exp_log h1
  have hrx : r * (x / r) = x := by field_simp
  rw [mul_klFun_one_add_div hr.ne']
  refine ⟨⟨s, ?_⟩, ?_⟩
  · change s * x - r * (exp s - s - 1) = (r + x) * s - x
    rw [hs]; linear_combination (-1 : ℝ) * hrx
  · rintro _ ⟨t, rfl⟩
    change t * x - r * (exp t - t - 1) ≤ (r + x) * s - x
    have h2 := add_one_le_exp (t - s)
    have h3 : exp t = exp s * exp (t - s) := by rw [← exp_add]; ring_nf
    rw [hs] at h3
    have h5 : r * exp t = (r + x) * exp (t - s) := by
      rw [h3]; linear_combination exp (t - s) * hrx
    have h6 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ r + x)
    nlinarith

section Transport

variable {α : Type*} [MeasurableSpace α] {P ν : Measure α} [IsProbabilityMeasure P]
  [IsProbabilityMeasure ν]

/-- A measurable `f` with `e^{f}, e^{-f} ∈ L¹(P)` is integrable against every probability
measure `ν` with `KL(ν ‖ P) < ∞`: Donsker–Varadhan with the truncations `min |f| M`, and monotone
convergence. -/
theorem integrable_of_klDiv_ne_top_of_integrable_exp (hKL : klDiv ν P ≠ ∞) {f : α → ℝ}
    (hf : Measurable f) (h1 : Integrable (fun x ↦ exp (f x)) P)
    (h2 : Integrable (fun x ↦ exp (-f x)) P) : Integrable f ν := by
  have h12 : Integrable (fun x ↦ exp (f x) + exp (-f x)) P := h1.add h2
  set B := (klDiv ν P).toReal + log (∫ x, (exp (f x) + exp (-f x)) ∂P)
  have hfa : Measurable fun x ↦ |f x| := continuous_abs.measurable.comp hf
  have hmeas : ∀ M : ℕ, Measurable fun x ↦ min |f x| M := fun M ↦
    hfa.min measurable_const
  have hfM : ∀ M : ℕ, Integrable (fun x ↦ min |f x| M) ν := fun M ↦
    (integrable_const (M : ℝ)).mono' (hmeas M).aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) M.cast_nonneg)]
      exact min_le_right _ _)
  have hM : ∀ M : ℕ, ∫ x, min |f x| M ∂ν ≤ B := by
    intro M
    have he : Integrable (fun x ↦ exp (min |f x| M)) P :=
      (integrable_const (exp (M : ℝ))).mono' (hmeas M).exp.aestronglyMeasurable
        (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
          exact exp_le_exp.2 (min_le_right _ _))
    have hDV := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (hfM M) he
    rw [← ENNReal.ofReal_toReal hKL] at hDV
    have hDV' := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 hDV
    have hlog : log (∫ x, exp (min |f x| M) ∂P) ≤ log (∫ x, (exp (f x) + exp (-f x)) ∂P) :=
      log_le_log (integral_exp_pos he) (integral_mono he h12 fun x ↦ by
        have := exp_pos (f x)
        have := exp_pos (-f x)
        have : exp (min |f x| M) ≤ exp |f x| := exp_le_exp.2 (min_le_left _ _)
        have hab : exp |f x| ≤ exp (f x) + exp (-f x) := by
          rcases abs_cases (f x) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
        linarith)
    linarith
  have hsup : (fun x ↦ ENNReal.ofReal |f x|) =
      fun x ↦ ⨆ M : ℕ, ENNReal.ofReal (min |f x| M) :=
    funext fun x ↦ le_antisymm
      (le_iSup_of_le ⌈|f x|⌉₊ (by rw [min_eq_left (Nat.le_ceil _)]))
      (iSup_le fun M ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have hlin : ∫⁻ x, ENNReal.ofReal |f x| ∂ν ≤ ENNReal.ofReal B := by
    rw [hsup, lintegral_iSup (f := fun (M : ℕ) x ↦ ENNReal.ofReal (min |f x| M))
      (fun M ↦ (hmeas M).ennreal_ofReal) fun M N hMN x ↦
      ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hMN))]
    refine iSup_le fun M ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hfM M)
      (.of_forall fun x ↦ le_min (abs_nonneg _) M.cast_nonneg)]
    exact ENNReal.ofReal_le_ofReal (hM M)
  have habs : Integrable (fun x ↦ |f x|) ν :=
    ⟨hfa.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun x ↦ abs_nonneg _)).2
        (hlin.trans_lt ENNReal.ofReal_lt_top)⟩
  exact (integrable_norm_iff hf.aestronglyMeasurable).1 (by simpa [Real.norm_eq_abs] using habs)

/-- **From Bennett to transport**, deviation form: if `f` is measurable, has all exponential
moments under `P` and satisfies `log E exp (t (f - E f)) ≤ R (eᵗ - t - 1)` for `t ≥ 0`, then
for `x > 0`, `KL(ν ‖ P) < R klFun (1 + x / R)` implies `∫ f dν - ∫ f dP < x`. -/
theorem integral_sub_integral_lt_of_klDiv_lt_of_mgf_le {R : ℝ} (hR : 0 < R) {f : α → ℝ}
    (hf : Measurable f) (hexp : ∀ s, Integrable (fun x ↦ exp (s * f x)) P)
    (hmgf : ∀ t, 0 ≤ t → mgf (fun x ↦ f x - ∫ y, f y ∂P) P t ≤ exp (R * (exp t - t - 1)))
    {x : ℝ} (hx : 0 < x) (hKL : klDiv ν P < ENNReal.ofReal (R * klFun (1 + x / R))) :
    ∫ y, f y ∂ν - ∫ y, f y ∂P < x := by
  set m := ∫ y, f y ∂P
  set t := log (1 + x / R)
  have h1 : 0 < 1 + x / R := by positivity
  have ht : 0 < t := log_pos (by linarith [div_pos hx hR])
  have hexpt : exp t = 1 + x / R := exp_log h1
  have hKLne : klDiv ν P ≠ ∞ := ne_top_of_lt hKL
  have hfν := integrable_of_klDiv_ne_top_of_integrable_exp hKLne hf (by simpa using hexp 1)
    (by simpa using hexp (-1))
  have hK := ENNReal.toReal_lt_of_lt_ofReal hKL
  rw [mul_klFun_one_add_div hR.ne'] at hK
  have hint : Integrable (fun y ↦ t * (f y - m)) ν := (hfν.sub (integrable_const m)).const_mul t
  have hexp' : Integrable (fun y ↦ exp (t * (f y - m))) P := by
    refine ((hexp t).mul_const (exp (-(t * m)))).congr (.of_forall fun y ↦ ?_)
    simp only
    rw [← exp_add]; ring_nf
  have hDV := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hint hexp'
  rw [← ENNReal.ofReal_toReal hKLne] at hDV
  have hDV' := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 hDV
  have hmean : ∫ y, t * (f y - m) ∂ν = t * (∫ y, f y ∂ν - m) := by
    rw [integral_const_mul, integral_sub hfν (integrable_const m), integral_const]
    simp
  have hlog : log (∫ y, exp (t * (f y - m)) ∂P) ≤ R * (exp t - t - 1) := by
    have h := hmgf t ht.le
    rw [mgf] at h
    rw [← log_exp (R * (exp t - t - 1))]
    exact log_le_log (integral_exp_pos hexp') h
  rw [hmean] at hDV'
  rw [hexpt] at hlog
  have hrx : R * (x / R) = x := by field_simp
  have : t * (∫ y, f y ∂ν - m) < t * x := by nlinarith
  exact lt_of_mul_lt_mul_left this ht.le

/-- **From Bennett to transport**: if `f` is measurable, has all exponential moments under `P`,
and both `f` and `-f` satisfy `log E exp (t (g - E g)) ≤ R (eᵗ - t - 1)` for `t ≥ 0`, then
`R klFun (1 + |∫ f dν - ∫ f dP| / R) ≤ KL(ν ‖ P)` for every probability measure `ν` with
`KL(ν ‖ P) < ∞`. -/
theorem mul_klFun_le_toReal_klDiv_of_mgf_le {R : ℝ} (hR : 0 < R) {f : α → ℝ} (hf : Measurable f)
    (hexp : ∀ s, Integrable (fun x ↦ exp (s * f x)) P)
    (hmgf : ∀ t, 0 ≤ t → mgf (fun x ↦ f x - ∫ y, f y ∂P) P t ≤ exp (R * (exp t - t - 1)))
    (hmgf' : ∀ t, 0 ≤ t → mgf (fun x ↦ -f x - ∫ y, -f y ∂P) P t ≤ exp (R * (exp t - t - 1)))
    (hKL : klDiv ν P ≠ ∞) :
    R * klFun (1 + |∫ y, f y ∂ν - ∫ y, f y ∂P| / R) ≤ (klDiv ν P).toReal := by
  set G := ∫ y, f y ∂ν - ∫ y, f y ∂P
  by_contra hcon
  have hlt : klDiv ν P < ENNReal.ofReal (R * klFun (1 + |G| / R)) := by
    rw [← ENNReal.ofReal_toReal hKL]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2 (not_le.1 hcon)
  rcases lt_trichotomy G 0 with hG | hG | hG
  · have h := integral_sub_integral_lt_of_klDiv_lt_of_mgf_le (f := fun y ↦ -f y) hR hf.neg
      (fun s ↦ by simpa only [neg_mul, mul_neg] using hexp (-s)) hmgf' (abs_pos.2 hG.ne) hlt
    rw [integral_neg, integral_neg, abs_of_neg hG] at h
    linarith
  · rw [hG, abs_zero, zero_div, add_zero, klFun_one, mul_zero] at hcon
    simp at hcon
  · have h := integral_sub_integral_lt_of_klDiv_lt_of_mgf_le hR hf hexp hmgf (abs_pos.2 hG.ne')
      hlt
    rw [abs_of_pos hG] at h
    exact lt_irrefl _ h

end Transport

/-! ### Transport inequality on `ℕ` -/

section Poisson

variable {r : ℝ≥0} {ν : Measure ℕ} [IsProbabilityMeasure ν] {g : ℕ → ℝ}

/-- A `1`-Lipschitz function on `ℕ` is integrable against every probability measure of finite
relative entropy with respect to `Po(r)`. -/
theorem integrable_of_klDiv_poissonMeasure_ne_top (hKL : klDiv ν Po(r) ≠ ∞)
    (hg : ∀ k, |g (k + 1) - g k| ≤ 1) : Integrable g ν :=
  integrable_of_klDiv_ne_top_of_integrable_exp hKL Measurable.of_discrete
    (by simpa using integrable_exp_mul_poissonMeasure r hg 1)
    (by simpa using integrable_exp_mul_poissonMeasure r hg (-1))

/-- **Transport inequality for the Poisson law**, deviation form: for `r > 0`, a
`1`-Lipschitz `g : ℕ → ℝ`, a probability measure `ν` on `ℕ` and `x > 0`, if
`KL(ν ‖ Po(r)) < r klFun (1 + x / r)` then `∫ g dν - ∫ g dPo(r) < x`. -/
theorem integral_sub_integral_poissonMeasure_lt_of_klDiv_lt (hr : 0 < r)
    (hg : ∀ k, |g (k + 1) - g k| ≤ 1) {x : ℝ} (hx : 0 < x)
    (hKL : klDiv ν Po(r) < ENNReal.ofReal (r * klFun (1 + x / r))) :
    ∫ k, g k ∂ν - ∫ k, g k ∂Po(r) < x :=
  integral_sub_integral_lt_of_klDiv_lt_of_mgf_le (NNReal.coe_pos.2 hr) Measurable.of_discrete
    (integrable_exp_mul_poissonMeasure r hg)
    (fun _ ht ↦ mgf_sub_integral_poissonMeasure_le r hg ht) hx hKL

/-- **Transport inequality for the Poisson law**: for `r > 0`, a
`1`-Lipschitz `g : ℕ → ℝ` and a probability measure `ν` on `ℕ` of finite relative entropy with
respect to `Po(r)`, `r klFun (1 + |∫ g dν - ∫ g dPo(r)| / r) ≤ KL(ν ‖ Po(r))`. -/
theorem mul_klFun_le_toReal_klDiv_poissonMeasure (hr : 0 < r)
    (hg : ∀ k, |g (k + 1) - g k| ≤ 1) (hKL : klDiv ν Po(r) ≠ ∞) :
    r * klFun (1 + |∫ k, g k ∂ν - ∫ k, g k ∂Po(r)| / r) ≤ (klDiv ν Po(r)).toReal := by
  have hneg : ∀ k, |-g (k + 1) - -g k| ≤ 1 := fun k ↦ by
    rw [← abs_neg]; convert hg k using 2; ring
  exact mul_klFun_le_toReal_klDiv_of_mgf_le (NNReal.coe_pos.2 hr) Measurable.of_discrete
    (integrable_exp_mul_poissonMeasure r hg)
    (fun _ ht ↦ mgf_sub_integral_poissonMeasure_le r hg ht)
    (fun _ ht ↦ mgf_sub_integral_poissonMeasure_le r hneg ht) hKL

end Poisson

/-! ### Transport inequality on `ℕ^ι` -/

section PiTransport

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Transport inequality for products of Poisson laws**, deviation form: for
`R = ∑ᵢ rᵢ > 0`, `F : ℕ^ι → ℝ` with `|F (x + eᵢ) - F x| ≤ 1`, a probability measure `ν` on
`ℕ^ι` and `x > 0`, if `KL(ν ‖ ⊗ᵢ Po(rᵢ)) < R klFun (1 + x / R)` then
`∫ F dν - ∫ F d(⊗ᵢ Po(rᵢ)) < x`. -/
theorem integral_sub_integral_pi_poissonMeasure_lt_of_klDiv_lt {r : ι → ℝ≥0}
    (hr : 0 < ∑ i, (r i : ℝ)) {ν : Measure (ι → ℕ)} [IsProbabilityMeasure ν] {F : (ι → ℕ) → ℝ}
    (hF : ∀ x i, |F (Function.update x i (x i + 1)) - F x| ≤ 1) {x : ℝ} (hx : 0 < x)
    (hKL : klDiv ν (Measure.pi fun i ↦ Po(r i)) <
      ENNReal.ofReal ((∑ i, (r i : ℝ)) * klFun (1 + x / ∑ i, (r i : ℝ)))) :
    ∫ y, F y ∂ν - ∫ y, F y ∂(Measure.pi fun i ↦ Po(r i)) < x :=
  integral_sub_integral_lt_of_klDiv_lt_of_mgf_le hr Measurable.of_discrete
    (integrable_exp_mul_pi_poissonMeasure r hF)
    (fun _ ht ↦ mgf_sub_integral_pi_poissonMeasure_le r hF ht) hx hKL

/-- **Transport inequality for products of Poisson laws**: for `R = ∑ᵢ rᵢ > 0`,
`F : ℕ^ι → ℝ` with `|F (x + eᵢ) - F x| ≤ 1` (`1`-Lipschitz for adding or removing one point in
each coordinate) and a probability measure `ν` on `ℕ^ι` with `KL(ν ‖ ⊗ᵢ Po(rᵢ)) < ∞`,
`R klFun (1 + |∫ F dν - ∫ F d(⊗ᵢ Po(rᵢ))| / R) ≤ KL(ν ‖ ⊗ᵢ Po(rᵢ))`. -/
theorem mul_klFun_le_toReal_klDiv_pi_poissonMeasure {r : ι → ℝ≥0} (hr : 0 < ∑ i, (r i : ℝ))
    {ν : Measure (ι → ℕ)} [IsProbabilityMeasure ν] {F : (ι → ℕ) → ℝ}
    (hF : ∀ x i, |F (Function.update x i (x i + 1)) - F x| ≤ 1)
    (hKL : klDiv ν (Measure.pi fun i ↦ Po(r i)) ≠ ∞) :
    (∑ i, (r i : ℝ)) * klFun (1 + |∫ y, F y ∂ν - ∫ y, F y ∂(Measure.pi fun i ↦ Po(r i))| /
      ∑ i, (r i : ℝ)) ≤ (klDiv ν (Measure.pi fun i ↦ Po(r i))).toReal := by
  have hF' : ∀ x i, |-F (Function.update x i (x i + 1)) - -F x| ≤ 1 := fun x i ↦ by
    rw [← abs_neg]; convert hF x i using 2; ring
  exact mul_klFun_le_toReal_klDiv_of_mgf_le hr Measurable.of_discrete
    (integrable_exp_mul_pi_poissonMeasure r hF)
    (fun _ ht ↦ mgf_sub_integral_pi_poissonMeasure_le r hF ht)
    (fun _ ht ↦ mgf_sub_integral_pi_poissonMeasure_le r hF' ht) hKL

end PiTransport

/-! ### Functionals of finitely many cell counts of a Poisson random measure -/

section PoissonLaw

variable {ι : Type*} {X : Type*} [MeasurableSpace X] [DecidableEq ι]

/-- **Transport inequality for a Poisson random measure**, for functionals of the counts
on finitely many disjoint cells: if `0 < Λ(X) < ∞`, the `Aᵢ` are disjoint and measurable,
`|F (x + eᵢ) - F x| ≤ 1` and `Φ(ξ) = F(ξ(A₁), …, ξ(Aₙ))`, then for every probability measure
`ν` on the space of measures with `KL(ν ‖ π_Λ) < ∞`,
`Λ(X) klFun (1 + |∫ Φ dν - ∫ Φ dπ_Λ| / Λ(X)) ≤ KL(ν ‖ π_Λ)`. -/
theorem mul_klFun_le_toReal_klDiv_poissonLaw [Finite ι] (Λ : Measure X) [IsFiniteMeasure Λ]
    (hΛ : 0 < (Λ Set.univ).toReal) {A : ι → Set X} (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) {F : (ι → ℕ) → ℝ}
    (hF : ∀ x i, |F (Function.update x i (x i + 1)) - F x| ≤ 1) {ν : Measure (Measure X)}
    [IsProbabilityMeasure ν] (hKL : klDiv ν Λ.poissonLaw ≠ ∞) :
    (Λ Set.univ).toReal * klFun
      (1 + |∫ ξ, F (cellCounts A ξ) ∂ν - ∫ ξ, F (cellCounts A ξ) ∂Λ.poissonLaw| /
        (Λ Set.univ).toReal) ≤ (klDiv ν Λ.poissonLaw).toReal := by
  have := Fintype.ofFinite ι
  have hY := hasLaw_cellCounts Λ hA hd
  have : IsProbabilityMeasure Λ.poissonLaw := hY.isProbabilityMeasure
  have hF' : ∀ x i, |-F (Function.update x i (x i + 1)) - -F x| ≤ 1 := fun x i ↦ by
    rw [← abs_neg]; convert hF x i using 2; ring
  exact mul_klFun_le_toReal_klDiv_of_mgf_le hΛ
    (Measurable.of_discrete.comp (measurable_cellCounts hA))
    (fun s ↦ hY.integrable_comp (integrable_exp_mul_pi_poissonMeasure _ hF s))
    (fun _ ht ↦ mgf_sub_integral_cellCounts_le_univ Λ hA hd hF ht)
    (fun _ ht ↦ mgf_sub_integral_cellCounts_le_univ Λ hA hd (F := fun x ↦ -F x) hF' ht) hKL

end PoissonLaw

end InformationTheory
