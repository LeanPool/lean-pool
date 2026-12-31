/-
Copyright (c) 2026 Peter Burton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Burton
-/
module

public import LeanPool.SetsOfUniqueness.Defs

/-!
# The Wiener algebra (PROOF.md, 1.1 to 1.3)

`Wiener` is the algebra of the continuous functions `f` on the circle with `∑ |f̂(n)| < ∞`, a
subalgebra of `C(𝕋, ℂ)`, so that products and values are pointwise. Its norm `‖f‖_A = ∑ |f̂(n)|` is
the plain function `wnorm`: the subtype already carries the supremum norm as an instance. The file
proves that absolutely convergent series of characters, uniform limits with bounded norms, and
exponentials stay in the algebra, with bounds for the norm. Completeness is never used.
-/

@[expose] public section

namespace Uniq

open Filter Topology MeasureTheory Set

/-- A continuous function on the circle is integrable for the normalized measure. -/
theorem wiener_integrable_aux (f : C(𝕋, ℂ)) :
    Integrable (f : 𝕋 → ℂ) AddCircle.haarAddCircle :=
  f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- A continuous function with absolutely summable coefficients is the sum of its Fourier series. -/
theorem wiener_hasSum_aux (f : C(𝕋, ℂ))
    (hf : Summable fun k : ℤ => ‖AddCircle.fourierCoeff f k‖) (x : 𝕋) :
    HasSum (fun k : ℤ => AddCircle.fourierCoeff f k * AddCircle.fourier k x) (f x) :=
  AddCircle.hasSum_fourier_series_apply_of_summable hf.of_norm x

/-- For continuous functions `f` and `g` the Fourier coefficients of `f + g` are `f̂(n) + ĝ(n)`. -/
theorem wiener_coeff_add_aux (f g : C(𝕋, ℂ)) (n : ℤ) :
    AddCircle.fourierCoeff ((f + g : C(𝕋, ℂ)) : 𝕋 → ℂ) n =
      AddCircle.fourierCoeff f n + AddCircle.fourierCoeff g n := by
  change AddCircle.fourierCoeff ((f : 𝕋 → ℂ) + (g : 𝕋 → ℂ)) n = AddCircle.fourierCoeff f n +
      AddCircle.fourierCoeff g n
  exact congrFun (AddCircle.fourierCoeff_add (wiener_integrable_aux f) (wiener_integrable_aux g)) n

/-- The workhorse (1.1) for `C(𝕋, ℂ)`: if `∑ |a_j| < ∞`, then `∑ a_j exp (i n_j x)` is a continuous
function `g` with `∑ |ĝ(k)| ≤ ∑ |a_j|` and `ĝ(k) = ∑_{n_j = k} a_j`. -/
theorem wiener_series_aux {ι : Type*} (a : ι → ℂ) (n : ι → ℤ)
    (h : Summable fun i => ‖a i‖) :
    ∃ g : C(𝕋, ℂ), (Summable fun k : ℤ => ‖AddCircle.fourierCoeff g k‖) ∧
      ∑' k : ℤ, ‖AddCircle.fourierCoeff g k‖ ≤ ∑' i, ‖a i‖ ∧
      (∀ x : 𝕋, HasSum (fun i => a i * AddCircle.fourier (n i) x) (g x)) ∧
      ∀ k : ℤ, HasSum (fun i => if n i = k then a i else 0) (AddCircle.fourierCoeff g k) := by
  have hs : Summable fun i => a i • (AddCircle.fourier (n i) : C(𝕋, ℂ)) :=
    .of_norm (by simpa only [norm_smul, AddCircle.fourier_norm, mul_one] using h)
  obtain ⟨g, hg⟩ := hs
  have hx (x : 𝕋) : HasSum (fun i => a i * AddCircle.fourier (n i) x) (g x) :=
    (ContinuousMap.evalCLM ℂ x).hasSum hg
  have hn := h.hasSum.tsum_fiberwise n
  have hc (k : ℤ) : ‖∑' i : n ⁻¹' {k}, a i‖ ≤ ∑' i : n ⁻¹' {k}, ‖a i‖ :=
    norm_tsum_le_tsum_norm (h.subtype _)
  have hcs : Summable fun k : ℤ => ‖∑' i : n ⁻¹' {k}, a i‖ :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) hc hn.summable
  have hcoeff : AddCircle.fourierCoeff g = fun k : ℤ => ∑' i : n ⁻¹' {k}, a i := by
    refine AddCircle.fourierCoeff_eq_of_hasSum_of_summable_norm (fun x => ?_) hcs
    have hk (k : ℤ) : ∑' i : n ⁻¹' {k}, a i * AddCircle.fourier (n i) x =
        AddCircle.fourier k x • ∑' i : n ⁻¹' {k}, a i := by
      rw [smul_eq_mul, mul_comm (AddCircle.fourier k x), ← tsum_mul_right]
      exact tsum_congr fun i => by rw [show n i = k from i.property]
    simpa only [hk] using (hx x).tsum_fiberwise n
  refine ⟨g, ?_, ?_, hx, fun k => ?_⟩
  · rw [hcoeff]; exact hcs
  · rw [hcoeff]; exact (hcs.tsum_le_tsum hc hn.summable).trans_eq hn.tsum_eq
  · have hi : (fun i => if n i = k then a i else 0) = (n ⁻¹' {k}).indicator a := by
      ext i
      by_cases hik : n i = k
      · exact (ite_eq_left hik).trans (Set.indicator_of_mem (s := n ⁻¹' {k}) hik a).symm
      · exact (ite_eq_right hik).trans (Set.indicator_of_notMem (s := n ⁻¹' {k}) hik a).symm
    rw [hcoeff, hi]
    exact hasSum_subtype_iff_indicator.1 (h.of_norm.subtype _).hasSum

/-- If `f` and `g` have absolutely summable coefficients, so has `f g`: its coefficients are their
convolution, and its norm is at most the product of the norms ((1.1) for `ℤ × ℤ`). -/
theorem wiener_mul_aux (f g : C(𝕋, ℂ))
    (hf : Summable fun k : ℤ => ‖AddCircle.fourierCoeff f k‖)
    (hg : Summable fun k : ℤ => ‖AddCircle.fourierCoeff g k‖) :
    (Summable fun k : ℤ => ‖AddCircle.fourierCoeff ((f * g : C(𝕋, ℂ)) : 𝕋 → ℂ) k‖) ∧
      ∑' k : ℤ, ‖AddCircle.fourierCoeff ((f * g : C(𝕋, ℂ)) : 𝕋 → ℂ) k‖ ≤
        (∑' k : ℤ, ‖AddCircle.fourierCoeff f k‖) * ∑' k : ℤ, ‖AddCircle.fourierCoeff g k‖ ∧
      ∀ n : ℤ, HasSum (fun k : ℤ => AddCircle.fourierCoeff f k * AddCircle.fourierCoeff g (n - k))
        (AddCircle.fourierCoeff ((f * g : C(𝕋, ℂ)) : 𝕋 → ℂ) n) := by
  obtain ⟨h, h1, h2, h3, h4⟩ := wiener_series_aux
    (fun p : ℤ × ℤ => AddCircle.fourierCoeff f p.1 * AddCircle.fourierCoeff g p.2)
    (fun p => p.1 + p.2) (hf.mul_norm hg)
  have e : f * g = h := by
    ext x
    refine (wiener_hasSum_aux f hf x).mul_eq (wiener_hasSum_aux g hg x) ?_
    convert h3 x using 2 with p
    rw [AddCircle.fourier_add]; ring
  rw [e]
  refine ⟨h1, h2.trans_eq ?_, fun n => ?_⟩
  · simp only [norm_mul]
    exact (hf.tsum_mul_tsum hg (hf.mul_of_nonneg hg (fun _ => norm_nonneg _)
      fun _ => norm_nonneg _)).symm
  · have hi : Function.Injective fun k : ℤ => (k, n - k) := fun k l hkl => congrArg Prod.fst hkl
    have := (hi.hasSum_iff fun p hp => ?_).2 (h4 n)
    · simpa [Function.comp_def] using this
    · refine ite_eq_right fun hpn => hp ⟨p.1, ?_⟩
      ext
      · rfl
      · simp only; omega

/-- Constants have absolutely summable Fourier coefficients. -/
theorem wiener_const_aux (r : ℂ) :
    Summable fun k : ℤ => ‖AddCircle.fourierCoeff (algebraMap ℂ C(𝕋, ℂ) r : 𝕋 → ℂ) k‖ := by
  have h : AddCircle.fourierCoeff (algebraMap ℂ C(𝕋, ℂ) r : 𝕋 → ℂ) = Pi.single 0 r :=
    AddCircle.fourierCoeff_const r
  rw [h]
  exact (hasSum_single (0 : ℤ) fun k hk => by simp [hk]).summable

/-- The Wiener algebra: continuous functions with absolutely summable Fourier coefficients. -/
def Wiener : Subalgebra ℂ C(𝕋, ℂ) where
  carrier := {f | Summable fun n : ℤ => ‖AddCircle.fourierCoeff f n‖}
  mul_mem' := by exact fun hf hg => (wiener_mul_aux _ _ hf hg).1
  add_mem' := by
    exact fun hf hg => .of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => by rw [wiener_coeff_add_aux]; exact norm_add_le _ _) (hf.add hg)
  algebraMap_mem' := by exact wiener_const_aux

/-- The value of an element of the Wiener algebra at a point. -/
noncomputable def ev (f : Wiener) (x : 𝕋) : ℂ := (f : C(𝕋, ℂ)) x

/-- The `n`-th Fourier coefficient `f̂(n)` of an element of the Wiener algebra. -/
noncomputable def coeff (f : Wiener) (n : ℤ) : ℂ := AddCircle.fourierCoeff (f : C(𝕋, ℂ)) n

/-- The norm `‖f‖_A = ∑ |f̂(n)|` of the Wiener algebra. -/
noncomputable def wnorm (f : Wiener) : ℝ := ∑' n, ‖coeff f n‖

/-- The value of a product is the product of the values. -/
theorem ev_mul (f g : Wiener) (x : 𝕋) : ev (f * g) x = ev f x * ev g x := rfl
/-- The value of a sum is the sum of the values. -/
theorem ev_add (f g : Wiener) (x : 𝕋) : ev (f + g) x = ev f x + ev g x := rfl
/-- The value of a difference is the difference of the values. -/
theorem ev_sub (f g : Wiener) (x : 𝕋) : ev (f - g) x = ev f x - ev g x := rfl
/-- The value of a scalar multiple is the multiple of the value. -/
theorem ev_smul (c : ℂ) (f : Wiener) (x : 𝕋) : ev (c • f) x = c * ev f x := rfl
/-- The unit of the algebra is the constant function `1`. -/
theorem ev_one (x : 𝕋) : ev 1 x = 1 := rfl
/-- The zero of the algebra is the constant function `0`. -/
theorem ev_zero (x : 𝕋) : ev 0 x = 0 := rfl
/-- Two elements of the Wiener algebra with the same values are equal. -/
theorem ev_ext {f g : Wiener} (h : ∀ x, ev f x = ev g x) : f = g :=
  Subtype.ext (ContinuousMap.ext h)
/-- The elements of the Wiener algebra are continuous functions. -/
theorem continuous_ev (f : Wiener) : Continuous (ev f) := (f : C(𝕋, ℂ)).continuous

/-- The Fourier coefficients of an element of the Wiener algebra are absolutely summable. -/
theorem summable_norm_coeff (f : Wiener) : Summable fun n : ℤ => ‖coeff f n‖ := f.property

/-- The norm `∑ |f̂(n)|` is not negative. -/
theorem wnorm_nonneg (f : Wiener) : 0 ≤ wnorm f := tsum_nonneg fun _ => norm_nonneg _

/-- Every element of the Wiener algebra is the sum of its Fourier series. -/
theorem hasSum_ev (f : Wiener) (x : 𝕋) :
    HasSum (fun n : ℤ => coeff f n * AddCircle.fourier n x) (ev f x) := by
  exact wiener_hasSum_aux _ f.property x

/-- Every value is bounded by the norm: `|f(x)| ≤ ∑ |f̂(n)|`. -/
theorem norm_ev_le_wnorm (f : Wiener) (x : 𝕋) : ‖ev f x‖ ≤ wnorm f := by
  refine (hasSum_ev f x).norm_le_of_bounded (summable_norm_coeff f).hasSum fun n => ?_
  rw [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, mul_one]

/-- (1.1) If `∑ |a_j| < ∞`, the series `∑ a_j exp (i n_j x)` with arbitrary frequencies is in the
Wiener algebra, with norm at most `∑ |a_j|`; its `k`-th coefficient is `∑_{n_j = k} a_j`. -/
theorem exists_wiener_of_series {ι : Type*} (a : ι → ℂ) (n : ι → ℤ)
    (h : Summable fun i => ‖a i‖) :
    ∃ g : Wiener, wnorm g ≤ ∑' i, ‖a i‖ ∧
      (∀ x : 𝕋, HasSum (fun i => a i * AddCircle.fourier (n i) x) (ev g x)) ∧
      ∀ k : ℤ, HasSum (fun i => if n i = k then a i else 0) (coeff g k) := by
  obtain ⟨g, h1, h2, h3, h4⟩ := wiener_series_aux a n h
  exact ⟨⟨g, h1⟩, h2, h3, h4⟩

/-- The coefficients of a sum are the sums of the coefficients. -/
theorem coeff_add (f g : Wiener) (n : ℤ) : coeff (f + g) n = coeff f n + coeff g n := by
  exact wiener_coeff_add_aux f g n

/-- The coefficients of the scalar multiple `c f` are `c f̂(n)`. -/
theorem coeff_smul (c : ℂ) (f : Wiener) (n : ℤ) : coeff (c • f) n = c * coeff f n := by
  exact AddCircle.fourierCoeff_const_smul ((f : C(𝕋, ℂ)) : 𝕋 → ℂ) c n

/-- The coefficients of a product are the convolution `∑_k f̂(k) ĝ(n - k)` of the coefficients. -/
theorem hasSum_coeff_mul (f g : Wiener) (n : ℤ) :
    HasSum (fun k : ℤ => coeff f k * coeff g (n - k)) (coeff (f * g) n) := by
  exact (wiener_mul_aux f g f.property g.property).2.2 n

/-- The triangle inequality for the Wiener norm. -/
theorem wnorm_add_le (f g : Wiener) : wnorm (f + g) ≤ wnorm f + wnorm g := by
  have hf := summable_norm_coeff f
  have hg := summable_norm_coeff g
  rw [wnorm, wnorm, wnorm, ← hf.tsum_add hg]
  exact (summable_norm_coeff _).tsum_le_tsum
    (fun n => by rw [coeff_add]; exact norm_add_le _ _) (hf.add hg)

/-- The Wiener norm is homogeneous: `‖c f‖_A = |c| ‖f‖_A`. -/
theorem wnorm_smul (c : ℂ) (f : Wiener) : wnorm (c • f) = ‖c‖ * wnorm f := by
  simp only [wnorm, coeff_smul, norm_mul, tsum_mul_left]

/-- The Wiener norm is submultiplicative: `‖f g‖_A ≤ ‖f‖_A ‖g‖_A`. -/
theorem wnorm_mul_le (f g : Wiener) : wnorm (f * g) ≤ wnorm f * wnorm g := by
  exact (wiener_mul_aux f g f.property g.property).2.1

/-- The character `x ↦ exp (i m x)` is in the Wiener algebra, with norm `1`. Its `m`-th coefficient
is `1`, all others are `0`. -/
theorem exists_character (m : ℤ) :
    ∃ e : Wiener, wnorm e = 1 ∧ (∀ x, ev e x = AddCircle.fourier m x) ∧
    ∀ k : ℤ, coeff e k = if k = m then 1 else 0 := by
  obtain ⟨e, -, h2, h3⟩ := exists_wiener_of_series (fun _ : Unit => (1 : ℂ)) (fun _ => m)
    .of_finite
  have hc (k : ℤ) : coeff e k = if k = m then 1 else 0 := by
    rw [(h3 k).unique (hasSum_unique _)]; simp only [eq_comm]
  refine ⟨e, ?_, fun x => ?_, hc⟩
  · rw [wnorm, tsum_eq_single m fun k hk => by rw [hc, ite_eq_right hk, norm_zero], hc,
      ite_eq_left rfl, norm_one]
  · rw [(h2 x).unique (hasSum_unique _), one_mul]

/-- Dilations do not increase the norm: `x ↦ f(m x)` is in the Wiener algebra, with norm at most
`‖f‖_A`. Its `n`-th coefficient is the sum of the `f̂(k)` with `m k = n`. -/
theorem exists_dilation (f : Wiener) (m : ℤ) : ∃ g : Wiener, wnorm g ≤ wnorm f ∧
    (∀ x : 𝕋, ev g x = ev f (m • x)) ∧
    ∀ n : ℤ, HasSum (fun k : ℤ => if m * k = n then coeff f k else 0) (coeff g n) := by
  obtain ⟨g, h1, h2, h3⟩ := exists_wiener_of_series (coeff f) (fun k => m * k)
    (summable_norm_coeff f)
  refine ⟨g, h1, fun x => (h2 x).unique ?_, h3⟩
  convert hasSum_ev f (m • x) using 3 with k
  rw [AddCircle.fourier_apply, AddCircle.fourier_apply, smul_smul, mul_comm m k]

/-- (1.2) A uniform limit of elements of the Wiener algebra with norms at most `B` is in the
algebra, with norm at most `B`. -/
theorem exists_wiener_of_tendsto (f : ℕ → Wiener) (g : 𝕋 → ℂ) (B : ℝ)
    (hB : ∀ j, wnorm (f j) ≤ B)
    (h : TendstoUniformly (fun (j : ℕ) (x : 𝕋) => ev (f j) x) g atTop) :
    ∃ G : Wiener, wnorm G ≤ B ∧ ∀ x, ev G x = g x := by
  have hg : Continuous g :=
    h.continuous (Eventually.of_forall fun j => continuous_ev (f j)).frequently
  have hlim (k : ℤ) :
      Tendsto (fun j => coeff (f j) k) atTop (𝓝 (AddCircle.fourierCoeff g k)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B) (fun j => ?_)
      (integrable_const _) (fun j => ?_) ?_
    · exact ((AddCircle.fourier (-k)).continuous.smul (continuous_ev (f j))).aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]
      exact (norm_ev_le_wnorm (f j) x).trans (hB j)
    · exact Eventually.of_forall fun x => (h.tendsto_at x).const_smul _
  have hs (s : Finset ℤ) : ∑ k ∈ s, ‖AddCircle.fourierCoeff g k‖ ≤ B :=
    le_of_tendsto' (tendsto_finsetSum s fun k _ => (hlim k).norm) fun j =>
      ((summable_norm_coeff (f j)).sum_le_tsum s fun _ _ => norm_nonneg _).trans (hB j)
  exact ⟨⟨⟨g, hg⟩, summable_of_sum_le (fun _ => norm_nonneg _) hs⟩,
    Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) hs, fun _ => rfl⟩

/-- The values of a power are the powers of the values. -/
theorem wiener_ev_pow_aux (a : Wiener) (j : ℕ) (x : 𝕋) : ev (a ^ j) x = ev a x ^ j := by
  induction j with
  | zero => rw [pow_zero, pow_zero, ev_one]
  | succ j ih => rw [pow_succ, pow_succ, ev_mul, ih]

/-- The norm of a power is at most the power of the norm. -/
theorem wiener_wnorm_pow_aux (a : Wiener) (j : ℕ) : wnorm (a ^ j) ≤ wnorm a ^ j := by
  induction j with
  | zero =>
    obtain ⟨e, h1, h2, -⟩ := exists_character 0
    have he : e = 1 := ev_ext fun x => by rw [h2, ev_one, AddCircle.fourier_zero]
    rw [pow_zero, pow_zero, ← he, h1]
  | succ j ih =>
    rw [pow_succ, pow_succ]
    exact (wnorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (wnorm_nonneg a))

/-- The partial sum `∑_{j < J} a ^ j / j!` of the exponential series is in the Wiener algebra, with
norm at most `∑_{j < J} ‖a‖_A ^ j / j!`. -/
theorem wiener_exp_partial_aux (a : Wiener) (J : ℕ) :
    ∃ p : Wiener, wnorm p ≤ ∑ j ∈ Finset.range J, wnorm a ^ j / j.factorial ∧
      ∀ x, ev p x = ∑ j ∈ Finset.range J, ev a x ^ j / j.factorial := by
  induction J with
  | zero =>
    refine ⟨0, le_of_eq ?_, fun x => ?_⟩
    · simpa using wnorm_smul 0 0
    · rw [ev_zero, Finset.sum_range_zero]
  | succ J ih =>
    obtain ⟨p, h1, h2⟩ := ih
    refine ⟨p + (J.factorial : ℂ)⁻¹ • a ^ J, ?_, fun x => ?_⟩
    · rw [Finset.sum_range_succ]
      refine (wnorm_add_le _ _).trans (add_le_add h1 ?_)
      rw [wnorm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (wiener_wnorm_pow_aux a J) (Nat.cast_nonneg _)
    · rw [ev_add, ev_smul, h2, wiener_ev_pow_aux, Finset.sum_range_succ, inv_mul_eq_div]

/-- (1.3) The exponential `exp ∘ a` is in the Wiener algebra, with norm at most `exp ‖a‖_A`. -/
theorem exists_wiener_exp (a : Wiener) :
    ∃ g : Wiener, wnorm g ≤ Real.exp (wnorm a) ∧ ∀ x, ev g x = Complex.exp (ev a x) := by
  choose p h1 h2 using wiener_exp_partial_aux a
  refine exists_wiener_of_tendsto p _ _
    (fun J => (h1 J).trans (Real.sum_le_exp_of_nonneg (wnorm_nonneg a) J)) ?_
  have h := tendstoUniformly_tsum_nat (f := fun (j : ℕ) (x : 𝕋) => ev a x ^ j / j.factorial)
    (Real.summable_pow_div_factorial (wnorm a)) fun j x => by
      rw [norm_div, norm_pow, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (norm_ev_le_wnorm a x) j) (Nat.cast_nonneg _)
  simpa only [h2, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div] using h

/-- If `|u| ≤ B` on the circle, then `∫ |g u| ≤ B ∫ |g|`. -/
theorem integral_mul_le (g u : Wiener) (B : ℝ) (hB : ∀ x, ‖ev u x‖ ≤ B) :
    ∫ x : 𝕋, ‖ev (g * u) x‖ ≤ B * ∫ x : 𝕋, ‖ev g x‖ := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _) ?_
    (Eventually.of_forall fun x => ?_)
  · exact (continuous_const.mul (continuous_ev g).norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · simp only [ev_mul, norm_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)

end Uniq
