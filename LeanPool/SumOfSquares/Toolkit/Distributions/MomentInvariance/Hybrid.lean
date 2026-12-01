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

public import LeanPool.SumOfSquares.Toolkit.Distributions.MomentInvariance.Step

/-!
# Moment invariance from a Bonami bound on the hybrids

Let `X` and `Y` have independent coordinates `Xᵢ`, `Yᵢ` (`i ∈ ι`, `n = |ι|`) with moments
`E[Xᵢ^k] = mX i k` and `E[Yᵢ^k] = mY i k` (`SoS.indepExpect`), normalized (`m i 0 = 1`), positive
up to degree `t ≥ 2` (`SoS.IsPosMoment`), with equal moments of orders `1` and `2` and
`|mY i r - mX i r| ≤ Γᵣ` for `3 ≤ r ≤ 2t`. Suppose that every hybrid, taking each coordinate from
`X` or from `Y`, satisfies the product Bonami bound with constant `c ≥ 1` for `t` functions
(`SoS.BonamiBound`). Let `R = √c`, `α = ½ C(2t, 3) Γ₃ R^{2td-3}`,
`β = ∑_{4 ≤ r ≤ 2t} C(2t, r) Γᵣ R^{2td-r}`, and `θ > 0`. These general forms apply to any laws
with a Bonami constant; the canonical statements, with the constant of
`SoS.bonamiBound_of_moment_le`, are `SoS.Derives.moment_invariance` and
`SoS.Derives.moment_invariance_of_third_moment_eq`.

* **Sums of squares** (`SoS.MomentInvariance.isSumSq_of_bonamiBound`): for multilinear `F` of
  degree at most `d ≥ 1` with coefficients in `ℝ[a]`, `N = W_1(F) = ∑_β F_β²`, and
  `hᵢ = W_1(∂ᵢ F)` (`SoS.weightedSqNorm`),
  `α θ (∑ᵢ hᵢ) N^{t-1} + (β + α θ⁻¹) (∑ᵢ hᵢ²) N^{t-2} - (E[F(Y)^{2t}] - E[F(X)^{2t}])` is a sum of
  squares in `a`.
* **In Fourier coefficients** (`SoS.MomentInvariance.derives_of_bonamiBound`): for
  `f(x) = ∑_{|S| ≤ d} f̂_S ∏_{i ∈ S} xᵢ` with indeterminates `f̂_S = X S`, `N = ∑_{|S| ≤ d} f̂_S²`,
  `I = ∑_{|S| ≤ d} |S| f̂_S²`, and the influences `Infᵢ = ∑_{S ∋ i, |S| ≤ d} f̂_S²`,
  `E[f(Y)^{2t}] ≤ E[f(X)^{2t}] + α θ I N^{t-1} + (β + α θ⁻¹) (∑ᵢ Infᵢ²) N^{t-2}`: from no
  hypotheses (`q = 0`), in degree `2t` and size `n K^t (α (θ + θ⁻¹) + β) + K^{2t} (P_X + P_Y)`,
  for `K = ∑_{k ≤ d} C(n, k)` sets `|S| ≤ d` and `P_X = ∏ᵢ ∑_{k ≤ t} mX i (2k)`, `P_Y` alike.
* **Matching third moments**
  (`SoS.MomentInvariance.derives_of_bonamiBound_of_third_moment_eq`): if moreover
  `mX i 3 = mY i 3`, then `E[f(Y)^{2t}] ≤ E[f(X)^{2t}] + β (∑ᵢ Infᵢ²) N^{t-2}`: from no
  hypotheses, in degree `2t` and size `n K^t β + K^{2t} (P_X + P_Y)`.

**Proof sketch.** The coordinates are replaced one at a time, by induction on the set `D` of
coordinates taken from `Y`. Adding `e ∉ D`, `F = A + xₑ B` with `B = ∂ₑ F` and `A = F - xₑ B`
multilinear and not involving `xₑ`, `u = W_1(A)`, `h = W_1(B)`, and `N = u + h`. With `E` the
expectation over the hybrid, by independence and the matching moments of orders `0`, `1`, `2`,
the expectations of `F^{2t}` differ by `∑_{3 ≤ m ≤ 2t} C(2t, m) δₘ E[B^m A^{2t-m}]`, where
`|δₘ| ≤ Γₘ`.

1. Even products: `E[B^{2k} A^{2t-2k}] ≤ W_c(A)^{t-k} W_c(B)^k ≤ R^{2td-2k} u^{t-k} h^k` by the
   Bonami bound for `t - k` copies of `A` and `k` of `B`, as `W_c(A) ≤ c^d u` and
   `W_c(B) ≤ c^{d-1} h`; this is at most `R^{2td-2} N^{t-1} h` for `k = 1`, and at most
   `R^{2td-2k} N^{t-2} h²` for `k ≥ 2`.
2. Odd products, `m = 2k + 1`, with `U = B^k A^{t-k}`, `V = B^{k+1} A^{t-k-1}`: by
   `(Γ/2)(η u² + η⁻¹ v²) - δ u v = ((Γ + δ)/(4η)) (η u - v)² + ((Γ - δ)/(4η)) (η u + v)²` under
   `E`, `δ E[UV] ≤ (Γ/2)(η E[U²] + η⁻¹ E[V²])`, with `η = R⁻¹` for `m ≥ 5` and `η = θ/R` for
   `m = 3`.

So the step is at most `α θ hₑ N^{t-1} + (β + α θ⁻¹) hₑ² N^{t-2}`. Every square has degree at most
`t` in each coordinate, so its expectation is a sum of squares (`SoS.isSumSq_indepExpect_sq`).
In Fourier coefficients, `W_1(f) = N` and `W_1(∂ᵢ f) = Infᵢ`; `E[f(X)^{2t}]` has `K^{2t}` terms
`E[x^β] ∏_l f̂_{S_l}`, with `|E[x^β]| ≤ P_X` as `|m r| ≤ ∑_{k ≤ t} m (2k)` for `r ≤ 2t`
(`SoS.IsPosMoment.abs_le_sum`).
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

variable {ι σ : Type*} [Fintype ι]

namespace MomentInvariance

/-- **Hybrids**: replacing the moments `mX i` by `mY i` for `i ∈ D` changes `E[F^{2t}]` by at most
`∑_{i ∈ D} (α θ hᵢ N^{t-1} + (β + α θ⁻¹) hᵢ² N^{t-2})`. -/
private theorem isSumSq_piecewise [DecidableEq ι] {mX mY : ι → ℕ → ℝ} {Γ : ℕ → ℝ} {t d : ℕ}
    {R θ : ℝ} (hX0 : ∀ i, mX i 0 = 1) (hY0 : ∀ i, mY i 0 = 1) (h1 : ∀ i, mX i 1 = mY i 1)
    (h2 : ∀ i, mX i 2 = mY i 2) (hposX : ∀ i, IsPosMoment (mX i) t)
    (hposY : ∀ i, IsPosMoment (mY i) t)
    (hΓ : ∀ i r, 3 ≤ r → r ≤ 2 * t → |mY i r - mX i r| ≤ Γ r) (hR : 1 ≤ R)
    (hB : ∀ D : Finset ι, BonamiBound σ (D.piecewise mY mX) t (R ^ 2)) (ht : 2 ≤ t)
    (hd : 1 ≤ d) (hθ : 0 < θ) {F : MvPolynomial ι (MvPolynomial σ ℝ)}
    (hF : ∀ β ∈ F.support, ∀ i, β i ≤ 1) (hFd : F.totalDegree ≤ d) (D : Finset ι) :
    IsSumSq (∑ i ∈ D, (C (((2 * t).choose 3 : ℝ) / 2 * Γ 3 * R ^ (2 * t * d - 3) * θ) *
          weightedSqNorm 1 (pderiv i F) * weightedSqNorm 1 F ^ (t - 1) +
        C (∑ r ∈ Icc 4 (2 * t), ((2 * t).choose r : ℝ) * Γ r * R ^ (2 * t * d - r) +
            ((2 * t).choose 3 : ℝ) / 2 * Γ 3 * R ^ (2 * t * d - 3) * θ⁻¹) *
          weightedSqNorm 1 (pderiv i F) ^ 2 * weightedSqNorm 1 F ^ (t - 2)) -
      (indepExpect (D.piecewise mY mX) (F ^ (2 * t)) - indepExpect mX (F ^ (2 * t)))) := by
  induction D using Finset.induction_on with
  | empty =>
    rw [piecewise_empty, sum_empty, sub_self, sub_self]
    exact IsSumSq.zero
  | insert e D he ih =>
    have h1' : D.piecewise mY mX e = mX e := piecewise_eq_of_notMem _ _ _ he
    have h2' : (insert e D).piecewise mY mX e = mY e := piecewise_insert_self _ _ _
    have hstep := isSumSq_step (μ := D.piecewise mY mX) (μ' := (insert e D).piecewise mY mX)
      (fun i hi ↦ piecewise_insert_of_ne _ _ _ hi) (by rw [h1', hX0]) (by rw [h2', hY0])
      (by rw [h1', h2', h1]) (by rw [h1', h2', h2]) (Γ := Γ)
      (fun r hr hr' ↦ by rw [h1', h2']; exact hΓ e r hr hr')
      (fun i ↦ piecewise_cases D mY mX (fun μ ↦ IsPosMoment μ t) (hposY i) (hposX i)) (hB D) hR
      ht hd hθ hF hFd
    rw [sum_insert he]
    convert hstep.add ih using 1
    ring

/-- **The invariance principle for moments from a Bonami bound**: let the coordinates of `X` and
`Y` be independent, with moments `mX i`, `mY i` normalized (`m i 0 = 1`), positive up to degree
`t ≥ 2`, with equal moments of orders `1` and `2` and `|mY i r - mX i r| ≤ Γᵣ` for `3 ≤ r ≤ 2t`,
and let every hybrid law, taking each coordinate from `X` or from `Y`, satisfy the product Bonami
bound with constant `c ≥ 1` for `t` functions. Then for multilinear `F` of degree at most `d ≥ 1`
with coefficients in `ℝ[a]`, `N = W_1(F)`, `hᵢ = W_1(∂ᵢ F)`, `R = √c`,
`α = ½ C(2t, 3) Γ₃ R^{2td-3}`, `β = ∑_{4 ≤ r ≤ 2t} C(2t, r) Γᵣ R^{2td-r}`, and `θ > 0`,
`α θ (∑ᵢ hᵢ) N^{t-1} + (β + α θ⁻¹) (∑ᵢ hᵢ²) N^{t-2} - (E[F(Y)^{2t}] - E[F(X)^{2t}])` is a sum of
squares in `a`. -/
theorem isSumSq_of_bonamiBound {mX mY : ι → ℕ → ℝ} {Γ : ℕ → ℝ} {t d : ℕ} {c θ : ℝ}
    (hX0 : ∀ i, mX i 0 = 1) (hY0 : ∀ i, mY i 0 = 1) (h1 : ∀ i, mX i 1 = mY i 1)
    (h2 : ∀ i, mX i 2 = mY i 2) (hposX : ∀ i, IsPosMoment (mX i) t)
    (hposY : ∀ i, IsPosMoment (mY i) t)
    (hΓ : ∀ i r, 3 ≤ r → r ≤ 2 * t → |mY i r - mX i r| ≤ Γ r) (hc : 1 ≤ c)
    (hB : ∀ μ : ι → ℕ → ℝ, (∀ i, μ i = mX i ∨ μ i = mY i) → BonamiBound σ μ t c)
    (ht : 2 ≤ t) (hd : 1 ≤ d) (hθ : 0 < θ) {F : MvPolynomial ι (MvPolynomial σ ℝ)}
    (hF : ∀ β ∈ F.support, ∀ i, β i ≤ 1) (hFd : F.totalDegree ≤ d) :
    IsSumSq (C (((2 * t).choose 3 : ℝ) / 2 * Γ 3 * √c ^ (2 * t * d - 3) * θ) *
        (∑ i, weightedSqNorm 1 (pderiv i F)) * weightedSqNorm 1 F ^ (t - 1) +
      C (∑ r ∈ Icc 4 (2 * t), ((2 * t).choose r : ℝ) * Γ r * √c ^ (2 * t * d - r) +
          ((2 * t).choose 3 : ℝ) / 2 * Γ 3 * √c ^ (2 * t * d - 3) * θ⁻¹) *
        (∑ i, weightedSqNorm 1 (pderiv i F) ^ 2) * weightedSqNorm 1 F ^ (t - 2) -
      (indepExpect mY (F ^ (2 * t)) - indepExpect mX (F ^ (2 * t)))) := by
  classical
  have hB' : ∀ D : Finset ι, BonamiBound σ (D.piecewise mY mX) t (√c ^ 2) := fun D ↦ by
    rw [Real.sq_sqrt (zero_le_one.trans hc)]
    refine hB _ fun i ↦ ?_
    by_cases hi : i ∈ D
    · exact Or.inr (piecewise_eq_of_mem _ _ _ hi)
    · exact Or.inl (piecewise_eq_of_notMem _ _ _ hi)
  have h := isSumSq_piecewise hX0 hY0 h1 h2 hposX hposY hΓ
    (Real.one_le_sqrt.2 hc) hB' ht hd hθ hF hFd univ
  rw [piecewise_univ, sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum, ← mul_sum] at h
  exact h

/-- `|a| x ≤ a (n y)` for `0 ≤ x ≤ n y` when `a ≥ 0` unless `n = 0`. -/
private theorem abs_mul_le {a x y : ℝ} {n : ℕ} (hx : 0 ≤ x) (hxy : x ≤ n * y)
    (ha : 0 < n → 0 ≤ a) : |a| * x ≤ a * (n * y) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [le_antisymm (by simpa using hxy) hx]
    simp
  · rw [abs_of_nonneg (ha hn)]
    exact mul_le_mul_of_nonneg_left hxy (ha hn)

/-- The influences `Infᵢ = ∑_{S ∋ i, |S| ≤ d} f̂_S²` have `‖Infᵢ‖₁ ≤ K` for `K` the number of sets
`|S| ≤ d`. -/
private theorem coeffNorm1_influence_le [DecidableEq ι] (d : ℕ) (i : ι) :
    coeffNorm1 (∑ S with i ∈ S ∧ S.card ≤ d, X S ^ 2 : MvPolynomial (Finset ι) ℝ) ≤
      #{S : Finset ι | S.card ≤ d} := by
  refine (coeffNorm1_sum_le_card_mul _ _ (b := 1) fun S _ ↦ (coeffNorm1_X_pow S 2).le).trans ?_
  rw [mul_one, Nat.cast_le]
  exact card_le_card fun S hS ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 hS).2.2⟩

/-- **The invariance principle for moments from a Bonami bound**: for independent coordinates with
moments `mX i`, `mY i` and constants `Γᵣ`, `c`, `θ` as in
`SoS.MomentInvariance.isSumSq_of_bonamiBound`, and for the multilinear
`f(x) = ∑_{|S| ≤ d} f̂_S ∏_{i ∈ S} xᵢ` with indeterminates `f̂_S = X S`,
`N = ∑_{|S| ≤ d} f̂_S²`, `I = ∑_{|S| ≤ d} |S| f̂_S²`, and `Infᵢ = ∑_{S ∋ i, |S| ≤ d} f̂_S²`:
`E[f(Y)^{2t}] ≤ E[f(X)^{2t}] + α θ I N^{t-1} + (β + α θ⁻¹) (∑ᵢ Infᵢ²) N^{t-2}` for
`α = ½ C(2t, 3) Γ₃ R^{2td-3}`, `β = ∑_{4 ≤ r ≤ 2t} C(2t, r) Γᵣ R^{2td-r}`, and `R = √c`, from no
hypotheses, in degree `2t` and size `n K^t (α (θ + θ⁻¹) + β) + K^{2t} (P_X + P_Y)`, with
`n = |ι|`, `K = ∑_{k ≤ d} C(n, k)`, and `P_X = ∏ᵢ ∑_{k ≤ t} mX i (2k)`, `P_Y` alike. -/
theorem derives_of_bonamiBound [DecidableEq ι] {mX mY : ι → ℕ → ℝ} {Γ : ℕ → ℝ} {t d : ℕ}
    {c θ : ℝ} (hX0 : ∀ i, mX i 0 = 1) (hY0 : ∀ i, mY i 0 = 1) (h1 : ∀ i, mX i 1 = mY i 1)
    (h2 : ∀ i, mX i 2 = mY i 2) (hposX : ∀ i, IsPosMoment (mX i) t)
    (hposY : ∀ i, IsPosMoment (mY i) t)
    (hΓ : ∀ i r, 3 ≤ r → r ≤ 2 * t → |mY i r - mX i r| ≤ Γ r) (hc : 1 ≤ c)
    (hB : ∀ μ : ι → ℕ → ℝ, (∀ i, μ i = mX i ∨ μ i = mY i) → BonamiBound (Finset ι) μ t c)
    (ht : 2 ≤ t) (hd : 1 ≤ d) (hθ : 0 < θ) :
    Derives (∅ : System (Finset ι)) (2 * t) 0
      (Fintype.card ι * (∑ k ∈ range (d + 1), ((Fintype.card ι).choose k : ℝ)) ^ t *
          (((2 * t).choose 3 : ℝ) / 2 * Γ 3 * √c ^ (2 * t * d - 3) * (θ + θ⁻¹) +
            ∑ r ∈ Icc 4 (2 * t), ((2 * t).choose r : ℝ) * Γ r * √c ^ (2 * t * d - r)) +
        (∑ k ∈ range (d + 1), ((Fintype.card ι).choose k : ℝ)) ^ (2 * t) *
          (∏ i, ∑ k ∈ range (t + 1), mX i (2 * k) + ∏ i, ∑ k ∈ range (t + 1), mY i (2 * k)))
      (indepExpect mX ((∑ S with S.card ≤ d, C (X S) * ∏ i ∈ S, X i) ^ (2 * t)) +
        C (((2 * t).choose 3 : ℝ) / 2 * Γ 3 * √c ^ (2 * t * d - 3) * θ) *
          (∑ S with S.card ≤ d, C (S.card : ℝ) * X S ^ 2) *
          (∑ S with S.card ≤ d, X S ^ 2) ^ (t - 1) +
        C (∑ r ∈ Icc 4 (2 * t), ((2 * t).choose r : ℝ) * Γ r * √c ^ (2 * t * d - r) +
            ((2 * t).choose 3 : ℝ) / 2 * Γ 3 * √c ^ (2 * t * d - 3) * θ⁻¹) *
          (∑ i, (∑ S with i ∈ S ∧ S.card ≤ d, X S ^ 2) ^ 2) *
          (∑ S with S.card ≤ d, X S ^ 2) ^ (t - 2) -
        indepExpect mY ((∑ S with S.card ≤ d, C (X S) * ∏ i ∈ S, X i) ^ (2 * t))) := by
  have hInf : ∀ i, (∑ S ∈ {S : Finset ι | S.card ≤ d} with i ∈ S, X S ^ 2 :
      MvPolynomial (Finset ι) ℝ) = ∑ S with i ∈ S ∧ S.card ≤ d, X S ^ 2 := fun i ↦ by
    rw [filter_filter]
    exact sum_congr (filter_congr fun S _ ↦ and_comm) fun _ _ ↦ rfl
  have h := isSumSq_of_bonamiBound hX0 hY0 h1 h2 hposX hposY hΓ hc hB ht hd hθ
    (fun β hβ i ↦ le_one_of_mem_support_sum_C_mul_prod_X {S : Finset ι | S.card ≤ d} X hβ i)
    (totalDegree_sum_C_mul_prod_X_le (fun S hS ↦ (mem_filter.1 hS).2) X)
  simp only [weightedSqNorm_sum_C_mul_prod_X, weightedSqNorm_pderiv_sum_C_mul_prod_X, one_pow,
    map_one, one_mul] at h
  rw [sum_sum_filter_mem] at h
  simp only [univ_inter, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_C_mul, hInf] at h
  set n := Fintype.card ι
  set K : ℝ := ∑ k ∈ range (d + 1), ((Fintype.card ι).choose k : ℝ)
  set α : ℝ := ((2 * t).choose 3 : ℝ) / 2 * Γ 3 * √c ^ (2 * t * d - 3)
  set β : ℝ := ∑ r ∈ Icc 4 (2 * t), ((2 * t).choose r : ℝ) * Γ r * √c ^ (2 * t * d - r)
  have hK : (#{S : Finset ι | S.card ≤ d} : ℝ) = K := by
    rw [card_filter_card_le]
    push_cast
    rfl
  have hΓ0 : 0 < n → ∀ r, 3 ≤ r → r ≤ 2 * t → 0 ≤ Γ r := fun hn r hr hr' ↦ by
    obtain ⟨i⟩ := Fintype.card_pos_iff.1 hn
    exact (abs_nonneg _).trans (hΓ i r hr hr')
  have hα : 0 < n → 0 ≤ α := fun hn ↦ by
    have := hΓ0 hn 3 le_rfl (by omega)
    positivity
  have hβ : 0 < n → 0 ≤ β := fun hn ↦ sum_nonneg fun r hr ↦ by
    have := hΓ0 hn r (by linarith [(mem_Icc.1 hr).1]) (mem_Icc.1 hr).2
    positivity
  have hEX := indepExpect_fourier_pow_le mX {S : Finset ι | S.card ≤ d} (2 * t)
    (b := fun i ↦ ∑ k ∈ range (t + 1), mX i (2 * k)) fun i _ hk ↦ (hposX i).abs_le_sum hk
  have hEY := indepExpect_fourier_pow_le mY {S : Finset ι | S.card ≤ d} (2 * t)
    (b := fun i ↦ ∑ k ∈ range (t + 1), mY i (2 * k)) fun i _ hk ↦ (hposY i).abs_le_sum hk
  rw [hK] at hEX hEY
  have hN : coeffNorm1 (∑ S with S.card ≤ d, X S ^ 2 : MvPolynomial (Finset ι) ℝ) ≤ K := by
    refine (coeffNorm1_sum_le_card_mul _ _ (b := 1) fun S _ ↦ (coeffNorm1_X_pow S 2).le).trans ?_
    rw [mul_one, hK]
  have hI : coeffNorm1 (∑ S with S.card ≤ d, C (S.card : ℝ) * X S ^ 2 :
      MvPolynomial (Finset ι) ℝ) ≤ n * K := by
    refine (coeffNorm1_sum_le_card_mul _ _ (b := n) fun S _ ↦ ?_).trans_eq ?_
    · rw [coeffNorm1_C_mul, coeffNorm1_X_pow, mul_one, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast card_le_univ S
    · rw [hK, mul_comm]
  have hS2 : coeffNorm1 (∑ i, (∑ S with i ∈ S ∧ S.card ≤ d, X S ^ 2 :
      MvPolynomial (Finset ι) ℝ) ^ 2) ≤ n * K ^ 2 := by
    refine (coeffNorm1_sum_le_card_mul _ _ (b := K ^ 2) fun i _ ↦ coeffNorm1_pow_le_of_le
      ((coeffNorm1_influence_le d i).trans hK.le) 2).trans_eq ?_
    rw [card_univ]
  have hN2 : (∑ S with S.card ≤ d, X S ^ 2 : MvPolynomial (Finset ι) ℝ).totalDegree ≤ 2 :=
    totalDegree_finsetSum_le fun S _ ↦ (totalDegree_X_pow S 2).le
  have hI2 : (∑ S with S.card ≤ d, C (S.card : ℝ) * X S ^ 2 :
      MvPolynomial (Finset ι) ℝ).totalDegree ≤ 2 :=
    totalDegree_finsetSum_le fun S _ ↦ (totalDegree_C_mul_le _ _).trans (totalDegree_X_pow S 2).le
  have hS4 : (∑ i, (∑ S with i ∈ S ∧ S.card ≤ d, X S ^ 2 :
      MvPolynomial (Finset ι) ℝ) ^ 2).totalDegree ≤ 2 * 2 :=
    totalDegree_finsetSum_le fun i _ ↦ totalDegree_pow_le_of_le 2
      (totalDegree_finsetSum_le fun S _ ↦ (totalDegree_X_pow S 2).le)
  refine Derives.of_isSumSq ∅ (by convert h using 1; ring) ?_ ?_
  · refine (totalDegree_sub_le_of_le (totalDegree_add_le_of_le (totalDegree_add_le_of_le hEX.1
      (totalDegree_mul_le_of_le ((totalDegree_C_mul_le _ _).trans hI2)
        (totalDegree_pow_le_of_le (t - 1) hN2)))
      (totalDegree_mul_le_of_le ((totalDegree_C_mul_le _ _).trans hS4)
        (totalDegree_pow_le_of_le (t - 2) hN2))) hEY.1).trans ?_
    omega
  · have hT1 := coeffNorm1_mul_le_of_le ((coeffNorm1_C_mul (α * θ) _).trans_le
      (abs_mul_le (coeffNorm1_nonneg _) hI fun hn ↦ mul_nonneg (hα hn) hθ.le))
      (coeffNorm1_pow_le_of_le hN (t - 1))
    have hT2 := coeffNorm1_mul_le_of_le ((coeffNorm1_C_mul (β + α * θ⁻¹) _).trans_le
      (abs_mul_le (coeffNorm1_nonneg _) hS2
        fun hn ↦ add_nonneg (hβ hn) (mul_nonneg (hα hn) (inv_nonneg.2 hθ.le))))
      (coeffNorm1_pow_le_of_le hN (t - 2))
    refine (coeffNorm1_sub_le_of_le (coeffNorm1_add_le_of_le (coeffNorm1_add_le_of_le hEX.2 hT1)
      hT2) hEY.2).trans_eq ?_
    have hK1 : K ^ (t - 1) * K = K ^ t := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hK2 : K ^ 2 * K ^ (t - 2) = K ^ t := by rw [← pow_add, Nat.add_sub_cancel' ht]
    linear_combination (α * θ * n) * hK1 + ((β + α * θ⁻¹) * n) * hK2

/-- **The invariance principle for moments from a Bonami bound, with matching third moments**: if
moreover `mX i 3 = mY i 3`, then with `f`, `N`, `Infᵢ`, `β`, `n`, `K`, `P_X`, and `P_Y` as in
`SoS.MomentInvariance.derives_of_bonamiBound`,
`E[f(Y)^{2t}] ≤ E[f(X)^{2t}] + β (∑ᵢ Infᵢ²) N^{t-2}`, from no hypotheses, in degree `2t` and size
`n K^t β + K^{2t} (P_X + P_Y)`. -/
theorem derives_of_bonamiBound_of_third_moment_eq [DecidableEq ι] {mX mY : ι → ℕ → ℝ}
    {Γ : ℕ → ℝ} {t d : ℕ} {c : ℝ} (hX0 : ∀ i, mX i 0 = 1) (hY0 : ∀ i, mY i 0 = 1)
    (h1 : ∀ i, mX i 1 = mY i 1) (h2 : ∀ i, mX i 2 = mY i 2) (h3 : ∀ i, mX i 3 = mY i 3)
    (hposX : ∀ i, IsPosMoment (mX i) t) (hposY : ∀ i, IsPosMoment (mY i) t)
    (hΓ : ∀ i r, 4 ≤ r → r ≤ 2 * t → |mY i r - mX i r| ≤ Γ r) (hc : 1 ≤ c)
    (hB : ∀ μ : ι → ℕ → ℝ, (∀ i, μ i = mX i ∨ μ i = mY i) → BonamiBound (Finset ι) μ t c)
    (ht : 2 ≤ t) (hd : 1 ≤ d) :
    Derives (∅ : System (Finset ι)) (2 * t) 0
      (Fintype.card ι * (∑ k ∈ range (d + 1), ((Fintype.card ι).choose k : ℝ)) ^ t *
          ∑ r ∈ Icc 4 (2 * t), ((2 * t).choose r : ℝ) * Γ r * √c ^ (2 * t * d - r) +
        (∑ k ∈ range (d + 1), ((Fintype.card ι).choose k : ℝ)) ^ (2 * t) *
          (∏ i, ∑ k ∈ range (t + 1), mX i (2 * k) + ∏ i, ∑ k ∈ range (t + 1), mY i (2 * k)))
      (indepExpect mX ((∑ S with S.card ≤ d, C (X S) * ∏ i ∈ S, X i) ^ (2 * t)) +
        C (∑ r ∈ Icc 4 (2 * t), ((2 * t).choose r : ℝ) * Γ r * √c ^ (2 * t * d - r)) *
          (∑ i, (∑ S with i ∈ S ∧ S.card ≤ d, X S ^ 2) ^ 2) *
          (∑ S with S.card ≤ d, X S ^ 2) ^ (t - 2) -
        indepExpect mY ((∑ S with S.card ≤ d, C (X S) * ∏ i ∈ S, X i) ^ (2 * t))) := by
  have hβ : ∑ r ∈ Icc 4 (2 * t), ((2 * t).choose r : ℝ) * Function.update Γ 3 0 r *
      √c ^ (2 * t * d - r) = ∑ r ∈ Icc 4 (2 * t), ((2 * t).choose r : ℝ) * Γ r *
        √c ^ (2 * t * d - r) := sum_congr rfl fun r hr ↦ by
    rw [Function.update_of_ne (by linarith [(mem_Icc.1 hr).1] : r ≠ 3)]
  have h := derives_of_bonamiBound hX0 hY0 h1 h2 hposX hposY (Γ := Function.update Γ 3 0)
    (θ := 1) (fun i r hr hr' ↦ ?_) hc hB ht hd one_pos
  · simp only [Function.update_self, mul_zero, zero_mul, map_zero, add_zero, zero_add, hβ] at h
    exact h
  · rcases eq_or_lt_of_le hr with rfl | hr
    · rw [Function.update_self, h3, sub_self, abs_zero]
    · rw [Function.update_of_ne (by omega)]
      exact hΓ i r hr hr'

end MomentInvariance

end SoS
