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

/-!
# Moments of a linear form in signs

For weights `μ(v) ≥ 0` and polynomials `e` and `b(v)`, `v ∈ Ω`, let
`h(ε) = ∑_v √μ(v) (-1)^{ε_v} b(v)` for a sign vector `ε : Ω → Bool`, and let `E_ε` be the average
over the `2^{|Ω|}` sign vectors. **The even moments of `e + h`** (`SoS.isSumSq_sign_moment`): for
every `s`,

  `E_ε (e + h(ε))^{2s} - e^{2s} - C(2s, 2) e^{2s-2} ∑_v μ(v) b(v)²`

is a sum of squares: an even moment of `e + h` is at least its terms of order at most two in `h`.

**Proof.** By the binomial theorem, `E_ε (e + h)^{2s} = ∑_{k ≤ 2s} C(2s, k) e^{2s-k} E_ε h^k`.
The odd moments of `h` vanish, since flipping every sign, `ε ↦ ¬ε`, maps `h` to `-h`. The second
moment is `E_ε h² = ∑_v μ(v) b(v)²`, by the orthogonality `E_ε (-1)^{ε_v} (-1)^{ε_w} = [v = w]`
(`SoS.Cube.sum_chi_mul_chi`). The term `k = 0` is `e^{2s}` and the term `k = 2` is
`C(2s, 2) e^{2s-2} ∑_v μ(v) b(v)²`, so the difference is
`∑_{ℓ = 2}^{s} C(2s, 2ℓ) E_ε (e^{s-ℓ} h(ε)^ℓ)²`, which is `0` for `s ≤ 1`.
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

variable {σ : Type*}

namespace SignMoments

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The odd moments of a linear form in signs vanish: flipping every sign negates it. -/
private theorem sum_pow_odd (c : Ω → ℝ) (b : Ω → MvPolynomial σ ℝ) {k : ℕ} (hk : Odd k) :
    ∑ ε : Ω → Bool, (∑ v, C (c v * Cube.sgn (ε v)) * b v) ^ k = 0 := by
  have hinv : Function.Involutive fun (ε : Ω → Bool) v ↦ !ε v := fun ε ↦ by
    funext v
    simp
  have hneg : ∀ (ε : Ω → Bool), (∑ v, C (c v * Cube.sgn (!ε v)) * b v) ^ k =
      -(∑ v, C (c v * Cube.sgn (ε v)) * b v) ^ k := by
    intro ε
    simp only [Cube.sgn_not, mul_neg, map_neg, neg_mul, Finset.sum_neg_distrib, hk.neg_pow]
  have h := (Equiv.sum_comp (hinv.toPerm _)
    fun ε ↦ (∑ v, C (c v * Cube.sgn (ε v)) * b v) ^ k).symm
  simp only [Function.Involutive.coe_toPerm, hneg, Finset.sum_neg_distrib] at h
  exact CharZero.eq_neg_self_iff.1 h

/-- `∑_ε (-1)^{ε_v} (-1)^{ε_w} = 2^n [v = w]`. -/
private theorem sum_sgn_mul_sgn (v w : Ω) :
    ∑ ε : Ω → Bool, Cube.sgn (ε v) * Cube.sgn (ε w) =
      if v = w then (2 : ℝ) ^ Fintype.card Ω else 0 := by
  have h : ∀ ε : Ω → Bool, Cube.sgn (ε v) * Cube.sgn (ε w) = Cube.chi {v} ε * Cube.chi {w} ε :=
    fun ε ↦ by rw [Cube.chi_singleton, Cube.chi_singleton]
  simp_rw [h]
  rw [Cube.sum_chi_mul_chi]
  simp [Finset.singleton_inj]

/-- The second moment: `∑_ε h(ε)² = 2^n ∑_v μ(v) b(v)²`. -/
private theorem sum_sq (μ : Ω → ℝ) (hμ : ∀ v, 0 ≤ μ v) (b : Ω → MvPolynomial σ ℝ) :
    ∑ ε : Ω → Bool, (∑ v, C (Real.sqrt (μ v) * Cube.sgn (ε v)) * b v) ^ 2 =
      C (2 ^ Fintype.card Ω) * ∑ v, C (μ v) * b v ^ 2 := by
  have h1 : ∀ ε : Ω → Bool, (∑ v, C (Real.sqrt (μ v) * Cube.sgn (ε v)) * b v) ^ 2 =
      ∑ v, ∑ w, C (Real.sqrt (μ v) * Real.sqrt (μ w)) *
        C (Cube.sgn (ε v) * Cube.sgn (ε w)) * (b v * b w) := by
    intro ε
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [map_mul]
    ring
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have h2 : ∀ w, ∑ ε : Ω → Bool, C (Real.sqrt (μ v) * Real.sqrt (μ w)) *
      C (Cube.sgn (ε v) * Cube.sgn (ε w)) * (b v * b w) =
        if v = w then C (μ v * 2 ^ Fintype.card Ω) * (b v * b v) else 0 := by
    intro w
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← map_sum, sum_sgn_mul_sgn, ← map_mul]
    split_ifs with hvw
    · subst hvw
      rw [Real.mul_self_sqrt (hμ v)]
    · simp
  rw [Finset.sum_comm]
  simp_rw [h2]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, map_mul]
  ring

/-- Splitting a sum over `m ≤ 2s` whose odd terms vanish. -/
private theorem sum_range_even {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (hf : ∀ m, Odd m → f m = 0) (s : ℕ) :
    ∑ m ∈ range (2 * s + 1), f m = ∑ l ∈ range (s + 1), f (2 * l) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show 2 * (s + 1) + 1 = 2 * s + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (n := s + 1), hf (2 * s + 1) (odd_two_mul_add_one s), add_zero,
      show 2 * s + 1 + 1 = 2 * (s + 1) by ring]

/-- The even moments of `e + h` for `h` with vanishing odd moments:
`c ∑_i (e + h(i))^{2s} = ∑_{l ≤ s} C(2s, 2l) c ∑_i (e^{s-l} h(i)^l)²`. -/
private theorem sum_add_pow {ι : Type*} [Fintype ι] (c : ℝ) (e : MvPolynomial σ ℝ)
    (h : ι → MvPolynomial σ ℝ) (hodd : ∀ k, Odd k → ∑ i, h i ^ k = 0) (s : ℕ) :
    C c * ∑ i, (e + h i) ^ (2 * s) =
      ∑ l ∈ range (s + 1), C (((2 * s).choose (2 * l) : ℝ) * c) *
        ∑ i, (e ^ (s - l) * h i ^ l) ^ 2 := by
  have h1 : ∑ i, (e + h i) ^ (2 * s) = ∑ m ∈ range (2 * s + 1),
      (∑ i, h i ^ m) * e ^ (2 * s - m) * ((2 * s).choose m : MvPolynomial σ ℝ) := by
    simp_rw [add_comm e, add_pow, Finset.sum_mul]
    exact Finset.sum_comm
  rw [h1, sum_range_even _ (fun m hm ↦ by rw [hodd m hm, zero_mul, zero_mul]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl : l ≤ s := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
  have h2 : ∀ i, (e ^ (s - l) * h i ^ l) ^ 2 = e ^ (2 * s - 2 * l) * h i ^ (2 * l) := by
    intro i
    rw [mul_pow, ← pow_mul, ← pow_mul, show (s - l) * 2 = 2 * s - 2 * l by omega, mul_comm l]
  simp_rw [h2, ← Finset.mul_sum, map_mul, map_natCast]
  ring

/-- Dropping the first two terms of a sum. -/
private theorem isSumSq_sum_sub {T : ℕ → MvPolynomial σ ℝ} {t : ℕ}
    (hT : ∀ l, IsSumSq (T (l + 1 + 1))) {X Y : MvPolynomial σ ℝ} (h0 : T 0 = X) (h1 : T 1 = Y) :
    IsSumSq (∑ l ∈ range (t + 1 + 1), T l - X - Y) := by
  rw [sum_range_succ', sum_range_succ', zero_add, ← h0, ← h1, add_sub_cancel_right,
    add_sub_cancel_right]
  exact IsSumSq.sum fun l _ ↦ hT l

end SignMoments

/-- **The even moments of `e + h`**, for `h(ε) = ∑_v √μ(v) (-1)^{ε_v} b(v)` over the sign vectors
`ε : Ω → Bool` and weights `μ ≥ 0`:
`E_ε (e + h(ε))^{2s} - e^{2s} - C(2s, 2) e^{2s-2} ∑_v μ(v) b(v)²` is a sum of squares. -/
theorem isSumSq_sign_moment {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (μ : Ω → ℝ) (hμ : ∀ v, 0 ≤ μ v)
    (e : MvPolynomial σ ℝ) (b : Ω → MvPolynomial σ ℝ) (s : ℕ) :
    IsSumSq (C ((2 ^ Fintype.card Ω : ℝ)⁻¹) *
        ∑ ε : Ω → Bool, (e + ∑ v, C (Real.sqrt (μ v) * Cube.sgn (ε v)) * b v) ^ (2 * s) -
      e ^ (2 * s) - C ((2 * s).choose 2 : ℝ) * e ^ (2 * s - 2) * ∑ v, C (μ v) * b v ^ 2) := by
  have hconst : ∀ p : MvPolynomial σ ℝ,
      C ((2 ^ Fintype.card Ω : ℝ)⁻¹) * ∑ _ε : Ω → Bool, p = p := by
    intro p
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul,
      ← mul_assoc, ← map_natCast C, ← map_mul]
    push_cast
    rw [inv_mul_cancel₀ (by positivity), map_one, one_mul]
  rcases s with _ | t
  · simp only [mul_zero, pow_zero]
    rw [hconst]
    simp
  · rw [SignMoments.sum_add_pow _ e
      (fun ε : Ω → Bool ↦ ∑ v, C (Real.sqrt (μ v) * Cube.sgn (ε v)) * b v)
      (fun k hk ↦ SignMoments.sum_pow_odd _ b hk)]
    refine SignMoments.isSumSq_sum_sub (fun l ↦ ?_) ?_ ?_
    · exact (isSumSq_C (by positivity)).mul (IsSumSq.sum_sq _ _)
    · simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, pow_zero,
        mul_one]
      rw [hconst, ← pow_mul, mul_comm]
    · simp only [mul_one, pow_one, Nat.add_sub_cancel, mul_pow, ← Finset.mul_sum]
      rw [SignMoments.sum_sq μ hμ b, show 2 * (t + 1) - 2 = t * 2 by omega, pow_mul, map_mul]
      have hc : C ((2 ^ Fintype.card Ω : ℝ)⁻¹) * C (2 ^ Fintype.card Ω) =
          (1 : MvPolynomial σ ℝ) := by
        rw [← map_mul, inv_mul_cancel₀ (by positivity), map_one]
      linear_combination
        (C (((2 * (t + 1)).choose 2 : ℕ) : ℝ) * (e ^ t) ^ 2 * ∑ v, C (μ v) * b v ^ 2) * hc

end SoS
