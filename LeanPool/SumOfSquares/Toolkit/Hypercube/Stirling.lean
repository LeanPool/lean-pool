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

public import LeanPool.SumOfSquares.Toolkit.Hypercube.Boolean
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Powers of a sum of Boolean variables

For variables `xᵢ = X i`, `i ∈ U`, with the equalities `xᵢ² = xᵢ`, and `n = |U|`:

* **The Stirling expansion** (`SoS.DerivesEq.pow_sum_of_mem`):
  `(∑_{i ∈ U} xᵢ)^t = ∑_{m ≤ t} m! S(t, m) e_m`, a derived equality in degree `t` and size
  `t (t - 1) n^{t-1}`. Here `S(t, m)` are the Stirling numbers of the second kind
  (`Nat.stirlingSecond`) and `e_m = ∑_{S ⊆ U, |S| = m} ∏_{i ∈ S} xᵢ` (`SoS.esymmOn`) are the
  elementary symmetric polynomials. On `{0, 1}^n`, with `k` of the variables equal to `1`, both
  sides count the maps from a `t`-set to a `k`-set, grouped by their images.
* For all the variables of a finite type, `e_m` is Mathlib's `MvPolynomial.esymm`
  (`SoS.DerivesEq.pow_sum`, for the system `SoS.booleanSystem`).

**Proof.** Induction on `t`. For `s = ∑_{i ∈ U} xᵢ`,
`s e_m = ∑_{|S| = m} ∑_{i ∈ S} xᵢ x_S + (m + 1) e_{m+1}`, with `x_S = ∏_{i ∈ S} xᵢ`, and
`xᵢ x_S - x_S = x_{S ∖ i} (xᵢ² - xᵢ)` for `i ∈ S` is a multiple of an equality. By the recursion
`S(t + 1, m + 1) = (m + 1) S(t, m + 1) + S(t, m)`,
`s^{t+1} - E_{t+1} = s (s^t - E_t) + ∑_m m! S(t, m) ∑_{|S| = m} ∑_{i ∈ S} x_{S ∖ i} (xᵢ² - xᵢ)`,
where `E_t` is the right side. The first term multiplies the size by `‖s‖₁ = n`; the second has
size `2 ∑_m m! S(t, m) m C(n, m) ≤ 2 t n^t`, by `∑_m m! S(t, m) C(n, m) = n^t`
(`Nat.pow_eq_sum_stirlingSecond_mul_descFactorial`).

## References

* [D. M. Bressoud, *Combinatorial analysis*][DLMF]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

variable {σ : Type*}

/-- The elementary symmetric polynomial `e_m = ∑_{S ⊆ U, |S| = m} ∏_{i ∈ S} xᵢ` of the variables
in `U`. -/
noncomputable def esymmOn (U : Finset σ) (m : ℕ) : MvPolynomial σ ℝ :=
  ∑ S ∈ U.powersetCard m, ∏ i ∈ S, X i

@[simp] theorem esymmOn_univ [Fintype σ] (m : ℕ) : esymmOn (univ : Finset σ) m = esymm σ ℝ m := rfl

/-- The coefficient `m! S(t, m)`. -/
private def coef (t m : ℕ) : ℕ := m.factorial * Nat.stirlingSecond t m

private theorem coef_succ_succ (t m : ℕ) :
    coef (t + 1) (m + 1) = (m + 1) * (coef t m + coef t (m + 1)) := by
  simp only [coef, Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
  ring

private theorem coef_succ_zero (t : ℕ) : coef (t + 1) 0 = 0 := by
  simp [coef, Nat.stirlingSecond_succ_zero]

private theorem coef_of_lt {t m : ℕ} (h : t < m) : coef t m = 0 := by
  simp [coef, Nat.stirlingSecond_eq_zero_of_lt h]

/-- `∑_m m! S(t, m) C(n, m) = n^t`: the maps from a `t`-set to an `n`-set, by their images. -/
private theorem sum_coef_mul_choose (n t : ℕ) :
    ∑ m ∈ range (t + 1), coef t m * n.choose m = n ^ t := by
  rw [Nat.pow_eq_sum_stirlingSecond_mul_descFactorial n t]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [coef, Nat.descFactorial_eq_factorial_mul_choose]
  ring

/-- `s e_m = ∑_{|S| = m} ∑_{i ∈ S} xᵢ x_S + (m + 1) e_{m+1}` for `s = ∑ i ∈ U, xᵢ`, by double
counting the pairs `(S, i)`, `i ∉ S` (`Finset.sum_powersetCard_succ_sum`). -/
private theorem sum_X_mul_esymmOn (U : Finset σ) (m : ℕ) :
    (∑ i ∈ U, X i) * esymmOn U m =
      ∑ S ∈ U.powersetCard m, ∑ i ∈ S, X i * ∏ j ∈ S, X j +
        C ((m + 1 : ℕ) : ℝ) * esymmOn U (m + 1) := by
  classical
  have hsplit : ∀ S ∈ U.powersetCard m, ∑ i ∈ U, X i * ∏ j ∈ S, (X j : MvPolynomial σ ℝ) =
      ∑ i ∈ S, X i * ∏ j ∈ S, X j + ∑ i ∈ U \ S, ∏ j ∈ insert i S, X j := by
    intro S hS
    rw [← sum_sdiff (mem_powersetCard.1 hS).1, add_comm]
    congr 1
    exact sum_congr rfl fun i hi ↦ (prod_insert (mem_sdiff.1 hi).2).symm
  rw [esymmOn, mul_sum, sum_congr rfl fun S _ ↦
      (sum_mul U (fun i ↦ (X i : MvPolynomial σ ℝ)) (∏ j ∈ S, X j)),
    sum_congr rfl hsplit, sum_add_distrib,
    ← sum_powersetCard_succ_sum U m (fun T (_ : σ) ↦ (∏ j ∈ T, X j : MvPolynomial σ ℝ)),
    esymmOn, mul_sum]
  congr 1
  refine sum_congr rfl fun T hT ↦ ?_
  rw [sum_const, (mem_powersetCard.1 hT).2, nsmul_eq_mul, ← map_natCast C]

/-- `∑_{|S| = m} ∑_{i ∈ S} x_S = m e_m`. -/
private theorem sum_sum_prod (U : Finset σ) (m : ℕ) :
    ∑ S ∈ U.powersetCard m, ∑ _i ∈ S, ∏ j ∈ S, X j = C (m : ℝ) * esymmOn U m := by
  rw [esymmOn, mul_sum]
  refine sum_congr rfl fun S hS ↦ ?_
  rw [sum_const, (mem_powersetCard.1 hS).2, nsmul_eq_mul, ← map_natCast C]

/-- The recursion of the coefficients:
`∑_{m ≤ t} a(t, m) (m e_m + (m + 1) e_{m+1}) = ∑_{m ≤ t+1} a(t + 1, m) e_m`. -/
private theorem sum_coef_succ (U : Finset σ) (t : ℕ) :
    ∑ m ∈ range (t + 1), C (coef t m : ℝ) *
        (C (m : ℝ) * esymmOn U m + C ((m + 1 : ℕ) : ℝ) * esymmOn U (m + 1)) =
      ∑ m ∈ range (t + 2), C (coef (t + 1) m : ℝ) * esymmOn U m := by
  have hshift : ∑ m ∈ range (t + 1), C (coef t m : ℝ) * (C (m : ℝ) * esymmOn U m) =
      ∑ m ∈ range (t + 1), C (coef t (m + 1) : ℝ) *
        (C ((m + 1 : ℕ) : ℝ) * esymmOn U (m + 1)) := by
    have h₁ := sum_range_succ' (fun m ↦ C (coef t m : ℝ) * (C (m : ℝ) * esymmOn U m)) (t + 1)
    have h₂ := sum_range_succ (fun m ↦ C (coef t m : ℝ) * (C (m : ℝ) * esymmOn U m)) (t + 1)
    rw [coef_of_lt (by omega : t < t + 1)] at h₂
    simp only [Nat.cast_zero, map_zero, zero_mul, mul_zero, add_zero] at h₁ h₂
    rw [← h₂, h₁]
  rw [sum_range_succ' _ (t + 1), coef_succ_zero]
  simp only [coef_succ_succ, Nat.cast_zero, map_zero, zero_mul, add_zero, mul_add,
    sum_add_distrib]
  rw [hshift, ← sum_add_distrib]
  refine sum_congr rfl fun m _ ↦ ?_
  push_cast
  simp only [map_add, map_mul, map_one]
  ring

namespace DerivesEq

variable {A : System σ} {U : Finset σ}

/-- The equalities `xᵢ x_S = x_S`, `i ∈ S`, summed: `∑_{|S| = m} ∑_{i ∈ S} (xᵢ x_S - x_S) = 0`. -/
private theorem sum_X_mul_prod_sub (hA : ∀ i ∈ U, (X i ^ 2 - X i : MvPolynomial σ ℝ) ∈ A.eq)
    {m k : ℕ} (hm : m + 1 ≤ k) :
    DerivesEq A k (2 * m * (U.card.choose m))
      (∑ S ∈ U.powersetCard m, ∑ i ∈ S, (X i * ∏ j ∈ S, X j - ∏ j ∈ S, X j)) := by
  classical
  have hterm : ∀ S ∈ U.powersetCard m, ∀ i ∈ S,
      DerivesEq A k 2 (X i * ∏ j ∈ S, X j - ∏ j ∈ S, X j) := by
    intro S hS i hi
    have hSU := (mem_powersetCard.1 hS).1
    have hd : (∏ j ∈ S.erase i, X j : MvPolynomial σ ℝ).totalDegree +
        (X i ^ 2 - X i : MvPolynomial σ ℝ).totalDegree ≤ k := by
      have h1 : (∏ j ∈ S.erase i, X j : MvPolynomial σ ℝ).totalDegree ≤ m - 1 :=
        (totalDegree_prod_X (S.erase i) id).le.trans
          (by rw [card_erase_of_mem hi, (mem_powersetCard.1 hS).2])
      have h2 := totalDegree_X_sq_sub_X_le (σ := σ) i
      have : 1 ≤ m := by
        have := card_pos.2 ⟨i, hi⟩
        rw [(mem_powersetCard.1 hS).2] at this
        exact this
      omega
    have := DerivesEq.ideal (hA i (hSU hi)) (∏ j ∈ S.erase i, X j) hd
    refine (this.mono_size ?_).congr ?_
    · exact (mul_le_mul (coeffNorm1_prod_X _ id).le (coeffNorm1_X_sq_sub_X_le i)
        (coeffNorm1_nonneg _) zero_le_one).trans (by norm_num)
    · have hp : ∏ j ∈ S, (X j : MvPolynomial σ ℝ) = X i * ∏ j ∈ S.erase i, X j :=
        (mul_prod_erase S _ hi).symm
      rw [hp]
      ring
  have h := DerivesEq.sum (U.powersetCard m) fun S hS ↦
    DerivesEq.sum S fun i hi ↦ hterm S hS i hi
  refine h.mono_size (le_of_eq ?_)
  have hcard : ∀ S ∈ U.powersetCard m, ∑ _i ∈ S, (2 : ℝ) = 2 * m := by
    intro S hS
    rw [sum_const, (mem_powersetCard.1 hS).2, nsmul_eq_mul]
    ring
  rw [sum_congr rfl hcard, sum_const, card_powersetCard, nsmul_eq_mul]
  ring

private theorem pow_sum_of_mem_aux (hA : ∀ i ∈ U, (X i ^ 2 - X i : MvPolynomial σ ℝ) ∈ A.eq)
    (t : ℕ) :
    DerivesEq A t ((t : ℝ) * (t - 1) * U.card ^ (t - 1))
      ((∑ i ∈ U, X i) ^ t - ∑ m ∈ range (t + 1), C (coef t m : ℝ) * esymmOn U m) := by
  classical
  induction t with
  | zero =>
    refine (DerivesEq.zero A 0 (by simp)).congr ?_
    simp [coef, esymmOn, powersetCard_zero]
  | succ t ih =>
    set s : MvPolynomial σ ℝ := ∑ i ∈ U, X i
    set n : ℝ := (U.card : ℝ)
    have hn : 0 ≤ n := Nat.cast_nonneg _
    have hsn : coeffNorm1 s ≤ n := by
      have := coeffNorm1_sum_le_card_mul U (fun i ↦ (X i : MvPolynomial σ ℝ)) (b := 1)
        fun i _ ↦ (coeffNorm1_X i).le
      simpa [n] using this
    have hsd : s.totalDegree ≤ 1 := totalDegree_finsetSum_le fun i _ ↦ by rw [totalDegree_X]
    -- `s (s^t - E_t)`.
    have h₁ := ih.mul_left s
    -- The equalities `xᵢ x_S = x_S` in `s e_m`.
    have h₂ := DerivesEq.sum (k := t + 1) (range (t + 1)) fun m hm ↦
      ((sum_X_mul_prod_sub hA (k := t + 1) (m := m)
        (by have := mem_range.1 hm; omega)).C_mul (coef t m : ℝ))
    have hinner : ∀ m, ∑ S ∈ U.powersetCard m, ∑ i ∈ S,
        (X i * ∏ j ∈ S, X j - ∏ j ∈ S, X j) =
        s * esymmOn U m - C ((m + 1 : ℕ) : ℝ) * esymmOn U (m + 1) - C (m : ℝ) * esymmOn U m := by
      intro m
      simp only [sum_sub_distrib]
      rw [sum_sum_prod, sum_X_mul_esymmOn]
      ring
    have hid : s ^ (t + 1) - ∑ m ∈ range (t + 2), C (coef (t + 1) m : ℝ) * esymmOn U m =
        s * (s ^ t - ∑ m ∈ range (t + 1), C (coef t m : ℝ) * esymmOn U m) +
        ∑ m ∈ range (t + 1), C (coef t m : ℝ) *
          ∑ S ∈ U.powersetCard m, ∑ i ∈ S, (X i * ∏ j ∈ S, X j - ∏ j ∈ S, X j) := by
      rw [← sum_coef_succ U t]
      simp_rw [hinner]
      have e1 : s * ∑ m ∈ range (t + 1), C (coef t m : ℝ) * esymmOn U m =
          ∑ m ∈ range (t + 1), C (coef t m : ℝ) * (s * esymmOn U m) := by
        rw [mul_sum]
        exact sum_congr rfl fun m _ ↦ by ring
      have e2 : ∑ m ∈ range (t + 1), C (coef t m : ℝ) *
          (s * esymmOn U m - C ((m + 1 : ℕ) : ℝ) * esymmOn U (m + 1) -
            C (m : ℝ) * esymmOn U m) =
          ∑ m ∈ range (t + 1), C (coef t m : ℝ) * (s * esymmOn U m) -
          ∑ m ∈ range (t + 1), C (coef t m : ℝ) *
            (C (m : ℝ) * esymmOn U m + C ((m + 1 : ℕ) : ℝ) * esymmOn U (m + 1)) := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun m _ ↦ by ring
      rw [mul_sub, e1, e2, pow_succ]
      ring
    rw [hid]
    refine ((h₁.mono_degree (by omega)).add h₂).mono_size ?_
    -- The size.
    have hZ : (0 : ℝ) ≤ (t : ℝ) * (t - 1) * n ^ (t - 1) := by
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp
      · have : (1 : ℝ) ≤ t := by exact_mod_cast ht
        have : (0 : ℝ) ≤ t - 1 := by linarith
        positivity
    have hfirst : coeffNorm1 s * ((t : ℝ) * (t - 1) * n ^ (t - 1)) ≤ (t : ℝ) * (t - 1) * n ^ t := by
      refine (mul_le_mul_of_nonneg_right hsn hZ).trans (le_of_eq ?_)
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp
      · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        simp only [Nat.add_sub_cancel, pow_succ]
        ring
    have hsecond : ∑ m ∈ range (t + 1), |(coef t m : ℝ)| * (2 * m * (U.card.choose m)) ≤
        2 * t * n ^ t := by
      have hle : ∀ m ∈ range (t + 1), |(coef t m : ℝ)| * (2 * m * (U.card.choose m)) ≤
          2 * t * ((coef t m : ℝ) * (U.card.choose m)) := by
        intro m hm
        have hmt : (m : ℝ) ≤ t := by exact_mod_cast (by have := mem_range.1 hm; omega : m ≤ t)
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        have h0 : (0 : ℝ) ≤ (coef t m : ℝ) * (U.card.choose m) := by positivity
        linarith [mul_le_mul_of_nonneg_right hmt h0]
      refine (sum_le_sum hle).trans (le_of_eq ?_)
      rw [← mul_sum]
      congr 1
      have := congrArg (fun x : ℕ ↦ (x : ℝ)) (sum_coef_mul_choose U.card t)
      push_cast at this
      rw [this]
    calc coeffNorm1 s * ((t : ℝ) * (t - 1) * n ^ (t - 1)) +
          ∑ m ∈ range (t + 1), |(coef t m : ℝ)| * (2 * m * (U.card.choose m))
        ≤ (t : ℝ) * (t - 1) * n ^ t + 2 * t * n ^ t := add_le_add hfirst hsecond
      _ = ((t + 1 : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) - 1) * n ^ (t + 1 - 1) := by
          push_cast
          ring

/-- **The Stirling expansion**: for variables `xᵢ`, `i ∈ U`, with the equalities `xᵢ² = xᵢ` in
`A`, `(∑_{i ∈ U} xᵢ)^t = ∑_{m ≤ t} m! S(t, m) e_m`, a derived equality in degree `t` and size
`t (t - 1) n^{t-1}`, `n = |U|`.

No SoS source found; on the cube it is the expansion of powers into falling factorials [DLMF,
(26.8.10)]. -/
theorem pow_sum_of_mem (hA : ∀ i ∈ U, (X i ^ 2 - X i : MvPolynomial σ ℝ) ∈ A.eq) (t : ℕ) :
    DerivesEq A t ((t : ℝ) * (t - 1) * U.card ^ (t - 1))
      ((∑ i ∈ U, X i) ^ t - ∑ m ∈ range (t + 1),
        C ((m.factorial * Nat.stirlingSecond t m : ℕ) : ℝ) * esymmOn U m) :=
  pow_sum_of_mem_aux hA t

/-- **The Stirling expansion** for all the variables of a finite type:
`{xᵢ² = xᵢ} ⊢ (∑ᵢ xᵢ)^t = ∑_{m ≤ t} m! S(t, m) e_m`, in degree `t` and size
`t (t - 1) n^{t-1}`, with Mathlib's elementary symmetric polynomials `e_m`.

No SoS source found; on the cube it is the expansion of powers into falling factorials [DLMF,
(26.8.10)]. -/
theorem pow_sum [Fintype σ] (t : ℕ) :
    DerivesEq (booleanSystem (univ : Finset σ) id) t ((t : ℝ) * (t - 1) * Fintype.card σ ^ (t - 1))
      ((∑ i, X i) ^ t - ∑ m ∈ range (t + 1),
        C ((m.factorial * Nat.stirlingSecond t m : ℕ) : ℝ) * esymm σ ℝ m) := by
  have := pow_sum_of_mem (A := booleanSystem (univ : Finset σ) id) (U := univ)
    (fun i hi ↦ X_sq_sub_X_mem_booleanSystem (v := id) hi) t
  simpa using this

end DerivesEq

end SoS
