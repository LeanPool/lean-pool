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

public import LeanPool.SumOfSquares.Toolkit.Product.Leaf
public import LeanPool.SumOfSquares.Toolkit.Product.Tensorization
public import LeanPool.SumOfSquares.Toolkit.Product.Noise

/-!
# Hypercontractivity on finite product spaces

For a finite probability space `(Ω, μ)` (`SoS.FinProb`), coordinates `ι`, and the truth table
`f(w) = X w` of a function on `Ω^ι`, with `A_{S,z} = ‖(L_S f)_{S→z}‖₂²` (`SoS.FinProb.derivSq`)
and the noise operator `T_ρ` (`SoS.FinProb.noise`):

* **Hypercontractivity with derivatives** (`SoS.FinProb.isSumSq_hypercontractive`): for `q = 2s`,
  `s ≥ 2`, `a, ω > 0` with `a² (1 + ω)^{q-2} ≤ 1`, `β = a (1 + 1/ω)`, and `θ ≥ 0` with
  `(q - 1) θ² ≤ 1`, `∑_S (βθ)^{q|S|} E_z A_{S,z}^s - E[(T_{aθ} f)^q]` is a sum of squares. As a
  toolkit proof (`SoS.Derives.hypercontractive_derivSq`): from no hypotheses, in degree `q` and
  size `(1 + (2βθ)^q)^n + 1`, `n = |ι|`, since `‖A_{S,z}‖₁ ≤ 4^{|S|}` and `‖T_{aθ} f(x)‖₁ ≤ 1`.

**Proof.** Replace the coordinates one at a time by encodings with signs
(`SoS.FinProb.isSumSq_hyb_sub` at `D = ι`, with `F_∅ = E[(T_{aθ} f)^q]` by
`SoS.FinProb.hyb_empty`): `F_ι - E[(T_{aθ} f)^q]` is a sum of squares, with
`F_ι = ∑_S (βθ)^{q|S|} E_p[(op k_S p)^q]` (`SoS.FinProb.hyb_univ`), where `k_S` is `L_S` on `S`
and the encoding followed by cube noise `θ` off `S`. At each leaf, hypercontractivity on the cube
gives `E_p[(op k_S p)^q] ≤ E_z A_{S,z}^s` (`SoS.FinProb.isSumSq_leaf`).

## References

* [P. Keevash, N. Lifshitz, E. Long, and D. Minzer, *Forbidden intersections for codes*][KLLM23]
* [N. Keller, N. Lifshitz, and O. Marcus, *Sharp hypercontractivity for global functions*][KLM26]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

namespace FinProb

open Product

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι] (P : FinProb Ω)

/-- **Hypercontractivity with derivatives** on a finite product space: for `q = 2s`, `s ≥ 2`,
`a, ω > 0` with `a² (1 + ω)^{q-2} ≤ 1`, `β = a (1 + 1/ω)`, and `θ ≥ 0` with `(q - 1) θ² ≤ 1`,
`E[(T_{aθ} f)^q] ≤ ∑_S (βθ)^{q|S|} E_z A_{S,z}^s` is a sum of squares, with
`A_{S,z} = ‖(L_S f)_{S→z}‖₂²`. -/
theorem isSumSq_hypercontractive {s : ℕ} (hs : 2 ≤ s) {a ω θ : ℝ} (ha : 0 < a) (hω : 0 < ω)
    (h : a ^ 2 * (1 + ω) ^ (2 * s - 2) ≤ 1) (hθ0 : 0 ≤ θ) (hθ : (2 * s - 1 : ℝ) * θ ^ 2 ≤ 1) :
    IsSumSq (∑ S : Finset ι, C ((a * (1 + ω⁻¹) * θ) ^ (2 * s * S.card)) *
        P.expect (fun z ↦ P.derivSq S z ^ s) -
      P.expect (fun x : ι → Ω ↦ P.noise (a * θ) x ^ (2 * s))) := by
  have ht := P.isSumSq_hyb_sub (univ : Finset ι) hs ha hω h θ
  rw [hyb_univ, hyb_empty] at ht
  have hβ : 0 ≤ a * (1 + ω⁻¹) * θ := by positivity
  have hl : IsSumSq (∑ S : Finset ι, C ((a * (1 + ω⁻¹) * θ) ^ (2 * s * S.card)) *
      (P.expect (fun z ↦ P.derivSq S z ^ s) - avg P.hw (fun p : ι → Ω × (Ω → Bool) ↦
        op (fun i ↦ if i ∈ S then lift P.kL else P.kEnc θ) p ^ (2 * s)))) :=
    IsSumSq.sum fun S _ ↦ (isSumSq_C (by positivity)).mul (P.isSumSq_leaf S hθ)
  have e := hl.add ht
  convert e using 1
  simp only [mul_sub, sum_sub_distrib]
  ring

/-- The noise rate `aθ` of hypercontractivity with derivatives is in `[0, 1]`. -/
theorem rate_bounds_of_hypercontractive {s : ℕ} (hs : 2 ≤ s) {a ω θ : ℝ} (ha : 0 < a) (hω : 0 < ω)
    (h : a ^ 2 * (1 + ω) ^ (2 * s - 2) ≤ 1) (hθ0 : 0 ≤ θ) (hθ : (2 * s - 1 : ℝ) * θ ^ 2 ≤ 1) :
    0 ≤ a * θ ∧ a * θ ≤ 1 := by
  have h1 : (1 : ℝ) ≤ (1 + ω) ^ (2 * s - 2) := one_le_pow₀ (by linarith)
  have ha1 : a ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg a)]
  have hs' : (3 : ℝ) ≤ 2 * s - 1 := by
    have : (2 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have hθ1 : θ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hs' (sq_nonneg θ)]
  exact ⟨by positivity, by nlinarith⟩

/-- `(βθ)^{q k} (4^k)^s = ((2βθ)^q)^k`, `q = 2s`. -/
private theorem pow_mul_four_pow (x : ℝ) (s k : ℕ) :
    x ^ (2 * s * k) * ((4 : ℝ) ^ k) ^ s = ((2 * x) ^ (2 * s)) ^ k := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul, mul_pow,
    show 2 * (k * s) = 2 * s * k by ring, mul_comm]

end FinProb

namespace Derives

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι]

/-- **Hypercontractivity with derivatives**, as a toolkit proof: for `q = 2s`, `s ≥ 2`,
`a, ω > 0` with `a² (1 + ω)^{q-2} ≤ 1`, `β = a (1 + 1/ω)`, and `θ ≥ 0` with `(q - 1) θ² ≤ 1`,
`E[(T_{aθ} f)^q] ≤ ∑_S (βθ)^{q|S|} E_z A_{S,z}^s` from no hypotheses, in degree `q` and size
`(1 + (2βθ)^q)^n + 1`, `n = |ι|`.

Extends [KLLM23, Theorem 5.16] (the fourth moment) and [KLM26, Theorem 4.1] (every real exponent
at least `2`), not SoS proofs: an SoS proof for every even exponent at least `4`, with their
constants. -/
theorem hypercontractive_derivSq (P : FinProb Ω) {s : ℕ} (hs : 2 ≤ s) {a ω θ : ℝ} (ha : 0 < a)
    (hω : 0 < ω) (h : a ^ 2 * (1 + ω) ^ (2 * s - 2) ≤ 1) (hθ0 : 0 ≤ θ)
    (hθ : (2 * s - 1 : ℝ) * θ ^ 2 ≤ 1) :
    Derives (∅ : System (ι → Ω)) (2 * s) 0
      ((1 + (2 * (a * (1 + ω⁻¹) * θ)) ^ (2 * s)) ^ Fintype.card ι + 1)
      (∑ S : Finset ι, C ((a * (1 + ω⁻¹) * θ) ^ (2 * s * S.card)) *
          P.expect (fun z ↦ P.derivSq S z ^ s) -
        P.expect (fun x : ι → Ω ↦ P.noise (a * θ) x ^ (2 * s))) := by
  obtain ⟨h0, h1⟩ := FinProb.rate_bounds_of_hypercontractive hs ha hω h hθ0 hθ
  have hβ : 0 ≤ a * (1 + ω⁻¹) * θ := by positivity
  refine Derives.of_isSumSq _ (P.isSumSq_hypercontractive hs ha hω h hθ0 hθ) ?_ ?_
  · refine (totalDegree_sub_le_of_le (totalDegree_finsetSum_le fun S _ ↦
      (totalDegree_C_mul_le _ _).trans (P.totalDegree_expect_le fun z ↦ ?_))
      (P.totalDegree_expect_le fun x ↦ ?_)).trans_eq (max_self _)
    · exact (totalDegree_pow_le_of_le s (P.totalDegree_derivSq_le S z)).trans_eq (mul_comm _ _)
    · exact (totalDegree_pow_le_of_le (2 * s) (P.totalDegree_noise_le _ x)).trans_eq (mul_one _)
  · refine coeffNorm1_sub_le_of_le ?_ (P.coeffNorm1_expect_le fun x ↦
      (coeffNorm1_pow_le_of_le (P.coeffNorm1_noise_le h0 h1 x) _).trans_eq (one_pow _))
    rw [← Product.sum_pow_card (ι := ι) ((2 * (a * (1 + ω⁻¹) * θ)) ^ (2 * s))]
    refine (coeffNorm1_sum_le _ _).trans (sum_le_sum fun S _ ↦ ?_)
    rw [coeffNorm1_C_mul, abs_of_nonneg (pow_nonneg hβ _), ← FinProb.pow_mul_four_pow]
    exact mul_le_mul_of_nonneg_left (P.coeffNorm1_expect_le fun z ↦
      coeffNorm1_pow_le_of_le (P.coeffNorm1_derivSq_le S z) s) (pow_nonneg hβ _)

end Derives

end SoS
