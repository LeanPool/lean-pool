/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Entropy.Deficit

/-! # Information bounds with large overlap weights

For short intervals the normalized intersection of two prime rows can be
large. Keeping its first moment in Cauchy–Schwarz saves a square root of
the pointwise cap. The scalar estimate used for Pinsker already gives this
weighted comparison, so no separate Hellinger integral is needed.
-/

@[expose] public section
noncomputable section
open Finset

namespace Chowla.Entropy

section Cauchy

variable {I : Type*} [Fintype I] {w a b c : I → ℝ}

/-- Weighted Cauchy–Schwarz with no condition on terms of zero weight. -/
lemma weighted_sq_le (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 < w i → 0 ≤ a i)
    (hb : ∀ i, 0 < w i → 0 ≤ b i)
    (hc : ∀ i, 0 < w i → (c i) ^ 2 ≤ a i * b i) :
    (∑ i, w i * c i) ^ 2 ≤ (∑ i, w i * a i) * ∑ i, w i * b i := by
  have h {f : I → ℝ} (hf : ∀ i, 0 < w i → 0 ≤ f i) (i : I) : 0 ≤ w i * f i := by
    rcases (hw i).eq_or_lt with hi | hi
    · simp [← hi]
    exact mul_nonneg hi.le (hf i hi)
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _ => h ha i) (fun i _ => h hb i) ?_
  intro i _
  rcases (hw i).eq_or_lt with hi | hi
  · simp [← hi]
  rw [mul_pow, mul_mul_mul_comm (w i) (a i), ← sq]
  exact mul_le_mul_of_nonneg_left (hc i hi) (sq_nonneg _)

lemma sq_mean_le_mean_sq (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (c : I → ℝ) :
    (∑ i, w i * c i) ^ 2 ≤ ∑ i, w i * (c i) ^ 2 := by
  simpa only [mul_one, hw1, one_mul] using
    (weighted_sq_le (a := fun _ => 1) (b := fun i => (c i) ^ 2) (c := c)
      hw (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun _ _ => by simp))

/-- Unhalved ℓ¹ discrepancy of two laws tested with nonnegative weights. -/
def weightedDiff (K u v : I → ℝ) : ℝ := ∑ i, K i * |u i - v i|

/-- First moment of the same weights under the sum of the two laws. -/
def weightedMass (K u v : I → ℝ) : ℝ := ∑ i, K i * (u i + v i)

lemma weightedMass_nonneg {K u v : I → ℝ} (hK : ∀ i, 0 ≤ K i)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) : 0 ≤ weightedMass K u v :=
  sum_nonneg fun i _ => mul_nonneg (hK i) (add_nonneg (hu i) (hv i))

/-- The weighted overlap comparison of Appendix A.4, with arbitrary support
restriction encoded by setting the weight equal to zero off that support. -/
lemma weighted_pinsker {K u v : I → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hK : ∀ i, 0 ≤ K i) (hKL : ∀ i, K i ≤ L)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hu1 : ∑ i, u i = 1) (hv1 : ∑ i, v i = 1)
    (hs : ∀ i, 0 < u i → 0 < v i) :
    (weightedDiff K u v) ^ 2 ≤ weightedMass K u v * (2 * L * kl u v) := by
  rw [← sum_klTerm_eq_kl hu1 hv1, mul_sum]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _ => mul_nonneg (hK i) (add_nonneg (hu i) (hv i)))
    (fun i _ => mul_nonneg (mul_nonneg (by norm_num) hL)
      (klTerm_nonneg (hu i) (hv i) (hs i))) ?_
  intro i _
  have h1 : 2 / 3 * (u i + 2 * v i) ≤ 2 * (u i + v i) := by
    linarith [hu i, hv i]
  have h2 := (sq_sub_le_klTerm (hu i) (hv i) (hs i)).trans
    (mul_le_mul_of_nonneg_right h1 (klTerm_nonneg (hu i) (hv i) (hs i)))
  rw [mul_pow, sq_abs]
  calc
    _ ≤ (K i * L) * (2 * (u i + v i) * klTerm (u i) (v i)) :=
      mul_le_mul (by rw [sq]; exact mul_le_mul_of_nonneg_left (hKL i) (hK i))
        h2 (sq_nonneg _) (mul_nonneg (hK i) hL)
    _ = _ := by ring

end Cauchy

section Conditional

variable {Ω R M N : Type*} [Fintype Ω] [DecidableEq R]
  [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]
  {p : Ω → ℝ} {G : Ω → R} {A : Ω → M} {B : Ω → N}
  {K : Ω → M × N → ℝ} {L : ℝ}

/-- Average discrepancy between a conditional joint law and the product of
its two conditional marginals, allowing the test to depend on the sample. -/
def pairDiff (p : Ω → ℝ) (G : Ω → R) (A : Ω → M) (B : Ω → N) (K : Ω → M × N → ℝ) : ℝ :=
  ∑ x, p x * weightedDiff (K x) (prob p G (joint A B) x)
    (productLaw (prob p G A x) (prob p G B x))

/-- First-moment term accompanying the conditional discrepancy. -/
def pairMass (p : Ω → ℝ) (G : Ω → R) (A : Ω → M) (B : Ω → N) (K : Ω → M × N → ℝ) : ℝ :=
  ∑ x, p x * weightedMass (K x) (prob p G (joint A B) x)
    (productLaw (prob p G A x) (prob p G B x))

lemma pairMass_nonneg (hp : ∀ x, 0 ≤ p x) (hK : ∀ x m, 0 ≤ K x m) :
    0 ≤ pairMass p G A B K := by
  exact sum_nonneg fun x _ => mul_nonneg (hp x)
    (weightedMass_nonneg (hK x) (prob_nonneg hp x)
      (fun m => mul_nonneg (prob_nonneg hp x m.1) (prob_nonneg hp x m.2)))

lemma pairDiff_sq_le (hp : ∀ x, 0 ≤ p x) (hL : 0 ≤ L)
    (hK : ∀ x m, 0 ≤ K x m) (hKL : ∀ x m, K x m ≤ L) :
    (pairDiff p G A B K) ^ 2 ≤ pairMass p G A B K * (2 * L * cmi p G A B) := by
  unfold pairDiff pairMass
  rw [cmi_eq_sum_kl hp, mul_sum (a := 2 * L)]
  simp_rw [mul_left_comm (2 * L) (p _)]
  refine weighted_sq_le hp (fun x _ => weightedMass_nonneg (hK x) (prob_nonneg hp x)
    (fun m => mul_nonneg (prob_nonneg hp x m.1) (prob_nonneg hp x m.2))) ?_ ?_
  · intro x hx
    exact mul_nonneg (mul_nonneg (by norm_num) hL)
      (kl_nonneg (prob_nonneg hp x)
        (fun m => mul_nonneg (prob_nonneg hp x m.1) (prob_nonneg hp x m.2))
        (sum_prob_eq_one hp hx) (sum_productLaw (sum_prob_eq_one hp hx) (sum_prob_eq_one hp hx))
        (prob_joint_support hp))
  · intro x hx
    exact weighted_pinsker hL (hK x) (hKL x) (prob_nonneg hp x)
      (fun m => mul_nonneg (prob_nonneg hp x m.1) (prob_nonneg hp x m.2))
      (sum_prob_eq_one hp hx) (sum_productLaw (sum_prob_eq_one hp hx) (sum_prob_eq_one hp hx))
      (prob_joint_support hp)

end Conditional

section Rows

variable {Ω R I : Type*} [Fintype Ω] [DecidableEq R] [Fintype I]
  {M : I → Type*} [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
  {p : Ω → ℝ} {G : Ω → R} {Y : ∀ i, Ω → M i} {w : I → ℝ} {θ D L : ℝ}
  {K : ∀ i j, Ω → M i × M j → ℝ}

/-- Simultaneous weighted comparison of all pairs for one minimizing label.
In applications take the diagonal weights to be zero. -/
lemma IsMinLabel.overlap_bound (hG : IsMinLabel p Y w θ G)
    (hp : ∀ x, 0 ≤ p x) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hθ : 0 ≤ θ) (hY : ∀ i, entropy p (Y i) ≤ D) (hL : 0 ≤ L)
    (hK : ∀ i j x m, 0 ≤ K i j x m) (hKL : ∀ i j x m, K i j x m ≤ L) :
    (∑ j, w j * ∑ i, w i * pairDiff p G (Y i) (Y j) (K i j)) ^ 2 ≤
      (∑ j, w j * ∑ i, w i * pairMass p G (Y i) (Y j) (K i j)) * (2 * L * (θ * D)) := by
  have hm (j : I) : 0 ≤ ∑ i, w i * pairMass p G (Y i) (Y j) (K i j) :=
    sum_nonneg fun i _ => mul_nonneg (hw i) (pairMass_nonneg hp (hK i j))
  have hc (i j : I) : 0 ≤ 2 * L * cmi p G (Y i) (Y j) :=
    mul_nonneg (mul_nonneg (by norm_num) hL) (cmi_nonneg hp)
  refine le_trans (b := (∑ j, w j * ∑ i, w i * pairMass p G (Y i) (Y j) (K i j)) *
    ∑ j, w j * ∑ i, w i * (2 * L * cmi p G (Y i) (Y j))) ?_ ?_
  · refine weighted_sq_le hw (fun j _ => hm j) (fun j _ => sum_nonneg fun i _ => mul_nonneg (hw i)
      (hc i j)) ?_
    intro j _
    exact weighted_sq_le hw (fun i _ => pairMass_nonneg hp (hK i j)) (fun i _ => hc i j)
      fun i _ => pairDiff_sq_le hp hL (hK i j) (hKL i j)
  · refine mul_le_mul_of_nonneg_left ?_
      (sum_nonneg fun j _ => mul_nonneg (hw j) (hm j))
    have h := mul_le_mul_of_nonneg_left (hG.pair_bound hp hw hw1 hθ hY)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hL)
    simp_rw [mul_sum, mul_left_comm (2 * L) (w _)] at h
    simpa only [mul_sum] using h

end Rows
end Chowla.Entropy
