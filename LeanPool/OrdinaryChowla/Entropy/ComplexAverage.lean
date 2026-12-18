/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Entropy.RowMean
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Analysis.Complex.Basic

/-! # Complex averages and the normalized block pairing -/

@[expose] public section
noncomputable section
open Finset
open scoped ComplexConjugate

namespace Chowla.Entropy.Row

section Average

variable {I J : Type*} [Fintype I] [Fintype J]
  {w u v : I → ℝ} {f g : I → ℂ} {A : ℝ}

/-- A finite complex integral with real weights. -/
def cav (w : I → ℝ) (f : I → ℂ) : ℂ := ∑ i, (w i : ℂ) * f i

lemma cav_congr (h : ∀ i, f i = g i) : cav w f = cav w g := congrArg (cav w) (funext h)

lemma cav_const (hw : ∑ i, w i = 1) (c : ℂ) : cav w (fun _ => c) = c := by
  rw [cav, ← sum_mul, ← Complex.ofReal_sum, hw, Complex.ofReal_one, one_mul]

lemma cav_ofReal (w f : I → ℝ) : cav w (fun i => (f i : ℂ)) = (avg w f : ℂ) := by
  simp only [avg, cav, Complex.ofReal_sum, Complex.ofReal_mul]

lemma cav_add (w : I → ℝ) (f g : I → ℂ) : cav w (fun i => f i + g i) = cav w f + cav w g := by
  simp only [cav, mul_add, sum_add_distrib]

lemma cav_sub (w : I → ℝ) (f g : I → ℂ) : cav w (fun i => f i - g i) = cav w f - cav w g := by
  simp only [cav, mul_sub, sum_sub_distrib]

lemma cav_mul (w : I → ℝ) (f : I → ℂ) (c : ℂ) : cav w (fun i => f i * c) = cav w f * c := by
  simp only [cav, sum_mul, mul_assoc]

lemma mul_cav (w : I → ℝ) (f : I → ℂ) (c : ℂ) : cav w (fun i => c * f i) = c * cav w f := by
  unfold cav
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma conj_cav (w : I → ℝ) (f : I → ℂ) : conj (cav w f) = cav w (fun i => conj (f i)) := by
  simp only [cav, map_sum, map_mul, Complex.conj_ofReal]

lemma cav_swap (w : I → ℝ) (p : J → ℝ) (F : I → J → ℂ) :
    cav w (fun i => cav p (F i)) = cav p (fun j => cav w (fun i => F i j)) := by
  simp only [cav, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma cav_productLaw (w : I → ℝ) (p : J → ℝ) (F : I × J → ℂ) :
    cav (productLaw w p) F = cav w (fun i => cav p (fun j => F (i, j))) := by
  unfold cav
  rw [Fintype.sum_prod_type]
  simp only [productLaw, Complex.ofReal_mul, mul_assoc, mul_sum]

lemma cav_prob [DecidableEq J] {R : Type*} [DecidableEq R] {G : I → R} {A : I → J}
    {F : I → J → ℂ} (hw : ∀ i, 0 ≤ w i) (hF : ∀ i j, G i = G j → F i = F j) :
    cav w (fun i => cav (prob w G A i) (F i)) = cav w (fun i => F i (A i)) := by
  apply Complex.ext
  · simpa only [avg, cav, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] using
      (avg_prob (G := G) (A := A) (F := fun i j => (F i j).re) hw
        (fun i j h => by rw [hF i j h]))
  · simpa only [avg, cav, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero] using
      (avg_prob (G := G) (A := A) (F := fun i j => (F i j).im) hw
        (fun i j h => by rw [hF i j h]))

lemma norm_cav_le_avg (hw : ∀ i, 0 ≤ w i) (f : I → ℂ) :
    ‖cav w f‖ ≤ avg w (fun i => ‖f i‖) := by
  refine (norm_sum_le _ _).trans_eq ?_
  exact sum_congr rfl fun i _ => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i)]

lemma norm_cav_le (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hf : ∀ i, ‖f i‖ ≤ A) :
    ‖cav w f‖ ≤ A := (norm_cav_le_avg hw f).trans (avg_le hw hw1 hf)

lemma norm_cav_change (u v : I → ℝ) (f : I → ℂ) :
    ‖cav u f - cav v f‖ ≤ ∑ i, |u i - v i| * ‖f i‖ := by
  unfold cav
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans_eq ?_
  exact sum_congr rfl fun i _ => by
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]

lemma norm_cav_change_le (u v : I → ℝ) (hf : ∀ i, ‖f i‖ ≤ A) :
    ‖cav u f - cav v f‖ ≤ A * ∑ i, |u i - v i| := by
  refine (norm_cav_change u v f).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hf i) (abs_nonneg _)

lemma norm_cav_change_weighted (u v : I → ℝ) {K : I → ℝ} (hf : ∀ i, ‖f i‖ ≤ A * K i) :
    ‖cav u f - cav v f‖ ≤ A * weightedDiff K u v := by
  refine (norm_cav_change u v f).trans ?_
  rw [weightedDiff, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc, mul_comm (A * _)]
  exact mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)

end Average

section Block

variable {N : ℕ} {I J : Type*} [Fintype I] [Fintype J]

/-- Uniform normalized complex pairing, linear in the first word. -/
def pair (f g : Fin N → ℂ) : ℂ := cav (uniformLaw _) fun x => f x * conj (g x)

/-- Squared normalized block norm. -/
def energy (f : Fin N → ℂ) : ℝ := avg (uniformLaw _) fun x => ‖f x‖ ^ 2

lemma pair_self (f : Fin N → ℂ) : pair f f = (energy f : ℂ) := by
  unfold pair energy
  rw [← cav_ofReal]
  exact cav_congr fun x => by rw [Complex.mul_conj', Complex.ofReal_pow]

lemma pair_sub (f g h : Fin N → ℂ) : pair (f - g) h = pair f h - pair g h := by
  simp only [pair, Pi.sub_apply, sub_mul, cav_sub]

lemma pair_cav_left (w : I → ℝ) (F : I → Fin N → ℂ) (g : Fin N → ℂ) :
    pair (fun x => cav w (fun i => F i x)) g = cav w (fun i => pair (F i) g) := by
  unfold pair
  simp_rw [← cav_mul]
  rw [cav_swap]

lemma pair_cav_right (f : Fin N → ℂ) (w : I → ℝ) (G : I → Fin N → ℂ) :
    pair f (fun x => cav w (fun i => G i x)) = cav w (fun i => pair f (G i)) := by
  unfold pair
  simp_rw [conj_cav, ← mul_cav]
  rw [cav_swap]

lemma pair_productLaw (w : I → ℝ) (p : J → ℝ) (F : I → Fin N → ℂ) (G : J → Fin N → ℂ) :
    cav (productLaw w p) (fun z => pair (F z.1) (G z.2)) =
      pair (fun x => cav w (fun i => F i x)) (fun x => cav p (fun j => G j x)) := by
  rw [cav_productLaw, pair_cav_left]
  exact cav_congr fun i => (pair_cav_right (F i) p G).symm

lemma norm_pair_le (f g : Fin N → ℂ) :
    ‖pair f g‖ ≤ avg (uniformLaw _) (fun x => ‖f x‖ * ‖g x‖) := by
  refine (norm_cav_le_avg uniformLaw_nonneg _).trans_eq ?_
  exact avg_congr fun i => by rw [norm_mul, Complex.norm_conj]

lemma norm_pair_le_mul (hN : 0 < N) {f g : Fin N → ℂ} {A B : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ A) (hg : ∀ x, ‖g x‖ ≤ B) : ‖pair f g‖ ≤ A * B := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  refine (norm_pair_le _ _).trans (avg_le uniformLaw_nonneg (sum_uniformLaw _) fun x => ?_)
  exact mul_le_mul (hf x) (hg x) (norm_nonneg _) ((norm_nonneg _).trans (hf x))

end Block
end Chowla.Entropy.Row
