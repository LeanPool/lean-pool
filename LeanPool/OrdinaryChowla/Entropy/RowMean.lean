/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Entropy.Uniformize

/-! # Weighted finite expectations for the row estimates -/

@[expose] public section
noncomputable section
open Finset

namespace Chowla.Entropy.Row

variable {I J : Type*} [Fintype I] [Fintype J]
  {w : I → ℝ} {p : J → ℝ} {f g : I → ℝ}

/-- A finite integral. Its weights need not be normalized. -/
def avg (w f : I → ℝ) : ℝ := ∑ i, w i * f i

lemma avg_mono (hw : ∀ i, 0 ≤ w i) (h : ∀ i, f i ≤ g i) : avg w f ≤ avg w g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

lemma avg_nonneg (hw : ∀ i, 0 ≤ w i) (h : ∀ i, 0 ≤ f i) : 0 ≤ avg w f :=
  sum_nonneg fun i _ => mul_nonneg (hw i) (h i)

lemma avg_congr (h : ∀ i, f i = g i) : avg w f = avg w g := congrArg (avg w) (funext h)

lemma avg_const (hw : ∑ i, w i = 1) (c : ℝ) : avg w (fun _ => c) = c := by
  rw [avg, ← sum_mul, hw, one_mul]

lemma avg_le (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {c : ℝ} (h : ∀ i, f i ≤ c) :
    avg w f ≤ c := (avg_mono hw (g := fun _ => c) h).trans_eq (avg_const hw1 _)

lemma avg_add (w f g : I → ℝ) : avg w (fun i => f i + g i) = avg w f + avg w g := by
  simp only [avg, mul_add, sum_add_distrib]

lemma avg_mul (w f : I → ℝ) (c : ℝ) : avg w (fun i => f i * c) = avg w f * c := by
  simp only [avg, sum_mul, mul_assoc]

lemma mul_avg (w f : I → ℝ) (c : ℝ) : avg w (fun i => c * f i) = c * avg w f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma avg_swap (w : I → ℝ) (p : J → ℝ) (F : I → J → ℝ) :
    avg w (fun i => avg p (F i)) = avg p (fun j => avg w (fun i => F i j)) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma avg_swap_weight (w : I → ℝ) (p f : J → ℝ) (F : I → J → ℝ) :
    avg w (fun i => avg p (fun j => F i j * f j)) =
      avg p (fun j => avg w (fun i => F i j) * f j) := by
  rw [avg_swap]
  simp only [avg_mul]

lemma avg_productLaw (w : I → ℝ) (p : J → ℝ) (F : I × J → ℝ) :
    avg (productLaw w p) F = avg w (fun i => avg p (fun j => F (i, j))) := by
  unfold avg
  rw [Fintype.sum_prod_type]
  simp only [productLaw, mul_assoc, mul_sum]

lemma avg_atom [DecidableEq J] (w : I → ℝ) (b : I → J) (f : J → ℝ) :
    avg (atom w b) f = avg w (fun i => f (b i)) := sum_atom_mul w b f

lemma avg_replaceLaw [DecidableEq I] [DecidableEq J] {b : I → J} {d : J → I}
    (hd : ∀ t, b (d t) = t) (w : I → ℝ) (p f : J → ℝ) :
    avg (replaceLaw w b d p) (fun i => f (b i)) = avg p f := by
  rw [← avg_atom, atom_replaceLaw hd]

lemma avg_prob [DecidableEq J] {R : Type*} [DecidableEq R] {G : I → R} {A : I → J}
    {F : I → J → ℝ} (hw : ∀ i, 0 ≤ w i) (hF : ∀ i j, G i = G j → F i = F j) :
    avg w (fun i => avg (prob w G A i) (F i)) = avg w (fun i => F i (A i)) :=
  (sum_mul_prob hw hF).symm

lemma avg_avg_sq_le (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hp : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (F : I → J → ℝ) :
    (avg w (fun i => avg p (F i))) ^ 2 ≤ avg w (fun i => avg p (fun j => F i j ^ 2)) :=
  (sq_mean_le_mean_sq hw hw1 _).trans (avg_mono hw fun _ => sq_mean_le_mean_sq hp hp1 _)

lemma avg_avg_mul_le (hw : ∀ i, 0 ≤ w i) (hp : ∀ j, 0 ≤ p j)
    (F H : I → J → ℝ) :
    (avg w (fun i => avg p (fun j => F i j * H i j))) ^ 2 ≤
      avg w (fun i => avg p (fun j => F i j ^ 2)) *
      avg w (fun i => avg p (fun j => H i j ^ 2)) := by
  refine weighted_sq_le hw (fun i _ => avg_nonneg hp fun _ => sq_nonneg _)
    (fun i _ => avg_nonneg hp fun _ => sq_nonneg _) ?_
  exact fun i _ => weighted_sq_le hp (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _)
    (fun _ _ => (mul_pow ..).le)

end Chowla.Entropy.Row
