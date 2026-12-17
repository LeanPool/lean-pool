/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Bounds.Edges
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Relabel
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The signed cycle bound with the matching factor

The diagonal may change freely before taking the operator norm.
All averaging is finite, including for retention one.
-/

public section

namespace Lieb.Phase
open Finset Matching LiebAll.Cycles
open scoped ComplexConjugate

variable {a b n : ℕ} {D : Matrix (Fin n) (Fin n) ℂ} {M : ℝ}

open scoped Classical in
/-- The squared mass of a directed matrix entry weighted by the retention factors of its endpoints. -/
@[expose] noncomputable def edgeMass (D : Matrix (Fin n) (Fin n) ℂ) (y : Fin n → ℝ)
    (e : Fin n × Fin n) := retention (y e.1) * retention (y e.2) * ‖D e.1 e.2‖^2

open scoped Classical in
/-- The retention-weighted off-diagonal Frobenius mass. -/
@[expose] noncomputable def frobSq (D : Matrix (Fin n) (Fin n) ℂ) (y : Fin n → ℝ) :=
  ∑ e ∈ edges n, edgeMass D y e

open scoped Classical in
/-- The logarithmic cost of the product of coordinate retention factors. -/
@[expose] noncomputable def cost (y : Fin n → ℝ) := -∑ i, Real.log (retention (y i))

open scoped Classical in
theorem exp_cost (y : Fin n → ℝ) (hy : ∀ i, 0 < y i) :
    Real.exp (cost y) = (∏ i, retention (y i))⁻¹ := by
  rw [cost, Real.exp_neg, Real.exp_sum]
  simp_rw [fun i => Real.exp_log (retention_pos (hy i))]

open scoped Classical in
theorem edge_split (hd : ∀ i j, D i j = conj (D j i)) (y : Fin n → ℝ)
    (f : Fixed a b ↪ Fin n) (g : Fin b ↪ Rest f) :
    edgeProduct (edgeMass D y) (combine f g) =
      (∏ i, retention (y (f i))) * ‖shortTerm D f‖ *
        ∏ l, retention (y (g l)) * ‖pivot D f l (g l)‖^2 := by
  have hh (i j : Fin n) : ‖D j i‖ = ‖D i j‖ := by rw [hd j i, Complex.norm_conj]
  have hs : ‖shortTerm D f‖ =
      ∏ i, ‖D (f (.inl (i,false))) (f (.inl (i,true)))‖^2 := by
    rw [shortTerm, norm_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [norm_mul, hh _ (f (.inl (i,true))), sq]
  rw [hs, Fintype.prod_sum_type, Fintype.prod_prod_type]
  have hl (i : Fixed a b) : combine f g (.inl i) = f i := rfl
  have hr (i : Fin b) : combine f g (.inr i) = (g i).val := rfl
  simp only [Fintype.prod_bool, edgeProduct, edgeMass, hl, hr, pivot, prod_mul_distrib]
  ring

open scoped Classical in
theorem edge_sum (hd : ∀ i j, D i j = conj (D j i)) (y : Fin n → ℝ)
    (f : Fixed a b ↪ Fin n) :
    (∑ g : Fin b ↪ Rest f, edgeProduct (edgeMass D y) (combine f g)) =
      (∏ i, retention (y (f i))) * ‖shortTerm D f‖ *
        outerSum (pivot D f) (fun i => y i.val) := by
  simp_rw [edge_split hd, ← mul_sum]
  unfold outerSum
  rw [sum_embeddings (fun g : Fin b → Rest f =>
    ∏ l, retention (y (g l)) * ‖pivot D f l (g l)‖^2)]

open scoped Classical in
private theorem cancel_mass (a b c d e : ℝ) (ha : 0 < a) :
    c * (b⁻¹ * d * e) = (a * b)⁻¹ * d * (a * c * e) := by
  rw [mul_inv]
  field_simp

open scoped Classical in
theorem Bounded.scale_rest (y : Fin n → ℝ) (f : Fixed a b ↪ Fin n)
    (hC : Bounded (scale D y) (M / 2)) :
    Bounded (scale (restrict D f) (fun i => y i.val)) (M/2) := by
  have he : scale (restrict D f) (fun i => y i.val) = restrict (scale D y) f := by
    ext i j : 1
    rfl
  rw [he]
  exact hC.rest f

open scoped Classical in
theorem fixed_bound (hd : ∀ i j, D i j = conj (D j i)) (y : Fin n → ℝ) (hy : ∀ i, 0 < y i)
    (hC : Bounded (scale D y) (M / 2)) (hm : 0 ≤ M) (k : Fin b → ℕ) (f : Fixed a b ↪ Fin n) :
    ‖shortTerm D f * ∑ g : Slots k ↪ Rest f, slotTerm k (pivot D f) (restrict D f) g‖ ≤
      Real.exp (cost y) * M^(∑ l, (k l+1)) *
        ∑ g : Fin b ↪ Rest f, edgeProduct (edgeMass D y) (combine f g) := by
  rw [norm_mul, edge_sum hd, exp_cost y hy, prod_rest f]
  have ht := hC.scale_rest y f
  refine (mul_le_mul_of_nonneg_left (slot_bound (fun i : Rest f => y i.val) (fun i => hy i.val)
    (pivot D f) ht hm k) (norm_nonneg _)).trans_eq ?_
  have hp : 0 < ∏ i, retention (y (f i)) := prod_pos fun _ _ => retention_pos (hy _)
  rw [prod_inv_distrib]
  exact cancel_mass _ _ _ _ _ hp



open scoped Classical in
theorem signed_diagonal (hd : ∀ i j, D i j = conj (D j i)) (y : Fin n → ℝ) (hy : ∀ i, 0 < y i)
    (hC : Bounded (scale D y) (M / 2)) (hm : 0 ≤ M) :
    SignedHypothesis D (cost y) (frobSq D y) M (saving n) := by
  apply signedHypothesis_of_circuits
  intro a b k _ hsize
  have hlen : (∑ i, (k i + 3)) = (∑ i, k i) + b*3 := by
    simp [sum_add_distrib]
  have hb : a+b ≤ n/2 := by omega
  have he : 2*a + (∑ i, (k i+3)) - 2*(a+b) = ∑ i, (k i+1) := by
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  rw [sum_circuit D hd, he]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun f _ => fixed_bound hd y hy hC hm k f).trans ?_)
  rw [← mul_sum]
  have hw : ∀ e, 0 ≤ edgeMass D y e := fun e =>
    mul_nonneg (mul_nonneg (retention_pos (hy _)).le (retention_pos (hy _)).le) (sq_nonneg _)
  have h := edges_bound hb (edgeMass D y) hw
  rw [← (parts (α := Fixed a b) (β := Fin b) (ι := Fin n)).symm.sum_comp,
    Fintype.sum_sigma] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  unfold frobSq
  ring

open scoped Classical in
/-- A diagonal change is invisible on every derangement. -/
theorem signed {A : Matrix (Fin n) (Fin n) ℂ}
    (he : ∀ i j, i ≠ j → D i j = A i j)
    (hd : ∀ i j, D i j = conj (D j i)) (y : Fin n → ℝ) (hy : ∀ i, 0 < y i)
    (hC : Bounded (scale D y) (M / 2)) (hm : 0 ≤ M) :
    SignedHypothesis A (cost y) (frobSq A y) M (saving n) := by
  have hf : frobSq D y = frobSq A y := by
    unfold frobSq
    refine sum_congr rfl fun e h => ?_
    rw [edgeMass, edgeMass, he _ _ (mem_filter.mp h).2]
  rw [← hf]
  intro l hl hn π hp
  refine le_trans (le_of_eq ?_) (signed_diagonal hd y hy hC hm l hl hn π hp)
  congr 1
  exact sum_congr rfl fun f _ => prod_congr rfl fun i _ =>
    (he _ _ (f.injective.ne (hp i).symm)).symm

end Lieb.Phase
