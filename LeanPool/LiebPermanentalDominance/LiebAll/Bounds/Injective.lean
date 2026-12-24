/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Bounds.Expansion
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # A signed sum over injective path labels -/

public section

namespace Lieb.Phase
open Finset
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N b : ℕ} {ζ : ℂ}

open scoped Classical in
theorem filter_path_terms (hζ : IsPrimitiveRoot ζ N) (hodd : Odd N)
    (y : ι → ℝ) (hy : ∀ i, 0 < y i) (k : Fin b → ℕ) (hk : (∑ l, k l) + 2 < N)
    (A : Fin b → ι → ℂ) (D : Matrix ι ι ℂ) (p q : Fin b → ι) :
    (∑ f : ι → Fin N, weight N y (grid ζ f) *
      (outer A y (grid ζ f) p * (∏ l, path (scale D y) (grid ζ f) (k l) (p l) (q l)) *
        outer (fun l i => conj (A l i)) y (grid ζ f) q)) =
    ∑ u : ∀ l, Fin (k l) → ι, if Function.Injective (labels p q u)
      then pathTerm A D p q u else 0 := by
  by_cases h : Function.Injective p ∧ Function.Injective q
  · simp_rw [path_expand D y hy _ A h.1 h.2, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    simp_rw [mul_left_comm _ (pathTerm A D p q u), ← mul_sum,
      filter_slots hζ hodd y hy hk h.1 h.2]
    split <;> simp
  · have he (u : ∀ l, Fin (k l) → ι) : ¬ Function.Injective (labels p q u) := by
      intro hi
      apply h
      exact ⟨fun x x' hx => Sum.inl.inj (Sum.inl.inj
        (hi (a₁ := .inl (.inl x)) (a₂ := .inl (.inl x')) hx)),
        fun x x' hx => Sum.inr.inj (Sum.inl.inj
          (hi (a₁ := .inl (.inr x)) (a₂ := .inl (.inr x')) hx))⟩
    rcases not_and_or.mp h with h|h <;> simp [outer, h, he]

open scoped Classical in
/-- The path expansion summand indexed by one assignment to the endpoint and interior slots. -/
@[expose] noncomputable def slotTerm (k : Fin b → ℕ) (A : Fin b → ι → ℂ)
    (D : Matrix ι ι ℂ) (f : Slots k → ι) :=
  pathTerm A D (fun i => f (.inl (.inl i))) (fun i => f (.inl (.inr i)))
    (fun l t => f (.inr ⟨l,t⟩) : ∀ l, Fin (k l) → ι)

open scoped Classical in
/-- Packages separate endpoint and interior labelings as a single slot labeling. -/
def slotEquiv (k : Fin b → ℕ) :
    (Fin b → ι) × (Fin b → ι) × (∀ l, Fin (k l) → ι) ≃ (Slots k → ι) where
  toFun x := labels x.1 x.2.1 x.2.2
  invFun f := (fun i => f (.inl (.inl i)), fun i => f (.inl (.inr i)), fun l t => f (.inr ⟨l,t⟩))
  left_inv _ := rfl
  right_inv f := by funext x; rcases x with (i|i)|⟨l,t⟩ <;> rfl

open scoped Classical in
theorem sum_embeddings {α R : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid R]
    (g : (α → ι) → R) :
    ∑ f : α ↪ ι, g f = ∑ f : α → ι, if Function.Injective f then g f else 0 := by
  let e : (α ↪ ι) ≃ {f : α → ι // Function.Injective f} :=
    ⟨fun f => ⟨f, f.injective⟩, fun f => ⟨f.val, f.property⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← Fintype.sum_subtype_add_sum_subtype (Function.Injective (α := α) (β := ι))]
  simp only [Subtype.property, ite_true]
  rw [Fintype.sum_equiv e (fun f => g f) (fun f => g f.val) (fun _ => rfl)]
  exact (congrArg (_ + ·) (sum_eq_zero (fun i _ => ite_eq_right i.property))
    |>.trans (add_zero _)).symm


open scoped Classical in
/-- After fixing the short cycles and a pivot in each long cycle, all
remaining vertices range injectively over the allowed labels. -/
theorem slot_bound (y : ι → ℝ) (hy : ∀ i, 0 < y i)
    (A : Fin b → ι → ℂ) {D : Matrix ι ι ℂ} {M : ℝ}
    (hC : Bounded (scale D y) (M / 2)) (hm : 0 ≤ M) (k : Fin b → ℕ) :
    ‖∑ f : Slots k ↪ ι, slotTerm k A D f‖ ≤
    (∏ i, (retention (y i))⁻¹) * M^(∑ l, (k l + 1)) * outerSum A y := by
  let N := 2 * ((∑ l, k l) + 1) + 1
  have hodd : Odd N := ⟨_,rfl⟩
  have hk : (∑ l, k l) + 2 < N := by unfold N; omega
  have hζ := Complex.isPrimitiveRoot_exp N (by omega)
  refine le_trans (le_of_eq ?_) (average_paths hζ hodd (by omega) y hy A hC hm k)
  congr 1
  rw [sum_embeddings (slotTerm k A D), ← (slotEquiv k).sum_comp, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, mul_sum]
  conv_rhs =>
    rw [sum_comm]
    enter [2,p]
    rw [sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  exact (filter_path_terms hζ hodd y hy k hk A D p q).symm

end Lieb.Phase
