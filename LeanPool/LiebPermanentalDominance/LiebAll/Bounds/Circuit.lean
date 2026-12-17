/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Bounds.Separate
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Circuit
import Mathlib.Algebra.BigOperators.Fin

/-! # Cutting oriented cycles at their pivots -/

public section

namespace Lieb.Phase
open Finset LiebAll.Cycles
open scoped ComplexConjugate

variable {a b : ℕ} {k : Fin b → ℕ} {ι : Type*}

open scoped Classical in
/-- The fixed circuit positions for both endpoints of each short edge and the first endpoint of
each long path. -/
abbrev Fixed (a b : ℕ) := (Fin a × Bool) ⊕ Fin b

open scoped Classical in
/-- Places the fixed positions and free slots in their corresponding circuit positions. -/
@[expose] def arrange (a : ℕ) (k : Fin b → ℕ) : Fixed a b ⊕ Slots k → Circuit a k
  | .inl (.inl x) => .inl x
  | .inl (.inr l) => .inr ⟨l,0⟩
  | .inr (.inl (.inl l)) => .inr ⟨l,(0 : Fin (k l + 1)).succ.castSucc⟩
  | .inr (.inl (.inr l)) => .inr ⟨l,Fin.last _⟩
  | .inr (.inr ⟨l,t⟩) => .inr ⟨l,t.succ.succ.castSucc⟩

open scoped Classical in
theorem arrange_surjective (a : ℕ) (k : Fin b → ℕ) : Function.Surjective (arrange a k) := by
  rintro (x|⟨l,t⟩)
  · exact ⟨.inl (.inl x),rfl⟩
  induction t using Fin.lastCases with
  | last => exact ⟨.inr (.inl (.inr l)),rfl⟩
  | cast t =>
    induction t using Fin.cases with
    | zero => exact ⟨.inl (.inr l),rfl⟩
    | succ t =>
      induction t using Fin.cases with
      | zero => exact ⟨.inr (.inl (.inl l)),rfl⟩
      | succ t => exact ⟨.inr (.inr ⟨l,t⟩),rfl⟩

open scoped Classical in
/-- The bijection assembling the fixed and free circuit positions. -/
noncomputable def arrangeEquiv (a : ℕ) (k : Fin b → ℕ) : Fixed a b ⊕ Slots k ≃ Circuit a k :=
  Equiv.ofBijective (arrange a k) <| (Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨arrange_surjective a k, by
      simp only [Fixed, Slots, Circuit, Fintype.card_sum, Fintype.card_prod,
        Fintype.card_sigma, Fintype.card_fin, sum_add_distrib, sum_const,
        card_univ, smul_eq_mul]
      omega⟩

open scoped Classical in
theorem cycle_chain (D : Matrix ι ι ℂ) {m : ℕ} (v : Fin (m + 3) → ι) :
    (∏ i, D (v i) (v (i+1))) =
    D (v 0) (v ((0 : Fin (m+1)).succ.castSucc)) *
    chain D (v ((0 : Fin (m+1)).succ.castSucc)) (v (Fin.last _))
      (fun t : Fin m => v t.succ.succ.castSucc) * D (v (Fin.last _)) (v 0) := by
  rw [Fin.prod_univ_castSucc, Fin.last_add_one, Fin.prod_univ_succ]
  simp only [Fin.coeSucc_eq_succ]
  congr 2
  unfold chain
  refine prod_congr rfl fun i _ => ?_
  congr 1
  · induction i using Fin.cases <;> rfl
  · induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; rfl
    | cast t => rw [Fin.snoc_castSucc]; rfl

open scoped Classical in
/-- The product of both directed weights on each fixed short edge. -/
@[expose] noncomputable def shortTerm (D : Matrix ι ι ℂ) (f : Fixed a b ↪ ι) :=
  ∏ i, D (f (.inl (i,false))) (f (.inl (i,true))) *
    D (f (.inl (i,true))) (f (.inl (i,false)))

open scoped Classical in
/-- The weight from the fixed first vertex of a long path to a vertex in the free set. -/
@[expose] noncomputable def pivot (D : Matrix ι ι ℂ) (f : Fixed a b ↪ ι)
    (l : Fin b) (j : Rest f) := D (f (.inr l)) j

open scoped Classical in
/-- The submatrix on vertices outside the fixed circuit positions. -/
@[expose] noncomputable def restrict (D : Matrix ι ι ℂ) (f : Fixed a b ↪ ι) :=
  D.submatrix (fun i : Rest f => i.val) (fun i : Rest f => i.val)

open scoped Classical in
theorem split_term (D : Matrix ι ι ℂ) (hd : ∀ i j, D i j = conj (D j i))
    (f : Fixed a b ↪ ι) (g : Slots k ↪ Rest f)
    (v : Circuit a k ↪ ι) (hv : ∀ i, v (arrange a k i) = combine f g i) :
    (∏ i, D (v i) (v (circuitPerm a k i))) =
    shortTerm D f * slotTerm k (pivot D f) (restrict D f) g := by
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_sigma]
  congr 1
  · refine prod_congr rfl fun i _ => ?_
    rw [Fintype.prod_bool]
    have h (t : Bool) : v (.inl (i,t)) = f (.inl (i,t)) := hv (.inl (.inl (i,t)))
    simp only [circuitPerm_inl, h, Bool.not_true, Bool.not_false]
    rw [mul_comm]
  · unfold slotTerm pathTerm
    refine prod_congr rfl fun l _ => ?_
    simp only [circuitPerm_inr, cycle_chain D (fun t => v (.inr ⟨l,t⟩))]
    have h0 : v (.inr ⟨l,0⟩) = f (.inr l) := hv (.inl (.inr l))
    have hp : v (.inr ⟨l,(0 : Fin (k l+1)).succ.castSucc⟩) =
        (g (.inl (.inl l))).val := hv (.inr (.inl (.inl l)))
    have hq : v (.inr ⟨l,Fin.last _⟩) = (g (.inl (.inr l))).val := hv (.inr (.inl (.inr l)))
    have hu (t : Fin (k l)) : v (.inr ⟨l,t.succ.succ.castSucc⟩) =
        (g (.inr ⟨l,t⟩)).val := hv (.inr (.inr ⟨l,t⟩))
    simp only [h0, hp, hq, hu, pivot, ← hd]
    congr 1
    congr 1
    unfold chain
    refine prod_congr rfl fun t _ => ?_
    simp only [restrict, Matrix.submatrix_apply]
    congr 1
    · induction t using Fin.cases <;> rfl
    · induction t using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]


variable [Fintype ι] [DecidableEq ι]

open scoped Classical in
theorem sum_circuit (D : Matrix ι ι ℂ) (hd : ∀ i j, D i j = conj (D j i))
    (a : ℕ) (k : Fin b → ℕ) :
    (∑ v : Circuit a k ↪ ι, ∏ i, D (v i) (v (circuitPerm a k i))) =
    ∑ f : Fixed a b ↪ ι, shortTerm D f *
      ∑ g : Slots k ↪ Rest f, slotTerm k (pivot D f) (restrict D f) g := by
  let e := arrangeEquiv a k
  let r := (e.embeddingCongr (Equiv.refl ι)).symm.trans parts
  rw [← r.symm.sum_comp, Fintype.sum_sigma]
  refine sum_congr rfl fun f _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun g _ => split_term D hd f g _ fun i => ?_
  change combine f g (e.symm (e i)) = _
  rw [e.symm_apply_apply]

end Lieb.Phase
