/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Set.Card
import LeanPool.FPPFluctuations.Lattice.IntSparseCount.Binomial
import LeanPool.FPPFluctuations.Lattice.IntSparseCount.Dividers
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Hom.PowersetCard

/-! Counting short lists of visits in the proof of the lattice sparse lemma. -/

public section

open scoped BigOperators

namespace FPPLattice

/-- Total variation of a finite integer path, including the first displacement. -/
@[expose] def intVariation {k : ℕ} (a : Fin (k + 1) → ℤ) : ℕ :=
  ∑ j : Fin k, (a j.succ - a j.castSucc).natAbs

/-- Lists with strictly increasing times and position variation at most `D` from zero. -/
@[expose] def intVisitLists (k l D : ℕ) :
    Set ((Fin l → Fin k) × (Fin l → ℤ)) :=
  {p | StrictMono p.1 ∧ ∃ a : Fin (l + 1) → ℤ, a 0 = 0 ∧
    (∀ i : Fin l, a i.succ = p.2 i) ∧ intVariation a ≤ D}

private def intSparse_differences {l : ℕ} (b : Fin l → ℤ) (i : Fin l) : ℤ :=
  Fin.cons (α := fun _ ↦ ℤ) 0 b i.succ - Fin.cons (α := fun _ ↦ ℤ) 0 b i.castSucc

private theorem intSparse_differences_injective (l : ℕ) :
    Function.Injective (intSparse_differences (l := l)) := by
  intro b c h
  have heq (j : Fin (l + 1)) : Fin.cons (α := fun _ ↦ ℤ) 0 b j = Fin.cons (α := fun _ ↦ ℤ) 0 c j :=
    by
    refine Fin.inductionOn j rfl (fun i hi ↦ ?_)
    have hd := congrFun h i
    unfold intSparse_differences at hd
    rw [hi] at hd
    exact sub_left_inj.mp hd
  funext i
  simpa only [Fin.cons_succ] using heq i.succ

private theorem intSparse_sum_natAbs_le {k l D : ℕ} (p : intVisitLists k l D) :
    (∑ i, (intSparse_differences p.val.2 i).natAbs) ≤ D := by
  obtain ⟨_, a, ha₀, ha, hvar⟩ := p.prop
  have heq : Fin.cons (α := fun _ ↦ ℤ) 0 p.val.2 = a := by
    funext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · exact (Fin.cons_zero (α := fun _ ↦ ℤ) _ _).trans ha₀.symm
    · exact (Fin.cons_succ (α := fun _ ↦ ℤ) _ _ _).trans (ha i).symm
  unfold intSparse_differences
  rw [heq]
  exact hvar

private theorem intSparse_eq_of_sign_natAbs {x y : ℤ}
    (hs : decide (x < 0) = decide (y < 0)) (hm : x.natAbs = y.natAbs) : x = y := by
  have hsign : x < 0 ↔ y < 0 := by
    rw [← decide_eq_true_eq (p := x < 0), ← decide_eq_true_eq (p := y < 0), hs]
  by_cases hx : x < 0
  · rw [Int.eq_neg_natAbs_of_nonpos hx.le, Int.eq_neg_natAbs_of_nonpos (hsign.mp hx).le, hm]
  · rw [Int.eq_natAbs_of_nonneg (le_of_not_gt hx),
      Int.eq_natAbs_of_nonneg (le_of_not_gt (mt hsign.mpr hx)), hm]

private noncomputable def intSparse_visitCode {k l D : ℕ} (p : intVisitLists k l D) :
    (Set.powersetCard (Fin k) l × (Fin l → Bool)) × Set.powersetCard (Fin (D + l)) l :=
  ((Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono p.val.1 p.prop.1),
      fun i ↦ decide (intSparse_differences p.val.2 i < 0)),
    Set.powersetCard.ofFinEmbEquiv
      (intSparseDividers ⟨fun i ↦ (intSparse_differences p.val.2 i).natAbs,
        intSparse_sum_natAbs_le p⟩))

private theorem intSparse_visitCode_injective (k l D : ℕ) :
    Function.Injective (intSparse_visitCode (k := k) (l := l) (D := D)) := by
  intro p q hpq
  have ht := Set.powersetCard.ofFinEmbEquiv.injective (congrArg (fun c ↦ c.1.1) hpq)
  have hs := congrArg (fun c ↦ c.1.2) hpq
  have hm := intSparse_dividers_injective l D
    (Set.powersetCard.ofFinEmbEquiv.injective (congrArg (fun c ↦ c.2) hpq))
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun f : Fin l ↪o Fin k ↦ (f : Fin l → Fin k)) ht
  · apply intSparse_differences_injective l
    funext i
    exact intSparse_eq_of_sign_natAbs (congrFun hs i)
      (congrArg (fun a : {a : Fin l → ℕ // (∑ j, a j) ≤ D} ↦ a.val i) hm)

theorem int_visitLists_encard_le (k l D : ℕ) (_hl : 0 < l) (_hk : k ≤ D) :
    (intVisitLists k l D).encard ≤
      ((Nat.choose k l * 2 ^ l * Nat.choose (D + l) l : ℕ) : ℕ∞) := by
  rw [← ENat.card_coe_set_eq]
  refine (ENat.card_le_card_of_injective (intSparse_visitCode_injective k l D)).trans_eq ?_
  rw [ENat.card_eq_coe_fintype_card, ← Nat.card_eq_fintype_card,
    Nat.card_prod, Nat.card_prod, Nat.card_fun, Set.powersetCard.card, Set.powersetCard.card]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_bool]

theorem int_visitLists_encard_le_rpow (k l D : ℕ) (hl : 0 < l) (hlk : l ≤ k) (hk : k ≤ D) :
    ((intVisitLists k l D).encard.toNat : ℝ) ≤
      (32 * (D : ℝ) / l) ^ (2 * l) := by
  have h := int_visitLists_encard_le k l D hl hk
  have hfin := Set.finite_of_encard_le_coe h
  rw [hfin.encard_eq_coe, ENat.natCast_le_natCast] at h
  exact (Nat.cast_le.mpr h).trans (intSparse_choose_product_le k l D hl hlk hk)

end FPPLattice
