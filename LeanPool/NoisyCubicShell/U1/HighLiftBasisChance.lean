/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.ValuationResidueSpan
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Fintype.BigOperators

/-! # High Lift Basis Chance -/

@[expose] public section

namespace U1.Chi
open Finset
noncomputable section

variable {I F V : Type*} [Fintype I] [DecidableEq I] [Field F] [AddCommGroup V] [Module F V]

omit [DecidableEq I] in
/-- Independent directions leave at most one assignment of their scalar coefficients
after the nonbasis coefficients are fixed. -/
theorem independent_completion_unique (b : Finset I) (v : I → V)
    (hBasis : LinearIndependent F (fun i : ↥b => v i.val)) (x y : I → F)
    (hOutside : ∀ i ∉ b, x i = y i) (hSum : ∑ i, x i • v i = ∑ i, y i • v i) : x = y := by
  classical
  have hn : ∑ i : I, (x i - y i) • v i = 0 := by
    simp only [sub_smul, sum_sub_distrib, hSum, sub_self]
  have hh : ∑ i ∈ b, (x i - y i) • v i = 0 :=
    by
    rw [← hn]
    apply sum_subset (subset_univ b)
    intro i _ hi
    rw [hOutside i hi, sub_self, zero_smul]
  have hh' : ∑ i : ↥b, (x i.val - y i.val) • v i.val = 0 := by
    exact (sum_coe_sort b (fun i => (x i - y i) • v i)).trans hh
  have hRel := (linearIndependent_iff'.mp hBasis) univ (fun i => x i.val - y i.val) hh'
  funext i
  by_cases hi : i ∈ b
  · exact sub_eq_zero.mp (hRel ⟨i, hi⟩ (mem_univ _))
  · exact hOutside i hi

/-- The exact finite high-lift assignment space after the entire low profile is revealed. -/
abbrev LiftSpace (A : I → Finset F) :=
  ∀ i, ↥(A i)

/-- Admitted high-lift assignments whose field sum is the target. -/
def liftSolutions (A : I → Finset F) (v : I → V) (h : V) : Finset (LiftSpace A) := by
  classical exact univ.filter (fun x => (∑ i, (x i : F) • v i) = h)

theorem liftSolutions_card_le_complement (A : I → Finset F) (v : I → V) (h : V) (b : Finset I)
    (hBasis : LinearIndependent F (fun i : ↥b => v i.val)) :
    (liftSolutions A v h).card ≤ ∏ i ∈ bᶜ, (A i).card := by
  classical
  let S := liftSolutions A v h
  let f : ↥S → (∀ i : ↥bᶜ, ↥(A i.val)) := fun x i => x.val i.val
  have hInj : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    have hx := (mem_filter.mp x.property).2
    have hy := (mem_filter.mp y.property).2
    have he : (fun i => (x.val i : F)) = (fun i => (y.val i : F)) :=
      independent_completion_unique b v hBasis _ _
        (fun i hi => congrArg Subtype.val (congrFun e ⟨i, mem_compl.mpr hi⟩))
        (hx.trans hy.symm)
    funext i
    exact Subtype.ext (congrFun he i)
  have hc := Fintype.card_le_of_injective f hInj
  rw [Fintype.card_coe, Fintype.card_pi] at hc
  rw [← Finset.prod_coe_sort]
  simpa only [S, Fintype.card_coe] using hc

omit [Field F] in
theorem liftSpace_card (A : I → Finset F) (b : Finset I) :
    Fintype.card (LiftSpace A) = (∏ i ∈ b, (A i).card) * (∏ i ∈ bᶜ, (A i).card) :=
  by
  rw [prod_mul_prod_compl]
  simp [LiftSpace, Fintype.card_pi]

/-- Exact conditional upper bound P^rank for a revealed low profile. Each high coordinate
here is uniform on its genuine scalar fiber and all high coordinates are independent. -/
theorem liftSolutions_fraction_le_basis (A : I → Finset F) (v : I → V) (h : V)
    (b : Finset I) (hBasis : LinearIndependent F (fun i : ↥b => v i.val))
    (hA : ∀ i, (A i).Nonempty)
    (P : ℝ) (_hP : 0 ≤ P) (hAtom : ∀ i ∈ b, (1:ℝ)/((A i).card:ℝ) ≤ P) :
    ((liftSolutions A v h).card:ℝ)/(Fintype.card (LiftSpace A):ℝ) ≤ P^b.card := by
  classical
  let m : ℝ := ∏ i ∈ b, ((A i).card:ℝ)
  let a : ℝ := ∏ i ∈ bᶜ, ((A i).card:ℝ)
  have hp : ∀ i, 0 < ((A i).card:ℝ) := fun i => by exact_mod_cast card_pos.mpr (hA i)
  have hm : 0 < m := prod_pos fun i _ => hp i
  have ha : 0 < a := prod_pos fun i _ => hp i
  have hc : (Fintype.card (LiftSpace A):ℝ) = m*a := by
    rw [liftSpace_card A b,Nat.cast_mul,Nat.cast_prod,Nat.cast_prod]
  have hB : ((liftSolutions A v h).card:ℝ) ≤ a := by
    have hh := liftSolutions_card_le_complement A v h b hBasis
    dsimp [a]
    rw [← Nat.cast_prod]
    exact_mod_cast hh
  rw [hc]
  calc
    _ ≤ a/(m*a) := div_le_div_of_nonneg_right hB (mul_nonneg hm.le ha.le)
    _ = m⁻¹ := by field_simp
    _ = ∏ i ∈ b, (1:ℝ)/((A i).card:ℝ) := by
      simp [m,prod_inv_distrib,one_div]
    _ ≤ ∏ _i ∈ b, P := prod_le_prod₀ (fun _ _ => by positivity) hAtom
    _ = _ := prod_const P

end
end U1.Chi
