/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Tactic.Ring

/-! # Row Filter

Support for the physical clock synchronization theorem. -/

@[expose] public section
namespace C179
open Matrix
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
/-- Select the pivot contribution on the given rows and the full sum elsewhere. -/
def filterRows (E P : Matrix I I K) (s : Finset I) : Matrix I I K :=
  fun r c => if r ∈ s then P r c else E r c + P r c
/-- The background need not be a disjoint-cell matrix. Only its invariance
under the selected row's automorphism is used. -/
theorem nonsingular_from_filters (E P : Matrix I I K) (hP : P.det ≠ 0)
    (actions : ∀ i : I, ∃ σ : K ≃+* K, ∃ w : K, w ≠ 0 ∧
      (∀ r c, σ (E r c) = E r c) ∧
      (∀ r c, r ≠ i → σ (P r c) = P r c) ∧
      (∀ c, σ (P i c) + σ.symm (P i c) - 2 * P i c = w * P i c)) :
    (E + P).det ≠ 0 := by
  intro h0
  have allzero (s : Finset I) : (filterRows E P s).det = 0 := by
    induction s using Finset.induction_on with
    | empty => have eq : filterRows E P ∅ = E+P := by ext r c; simp [filterRows]
               exact eq.symm ▸ h0
    | insert i s hi ih =>
      obtain ⟨σ,w,hw,fixE,fixP,symP⟩ := actions i
      let A := filterRows E P s
      have hA : A.det = 0 := ih
      have fix (r c) (hr : r ≠ i) : σ (A r c) = A r c := by
        dsimp [A,filterRows];split <;> simp [fixE,fixP r c hr]
      have detMap (ρ : K ≃+* K) (f : ∀ r c, r ≠ i → ρ (A r c) = A r c) :
          (A.updateRow i (fun c => ρ (A i c))).det = 0 := by
        have eq : A.map ρ = A.updateRow i (fun c => ρ (A i c)) := by
          ext r c
          by_cases h : r=i
          · subst r; simp
          · simp [h,f r c h]
        rw [←eq]; exact (ρ.map_det A).symm.trans (by rw [hA,map_zero])
      have d₁ := detMap σ fix
      have d₂ := detMap σ.symm (fun r c hr => σ.injective (by simp [fix r c hr]))
      have row : w • P i = (fun c => σ (A i c)) + (fun c => σ.symm (A i c)) + (-2:K) • A i := by
        funext c
        have invE : σ.symm (E i c) = E i c := σ.injective (by simp [fixE])
        simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,A,filterRows,ite_eq_right_iff.mpr (fun h
          => (hi h).elim),map_add,fixE,invE]
        linear_combination -(symP c)
      have sumzero : w * (A.updateRow i (P i)).det = 0 := by
        rw [←det_updateRow_smul,row,det_updateRow_add,det_updateRow_add,det_updateRow_smul,
          updateRow_eq_self,d₁,d₂,hA]; ring
      have eq : A.updateRow i (P i) = filterRows E P (insert i s) := by
        ext r c
        by_cases h : r=i
        · subst r;simp [filterRows]
        · simp [filterRows,A,h]
      rw [←eq];exact (mul_eq_zero.mp sumzero).resolve_left hw
  have eq : filterRows E P Finset.univ = P := by ext; simp [filterRows]
  exact hP (eq ▸ allzero Finset.univ)
end C179
