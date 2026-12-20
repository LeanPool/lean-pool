/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.Basic

/-! # Outer Weights -/

@[expose] public section

open Finset
open scoped BigOperators

noncomputable section
namespace Fdf

open scoped Classical in
private def replaceWeight {V : Type} (w : V → ℤ) (a : V) (t : ℤ) : V → ℤ :=
  fun v => if v = a then t else w v

open scoped Classical in
private theorem affineEndpoint {V : Type} (S : Finset V) (D : ℤ) (hD : 0 < D)
    (F : (V → ℤ) → ℤ)
    (haff : ∀ a ∈ S, ∀ w : V → ℤ,
      D * F w =
        (D - w a) * F (replaceWeight w a 0) + w a * F (replaceWeight w a D))
    (hend : ∀ w : V → ℤ, (∀ a ∈ S, w a = 0 ∨ w a = D) → 0 ≤ F w)
    (w : V → ℤ) (hw : ∀ a ∈ S, 0 ≤ w a ∧ w a ≤ D) : 0 ≤ F w := by
  classical
  suffices ∀ R : Finset V, R ⊆ S → ∀ u : V → ℤ,
      (∀ a ∈ S, 0 ≤ u a ∧ u a ≤ D) →
      (∀ a ∈ S, a ∉ R → u a = 0 ∨ u a = D) → 0 ≤ F u by
    exact this S Subset.rfl w hw (fun a ha hna => (hna ha).elim)
  intro R
  induction R using Finset.induction_on with
  | empty =>
    intro _ u _ hu
    exact hend u (fun a ha => hu a ha (Finset.notMem_empty a))
  | @insert a R haR ih =>
    intro hRS u hu hends
    have haS : a ∈ S := hRS (Finset.mem_insert_self _ _)
    have hsub : R ⊆ S := fun v hv => hRS (Finset.mem_insert_of_mem hv)
    have hrep (s : ℤ) (hs : s = 0 ∨ s = D) : 0 ≤ F (replaceWeight u a s) := by
      apply ih hsub
      · intro b hb
        by_cases hba : b = a
        · simp only [replaceWeight, hba, ite_true]
          rcases hs with rfl | rfl <;> omega
        · simpa [replaceWeight, hba] using hu b hb
      · intro b hb hbr
        by_cases hba : b = a
        · simpa [replaceWeight, hba] using hs
        · have hn : b ∉ insert a R := by
            simp [Finset.mem_insert, hba, hbr]
          simpa [replaceWeight, hba] using hends b hb hn
    have hprod : 0 ≤ D * F u := by
      rw [haff a haS u]
      exact add_nonneg
        (mul_nonneg (sub_nonneg.mpr (hu a haS).2) (hrep 0 (Or.inl rfl)))
        (mul_nonneg (hu a haS).1 (hrep D (Or.inr rfl)))
    by_contra! h
    exact (not_lt_of_ge hprod) (mul_neg_of_pos_of_neg hD h)

open scoped Classical in
/-- The sum of weighted exterior point contributions and products of weights along pairs. -/
def outerWeighted {V : Type} (S : Finset V) (D : ℤ) (c : V → ℤ)
    (B : V → V → ℤ) (w : V → ℤ) : ℤ :=
  D * (∑ i ∈ S, w i * c i) + ∑ i ∈ S, ∑ j ∈ S, w i * w j * B i j

open scoped Classical in
theorem outerWeighted_nonneg {V : Type} (S : Finset V) (D : ℤ) (hD : 0 < D)
    (c : V → ℤ) (B : V → V → ℤ) (hdiag : ∀ i, B i i = 0)
    (hU : ∀ U : Finset V, U ⊆ S →
      0 ≤ (∑ i ∈ U, c i) + ∑ i ∈ U, ∑ j ∈ U, B i j)
    (w : V → ℤ) (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ D) :
    0 ≤ outerWeighted S D c B w := by
  classical
  apply affineEndpoint S D hD (outerWeighted S D c B) _ _ w hw
  · intro a _ u
    let u0 := replaceWeight u a 0
    let uD := replaceWeight u a D
    have h1 : D * (∑ i ∈ S, u i * c i) =
        (D - u a) * (∑ i ∈ S, u0 i * c i) + u a * (∑ i ∈ S, uD i * c i) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i = a
      · subst i
        simp [u0, uD, replaceWeight]; ring
      · simp [u0, uD, replaceWeight, h]; ring
    have h2 : D * (∑ i ∈ S, ∑ j ∈ S, u i * u j * B i j) =
        (D - u a) * (∑ i ∈ S, ∑ j ∈ S, u0 i * u0 j * B i j) +
          u a * (∑ i ∈ S, ∑ j ∈ S, uD i * uD j * B i j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hi : i = a <;> by_cases hj : j = a
      · subst i
        subst j
        simp [hdiag]
      all_goals simp [u0, uD, replaceWeight, hi, hj]; ring
    calc
      D * outerWeighted S D c B u =
        D * (D * (∑ i ∈ S, u i * c i)) + D * (∑ i ∈ S, ∑ j ∈ S, u i * u j * B i j) := by
          unfold outerWeighted
          ring
      _ = _ := by
        rw [h1, h2]
        dsimp [outerWeighted, u0, uD]
        ring
  · intro u hu
    let U := S.filter (fun i => u i = D)
    have hsub : U ⊆ S := Finset.filter_subset _ _
    have hu' (i : V) (hi : i ∈ S) : u i = if u i = D then D else 0 := by
      rcases hu i hi with hh | hh
      · have hne : u i ≠ D := by omega
        simp [hh]
      · simp [hh]
    have h1 : (∑ i ∈ S, u i * c i) = D * ∑ i ∈ U, c i := by
      rw [Finset.mul_sum]
      dsimp [U]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases he : u i = D
      · simp [he]
      · have hz : u i = 0 := (hu i hi).resolve_right he
        simp [hz, (ne_of_gt hD).symm]
    have h2 : (∑ i ∈ S, ∑ j ∈ S, u i * u j * B i j) =
        D ^ 2 * (∑ i ∈ U, ∑ j ∈ U, B i j) := by
      rw [Finset.mul_sum]
      dsimp [U]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases heq : u i = D
      · rw [ite_eq_left heq, Finset.mul_sum, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hjD : u j = D
        · simp [heq, hjD, pow_two]
        · have hz : u j = 0 := (hu j hj).resolve_right hjD
          simp [heq, hz, (ne_of_gt hD).symm]
      · have hz : u i = 0 := (hu i hi).resolve_right heq
        simp [hz, (ne_of_gt hD).symm]
    rw [outerWeighted, h1, h2]
    have hh := mul_nonneg (sq_nonneg D) (hU U hsub)
    nlinarith only [hh]

end Fdf
