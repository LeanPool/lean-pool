/-
Copyright (c) 2026 Eric Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Li
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Finset.Sum
public import Mathlib.Tactic.Abel
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-! # Growth of signed triples

The Ruzsa triangle and Plünnecke–Petridis inequalities from Mathlib
provide the bounds used in the minimum-growth subset construction. -/

@[expose] public section

section

open Finset
open scoped Pointwise
noncomputable section
namespace Dilates
variable {V : Type} [AddCommGroup V]

open Classical in
/-- The pointwise sum of two finite subsets of an additive commutative group. -/
def plus (A B : Finset V) : Finset V := image₂ (· + ·) A B
open Classical in
/-- The pointwise difference of two finite subsets of an additive commutative group. -/
def minus (A B : Finset V) : Finset V := image₂ (· - ·) A B

open Classical in
theorem triangle (U W X : Finset V) :
    (minus U W).card * X.card ≤ (plus X U).card * (plus X W).card := by
  change (U - W).card * X.card ≤ (X + U).card * (X + W).card
  simpa only [add_comm U X, add_comm W X] using
    Finset.ruzsa_triangle_inequality_sub_add_add U X W

open Classical in
theorem min_growth {X A : Finset V} {k : ℝ}
    (he : ((plus X A).card : ℝ) = k * X.card)
    (hm : ∀ Y ⊆ X, k * Y.card ≤ ((plus Y A).card : ℝ)) (C : Finset V) :
    ((plus (plus X A) C).card : ℝ) ≤ k * (plus X C).card := by
  by_cases hX : X.Nonempty
  · have hx : 0 < (X.card : ℝ) := by exact_mod_cast hX.card_pos
    have hmin : ∀ Y ⊆ X, (X + A).card * Y.card ≤ (Y + A).card * X.card := by
      intro Y hY
      have hmul := mul_le_mul_of_nonneg_right (hm Y hY) hx.le
      rw [mul_right_comm k, ← he] at hmul
      exact_mod_cast hmul
    have h := Finset.pluennecke_petridis_inequality_add C hmin
    rw [add_comm C X, add_right_comm X C A] at h
    have hr : ((plus (plus X A) C).card : ℝ) * X.card ≤
        ((plus X A).card : ℝ) * (plus X C).card := by exact_mod_cast h
    rw [he, mul_right_comm k] at hr
    exact le_of_mul_le_mul_right hr hx
  · rw [Finset.not_nonempty_iff_eq_empty.mp hX]
    simp [plus]

open Classical in
/-- A bound on either the doubling or the difference-set growth of A. -/
def Doubles (A : Finset V) (K : ℝ) : Prop :=
  ((plus A A).card : ℝ) ≤ K * A.card ∨ ((minus A A).card : ℝ) ≤ K * A.card

open Classical in
theorem small_witness {A : Finset V} (ha : A.Nonempty) {K : ℝ} (h : Doubles A K) :
    ∃ X : Finset V, X.Nonempty ∧ X.card ≤ A.card ∧
      ((plus X A).card : ℝ) ≤ K * X.card ∧ ((plus X (plus A A)).card : ℝ) ≤ K ^ 2 * X.card := by
  have h₀ : ∃ B : Finset V, B.card = A.card ∧ ((plus B A).card : ℝ) ≤ K * B.card := by
    rcases h with h|h
    · exact ⟨A, rfl, h⟩
    · let B := A.image (fun x ↦ -x)
      have hb : B.card = A.card := card_image_of_injective _ neg_injective
      have hi : plus B A ⊆ minus A A := by
        intro z hz
        obtain ⟨b, hb, a, ha, rfl⟩ := mem_image₂.mp hz
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hb
        exact mem_image₂.mpr ⟨a, ha, u, hu, by abel⟩
      exact ⟨B, hb, by rw [hb]; exact le_trans (Nat.cast_le.mpr (card_le_card hi)) h⟩
  obtain ⟨B, hB, h₀⟩ := h₀
  let S := B.powerset.filter Finset.Nonempty
  have hb : B.Nonempty := card_pos.mp (hB.symm ▸ card_pos.mpr ha)
  have hbs : B ∈ S := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hb⟩
  let ratio := fun X : Finset V ↦ ((plus X A).card : ℝ) / X.card
  obtain ⟨X, hx, hmin⟩ := exists_min_image S ratio ⟨B, hbs⟩
  obtain ⟨hxb, hx⟩ := mem_filter.mp hx
  have sub : X ⊆ B := mem_powerset.mp hxb
  have hx' : 0 < (X.card : ℝ) := by exact_mod_cast card_pos.mpr hx
  have hb' : 0 < (B.card : ℝ) := by exact_mod_cast card_pos.mpr hb
  have hk := (hmin _ hbs).trans ((div_le_iff₀ hb').mpr h₀)
  have he : ((plus X A).card : ℝ) = ratio X * X.card := (div_mul_cancel₀ _ hx'.ne').symm
  have hm : ∀ Y ⊆ X, ratio X * Y.card ≤ ((plus Y A).card : ℝ) := by
    intro Y hy
    rcases eq_empty_or_nonempty Y with rfl | hne
    · simp
    · exact (le_div_iff₀ (by exact_mod_cast card_pos.mpr hne : 0 < (Y.card : ℝ))).mp
        (hmin Y (mem_filter.mpr ⟨mem_powerset.mpr (hy.trans sub), hne⟩))
  have h₁ : ((plus X A).card : ℝ) ≤ K * X.card := (div_le_iff₀ hx').mp hk
  refine ⟨X, hx, (card_le_card sub).trans_eq hB, h₁, ?_⟩
  have eq : plus (plus X A) A = plus X (plus A A) := image₂_assoc add_assoc
  rw [← eq, sq, mul_assoc]
  calc
    _ ≤ ratio X * (plus X A).card := min_growth he hm A
    _ ≤ K * (plus X A).card := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (le_trans (div_nonneg (Nat.cast_nonneg _) hx'.le) hk)

open Classical in
theorem triple {A : Finset V} (ha : A.Nonempty) {K : ℝ} (h : Doubles A K)
    (hk : 1 ≤ K) :
    ((minus A (plus A A)).card : ℝ) ≤ K ^ 3 * A.card ∧
    ((minus (plus A A) A).card : ℝ) ≤ K ^ 3 * A.card := by
  obtain ⟨X, hx, hc, h₁, h₂⟩ := small_witness ha h
  have hx' : 0 < (X.card : ℝ) := by exact_mod_cast card_pos.mpr hx
  have hk' : 0 ≤ K := by linarith
  have h₃ : ((plus X A).card : ℝ) * (plus X (plus A A)).card ≤ K ^ 3 * A.card * X.card := by
    calc
      _ ≤ K * X.card * (K ^ 2 * X.card) := mul_le_mul h₁ h₂ (by positivity) (by positivity)
      _ = K ^ 3 * X.card * X.card := by ring
      _ ≤ _ := by gcongr
  constructor
  · apply le_of_mul_le_mul_right _ hx'
    exact le_trans (by exact_mod_cast triangle A (plus A A) X) h₃
  · apply le_of_mul_le_mul_right _ hx'
    rw [mul_comm ((plus X A).card : ℝ)] at h₃
    exact le_trans (by exact_mod_cast triangle (plus A A) A X) h₃

end Dilates
end
end
