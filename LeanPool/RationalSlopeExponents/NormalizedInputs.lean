/-
Copyright (c) 2026 Eric Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Li
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.RationalSlopeExponents.SamplingInequality

/-! Normalization from a finite set of projective rational directions.
The auxiliary list contains only the directions other than 0, 1 and infinity. -/

@[expose] public section

noncomputable section
open Finset
namespace Slopes.Projections
open Information Total

variable {S : Finset Dir} {k : ℕ} {s : ℚ}

open Classical in
/-- Enumerate the finite input slopes other than zero and one. -/
def extra (S : Finset Dir) : List ℚ := (((eraseNone S).erase 0).erase 1).toList

open Classical in
theorem directions (hinf : none ∈ S) (h₀ : some 0 ∈ S) (h₁ : some 1 ∈ S)
    (hc : S.card = k + 3) :
    (extra S).Nodup ∧ (extra S).length = k ∧
    (∀ r, r ∈ extra S ↔ some r ∈ S ∧ r ≠ 0 ∧ r ≠ 1) ∧ dirs (extra S) = S := by
  have hz : (0 : ℚ) ∈ eraseNone S := mem_eraseNone.mpr h₀
  have ho : (1 : ℚ) ∈ (eraseNone S).erase 0 :=
    mem_erase.mpr ⟨one_ne_zero, mem_eraseNone.mpr h₁⟩
  have he (r : ℚ) : r ∈ extra S ↔ some r ∈ S ∧ r ≠ 0 ∧ r ≠ 1 := by
    simp only [extra, mem_toList, mem_erase, mem_eraseNone]
    exact ⟨fun h ↦ ⟨h.2.2, h.2.1, h.1⟩, fun h ↦ ⟨h.2.2, h.2.1, h.1⟩⟩
  refine ⟨nodup_toList _, ?_, he, ?_⟩
  · unfold extra
    rw [← List.toFinset_card_of_nodup (nodup_toList _), toList_toFinset,
      card_erase_of_mem ho, card_erase_of_mem hz, card_eraseNone_of_mem hinf, hc]
    omega
  · ext r
    cases r with
    | none => exact iff_of_true (mem_insert_self ..) hinf
    | some r =>
      rw [mem_dirs, he]
      constructor
      · rintro (rfl | rfl|h)
        · exact h₀
        · exact h₁
        · exact h.1
      · intro hr
        by_cases z : r = 0
        · exact Or.inl z
        by_cases o : r = 1
        · exact Or.inr (Or.inl o)
        exact Or.inr (Or.inr ⟨hr, z, o⟩)

open Classical in
/-- The cardinality exponent bound expressed using an arbitrary finite set of directions. -/
def CardOn (S : Finset Dir) (s : ℚ) (σ : ℝ) :=
  0 ≤ σ ∧ ∃ h : S.Nonempty, ∀ A : Points, A.Nonempty →
    ((A.image (π (some s))).card : ℝ) ≤
      ((S.sup' h (fun r ↦ (A.image (π r)).card) : ℕ) : ℝ) ^ σ

open Classical in
/-- The entropy exponent bound expressed using an arbitrary finite set of directions. -/
def EntropyOn (S : Finset Dir) (s : ℚ) (σ : ℝ) :=
  0 ≤ σ ∧ ∃ h : S.Nonempty, ∀ P : Law, P.H (some s) ≤ σ * S.sup' h P.H

open Classical in
theorem set_cardinality (R : List ℚ) (s : ℚ) (σ : ℝ) :
    CardOn (dirs R) s σ ↔ Cardinality R s σ := by
  exact ⟨fun h ↦ ⟨h.1, h.2.choose_spec⟩,
      fun h ↦ ⟨h.1, has_dirs R, h.2⟩⟩

open Classical in
theorem set_entropy (R : List ℚ) (s : ℚ) (σ : ℝ) :
    EntropyOn (dirs R) s σ ↔ Entropic R s σ := by
  exact ⟨fun h ↦ ⟨h.1, h.2.choose_spec⟩,
      fun h ↦ ⟨h.1, has_dirs R, h.2⟩⟩

open Classical in
/-- The finite input set formulation, using the paper's k and the
actual maximum over S. This stronger version allows the output to be an input. -/
theorem finite_inputs (S : Finset Dir) (s : ℚ)
    (hinf : none ∈ S) (h₀ : some 0 ∈ S) (h₁ : some 1 ∈ S) (hc : S.card = k + 3) :
    ∃ D σ, LeastComplexity (extra S) s D ∧
      IsLeast {a | CardOn S s a} σ ∧ IsLeast {a | EntropyOn S s a} σ ∧
      1 / (360000 * ((k : ℝ) + 1) ^ 2 * ((Nat.log 2 (4 * k + 2) : ℝ) + 3) * D) ≤ 2 - σ ∧
      2 - σ ≤ 6 * (3 * (k : ℝ) + 1) * Real.log 2 / D := by
  obtain ⟨_, hl, _, hd⟩ := directions hinf h₀ h₁ hc
  obtain ⟨D, hm⟩ := least_exists (extra S) s
  have h := projection_bounds hl hm
  have hc' : CardOn S s = Cardinality (extra S) s := by
    funext a
    have t := set_cardinality (extra S) s a
    rw [hd] at t
    exact propext t
  have he' : EntropyOn S s = Entropic (extra S) s := by
    funext a
    have t := set_entropy (extra S) s a
    rw [hd] at t
    exact propext t
  rw [hc', he']
  exact ⟨D, SD (extra S) s, hm, h⟩

end Slopes.Projections
