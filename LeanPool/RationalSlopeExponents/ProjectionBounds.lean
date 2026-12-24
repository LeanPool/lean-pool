/-
Copyright (c) 2026 Eric Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Li
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.RationalSlopeExponents.Monomials
public import LeanPool.RationalSlopeExponents.Information
public import LeanPool.RationalSlopeExponents.VectorDilates
public import LeanPool.RationalSlopeExponents.Pascal

/-! Ordinary cardinalities and entropy, with maxima over the input directions. -/

@[expose] public section

noncomputable section
open Finset
namespace Slopes.Projections
open Information Interpolation Total Strips

variable {R : List ℚ} {s : ℚ} {σ : ℝ} {D k : ℕ}

open Classical in
theorem has_dirs (R : List ℚ) : (dirs R).Nonempty := ⟨none, mem_insert_self ..⟩

open Classical in
/-- The largest size of an input projection of a finite set of rational points. -/
def maximum (R : List ℚ) (A : Points) :=
  (dirs R).sup' (has_dirs R) (fun r ↦ (A.image (π r)).card)

open Classical in
/-- The maximum Shannon entropy among the input projections of a finite probability law. -/
def maxH (R : List ℚ) (P : Law) := (dirs R).sup' (has_dirs R) P.H

open Classical in
/-- The cardinality exponent inequality with a nonnegative real exponent. -/
def Cardinality (R : List ℚ) (s : ℚ) (σ : ℝ) : Prop :=
  0 ≤ σ ∧ ∀ A : Points, A.Nonempty →
    ((A.image (π (some s))).card : ℝ) ≤ (maximum R A : ℝ) ^ σ

open Classical in
/-- The corresponding Shannon entropy inequality with a nonnegative real exponent. -/
def Entropic (R : List ℚ) (s : ℚ) (σ : ℝ) : Prop :=
  0 ≤ σ ∧ ∀ P : Law, P.H (some s) ≤ σ * maxH R P

open Classical in
theorem max_iff (A : Points) (K : ℕ) : maximum R A ≤ K ↔ Inputs R A K := by
  unfold maximum
  constructor
  · intro h
    have hi (r : Dir) (hr : r ∈ dirs R) : (A.image (π r)).card ≤ K :=
      (le_sup' (s := dirs R) (fun t ↦ (A.image (π t)).card) hr).trans h
    exact ⟨hi none (mem_insert_self ..), fun t ht ↦ hi (some t) ((mem_dirs R t).mpr ht)⟩
  · intro h
    refine sup'_le _ _ fun r hr ↦ ?_
    cases r with
    | none => exact h.1
    | some t => exact h.2 t ((mem_dirs R t).mp hr)

open Classical in
lemma max_pos {A : Points} (ha : A.Nonempty) : 0 < maximum R A :=
  (card_pos.mpr (ha.image Prod.snd)).trans_le ((max_iff A _).mp (le_refl (maximum R A))).1

open Classical in
lemma log_card {A : Points} (ha : A.Nonempty) :
    ((A.image (π (some s))).card : ℝ) ≤ (maximum R A : ℝ) ^ σ ↔
      Real.log (proj s A).card ≤ σ * Real.log (maximum R A) := by
  have h₁ : 0 < ((A.image (π (some s))).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (ha.image _))
  have h₂ : 0 < (maximum R A : ℝ) := Nat.cast_pos.mpr (max_pos ha)
  rw [← Real.log_le_log_iff h₁ (Real.rpow_pos_of_pos h₂ σ), Real.log_rpow h₂]
  rfl

open Classical in
theorem cardinality_iff : Cardinality R s σ ↔ Admissible R s σ := by
  constructor
  · rintro ⟨hp, he⟩
    refine ⟨hp, fun A K ha _ hi ↦ ?_⟩
    have h := (log_card (R := R) (s := s) (σ := σ) ha).mp (he A ha)
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (Nat.cast_pos.mpr (max_pos ha))
        (Nat.cast_le.mpr ((max_iff A K).mpr hi))) hp)
  · rintro ⟨hp, he⟩
    exact ⟨hp, fun A ha ↦ (log_card ha).mpr
      (he A _ ha (max_pos ha) ((max_iff A _).mp le_rfl))⟩

open Classical in
theorem entropic_iff : Entropic R s σ ↔ AdmissibleH R s σ := by
  constructor
  · rintro ⟨hp, h⟩
    exact ⟨hp, fun P _ hb ↦ (h P).trans (mul_le_mul_of_nonneg_left
      (sup'_le (has_dirs R) _ hb) hp)⟩
  · rintro ⟨hp, h⟩
    exact ⟨hp, fun P ↦ h P _ (fun r hr ↦ le_sup' P.H hr)⟩

open Classical in
theorem entropy_cardinality : Entropic R s σ ↔ Cardinality R s σ :=
  entropic_iff.trans (iff_card.trans cardinality_iff.symm)

open Classical in
theorem least_exponents (R : List ℚ) (s : ℚ) :
    IsLeast {σ | Cardinality R s σ} (SD R s) ∧
    IsLeast {σ | Entropic R s σ} (SD R s) := by
  have h : IsLeast {σ | Cardinality R s σ} (SD R s) :=
    ⟨cardinality_iff.mpr (admissible_SD R s), fun _ hv ↦ SD_le (cardinality_iff.mp hv)⟩
  exact ⟨h, entropy_cardinality.mpr h.1, fun _ hv ↦ h.2 (entropy_cardinality.mp hv)⟩

open Classical in
theorem projection_bounds (hR : R.length = k) (hc : LeastComplexity R s D) :
    IsLeast {σ | Cardinality R s σ} (SD R s) ∧
    IsLeast {σ | Entropic R s σ} (SD R s) ∧
    1 / (360000 * ((k : ℝ) + 1) ^ 2 * ((Nat.log 2 (4 * k + 2) : ℝ) + 3) * D) ≤ 2 - SD R s ∧
    2 - SD R s ≤ 6 * (3 * (k : ℝ) + 1) * Real.log 2 / D := by
  obtain ⟨hc₁, hc₂⟩ := least_exponents R s
  have hu := uniform_gap (least_iff.mp hc)
  have hl := SD_lower (least_iff.mp hc)
  rw [hR] at hu hl
  refine ⟨hc₁, hc₂, ?_, by linarith only [hl]⟩
  unfold bits at hu
  rw [Nat.cast_add, Nat.cast_one, add_assoc, show (1 : ℝ) + 2 = 3 by norm_num] at hu
  exact hu

open Classical in
theorem power_sum_formula (R : List ℚ) (D : ℕ) :
    powerSum R D = 1 + (R.map (fun r ↦ r ^ D)).sum := by
  induction R with
  | nil => simp [powerSum]
  | cons r R ih => rw [powerSum, ih, List.map_cons, List.sum_cons]; ring

open Classical in
theorem examples (hk : 0 < k) (hd : 0 < D) {ε : ℝ} (he : 0 < ε) :
    ∃ R : List ℚ, ∃ s : ℚ, R.length = k ∧ R.Nodup ∧
      (∀ r ∈ R, r ≠ 0 ∧ r ≠ 1) ∧ (s ≠ 0 ∧ s ≠ 1 ∧ s ∉ R) ∧
      s = 1 + (R.map (fun r ↦ r ^ D)).sum ∧ LeastComplexity R s D ∧
      2 - SD R s < 2 / ((k : ℝ) * D + 1) + ε := by
  obtain ⟨R, hr, h⟩ := near_extremal hk hd he
  exact ⟨R, _, hr.length, hr.nodup, hr.excludes, hr.outside, power_sum_formula R D,
    least_iff.mpr hr.complexity, h⟩

open Classical in
theorem extremal_bounds (hk : 0 < k) (hd : 0 < D) :
    sInf (deficits k D) ≤ sInf (powerDeficits k D) ∧
    sInf (powerDeficits k D) ≤ 2 / ((k : ℝ) * D + 1) ∧
    1 / (92 * (k : ℝ) * D) ≤ sInf (powerDeficits k D) :=
  ⟨csInf_le_csInf ⟨0, deficit_nonneg k D⟩ (power_nonempty hk hd) (power_subset k D),
    (power_sharp hk hd).2, (power_sharp hk hd).1⟩

end Slopes.Projections
