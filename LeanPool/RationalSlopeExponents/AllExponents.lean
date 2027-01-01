/-
Copyright (c) 2026 Eric Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Li
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.RationalSlopeExponents.SamplingInequality

/-! Exponents over all real numbers and the grouped Shannon formula. -/

@[expose] public section

noncomputable section
open Finset
namespace Slopes.Projections
open Information Total

open Classical in
theorem grouped_entropy (P : Law) (r : Dir) :
    P.H r = -(∑ y ∈ univ.image (P.val r), P.mass r y * Real.log (P.mass r y)) := by
  unfold Law.H Law.info
  rw [P.group_mass r (fun y ↦ -Real.log (P.mass r y))]
  simp only [mul_neg, Finset.sum_neg_distrib]

open Classical in
private def twoPoints : Points := {(0, 0), (1, 0)}

open Classical in
private lemma two_nonempty : twoPoints.Nonempty := ⟨(0, 0), by simp [twoPoints]⟩

open Classical in
private lemma two_log : 0 < Real.log twoPoints.card := by
  apply Real.log_pos
  norm_num [twoPoints]

open Classical in
private lemma test_inj (r : ℚ) : Set.InjOn (π (some r)) ↑twoPoints := by
  intro x hx y hy he
  simp only [Finset.mem_coe, twoPoints, mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [π]

open Classical in
private lemma two_input_card (R : List ℚ) : maximum R twoPoints = twoPoints.card := by
  refine le_antisymm (sup'_le _ _ fun _ _ ↦ card_image_le) ?_
  have h := le_sup' (s := dirs R) (fun r ↦ (twoPoints.image (π r)).card)
    ((mem_dirs R 0).mpr (Or.inl rfl))
  rwa [card_image_of_injOn (test_inj 0)] at h

open Classical in
private lemma two_input_entropy (R : List ℚ) :
    maxH R (Law.uniform twoPoints two_nonempty) = Real.log twoPoints.card := by
  refine le_antisymm (sup'_le _ _ fun r _ ↦ ?_) ?_
  · apply Law.entropy_le _ r (card_pos.mpr two_nonempty)
    refine card_image_le.trans ?_
    rw [card_univ]
    exact (Fintype.card_coe twoPoints).le
  · rw [← Law.output_uniform (some 0) twoPoints two_nonempty (test_inj 0)]
    exact le_sup' _ ((mem_dirs R 0).mpr (Or.inl rfl))

variable {R : List ℚ} {s : ℚ} {σ : ℝ}

open Classical in
theorem one_le_cardinality_exponent
    (h : ∀ A : Points, A.Nonempty →
      ((A.image (π (some s))).card : ℝ) ≤ (maximum R A : ℝ) ^ σ) : 1 ≤ σ := by
  have he := (log_card (R := R) (s := s) (σ := σ) two_nonempty).mp (h _ two_nonempty)
  change Real.log (twoPoints.image (π (some s))).card ≤ _ at he
  rw [card_image_of_injOn (test_inj s), two_input_card] at he
  exact (mul_le_mul_iff_left₀ two_log).mp (by simpa using he)

open Classical in
theorem one_le_entropy_exponent
    (h : ∀ P : Law, P.H (some s) ≤ σ * maxH R P) : 1 ≤ σ := by
  have he := h (Law.uniform twoPoints two_nonempty)
  rw [Law.output_uniform (some s) _ _ (test_inj s), two_input_entropy] at he
  exact (mul_le_mul_iff_left₀ two_log).mp (by simpa using he)

open Classical in
theorem least_real (R : List ℚ) (s : ℚ) :
    IsLeast {σ : ℝ | ∀ A : Points, A.Nonempty →
      ((A.image (π (some s))).card : ℝ) ≤ (maximum R A : ℝ) ^ σ} (SD R s) ∧
    IsLeast {σ : ℝ | ∀ P : Law, P.H (some s) ≤ σ * maxH R P} (SD R s) := by
  obtain ⟨a, b⟩ := least_exponents R s
  exact ⟨⟨a.1.2, fun _ h ↦ a.2 ⟨zero_le_one.trans (one_le_cardinality_exponent h), h⟩⟩,
    ⟨b.1.2, fun _ h ↦ b.2 ⟨zero_le_one.trans (one_le_entropy_exponent h), h⟩⟩⟩

end Slopes.Projections

namespace Slopes.Projections
open Information Total

section Weights
variable {Ω : Type} [Fintype Ω] (z : Ω → Pt) (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i)
  (ht : ∑ i, w i = 1)

open Classical in
/-- Total probability of outcomes projecting to y in direction r. -/
def pointMass (r : Dir) (y : ℚ) : ℝ := ∑ i, if π r (z i) = y then w i else 0

open Classical in
/-- Shannon entropy of the projection, retaining sample points of probability zero. -/
def projectedEntropy (r : Dir) :=
  -(∑ y ∈ univ.image (fun i ↦ π r (z i)), pointMass z w r y * Real.log (pointMass z w r y))

open Classical in
include hw in
lemma restrict_sum (g : Ω → ℝ) (hg : ∀ i, w i = 0 → g i = 0) :
    ∑ i : {j // 0 < w j}, g i.val = ∑ i, g i := by
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _ ↦ rfl)
  intro i hi
  exact hg i (le_antisymm (le_of_not_gt fun h ↦ hi ⟨⟨i, h⟩, rfl⟩) (hw i))

open Classical in
/-- The probability law obtained by restricting a finite weight vector to positive masses. -/
def supportedLaw : Law where
  Ω := {i // 0 < w i}
  fin := inferInstance
  z i := z i.val
  w i := w i.val
  pos i := i.property
  total := (restrict_sum w hw w (fun _ h ↦ h)).trans ht

open Classical in
theorem supported_entropy (r : Dir) :
    (supportedLaw z w hw ht).H r = projectedEntropy z w r := by
  have e (y : ℚ) : (supportedLaw z w hw ht).mass r y = pointMass z w r y :=
    restrict_sum w hw (fun i ↦ if π r (z i) = y then w i else 0) (fun i hi ↦ by simp [hi])
  unfold Law.H Law.info
  simp only [e]
  have eq := restrict_sum w hw
    (fun i ↦ w i * -Real.log (pointMass z w r (π r (z i)))) (fun i hi ↦ by simp [hi])
  apply eq.trans
  unfold projectedEntropy
  let s := univ.image (fun i ↦ π r (z i))
  rw [← Finset.sum_neg_distrib]
  change _ = ∑ y ∈ s, _
  have H : (∑ y ∈ s, -(pointMass z w r y * Real.log (pointMass z w r y))) =
      ∑ y ∈ s, ∑ i, (if π r (z i) = y then w i else 0) * -Real.log (pointMass z w r y) := by
    apply sum_congr rfl
    intro y _
    rw [← sum_mul, mul_neg]
    rfl
  rw [H, sum_comm]
  exact sum_congr rfl fun i _ ↦ by simp [ite_mul, s, mem_image_of_mem _ (mem_univ i)]

end Weights

open Classical in
/-- All real exponents and all finite probability vectors, including zero entries. -/
theorem least_real_distributions (R : List ℚ) (s : ℚ) :
    IsLeast {σ : ℝ | ∀ (Ω : Type) [Fintype Ω] (z : Ω → Pt) (w : Ω → ℝ),
      (∀ i, 0 ≤ w i) → (∑ i, w i = 1) →
      projectedEntropy z w (some s) ≤ σ * (dirs R).sup' (has_dirs R) (projectedEntropy z w)}
    (SD R s) := by
  have H := (least_real R s).2
  constructor
  · intro Ω _ z w hw ht
    have h := H.1 (supportedLaw z w hw ht)
    unfold maxH at h
    rw [show (supportedLaw z w hw ht).H = projectedEntropy z w from
      funext (supported_entropy z w hw ht)] at h
    exact h
  · intro σ h
    refine H.2 (fun P ↦ ?_)
    have he : P.H = projectedEntropy P.z P.w := by
      funext r
      exact grouped_entropy P r
    unfold maxH
    rw [he]
    exact h P.Ω P.z P.w (fun i ↦ (P.pos i).le) P.total

end Slopes.Projections
