/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicQuadrantProfile
public import LeanPool.NoisyCubicShell.U1.ThermalTwoCopyDeletion

/-! # Cubic Puncture Substitution -/

@[expose] public section

namespace U1.N5

open Finset U1.Chi U1.OpenFace
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem punctureSignedAtom_data_mul {S : Finset Site} (μ f : PunctureLatent S → ℝ)
    (s : (↥S → Bit) → ℝ) (d : ↥S → Bit) :
    punctureSignedAtom μ (fun z => s (punctureData z) * f z) d =
      s d * punctureSignedAtom μ f d :=
  by
  unfold punctureSignedAtom
  rw [mul_sum]
  refine sum_congr rfl fun z hz => ?_
  dsimp only
  rw [(mem_filter.mp hz).2]
  ring

private theorem punctureSignedAtom_l1 {S : Finset Site}
    (μ f g : PunctureLatent S → ℝ) (hμ : ∀ z, 0 ≤ μ z)
    (hf : ∀ z, |f z| = 1) (hg : ∀ z, |g z| = 1) :
    (∑ d, |punctureSignedAtom μ f d - punctureSignedAtom μ g d|) ≤
      2 * finiteEventMass μ (fun z => f z ≠ g z) := by
  have hdiff (d : ↥S → Bit) :
      |punctureSignedAtom μ f d - punctureSignedAtom μ g d| ≤
        ∑ z with punctureData z = d, if f z ≠ g z then 2 * μ z else 0 := by
    unfold punctureSignedAtom
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
    by_cases hz : f z = g z
    · simp [hz]
    · rw [ite_eq_left hz, ← mul_sub, abs_mul, abs_of_nonneg (hμ z)]
      have he : |f z - g z| ≤ 2 := by
        have ht := abs_sub_le (f z) 0 (g z)
        simpa only [sub_zero, zero_sub, abs_neg, hf, hg, one_add_one_eq_two] using ht
      simpa only [mul_comm (μ z) 2] using mul_le_mul_of_nonneg_left he (hμ z)
  calc
    _ ≤ ∑ d, ∑ z with punctureData z = d, if f z ≠ g z then 2 * μ z else 0 :=
      sum_le_sum fun d _ => hdiff d
    _ = ∑ z, if f z ≠ g z then 2 * μ z else 0 := sum_fiberwise univ punctureData _
    _ = _ := by
      unfold finiteEventMass
      rw [mul_sum]
      refine sum_congr rfl fun z _ => ?_
      by_cases hz : f z = g z <;> simp [hz]

/-- Replacing either sign by the old sign times a data-measurable sign
costs at most twice its disagreement mass, with weight δ on the second sign. -/
theorem punctureDecision_substitution {S : Finset Site} {δ : ℝ} (hδ : 0 ≤ δ)
    (μ A B a b : PunctureLatent S → ℝ) (σ τ : (↥S → Bit) → ℝ) (hμ : ∀ z, 0 ≤ μ z)
    (hA : ∀ z, |A z| = 1) (hB : ∀ z, |B z| = 1) (ha : ∀ z, |a z| = 1) (hb : ∀ z, |b z| = 1)
    (hσ : ∀ d, |σ d| = 1) (hτ : ∀ d, |τ d| = 1) :
    |(∑ d, posteriorScore δ (punctureSignedAtom μ A d) (punctureSignedAtom μ B d)) -
          (∑ d, posteriorScore δ (punctureSignedAtom μ a d) (punctureSignedAtom μ b d))| ≤
      2 * finiteEventMass μ (fun z => A z ≠ σ (punctureData z) * a z) +
        δ * (2 * finiteEventMass μ (fun z => B z ≠ τ (punctureData z) * b z)) :=
  by
  let a' z := σ (punctureData z) * a z
  let b' z := τ (punctureData z) * b z
  have ha' z : |a' z| = 1 := by simp only [a', abs_mul, hσ, ha, one_mul]
  have hb' z : |b' z| = 1 := by simp only [b', abs_mul, hτ, hb, one_mul]
  have hscore d :
    posteriorScore δ (punctureSignedAtom μ a d) (punctureSignedAtom μ b d) =
      posteriorScore δ (punctureSignedAtom μ a' d) (punctureSignedAtom μ b' d) :=
    by
    simp only [a', b', punctureSignedAtom_data_mul]
    symm
    exact posteriorScore_sign_mul _ _ _ _ _ (hσ d) (hτ d)
  simp only [hscore, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤
        ∑ d,
          (|punctureSignedAtom μ A d - punctureSignedAtom μ a' d| +
            δ * |punctureSignedAtom μ B d - punctureSignedAtom μ b' d|) :=
      sum_le_sum fun d _ => posteriorScore_lipschitz hδ _ _ _ _
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      exact
        add_le_add (punctureSignedAtom_l1 μ A a' hμ hA ha')
          (mul_le_mul_of_nonneg_left (punctureSignedAtom_l1 μ B b' hμ hB hb') hδ)

private theorem truncatedSubmasks_mono (a : ℕ) : Monotone (fun L => truncatedSubmasks L a) :=
  by
  intro L M h l hl
  obtain ⟨hr, hcond⟩ := mem_filter.mp hl
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hr).trans_le h), hcond⟩

private theorem truncatedSubmasks_sdiff_subset_Ico (L M a : ℕ) :
    truncatedSubmasks M a \ truncatedSubmasks L a ⊆ Ico L M :=
  by
  intro l hl
  obtain ⟨hM, hL⟩ := mem_sdiff.mp hl
  obtain ⟨hr, hcond⟩ := mem_filter.mp hM
  exact
    mem_Ico.mpr
      ⟨le_of_not_gt (fun h => hL (mem_filter.mpr ⟨mem_range.mpr h, hcond⟩)), mem_range.mp hr⟩

/-- A union bound over the actual discarded diagonal offsets controls
the decision change on one and the same native finite observation window. -/
theorem punctureDecision_cutoffs_of_estimators {S : Finset Site} (u : ℝ) (hu : 0 ≤ u)
    (hs : 629856 * u < 1) (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) {L M : ℕ} (hLM : L ≤ M)
    (a b : ℕ) (decode : ℕ → (↥S → Bit) → Bit) (error : ℕ → ℝ)
    (herror :
      ∀ l ∈ Ico L M,
        bitRisk (punctureMass S u hu hs δ) (fun z => decode l (punctureData z))
            (fun z => cubicHaarExtend _ z.2.1 (siteM (diagonalSite l))) ≤
          error l) :
    |punctureDecision S u hu hs δ (truncatedDiagonalLabel M a) (truncatedDiagonalLabel M b) -
          punctureDecision S u hu hs δ (truncatedDiagonalLabel L a)
            (truncatedDiagonalLabel L b)| ≤
      4 * ∑ l ∈ Ico L M, error l :=
  by
  let μ := punctureMass S u hu hs δ
  let x (z : PunctureLatent S) (l : ℕ) := cubicHaarExtend _ z.2.1 (siteM (diagonalSite l))
  let bitError (l : ℕ) (z : PunctureLatent S) := decode l (punctureData z) ≠ x z l
  let anyError (z : PunctureLatent S) := ∃ l ∈ Ico L M, bitError l z
  let guess (c : ℕ) (d : ↥S → Bit) :=
    ∏ l ∈ truncatedSubmasks M c \ truncatedSubmasks L c, bitSign (decode l d)
  let σ (d : ↥S → Bit) := guess a d * guess b d
  have hguess (c : ℕ) (d : ↥S → Bit) : |guess c d| = 1 := by
    simp only [guess, abs_prod, abs_bitSign_eq_one, prod_const_one]
  have hσ d : |σ d| = 1 := by simp only [σ, abs_mul, hguess, one_mul]
  have heq (z : PunctureLatent S) (hz : ¬anyError z) (c : ℕ) :
    bitSign (cubicHaarExtend _ z.2.1 (truncatedDiagonalLabel M c)) =
      guess c (punctureData z) *
        bitSign (cubicHaarExtend _ z.2.1 (truncatedDiagonalLabel L c)) :=
    by
    rw [truncatedDiagonalLabel_sign, truncatedDiagonalLabel_sign]
    rw [← prod_sdiff (truncatedSubmasks_mono c hLM)]
    congr 1
    refine prod_congr rfl fun l hl => congrArg bitSign ?_
    have hc := truncatedSubmasks_sdiff_subset_Ico L M c hl
    have he : ¬bitError l z := fun hh => hz ⟨l, hc, hh⟩
    exact (not_ne_iff.mp he).symm
  have hA (z : PunctureLatent S) (hz : ¬anyError z) :
    punctureTargetA (truncatedDiagonalLabel M a) (truncatedDiagonalLabel M b) z =
      σ (punctureData z) *
        punctureTargetA (truncatedDiagonalLabel L a) (truncatedDiagonalLabel L b) z :=
    by
    simp only [punctureTargetA, map_add, bitSign_add, heq z hz, σ]
    ring
  have hB (z : PunctureLatent S) (hz : ¬anyError z) :
    punctureTargetB (truncatedDiagonalLabel M a) z =
      guess a (punctureData z) * punctureTargetB (truncatedDiagonalLabel L a) z :=
    by
    simp only [punctureTargetB, bitSign_add, heq z hz]
    ring
  have hμ := punctureMass_nonneg S u hu hs δ hδ₀ hδ₁
  have hUnion : finiteEventMass μ anyError ≤ ∑ l ∈ Ico L M, error l :=
    (finiteEventMass_cover_sum μ hμ anyError (Ico L M) bitError (fun _ h => h)).trans
      (sum_le_sum fun l hl => herror l hl)
  have hErrA :
    finiteEventMass μ
        (fun z =>
          punctureTargetA (truncatedDiagonalLabel M a) (truncatedDiagonalLabel M b) z ≠
            σ (punctureData z) *
              punctureTargetA (truncatedDiagonalLabel L a) (truncatedDiagonalLabel L b) z) ≤
      ∑ l ∈ Ico L M, error l :=
    (finiteEventMass_mono_pred μ hμ (fun z hz => not_not.mp (fun h => hz (hA z h)))).trans
      hUnion
  have hErrB :
    finiteEventMass μ
        (fun z =>
          punctureTargetB (truncatedDiagonalLabel M a) z ≠
            guess a (punctureData z) * punctureTargetB (truncatedDiagonalLabel L a) z) ≤
      ∑ l ∈ Ico L M, error l :=
    (finiteEventMass_mono_pred μ hμ (fun z hz => not_not.mp (fun h => hz (hB z h)))).trans
      hUnion
  unfold punctureDecision
  refine
    (punctureDecision_substitution hδ₀ μ _ _ _ _ σ (guess a) hμ
          (fun _ => abs_bitSign_eq_one _) (fun _ => abs_bitSign_eq_one _)
          (fun _ => abs_bitSign_eq_one _) (fun _ => abs_bitSign_eq_one _) hσ (hguess a)).trans
      ?_
  have hne : 0 ≤ ∑ l ∈ Ico L M, error l := (finiteEventMass_nonneg μ hμ anyError).trans hUnion
  calc
    _ ≤ 2 * (∑ l ∈ Ico L M, error l) + δ * (2 * (∑ l ∈ Ico L M, error l)) :=
      add_le_add (mul_le_mul_of_nonneg_left hErrA (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hErrB (by positivity)) hδ₀)
    _ ≤ _ := by nlinarith only [mul_nonneg (sub_nonneg.mpr hδ₁) hne]

end
end U1.N5
