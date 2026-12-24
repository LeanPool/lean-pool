/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Entropy.RowFamily

/-! # Conditioning a family of prime rows (Appendix A.4)

`Family.Hyp.exists_conditioned` gives the three simultaneous estimates of
the row lemma for a common finite partition. The error in the off-diagonal
comparison is bounded by a constant times the square root of the error
parameter. `Family.Conditioned.energy_quarter` gives the stated fourth-root
bound as a consequence. All constants are explicit.
-/

@[expose] public section
noncomputable section
open Finset

namespace Chowla.Entropy

section Observations

variable {Ω R S : Type*} [Fintype Ω] [DecidableEq R] [DecidableEq S]
  {p : Ω → ℝ} {G : Ω → R} {Z : Ω → S}

/-- The range of an observation on the finite sample space is finite, even
when the ambient alphabet is infinite. -/
lemma ent_le_entropy_of_finite_sample (hp : ∀ x, 0 ≤ p x) : ent p G Z ≤ entropy p Z := by
  have he : ∀ x y, Z x = Z y ↔ Set.rangeFactorization Z x = Set.rangeFactorization Z y :=
    fun x y => by simp
  rw [ent_congr_letter he, entropy_congr he]
  exact ent_le_entropy hp

lemma ent_zero_of_determined (hp : ∀ x, 0 ≤ p x)
    (h : ∀ x y, G x = G y → Z x = Z y) : ent p G Z = 0 := by
  rw [ent_eq_sum_log_mass hp]
  exact sum_eq_zero fun x _ => by
    rw [mass_congr (G := joint G Z) (G' := G) (fun i j => by
      rw [joint_eq_iff]
      exact ⟨And.left, fun hg => ⟨hg, h i j hg⟩⟩) x]
    simp

end Observations

namespace Row.Family

variable {Ω I R : Type*} [Fintype Ω] [Fintype I] [DecidableEq I] [DecidableEq R]
  {F : Family Ω I} {G : Ω → R}

omit [DecidableEq I] in
lemma C_eq_of_eq (F : Family Ω I) {x y : Ω} (hxy : G x = G y) : F.C G x = F.C G y := by
  funext n
  simp only [C, CRow, conditionalWord, conditionalWeights, cav, hxy]

/-- The three row estimates, all for the same conditioning label. The
conditional word is the explicit fibre average `conditionalWord`. -/
structure Conditioned (F : Family Ω I) (G : Ω → R) : Prop where
  row_bound : ∀ i x n, ‖F.CRow G i x n‖ ≤ F.K
  energy_bound :
    ‖(avg F.p (fun x => energy (F.C G x)) : ℂ) - F.off‖ ≤
      F.K ^ 2 * ((pairFactor F.W + F.W) * Real.sqrt F.ε)
  test : ∀ (Z : Ω → Fin F.N → ℂ) (T : ℝ), 0 ≤ T → (∀ x n, ‖Z x n‖ ≤ T) →
    ent F.p G Z ≤ F.D →
    ‖cav F.p (fun x => pair (F.B x - F.C G x) (Z x))‖ ≤
      3 * (F.K * T) * (testFactor F.W * Real.sqrt F.ε)
  mark : ∀ (Z : Ω → Fin F.N → ℂ) (T : ℝ), 0 ≤ T → (∀ x n, ‖Z x n‖ ≤ T) →
    ent F.p G Z ≤ F.D →
    ‖cav F.p (fun x => pair (F.ν x - 1) (Z x))‖ ≤
      3 * T * (testFactor F.W * Real.sqrt F.ε)

namespace Hyp

open scoped Classical in
lemma energy_bound (h : F.Hyp) (hG : F.model.Min G) :
    ‖(avg F.p (fun x => energy (F.C G x)) : ℂ) - F.off‖ ≤
      F.K ^ 2 * ((pairFactor F.W + F.W) * Real.sqrt F.ε) := by
  rw [← h.predicted_values, ← F.offDiag_eq]
  refine h.model_hyp.block_energy hG F.value (sq_nonneg F.K) h.distinct_bound ?_
  intro i x
  rw [h.conditional_values, sq]
  exact norm_pair_le_mul h.geo.hN (h.conditional_bound G i x) (h.conditional_bound G i x)

open scoped Classical in
lemma test_bound (h : F.Hyp) (hG : F.model.Min G)
    (Z : Ω → Fin F.N → ℂ) (T : ℝ) (hT : 0 ≤ T) (hZ : ∀ x n, ‖Z x n‖ ≤ T)
    (he : ent F.p G Z ≤ F.D) :
    ‖cav F.p (fun x => pair (F.B x - F.C G x) (Z x))‖ ≤
      3 * (F.K * T) * (testFactor F.W * Real.sqrt F.ε) := by
  rw [← h.predicted_values, ← F.observed_values]
  refine h.model_hyp.block_test hG F.value he
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (mul_nonneg h.hK hT)) ?_
  exact fun i y x => response_test_le (b := F.read i) h.geo.hN (h.geo.small i)
    h.hK hT (h.word_bound i) y (hZ x)

open scoped Classical in
lemma mark_bound (h : F.Hyp) (hG : F.model.Min G)
    (Z : Ω → Fin F.N → ℂ) (T : ℝ) (hT : 0 ≤ T) (hZ : ∀ x n, ‖Z x n‖ ≤ T)
    (he : ent F.p G Z ≤ F.D) :
    ‖cav F.p (fun x => pair (F.ν x - 1) (Z x))‖ ≤
      3 * T * (testFactor F.W * Real.sqrt F.ε) := by
  have hb : ∀ i y x, ‖pair (F.mark i y) (Z x)‖ ≤ 3 * T := by
    intro i y x
    simpa only [one_mul, mark] using response_test_le (b := F.read i) (a := fun _ _ => 1)
      h.geo.hN (h.geo.small i) zero_le_one hT (fun _ _ => by simp) y (hZ x)
  have ht := h.model_hyp.block_test hG F.mark he (mul_nonneg (by norm_num) hT) hb
  rw [F.observed_marks, h.predicted_marks] at ht
  exact ht

open scoped Classical in
/-- The estimates hold for every minimizer, with no dependence on a test. -/
theorem conditioned_of_min (h : F.Hyp) (hG : F.model.Min G) : F.Conditioned G :=
  ⟨h.conditional_bound G, h.energy_bound hG, h.test_bound hG, h.mark_bound hG⟩

/-- Appendix A.4, with an explicit square-root error in all three bounds. -/
theorem exists_conditioned (h : F.Hyp) : ∃ G : Ω → Label Ω, F.Conditioned G := by
  classical
  obtain ⟨G, hG⟩ := exists_minLabel F.model.p F.model.Y F.model.w
    (rowPenalty F.model.m F.model.A)
  exact ⟨G, h.conditioned_of_min hG⟩

end Hyp

/-- The fourth-root formulation in the statement of the row lemma. -/
lemma Conditioned.energy_quarter (hG : F.Conditioned G) (h : F.Hyp) :
    ‖(avg F.p (fun x => energy (F.C G x)) : ℂ) - F.off‖ ≤
      F.K ^ 2 * ((pairFactor F.W + F.W) * Real.sqrt (Real.sqrt F.ε)) := by
  have hW := h.hW
  have hs : Real.sqrt F.ε ≤ 1 := by
    simpa using Real.sqrt_le_sqrt h.he
  have hr : Real.sqrt F.ε ≤ Real.sqrt (Real.sqrt F.ε) :=
    Real.le_sqrt_of_sq_le (by nlinarith [Real.sqrt_nonneg F.ε])
  refine hG.energy_bound.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hr ?_) (sq_nonneg _))
  unfold pairFactor
  positivity

omit [Fintype I] [DecidableEq I] in
lemma CRow_eq_of_eq (F : Family Ω I) {x y : Ω} (hxy : G x = G y) (i : I) :
    F.CRow G i x = F.CRow G i y := by
  funext n
  simp only [CRow, conditionalWord, conditionalWeights, cav, hxy]

lemma Hyp.entropy_of_label_test (h : F.Hyp) {Z : Ω → Fin F.N → ℂ}
    (hz : ∀ x y, G x = G y → Z x = Z y) : ent F.p G Z ≤ F.D := by
  rw [ent_zero_of_determined h.hp hz]
  exact zero_le_one.trans h.hD

lemma Hyp.entropy_of_bounded_test (h : F.Hyp) {Z : Ω → Fin F.N → ℂ}
    (hz : entropy F.p Z ≤ F.D) : ent F.p G Z ≤ F.D :=
  (ent_le_entropy_of_finite_sample h.hp).trans hz

end Row.Family
end Chowla.Entropy
