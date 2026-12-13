/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.IrregularRegular.FixedLabel
public import LeanPool.IrregularRegular.BinomialConvolution
import Mathlib.Tactic

/-! A finite independent family of interval tests. This lets us compute the
conditional law by partitioning into disjoint cylinders, without regular
conditional probabilities. -/

@[expose] public section
open Finset MeasureTheory
open scoped ENNReal
namespace IrregularRegular

/-- Labels in the intermediate strip pass the larger threshold only. -/
theorem uniform_threshold_middle {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) :
    uniformUnit {z | x + z < 1 ∧ 1 ≤ y + z} = ENNReal.ofReal (y - x) := by
  have he : {z : ℝ | x + z < 1 ∧ 1 ≤ y + z} = Set.Ico (1 - y) (1 - x) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hs : Set.Ico (1 - y) (1 - x) ⊆ Set.Icc 0 1 := by
    intro z hz
    exact ⟨by linarith only [hz.1, hy], by linarith only [hz.2, hx]⟩
  rw [he, uniformUnit, Measure.restrict_apply measurableSet_Ico, Set.inter_eq_left.mpr hs,
    Real.volume_Ico, show 1 - x - (1 - y) = y - x by ring]

/-- Probability of a cylinder that imposes conditions only on a finite subset. -/
theorem label_cylinder {V : Type*} [Fintype V] (S : Finset V) (A : V → Set ℝ) :
    labelMeasure V {z | ∀ v ∈ S, z v ∈ A v} = ∏ v ∈ S, uniformUnit (A v) := by
  classical
  let C (v : V) := if v ∈ S then A v else Set.univ
  have he : {z : V → ℝ | ∀ v ∈ S, z v ∈ A v} = Set.pi Set.univ C := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    apply forall_congr'
    intro v
    by_cases hv : v ∈ S <;> simp [C, hv]
  rw [he, labelMeasure, Measure.pi_pi]
  simp only [C, apply_ite, measure_univ, prod_ite_mem, univ_inter]

/-- Two distinct threshold outcomes on disjoint intervals give a binomial
coefficient times the common mass of an individual pattern. -/
theorem label_pattern_count {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) (A B : Set ℝ)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) (k : ℕ) :
    labelMeasure V (⋃ U ∈ S.powersetCard k, {z | ∀ v ∈ S, z v ∈ if v ∈ U then A else B}) =
      (S.card.choose k : ℝ≥0∞) * uniformUnit A ^ k * uniformUnit B ^ (S.card - k) := by
  classical
  let E (U : Finset V) := {z : V → ℝ | ∀ v ∈ S, z v ∈ if v ∈ U then A else B}
  have hmeas (U : Finset V) : MeasurableSet (E U) := by
    have he : E U = ⋂ v : V, ⋂ _ : v ∈ S, {z : V → ℝ | z v ∈ if v ∈ U then A else B} := by
      ext z; simp [E]
    rw [he]
    apply MeasurableSet.iInter
    intro v
    apply MeasurableSet.iInter
    intro _
    exact (show MeasurableSet (if v ∈ U then A else B) by split <;> assumption).preimage
      (measurable_pi_apply v)
  have hdis : (↑(S.powersetCard k) : Set (Finset V)).PairwiseDisjoint E := by
    intro U hU W hW hne
    change Disjoint (E U) (E W)
    rw [Set.disjoint_left]
    intro z hz hw
    apply hne
    ext v
    constructor
    · intro hv
      by_contra hn
      have hs := (mem_powersetCard.mp hU).1 hv
      have ha := hz v hs
      have hb := hw v hs
      simp only [ite_eq_left hv] at ha
      simp only [ite_eq_right hn] at hb
      exact Set.disjoint_left.mp hAB ha hb
    · intro hv
      by_contra hn
      have hs := (mem_powersetCard.mp hW).1 hv
      have ha := hw v hs
      have hb := hz v hs
      simp only [ite_eq_left hv] at ha
      simp only [ite_eq_right hn] at hb
      exact Set.disjoint_left.mp hAB ha hb
  change labelMeasure V (⋃ U ∈ S.powersetCard k, E U) = _
  rw [measure_biUnion_finset hdis (fun U _ => hmeas U)]
  have hprob (U : Finset V) (hU : U ∈ S.powersetCard k) :
      labelMeasure V (E U) = uniformUnit A ^ k * uniformUnit B ^ (S.card - k) := by
    have ⟨hsub, hcard⟩ := mem_powersetCard.mp hU
    change labelMeasure V {z | ∀ v ∈ S, z v ∈ if v ∈ U then A else B} = _
    rw [label_cylinder]
    simp only [apply_ite, prod_ite, filter_mem_eq_inter, filter_notMem_eq_sdiff,
      prod_const, inter_eq_right.mpr hsub, hcard, card_sdiff_of_subset hsub]
  rw [sum_congr rfl hprob, sum_const, nsmul_eq_mul, card_powersetCard, mul_assoc]

end IrregularRegular
