/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.Transducer
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch22Ratios
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch41JoinNormal
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch31Measurability
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch53OracleRate
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch53OracleUse
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch54RecordInjection
public import LeanPool.FiniteStateNormality.Agafonov.WeightedNormalAlmostSure
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Almost-sure finite-state independence

Becher, Carton and Heiber, *Finite-state independence*, Theory Comput.
Syst. 62 (2018), Theorems 5.4 and 5.1.

The rate and record-injection theorems bound the number of compressible
prefixes for each compressor on a fixed normal oracle. The null-set
consequence of this bound is an explicit hypothesis, so the assembly
does not import the separate null-set module.

A strict conditional ratio deficit is witnessed by a single compressor.
Countability makes the union of these exceptional sets null. On pairs,
measurability and the product-measure section theorem give the two
conditional-deficit null sets. Outside their union both conditional
ratios, and therefore both plain ratios, are one.
-/

@[expose] public section



namespace Agafonov.Becher

open MeasureTheory Filter
open scoped ENNReal

/-- The finite-prefix null-set implication from the proof of Theorem 5.4.
It is kept as an argument, not assumed as a global fact. -/
private abbrev PrefixNullImplication : Prop :=
  ∀ {b : ℕ} (hb : 2 ≤ b) (C : Transducer b 2) (y : ℕ → Fin b) (K M : ℕ),
    (∀ n N : ℕ, M ≤ n →
      (acceptedPrefixes C y n N).ncard ≤ C.size * (K * n + 1) * b ^ N) →
    unifMeasure b (by omega)
      {x | C.Accepts (input2 x y) ∧ C.ratio Nat.two_pos (input2 x y) < 1} = 0

/-- A strict deficit of an infimum is attained as a strict deficit by
some member of the defining family. The corresponding lemma in the
measurability module is private. -/
private theorem almostSure_ratio_deficit_iff {b : ℕ} (x y : ℕ → Fin b) :
    rhoCond x y < (1 : ℝ≥0∞) ↔
      ∃ C : Transducer b 2, ∃ _ : Compressor C,
        ∃ _ : C.Accepts (input2 x y),
          C.ratio Nat.two_pos (input2 x y) < (1 : ℝ≥0∞) := by
  unfold rhoCond
  simp only [iInf_lt_iff]

/-- Each individual compressor's exceptional primary streams are
null on a normal oracle, by the uniform rate and finite-record bound. -/
private theorem almostSure_compressor_null
    (hnull : PrefixNullImplication)
    {b : ℕ} (hb : 2 ≤ b) (C : Transducer b 2) (hC : Compressor C)
    (y : ℕ → Fin b) (hy : IsNormal y) :
    unifMeasure b (by omega)
      {x | C.Accepts (input2 x y) ∧ C.ratio Nat.two_pos (input2 x y) < 1} = 0 := by
  obtain ⟨K, M, _hK, hrate⟩ := oracle_use_rate hb C y hy
  exact hnull hb C y K M
    (acceptedPrefixes_ncard_le hb C hC y K M hrate)

/-- On any fixed normal oracle, almost no primary stream has a strict
conditional compression deficit. The union ranges only over actual
compressors, a subtype of the countable transducer type. -/
private theorem almostSure_conditional_deficit_null
    (hnull : PrefixNullImplication)
    {b : ℕ} (hb : 2 ≤ b) (y : ℕ → Fin b) (hy : IsNormal y) :
    unifMeasure b (by omega) {x | rhoCond x y < 1} = 0 := by
  classical
  let : Countable (Transducer b 2) := countable_transducer b 2
  have hset :
      {x : ℕ → Fin b | rhoCond x y < (1 : ℝ≥0∞)} =
        ⋃ C : {C : Transducer b 2 // Compressor C},
          {x | C.val.Accepts (input2 x y) ∧
            C.val.ratio Nat.two_pos (input2 x y) < 1} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨C, hC, hacc, hlt⟩ := (almostSure_ratio_deficit_iff x y).mp hx
      exact ⟨⟨C, hC⟩, hacc, hlt⟩
    · rintro ⟨⟨C, hC⟩, hacc, hlt⟩
      exact (almostSure_ratio_deficit_iff x y).mpr ⟨C, hC, hacc, hlt⟩
  rw [hset]
  exact measure_iUnion_null
    (fun C => almostSure_compressor_null hnull hb C.val C.property y hy)

/-- Theorem 5.4 of Becher, Carton and Heiber (2018).
The stronger strict-deficit nullity implies the stated no-help property,
since the plain ratio of every stream is at most one. -/
theorem oracleDoesNotHelp_of_null
    (hnull : ∀ {b : ℕ} (hb : 2 ≤ b) (C : Transducer b 2) (y : ℕ → Fin b) (K M : ℕ),
      (∀ n N : ℕ, M ≤ n → (acceptedPrefixes C y n N).ncard ≤ C.size * (K * n + 1) * b ^ N) →
      unifMeasure b (by omega) {x | C.Accepts (input2 x y) ∧
        C.ratio Nat.two_pos (input2 x y) < 1} = 0) :
    oracleDoesNotHelpStatement := by
  intro b hb y hy
  have hsub : {x : ℕ → Fin b | rhoCond x y < rho x} ⊆
      {x : ℕ → Fin b | rhoCond x y < 1} := by
    intro x hx
    exact lt_of_lt_of_le hx (rho_le_one x)
  exact measure_mono_null hsub (almostSure_conditional_deficit_null hnull hb y hy)

/-- The uniform Bernoulli strong law gives classical normality almost
everywhere, using the specialization of weighted normality. -/
private theorem almostSure_normal {b : ℕ} (hb : 0 < b) :
    ∀ᵐ y ∂unifMeasure b hb, IsNormal y := by
  change ∀ᵐ y ∂(LetterDistribution.uniform b hb).bernoulli, IsNormal y
  filter_upwards [(LetterDistribution.uniform b hb).ae_isWeightedNormal] with y hy
  exact (isWeightedNormal_uniform_iff hb y).mp hy

/-- If neither conditional ratio is strictly below one, then both
conditional and both plain ratios are one. This supplies all four
clauses of finite-state independence without an additional assumption
of normality on the two coordinates. -/
private theorem independent_of_no_conditional_deficit {b : ℕ} (x y : ℕ → Fin b)
    (hxy : ¬ rhoCond x y < 1) (hyx : ¬ rhoCond y x < 1) :
    FSIndependent x y := by
  have hcx : rhoCond x y = 1 :=
    le_antisymm ((rhoCond_le_rho x y).trans (rho_le_one x)) (le_of_not_gt hxy)
  have hcy : rhoCond y x = 1 :=
    le_antisymm ((rhoCond_le_rho y x).trans (rho_le_one y)) (le_of_not_gt hyx)
  have hx : rho x = 1 :=
    le_antisymm (rho_le_one x) ((le_of_not_gt hxy).trans (rhoCond_le_rho x y))
  have hy : rho y = 1 :=
    le_antisymm (rho_le_one y) ((le_of_not_gt hyx).trans (rhoCond_le_rho y x))
  refine ⟨hcx.trans hx.symm, hcy.trans hy.symm, ?_, ?_⟩
  · simp [hx]
  · simp [hy]

/-- Both orders of the conditional-deficit event are product-null.
Use the reversed order first so the sections in the product-measure
formula vary the primary stream, with the first coordinate fixed as
oracle. Then transport nullity by swapping the coordinates. -/
private theorem almostSure_pair_deficits_null
    (hnull : PrefixNullImplication) {b : ℕ} (hb : 2 ≤ b) :
    (unifMeasure b (by omega)).prod (unifMeasure b (by omega))
      ({p : (ℕ → Fin b) × (ℕ → Fin b) | rhoCond p.1 p.2 < 1} ∪
       {p : (ℕ → Fin b) × (ℕ → Fin b) | rhoCond p.2 p.1 < 1}) = 0 := by
  have hbpos : 0 < b := by omega
  let μ := unifMeasure b hbpos
  let : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (LetterDistribution.uniform b hbpos).bernoulli
    infer_instance
  let J : Set ((ℕ → Fin b) × (ℕ → Fin b)) :=
    {p | rhoCond p.1 p.2 < 1}
  let Jrev : Set ((ℕ → Fin b) × (ℕ → Fin b)) := Prod.swap ⁻¹' J
  have hJm : MeasurableSet J := measurableSet_rhoCond_lt_one
  have hJrevm : MeasurableSet Jrev := measurable_swap hJm
  have hnormal : ∀ᵐ y ∂μ, IsNormal y := almostSure_normal hbpos
  have hrev : μ.prod μ Jrev = 0 := by
    apply (Measure.measure_prod_null (μ := μ) (ν := μ) hJrevm).mpr
    filter_upwards [hnormal] with y hy
    change μ {x : ℕ → Fin b | rhoCond x y < 1} = 0
    exact almostSure_conditional_deficit_null hnull hb y hy
  have hJ : μ.prod μ J = 0 := by
    calc
      μ.prod μ J = (Measure.map Prod.swap (μ.prod μ)) J := by
        rw [Measure.prod_swap]
      _ = μ.prod μ Jrev := Measure.map_apply measurable_swap hJm
      _ = 0 := hrev
  change μ.prod μ (J ∪ Jrev) = 0
  exact measure_union_null hJ hrev

/-- Theorem 5.1 of Becher, Carton and Heiber (2018).
The failure of finite-state independence is contained in the union of
the two conditional-deficit events, both of which are product-null. -/
theorem independentPairs_of_null
    (hnull : ∀ {b : ℕ} (hb : 2 ≤ b) (C : Transducer b 2) (y : ℕ → Fin b) (K M : ℕ),
      (∀ n N : ℕ, M ≤ n → (acceptedPrefixes C y n N).ncard ≤ C.size * (K * n + 1) * b ^ N) →
      unifMeasure b (by omega) {x | C.Accepts (input2 x y) ∧
        C.ratio Nat.two_pos (input2 x y) < 1} = 0) :
    independentPairsStatement := by
  intro b hb
  have hsub :
      {p : (ℕ → Fin b) × (ℕ → Fin b) | ¬ FSIndependent p.1 p.2} ⊆
        ({p : (ℕ → Fin b) × (ℕ → Fin b) | rhoCond p.1 p.2 < 1} ∪
         {p : (ℕ → Fin b) × (ℕ → Fin b) | rhoCond p.2 p.1 < 1}) := by
    intro p hp
    by_cases hxy : rhoCond p.1 p.2 < 1
    · exact Or.inl hxy
    · by_cases hyx : rhoCond p.2 p.1 < 1
      · exact Or.inr hyx
      · exact (hp (independent_of_no_conditional_deficit p.1 p.2 hxy hyx)).elim
  exact measure_mono_null hsub (almostSure_pair_deficits_null hnull hb)

end Agafonov.Becher
