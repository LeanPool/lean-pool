/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteMultitimeGapLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteMultitimeMultipliers

/-! The finite upper-gap probability of the normalized Brownian chamber history. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal

namespace PathLaws

/-- The normalized Brownian chamber history has the finite upper-gap determinant
of masked scalar Hermite overlaps, with the clock product of
`brownianChamberEntranceHistoryLaw_hermite_polynomial_density`.
The overlaps follow the backward Gaussian transitions and the ordered
chamber integrals use the Andréief derivation for the downstream
Adler–van Moerbeke §7.1 formula. -/
theorem brownianChamberEntranceHistoryLaw_hermite_multitime_gap (n k : ℕ)
    (t : ℕ → ℝ≥0) (ht : 0 < t 0) (hs : StrictMono (fun l : Fin (k + 1) => t l))
    (a : Fin (k + 1) → ℝ) :
    ∃ f : Fin (k + 1) → Fin n → ℝ → ℝ,
      (∀ i, f 0 i = hermitePolynomialMode i) ∧
      (∀ j i, Measurable (f j i)) ∧
      (∀ (l : Fin k) i x,
        let r := Real.sqrt (t l.castSucc : ℝ) / Real.sqrt (t l.succ : ℝ)
        let μ := gaussianReal (r * x) ((t l.succ - t l.castSucc) / t l.succ)
        IntegrableOn (f l.castSucc i) (Set.Iic (a l.castSucc)) μ ∧
        f l.succ i x = ∫ y in Set.Iic (a l.castSucc), f l.castSucc i y ∂μ) ∧
      (∀ i j : Fin n, IntegrableOn (fun y => f (Fin.last k) i y * hermitePolynomialMode j y)
        (Set.Iic (a (Fin.last k))) (gaussianReal 0 1)) ∧
      ((brownianChamberEntranceHistoryLaw n t (k + 1)).map
        (fun Y (l : Fin (k + 1)) i => (Y l).val i / Real.sqrt (t l : ℝ)))
          {z | ∀ l i, z l i ≤ a l} =
        ENNReal.ofReal
          ((∏ l : Fin k, ∏ i : Fin n, (Real.sqrt (t l.succ : ℝ) /
            Real.sqrt (t l.castSucc : ℝ)) ^ i.val) *
            (Matrix.of fun i j : Fin n => ∫ y in Set.Iic (a (Fin.last k)),
              f (Fin.last k) i y * hermitePolynomialMode j y ∂gaussianReal 0 1).det) := by
  classical
  let q (l : Fin (k + 1)) : ℝ → ℝ := (Set.Iic (a l)).indicator (fun _ => 1)
  have hq (l : Fin (k + 1)) : Measurable (q l) := measurable_const.indicator measurableSet_Iic
  have hq0 (l : Fin (k + 1)) (x : ℝ) : 0 ≤ q l x := by
    by_cases hx : x ∈ Set.Iic (a l) <;> simp [q, hx]
  have hq1 (l : Fin (k + 1)) (x : ℝ) : q l x ≤ 1 := by
    by_cases hx : x ∈ Set.Iic (a l) <;> simp [q, hx]
  -- Specialize the weighted overlap identity to the upper-cutoff indicators.
  obtain ⟨f, hzero, hm, hf, hT, hi, he⟩ :=
    brownianChamberEntranceHistoryLaw_hermite_multitime_multiplier n k t ht hs q hq hq0 hq1
  have hind (l : Fin (k + 1)) (g : ℝ → ℝ) :
      (fun y => g y * q l y) = (Set.Iic (a l)).indicator g := by
    funext y
    by_cases hy : y ∈ Set.Iic (a l) <;> simp [q, hy]
  have hterminal (i j : Fin n) :
      (fun y => (f (Fin.last k) i y * q (Fin.last k) y) * hermitePolynomialMode j y) =
        (Set.Iic (a (Fin.last k))).indicator (fun y => f (Fin.last k) i y * hermitePolynomialMode j
          y) := by
    funext y
    rw [show f (Fin.last k) i y * q (Fin.last k) y =
      (Set.Iic (a (Fin.last k))).indicator (f (Fin.last k) i) y from congrFun (hind _ _) y]
    exact (Set.indicator_mul_left (i := y) (Set.Iic (a (Fin.last k)))
      (f (Fin.last k) i) (hermitePolynomialMode j)).symm
  refine ⟨f, hzero, hm, ?_, ?_, ?_⟩
  · intro l i x
    have h := hf l i x
    dsimp only at h ⊢
    rw [hind] at h
    rw [integrable_indicator_iff measurableSet_Iic, integral_indicator measurableSet_Iic] at h
    exact h
  · intro i j
    have h := hT i j
    rw [hterminal, integrable_indicator_iff measurableSet_Iic] at h
    exact h
  let A : Set (Fin (k + 1) → BrownianChamber n) :=
    {Y | ∀ l i, (Y l).val i / Real.sqrt (t l : ℝ) ≤ a l}
  have hA : MeasurableSet A := by
    simp only [A, Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro l
    apply MeasurableSet.iInter
    intro i
    have hcoord : Measurable (fun Y : Fin (k + 1) → BrownianChamber n =>
        (Y l).val i / Real.sqrt (t l : ℝ)) :=
      ((measurable_pi_apply i).comp (measurable_subtypeVal.comp (measurable_pi_apply l))).div_const
        _
    exact hcoord measurableSet_Iic
  have htest (Y : Fin (k + 1) → BrownianChamber n) :
      (∏ l : Fin (k + 1), ∏ i : Fin n, q l ((Y l).val i / Real.sqrt (t l : ℝ))) =
        A.indicator (fun _ => (1 : ℝ)) Y := by
    let z (l : Fin (k + 1)) (i : Fin n) := (Y l).val i / Real.sqrt (t l : ℝ)
    let U (l : Fin (k + 1)) : Set (Fin n → ℝ) := {y | ∀ j, y j ≤ a l}
    let E : Set (Fin (k + 1) → Fin n → ℝ) := {x | ∀ l i, x l i ≤ a l}
    -- First combine coordinate indicators, then combine the slice indicators.
    have hq (l : Fin (k + 1)) : (U l).indicator (1 : (Fin n → ℝ) → ℝ) (z l) =
        ∏ j : Fin n, q l (z l j) := by
      have hpi : Set.pi Set.univ (fun _ : Fin n => Set.Iic (a l)) = U l := by
        ext y
        simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Iic, U, Set.mem_ofPred_eq]
      simpa only [Finset.coe_univ, hpi, q,
        show (1 : ℝ → ℝ) = (fun _ => (1 : ℝ)) from funext fun y => Pi.one_apply y] using
        Set.indicator_pi_one_apply (M₀ := ℝ) Finset.univ (fun _ : Fin n => Set.Iic (a l)) (z l)
    have hpi : Set.pi Set.univ U = E := by
      ext y
      simp only [Set.mem_pi, Set.mem_univ, true_implies, U, E, Set.mem_ofPred_eq]
    have hE : E.indicator (1 : (Fin (k + 1) → Fin n → ℝ) → ℝ) z =
        ∏ l, ∏ j, q l (z l j) := by
      simpa only [Finset.coe_univ, hpi, hq] using
        Set.indicator_pi_one_apply (M₀ := ℝ) Finset.univ U z
    have hpre : A = (fun Y : Fin (k + 1) → BrownianChamber n =>
        fun l i => (Y l).val i / Real.sqrt (t l : ℝ)) ⁻¹' E := rfl
    rw [hpre]
    change (∏ l, ∏ j, q l (z l j)) = E.indicator (1 : (Fin (k + 1) → Fin n → ℝ) → ℝ) z
    exact hE.symm
  -- The product test is the single joint upper-gap event under the actual law.
  let μ := brownianChamberEntranceHistoryLaw n t (k + 1)
  let := brownianChamberEntranceHistoryLaw_isProbabilityMeasure n t ht (k + 1)
  have hmap : Measurable (fun (Y : Fin (k + 1) → BrownianChamber n) (l : Fin (k + 1)) i =>
      (Y l).val i / Real.sqrt (t l : ℝ)) := by
    apply Measurable.of_eval
    intro l
    apply Measurable.of_eval
    intro i
    exact ((measurable_pi_apply i).comp (measurable_subtypeVal.comp (measurable_pi_apply
      l))).div_const _
  have hE : MeasurableSet {z : Fin (k + 1) → Fin n → ℝ | ∀ l i, z l i ≤ a l} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun i => by
      change MeasurableSet ((fun z : Fin (k + 1) → Fin n → ℝ => z l i) ⁻¹' Set.Iic (a l))
      exact (show Measurable (fun z : Fin (k + 1) → Fin n → ℝ => z l i) by fun_prop)
        measurableSet_Iic
  have hmeasure : μ.map (fun Y (l : Fin (k + 1)) i => (Y l).val i / Real.sqrt (t l : ℝ))
      {z | ∀ l i, z l i ≤ a l} = μ A := by
    rw [Measure.map_apply hmap hE]
    rfl
  have he' := he
  simp_rw [htest] at he'
  change (∫ Y, A.indicator (1 : (Fin (k + 1) → BrownianChamber n) → ℝ) Y ∂μ) = _ at he'
  rw [integral_indicator_one hA] at he'
  have hpair (i j : Fin n) :
      (∫ y, (f (Fin.last k) i y * q (Fin.last k) y) * hermitePolynomialMode j y ∂gaussianReal 0 1) =
      ∫ y in Set.Iic (a (Fin.last k)), f (Fin.last k) i y * hermitePolynomialMode j y ∂gaussianReal
        0 1 := by
    rw [hterminal, integral_indicator measurableSet_Iic]
  simp_rw [hpair] at he'
  change μ.map _ _ = _
  rw [hmeasure, ← he', Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ A)]

/-- The threshold mask facts extracted from
`PathLaws.brownianChamberEntranceHistoryLaw_hermite_multitime_count`: the mask
is measurable, takes values in `[0,1]`, and its particle product is the product
of powers whose exponents count strict exceedances of each threshold. -/
theorem hermiteMultitimeThresholdMask_facts (n k m : ℕ)
    (a : Fin (k + 1) → Fin m → ℝ) (z : Fin (k + 1) → Fin m → ℝ)
    (hz0 : ∀ l j, 0 ≤ z l j) (hz1 : ∀ l j, z l j ≤ 1) :
    let q : Fin (k + 1) → ℝ → ℝ := fun l x => ∏ j, if a l j < x then z l j else 1
    (∀ l, Measurable (q l)) ∧
    (∀ l x, 0 ≤ q l x) ∧
    (∀ l x, q l x ≤ 1) ∧
    (∀ (x : Fin (k + 1) → Fin n → ℝ),
      (∏ l : Fin (k + 1), ∏ i : Fin n, q l (x l i)) =
        ∏ l : Fin (k + 1), ∏ j : Fin m, (z l j) ^
          (Finset.univ.filter (fun i : Fin n => a l j < x l i)).card) := by
  classical
  dsimp only
  let q : Fin (k + 1) → ℝ → ℝ := fun l x => ∏ j, if a l j < x then z l j else 1
  -- Each threshold contributes a measurable piecewise constant factor.
  have hq (l : Fin (k + 1)) : Measurable (q l) := by
    unfold q
    apply Finset.measurable_prod
    intro j _
    exact measurable_const.piecewise (measurableSet_lt measurable_const measurable_id)
      measurable_const
  -- The pointwise hypotheses on z make every finite product lie in [0,1].
  have hq0 (l : Fin (k + 1)) (x : ℝ) : 0 ≤ q l x := by
    apply Finset.prod_nonneg
    intro j _
    split <;> simp_all
  have hq1 (l : Fin (k + 1)) (x : ℝ) : q l x ≤ 1 := by
    apply Finset.prod_le_one₀
    · intro j _
      split <;> simp_all
    · intro j _
      split <;> simp_all
  -- Swap the finite products and gather identical threshold factors by count.
  have hcount (x : Fin (k + 1) → Fin n → ℝ) :
      (∏ l : Fin (k + 1), ∏ i : Fin n, q l (x l i)) =
      ∏ l : Fin (k + 1), ∏ j : Fin m, (z l j) ^
        (Finset.univ.filter (fun i : Fin n => a l j < x l i)).card := by
    apply Finset.prod_congr rfl
    intro l _
    simp only [q]
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro j _
    rw [← Finset.prod_filter]
    simp
  exact ⟨hq, hq0, hq1, hcount⟩

/-- The finite-threshold count generating function is the weighted Hermite
multitime determinant from `brownianChamberEntranceHistoryLaw_hermite_multitime_multiplier`. -/
theorem brownianChamberEntranceHistoryLaw_hermite_multitime_count (n k m : ℕ)
    (t : ℕ → ℝ≥0) (ht : 0 < t 0) (hs : StrictMono (fun l : Fin (k + 1) => t l))
    (a : Fin (k + 1) → Fin m → ℝ) (z : Fin (k + 1) → Fin m → ℝ)
    (hz0 : ∀ l j, 0 ≤ z l j) (hz1 : ∀ l j, z l j ≤ 1) :
    let q : Fin (k + 1) → ℝ → ℝ := fun l x => ∏ j, if a l j < x then z l j else 1
    ∃ f : Fin (k + 1) → Fin n → ℝ → ℝ,
      (∀ i, f 0 i = hermitePolynomialMode i) ∧
      (∀ j i, Measurable (f j i)) ∧
      (∀ (l : Fin k) i x,
        let r := Real.sqrt (t l.castSucc : ℝ) / Real.sqrt (t l.succ : ℝ)
        let μ := gaussianReal (r * x) ((t l.succ - t l.castSucc) / t l.succ)
        Integrable (fun y => f l.castSucc i y * q l.castSucc y) μ ∧
        f l.succ i x = ∫ y, f l.castSucc i y * q l.castSucc y ∂μ) ∧
      (∀ i j : Fin n, Integrable (fun y =>
        (f (Fin.last k) i y * q (Fin.last k) y) * hermitePolynomialMode j y) (gaussianReal 0 1)) ∧
      Integrable (fun Y => ∏ l : Fin (k + 1), ∏ j : Fin m,
        (z l j) ^ (Finset.univ.filter (fun i : Fin n => a l j <
          (Y l).val i / Real.sqrt (t l : ℝ))).card) (brownianChamberEntranceHistoryLaw n t
              (k + 1)) ∧
      (∫ Y, ∏ l : Fin (k + 1), ∏ j : Fin m,
        (z l j) ^ (Finset.univ.filter (fun i : Fin n => a l j <
          (Y l).val i / Real.sqrt (t l : ℝ))).card ∂brownianChamberEntranceHistoryLaw n t (k + 1)) =
        (∏ l : Fin k, ∏ i : Fin n, (Real.sqrt (t l.succ : ℝ) /
          Real.sqrt (t l.castSucc : ℝ)) ^ i.val) *
          (Matrix.of fun i j : Fin n => ∫ y,
            (f (Fin.last k) i y * q (Fin.last k) y) * hermitePolynomialMode j y ∂gaussianReal 0
              1).det := by
  classical
  dsimp only
  let q : Fin (k + 1) → ℝ → ℝ := fun l x => ∏ j, if a l j < x then z l j else 1
  -- Reuse the shared mask facts and instantiate its product identity at scaled coordinates.
  obtain ⟨hq, hq0, hq1, hcount⟩ := hermiteMultitimeThresholdMask_facts n k m a z hz0 hz1
  have hcount (Y : Fin (k + 1) → BrownianChamber n) :=
    hcount (fun l i => (Y l).val i / Real.sqrt (t l : ℝ))
  -- Apply the general multiplier identity and rewrite its test as count powers.
  obtain ⟨f, h0, hm, hf, hT, hi, he⟩ :=
    brownianChamberEntranceHistoryLaw_hermite_multitime_multiplier n k t ht hs q hq hq0 hq1
  refine ⟨f, h0, hm, hf, hT, ?_, ?_⟩
  · convert hi using 1
    funext Y
    exact (hcount Y).symm
  · convert he using 1
    congr 1
    funext Y
    exact (hcount Y).symm

end PathLaws
