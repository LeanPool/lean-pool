/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Cond
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.CorFill.Refill
import LeanPool.FPPFluctuations.Curvature.Found.Cond.Outside

/-! Simultaneous test failures on disjoint boxes (pl:4087–4090). -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

open Classical in
/-- If at least (m) independent tests fail, some (m)-element subfamily all fail. -/
theorem measure_encounter_test_failures_le {ι : Type*} (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F) (R : Finset ι) (m : ℕ)
    (S : R → Set (Edge 1)) (hS : Pairwise fun i j => Disjoint (S i) (S j))
    (G : R → Set (Config 1)) (hGmeas : ∀ i, MeasurableSet (G i))
    (hGlocal : ∀ i, IsDeterminedOutside (S i)ᶜ (G i))
    (ξ : ℝ≥0∞) (hGprob : ∀ i, P (G i) ≤ ξ) :
    P {ω | m ≤ (R.attach.filter fun i => ω ∈ G i).card} ≤ 2 ^ R.card * ξ ^ m := by
  classical
  let extend (i : R) (x : S i → ℝ≥0) : Config 1 :=
    fun e => if he : e ∈ S i then x ⟨e, he⟩ else 0
  have hext (i : R) : Measurable (extend i) := by
    refine measurable_pi_iff.mpr fun e => ?_
    by_cases h : e ∈ S i
    · simpa only [extend, dite_eq_left h] using measurable_pi_apply (⟨e, h⟩ : S i)
    · simpa only [extend, dite_eq_right h] using (measurable_const (a := (0 : ℝ≥0))
        (β := S i → ℝ≥0))
  have hpre (i : R) : (fun (ω : Config 1) (e : S i) => ω e) ⁻¹' (extend i ⁻¹' G i) = G i := by
    ext ω
    change extend i (fun e => ω e) ∈ G i ↔ ω ∈ G i
    apply hGlocal i
    intro e he
    have hs : e ∈ S i := by simpa using he
    exact dite_eq_left hs
  have hI := corFill_iIndepFun_restrict F P hP S hS
  have hprod (T : Finset R) :
      P (⋂ i ∈ T, G i) = ∏ i ∈ T, P (G i) := by
    simpa only [hpre] using hI.measure_inter_preimage_eq_mul T (sets := fun i => extend i ⁻¹' G i)
      (fun i _ => (hext i) (hGmeas i))
  have hcover : {ω | m ≤ (R.attach.filter fun i => ω ∈ G i).card} ⊆
      ⋃ T ∈ R.attach.powersetCard m, ⋂ i ∈ T, G i := by
    intro ω hω
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hω
    exact Set.mem_biUnion (Finset.mem_powersetCard.mpr
      ⟨hT.trans (Finset.filter_subset _ _), hTc⟩)
      (by simpa only [Set.mem_iInter] using fun i hi => (Finset.mem_filter.mp (hT hi)).2)
  calc
    _ ≤ ∑ T ∈ R.attach.powersetCard m, P (⋂ i ∈ T, G i) :=
      (measure_mono hcover).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _T ∈ R.attach.powersetCard m, ξ ^ m := by
      refine Finset.sum_le_sum fun T hT => ?_
      rw [hprod, ← (Finset.mem_powersetCard.mp hT).2, ← Finset.prod_const]
      exact Finset.prod_le_prod fun i _ => hGprob i
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← Nat.cast_ofNat (R := ℝ≥0∞) (n := 2),
        ← Nat.cast_pow]
      gcongr
      calc
        _ ≤ R.attach.powerset.card := Finset.card_le_card fun T hT =>
          Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hT).1
        _ = _ := by simp

end FPPCurvature
