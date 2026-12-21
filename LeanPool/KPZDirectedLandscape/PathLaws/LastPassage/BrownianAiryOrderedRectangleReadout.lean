/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAiryFiniteCDF
public import LeanPool.KPZDirectedLandscape.PathLaws.Convergence.FiniteLowerRectangleWeakLimit

/-! # Brownian airy ordered rectangle readout -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace PathLaws.DL

/-- The valid-rank evaluation map for the DOV `T:airy-line` scaling, used in
 the auxiliary readout for Corwin–Hammond Proposition 3.12 (H2). -/
def orderedRectangleReadout {k r N : ℕ} (y : Fin k → ℝ)
    (rank : Fin k → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1) (m : ℕ)
    (f : Fin (m + N + 1) → C(ℝ, ℝ)) : Fin (k * r) → ℝ :=
  fun a => f ⟨rank (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2,
    by have := hN (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2; omega⟩
    (y (finProdFinEquiv.symm a).1)

/-- The DOV `T:airy-line` valid-rank evaluation map is measurable; this is the
 readout used for Corwin–Hammond Proposition 3.12 (H2). -/
theorem measurable_orderedRectangleReadout {k r N : ℕ} (y : Fin k → ℝ)
    (rank : Fin k → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1) (m : ℕ) :
    Measurable (orderedRectangleReadout y rank hN m) := by
  apply Measurable.of_eval
  intro a
  exact (ContinuousMap.measurable_eval _).comp (measurable_pi_apply _)

/-- The actual finite evaluation law for the DOV `T:airy-line` scaling,
 used in the auxiliary readout for Corwin–Hammond Proposition 3.12 (H2). -/
noncomputable def orderedRectangleLaw {k r N : ℕ} (y : Fin k → ℝ)
    (rank : Fin k → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1) (m : ℕ) :
    ProbabilityMeasure (Fin (k * r) → ℝ) :=
  (rescaledBrownianMelonLaw (⟨m + N + 1, Nat.zero_lt_succ (m + N)⟩ : ℕ+)).map
    (orderedRectangleReadout y rank hN m)


/-- The actual valid-rank evaluation laws have convergent lower rectangle
probabilities. This is the readout from `tendsto_rescaledBrownianMelonLaw_finite_cdf`
for DOV `T:airy-line` and Corwin–Hammond Proposition 3.12 (H2). -/
theorem tendsto_orderedRectangleLaw_lower_rectangle {k r N : ℕ}
    (y : Fin k → ℝ) (hy : StrictMono y) (rank : Fin k → Fin r → ℕ)
    (hN : ∀ i j, rank i j < N + 1) (a : Fin (k * r) → ℝ) :
    ∃ p : ℝ≥0∞, Tendsto (fun m => (orderedRectangleLaw y rank hN m :
      Measure (Fin (k * r) → ℝ)) (pi univ (fun i => Iic (a i)))) atTop (𝓝 p) := by
  classical
  let e : Fin k × Fin r ≃ Fin (k * r) := finProdFinEquiv
  let u : Fin k → Fin r → ℝ := fun i j => a (e (i, j))
  -- Apply the finite CDF at the rectangle corner, then shift the size by N.
  obtain ⟨q, _, _, _, hcdf, _⟩ := tendsto_rescaledBrownianMelonLaw_finite_cdf y hy rank u
  let p := ∑ c ∈ Finset.pi Finset.univ
    (fun i => Finset.Iic (rank (e.symm i).1 (e.symm i).2)),
      q (fun i => c i (Finset.mem_univ i))
  refine ⟨ENNReal.ofReal p, ?_⟩
  have hshift := hcdf.comp (tendsto_add_atTop_nat N)
  have hreal : Tendsto (fun m => ((orderedRectangleLaw y rank hN m :
      Measure (Fin (k * r) → ℝ)).real (pi univ (fun i => Iic (a i))))) atTop (𝓝 p) := by
    apply hshift.congr'
    filter_upwards [] with m
    -- All ranks are valid at this size; evaluate the measurable preimage.
    let n : ℕ+ := ⟨m + N + 1, Nat.zero_lt_succ (m + N)⟩
    have hr : ∀ i : Fin (k * r), rank (e.symm i).1 (e.symm i).2 < m + N + 1 := by
      intro i
      have h := hN (e.symm i).1 (e.symm i).2
      omega
    have hrectangle : MeasurableSet (pi univ (fun i => Iic (a i))) :=
      MeasurableSet.univ_pi (fun _ => measurableSet_Iic)
    let μ : ProbabilityMeasure (Fin (m + N + 1) → C(ℝ, ℝ)) := rescaledBrownianMelonLaw n
    have heval := Measure.map_apply (μ := μ.toMeasure)
      (measurable_orderedRectangleReadout y rank hN m) hrectangle
    have hmap := ProbabilityMeasure.toMeasure_map μ (f := orderedRectangleReadout y rank hN m)
    have he : (orderedRectangleReadout y rank hN m) ⁻¹' (pi univ (fun i => Iic (a i))) =
        {f | ∀ i, f ⟨rank (e.symm i).1 (e.symm i).2, hr i⟩
          (y (e.symm i).1) ≤ a i} := by
      ext f
      simp only [mem_preimage, mem_ofPred_eq, Set.mem_pi, mem_univ, true_implies, mem_Iic,
        orderedRectangleReadout, e]
    have hmeasure : (orderedRectangleLaw y rank hN m : Measure (Fin (k * r) → ℝ))
        (pi univ (fun i => Iic (a i))) = μ.toMeasure
          {f | ∀ i, f ⟨rank (e.symm i).1 (e.symm i).2, hr i⟩
            (y (e.symm i).1) ≤ a i} := by
      change (μ.map (orderedRectangleReadout y rank hN m)).toMeasure _ = μ.toMeasure _
      exact (congrArg (fun ν : Measure (Fin (k*r) → ℝ) => ν _) hmap).trans
        (heval.trans (congrArg μ.toMeasure he))
    dsimp only [e] at hr
    -- Identify the CDF event with that preimage at the shifted size.
    simp only [Function.comp_def, dite_eq_left hr]
    change ENNReal.toReal _ = ENNReal.toReal _
    rw [hmeasure]
    congr 2
    ext f
    change (∀ i, f _ _ ≤ a (finProdFinEquiv (finProdFinEquiv.symm i))) ↔ _
    simp only [Equiv.apply_symm_apply, e]
    rfl
  -- Probability measures are finite, so real probabilities recover their ENNReal values.
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  convert h using 1
  funext m
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

end PathLaws.DL

end
