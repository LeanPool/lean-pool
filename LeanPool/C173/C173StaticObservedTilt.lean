/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173HarmonicInitialSplit
public import LeanPool.C173.C173InitialTilt

/-! # Actual stationary scalar likelihood from the Gibbs tilt -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace C173.RootDensity

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Reconstruct a spatial vector from its scalar sum and its centered residual. -/
def initialMerge (y : ℝ) (z : ι → ℝ) (i : ι) : ℝ :=
  z i + (Fintype.card ι : ℝ)⁻¹ * y

private theorem initialMerge_split (x : ι → ℝ) :
    initialMerge (initialBright x) (initialDark x) = x := by
  ext i
  simp [initialMerge, initialDark]

private theorem measurable_initialBright : Measurable (initialBright : (ι → ℝ) → ℝ) :=
  Finset.univ.measurable_fun_sum fun i _ ↦ measurable_pi_apply i

private theorem measurable_initialDark : Measurable (initialDark : (ι → ℝ) → (ι → ℝ)) := by
  apply Measurable.of_eval
  intro i
  exact (measurable_pi_apply i).sub (measurable_const.mul measurable_initialBright)

private theorem measurable_initialMerge :
    Measurable (fun p : ℝ × (ι → ℝ) ↦ initialMerge p.1 p.2) := by
  apply Measurable.of_eval
  intro i
  exact ((measurable_pi_apply i).comp measurable_snd).add
    (measurable_const.mul measurable_fst)

/-- Under an independent bright/dark split, tilting the spatial law and
projecting to the readout gives the exact averaged dark density. -/
theorem map_initialBright_withDensity (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    (hind : IndepFun initialBright initialDark μ) {r : (ι → ℝ) → ℝ≥0∞} (hr : Measurable r) :
    (μ.withDensity r).map initialBright =
      (μ.map initialBright).withDensity
        (fun y ↦ ∫⁻ z, r (initialMerge y z) ∂(μ.map initialDark)) := by
  let f : ℝ × (ι → ℝ) → ℝ≥0∞ := fun p ↦ r (initialMerge p.1 p.2)
  let split : (ι → ℝ) → ℝ × (ι → ℝ) := fun x ↦ (initialBright x, initialDark x)
  have hb := measurable_initialBright (ι := ι)
  have hd := measurable_initialDark (ι := ι)
  have hspl : Measurable split := hb.prodMk hd
  have hf : Measurable f := hr.comp measurable_initialMerge
  have hProd : μ.map split = (μ.map initialBright).prod (μ.map initialDark) :=
    hind.map_prod_eq_prod_map_map hb.aemeasurable hd.aemeasurable
  ext s hs
  rw [Measure.map_apply hb hs, withDensity_apply _ (hb hs), withDensity_apply _ hs]
  calc
    _ = ∫⁻ p in s ×ˢ Set.univ, f p ∂(μ.map split) := by
      rw [Measure.restrict_map hspl (hs.prod MeasurableSet.univ), lintegral_map hf hspl]
      have hpre : split ⁻¹' (s ×ˢ Set.univ) = initialBright ⁻¹' s := by
        ext x
        simp [split]
      rw [hpre]
      simp only [f, split, initialMerge_split]
    _ = _ := by
      rw [hProd, setLIntegral_prod _ hf.aemeasurable.restrict]
      simp only [Measure.restrict_univ, f]

variable [Nonempty ι] [DecidableEq ι]

/-- The actual harmonic Gibbs reference law splits into independent scalar
readout and centered spatial residual. -/
theorem harmonic_gibbs_initial_indep (G : SimpleGraph ι) [DecidableRel G.Adj]
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    [IsProbabilityMeasure (gibbsMeasure 0 0 (harmonicGraphMatrix G α κ) T)] :
    IndepFun initialBright initialDark (gibbsMeasure 0 0 (harmonicGraphMatrix G α κ) T) := by
  let M := harmonicGraphMatrix G α κ
  have hM := harmonicGraphMatrix_posDef G hα hκ
  exact (gaussian_initial_split (hM.inv.posSemidef.smul hT.le)
    (harmonicGraphMatrix_covariance_row G hα hκ)
    (harmonic_gibbs_hasLaw_multivariate M hM hT)).2.1

/-- The printed time-zero observed likelihood, as a physical dark Gibbs
integral at the actual scalar readout. -/
theorem static_graph_observed_tilt (G : SimpleGraph ι) [DecidableRel G.Adj]
    {α κ T g : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (hg : 0 ≤ g)
    [IsProbabilityMeasure (gibbsMeasure 0 0 (harmonicGraphMatrix G α κ) T)] :
    let M := harmonicGraphMatrix G α κ
    let Q := gibbsMeasure 0 0 M T
    let D := Q.map initialDark
    (gibbsMeasure (fun _ ↦ g) 0 M T).map initialBright =
      (Q.map initialBright).withDensity fun y ↦ ∫⁻ z,
        ENNReal.ofReal ((gibbsNormalizer 0 0 M T / gibbsNormalizer (fun _ ↦ g) 0 M T) *
          Real.exp (-(g * ∑ i, initialMerge y z i ^ 4) / (4 * T))) ∂D := by
  dsimp only
  rw [initial_gibbs_tilt (a := α/2) (by positivity) hT hg _
      (harmonicGraphMatrix_coercive G α hκ)]
  exact map_initialBright_withDensity _ (harmonic_gibbs_initial_indep G hα hκ hT)
    (by fun_prop)

end
end C173.RootDensity
