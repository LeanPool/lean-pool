/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegPredictable.Defs
import LeanPool.FPPFluctuations.Lattice.RegPredictable.Heavy

/-! The first-hit square identity loses at most the bad-event probability in each column. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

private theorem regGain_integrable_heavy_product
    (P : Measure (Config 1)) [IsProbabilityMeasure P] {u z : Vertex 1}
    (γ : Config 1 → (latticeGraph 1).Walk u z) (hγ : ∀ w, MeasurableSet {ω | γ ω = w})
    (hp : ∀ᵐ ω ∂P, (γ ω).IsPath) (v : ℝ≥0) (i y : ℤ) (b : ℕ) :
    Integrable (fun ω => regPosterior P γ i y ω * (regHeavyIn v i y b ω (γ ω) : ℝ)) P := by
  let p := regPosterior P γ i y
  let eSet := regVarianceFinset i y b
  let q (e : Edge 1) := (regHeavyEvent γ v e).indicator (fun _ => (1 : ℝ))
  have hm (e : Edge 1) : MeasurableSet (regHeavyEvent γ v e) :=
    reg_measurableSet_heavyEvent γ hγ v e
  have hpMeas : AEStronglyMeasurable p P := ((regPosterior_properties P γ hγ i y).1.mono
    (regPast_le i)).aestronglyMeasurable
  have hint (e : Edge 1) : Integrable (fun ω => p ω * q e ω) P := by
    refine (integrable_const (1 : ℝ)).mono'
      (hpMeas.mul ((measurable_const.indicator (hm e)).aestronglyMeasurable)) ?_
    filter_upwards [(regPosterior_properties P γ hγ i y).2.1] with ω hω
    dsimp [p, q]
    by_cases h : ω ∈ regHeavyEvent γ v e
    · simpa only [Set.indicator_of_mem h, mul_one, Real.norm_eq_abs, abs_of_nonneg hω.1] using hω.2
    · simp [Set.indicator_of_notMem h]
  refine (integrable_finsetSum eSet (fun e _ => hint e)).congr ?_
  filter_upwards [hp] with ω hω
  rw [reg_heavyIn_eq_sum_indicator γ v i y b ω hω, Finset.mul_sum]

/-- Keeping only the observed first hit gives a loss of at most the bad mass per column. -/
theorem regGain_column_heavy_lower
    (P : Measure (Config 1)) [IsProbabilityMeasure P] {u z : Vertex 1}
    (γ : Config 1 → (latticeGraph 1).Walk u z) (hγ : ∀ w, MeasurableSet {ω | γ ω = w})
    (hp : ∀ᵐ ω ∂P, (γ ω).IsPath) (v : ℝ≥0) (i : ℤ) (b : ℕ) (Y : Finset ℤ)
    (E : Set (Config 1)) (hE : MeasurableSet E) {L : ℝ} (hL : 0 ≤ L)
    (hgood : ∀ᵐ ω ∂P, ω ∉ E → ∀ y ∈ Y, regFirstHit i (γ ω) = some (vtx i y) →
      L ≤ (regHeavyIn v i y b ω (γ ω) : ℝ)) :
    L * ((∑ y ∈ Y, ∫ ω, regPosterior P γ i y ω ^ 2 ∂P) - P.real E) ≤
      ∑ y ∈ Y, ∫ ω, regPosterior P γ i y ω * (regHeavyIn v i y b ω (γ ω) : ℝ) ∂P := by
  let H (y : ℤ) := {ω | regFirstHit i (γ ω) = some (vtx i y)}
  let p (y : ℤ) := regPosterior P γ i y
  let f (ω : Config 1) := ∑ y ∈ Y, (H y).indicator (p y) ω
  let g (ω : Config 1) := ∑ y ∈ Y, p y ω * (regHeavyIn v i y b ω (γ ω) : ℝ)
  have hH (y : ℤ) : MeasurableSet (H y) := measurableSet_regFirstHit_eq γ hγ i _
  have hf : Integrable f P := integrable_finsetSum _ fun y _ => integrable_condExp.indicator (hH y)
  have hgTerm (y : ℤ) := regGain_integrable_heavy_product P γ hγ hp v i y b
  have hg : Integrable g P := integrable_finsetSum _ fun y _ => hgTerm y
  have hpost : ∀ᵐ ω ∂P, ∀ y, 0 ≤ p y ω ∧ p y ω ≤ 1 :=
    ae_all_iff.2 fun y => (regPosterior_properties P γ hγ i y).2.1
  have hfg : ∀ᵐ ω ∂P, Eᶜ.indicator (fun ω => L * f ω) ω ≤ g ω := by
    filter_upwards [hpost, hgood] with ω hω htest
    by_cases he : ω ∈ E
    · rw [Set.indicator_of_notMem (show ω ∉ Eᶜ from not_not_intro he)]
      exact Finset.sum_nonneg fun y _ => mul_nonneg (hω y).1 (Nat.cast_nonneg _)
    · rw [Set.indicator_of_mem (show ω ∈ Eᶜ from he)]
      dsimp only [f, g]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro y hy
      by_cases hh : ω ∈ H y
      · rw [Set.indicator_of_mem hh, mul_comm L]
        exact mul_le_mul_of_nonneg_left (htest he y hy hh) (hω y).1
      · rw [Set.indicator_of_notMem hh, mul_zero]
        exact mul_nonneg (hω y).1 (Nat.cast_nonneg _)
  have hf₁ : ∀ᵐ ω ∂P, f ω ≤ 1 := by
    filter_upwards [hpost] with ω hω
    by_cases he : ∃ y ∈ Y, ω ∈ H y
    · obtain ⟨y, hy, hh⟩ := he
      rw [show f ω = (H y).indicator (p y) ω by
        apply Finset.sum_eq_single_of_mem y hy
        intro z _ hzy
        apply Set.indicator_of_notMem
        intro hz
        apply hzy
        have h₁ : regFirstHit i (γ ω) = some (vtx i z) := hz
        have h₂ : regFirstHit i (γ ω) = some (vtx i y) := hh
        exact congrArg (fun x : Vertex 1 => x.2 0) (Option.some.inj (h₁.symm.trans h₂))]
      rw [Set.indicator_of_mem hh]
      exact (hω y).2
    · have hzero : f ω = 0 := Finset.sum_eq_zero fun y hy =>
        Set.indicator_of_notMem (fun hh => he ⟨y, hy, hh⟩) _
      rw [hzero]
      exact zero_le_one
  have hbad : (∫ ω in E, f ω ∂P) ≤ P.real E := by
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using
      setIntegral_mono_ae hf.integrableOn (integrable_const (1 : ℝ)).integrableOn hf₁
  have htotal : (∫ ω, f ω ∂P) = ∑ y ∈ Y, ∫ ω, p y ω ^ 2 ∂P := by
    rw [integral_finsetSum Y (f := fun y => (H y).indicator (p y))
      (fun y _ => integrable_condExp.indicator (hH y))]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [integral_indicator (hH y)]
    exact (reg_integral_posterior_sq P γ hγ i y).symm
  have hcompare := integral_mono_ae ((hf.const_mul L).indicator hE.compl) hg hfg
  rw [integral_indicator hE.compl, integral_const_mul] at hcompare
  have hsplit := integral_add_compl hE hf
  have hgEq : (∫ ω, g ω ∂P) =
      ∑ y ∈ Y, ∫ ω, p y ω * (regHeavyIn v i y b ω (γ ω) : ℝ) ∂P :=
    integral_finsetSum Y (fun y _ => hgTerm y)
  rw [hgEq] at hcompare
  refine (mul_le_mul_of_nonneg_left ?_ hL).trans hcompare
  rw [← htotal, ← hsplit]
  linarith only [hbad]

end FPPLattice
