/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Useful.Oriented.Sharp.Integration
public import LeanPool.FPPFluctuations.Curvature.Useful.Oriented.Basic.Threshold
import LeanPool.FPPFluctuations.Curvature.Useful.Oriented.Explore.Decay
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Percolation.Critical
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Sharpness of oriented percolation

Ported from FPPVariance@95ee324: CurvatureVariance/Infra/Percolation/Sharpness.lean

The finite-volume differential inequality gives a positive probability of
infinite oriented reachability above the threshold defined by `φ`.
The exploration bound gives exponential decay below the same threshold.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval Filter
open scoped ENNReal Topology
open CurvatureVariance CurvatureVariance.Infra.Percolation

namespace FPPCurvature.Oriented

/-- The critical parameter `pTilde_c` of Duminil-Copin and Tassion for oriented percolation. -/
@[expose] noncomputable def orientedPhiCriticalProb : ℝ :=
  sSup (Subtype.val '' {p : unitInterval |
    ∃ S : Finset (Vertex 1), (0 : Vertex 1) ∈ S ∧ orientedPhi p 0 S < 1})

private theorem orientedPhiCriticalProb_mem_Icc : orientedPhiCriticalProb ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sSup_image_val_nonneg _, sSup_image_val_le_one _⟩

/-- Above `pTilde_c`, every finite set containing the origin has `φ_p(S) ≥ 1`. -/
private theorem one_le_orientedPhi_of_phiCriticalProb_lt {p : unitInterval}
    (hp : orientedPhiCriticalProb < p) (S : Finset (Vertex 1)) (hoS : (0 : Vertex 1) ∈ S) : 1 ≤
      orientedPhi p 0 S :=
  not_lt.1 fun h => (not_le.2 hp) (le_sSup_image_val
    (s := {p : unitInterval | ∃ S : Finset (Vertex 1), (0 : Vertex 1) ∈ S ∧ orientedPhi p 0 S < 1})
    ⟨S, hoS, h⟩)

/-- The mean-field lower bound with any `q ∈ (pTilde_c, p]` in place of `pTilde_c`. -/
private theorem le_orientedPercolationProb_of_lt {q : ℝ} {p : unitInterval}
    (hq : orientedPhiCriticalProb < q) (hqp : q ≤ p) (hp1 : (p : ℝ) < 1) :
    ENNReal.ofReal ((p - q) / (p * (1 - q))) ≤ orientedPercolationProb p := by
  rw [orientedPercolationProb_eq]
  have ht := tendsto_measure_iInter_atTop (μ := percolation (latticeGraph 1) p)
    (fun n => (measurableSet_orientedArm 0 n).nullMeasurableSet)
    (antitone_orientedArm 0) ⟨0, measure_ne_top _ _⟩
  refine ge_of_tendsto' ht fun n => ?_
  change _ ≤ percolation (latticeGraph 1) p (orientedArm 0 n)
  rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
  exact le_toReal_percolation_orientedArm n (orientedPhiCriticalProb_mem_Icc.1.trans_lt hq)
    hqp hp1 fun _ hqp' _ S h0 => one_le_orientedPhi_of_phiCriticalProb_lt (hq.trans hqp') S h0

/-- **The mean-field lower bound** ([Duminil-Copin and Tassion, Theorem 1.1(2)] for `pTilde_c`,
proved in §2.2): for `pTilde_c < p < 1`, `θ(p) ≥ (p - pTilde_c)/(p (1 - pTilde_c))`. -/
private theorem le_orientedPercolationProb_mean_field {p : unitInterval}
    (hp : orientedPhiCriticalProb < p) (hp1 : (p : ℝ) < 1) :
    ENNReal.ofReal ((p - orientedPhiCriticalProb) / (p * (1 - orientedPhiCriticalProb))) ≤
      orientedPercolationProb p := by
  set pc := orientedPhiCriticalProb
  have hcont : ContinuousAt (fun q : ℝ => ENNReal.ofReal ((p - q) / (p * (1 - q)))) pc := by
    refine ENNReal.continuous_ofReal.continuousAt.comp ?_
    refine ContinuousAt.div (continuousAt_const.sub continuousAt_id)
      (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)) ?_
    have : 0 < (p : ℝ) := orientedPhiCriticalProb_mem_Icc.1.trans_lt hp
    have : 0 < 1 - pc := by linarith
    positivity
  refine le_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi pc))) ?_
  filter_upwards [Ioo_mem_nhdsGT hp] with q hq
  exact le_orientedPercolationProb_of_lt hq.1 hq.2.le hp1

/-- The mean-field bound is positive above `pTilde_c`. -/
private theorem orientedPercolationProb_pos_of_phiCriticalProb_lt {p : unitInterval}
    (hp : orientedPhiCriticalProb < p) : 0 < orientedPercolationProb p := by
  set pc := orientedPhiCriticalProb
  have hpc0 : 0 ≤ pc := orientedPhiCriticalProb_mem_Icc.1
  -- The midpoint stays below one even when the target parameter equals one.
  set p' : ℝ := (pc + p) / 2
  have hp'1 : p' < 1 := by
    have := p.property.2; simp only [p']; linarith
  have hp'p : p' ≤ p := by simp only [p']; linarith
  have hpcp' : pc < p' := by simp only [p']; linarith
  set p'I : unitInterval := ⟨p', by linarith, hp'1.le⟩
  have hpos : 0 < ENNReal.ofReal ((p' - pc) / (p' * (1 - pc))) := by
    rw [ENNReal.ofReal_pos]
    have : 0 < 1 - pc := by linarith
    have : 0 < p' := by linarith
    have : 0 < p' - pc := by linarith
    positivity
  exact (hpos.trans_le (le_orientedPercolationProb_mean_field (p := p'I) hpcp' hp'1)).trans_le
    (monotone_orientedPercolationProb (show p'I ≤ p from hp'p))

/-- **`p_c ≤ pTilde_c`.** -/
private theorem orientedCriticalProb_le_phiCriticalProb :
    orientedCriticalProb ≤ orientedPhiCriticalProb := by
  refine Real.sSup_le ?_ orientedPhiCriticalProb_mem_Icc.1
  rintro _ ⟨p, hp, rfl⟩
  by_contra h
  exact (orientedPercolationProb_pos_of_phiCriticalProb_lt (not_le.1 h)).ne' hp

/-- Below `pTilde_c`, some finite set containing the origin has `φ_p(S) < 1`, since `φ_p(S)`
increases with `p`. -/
private theorem exists_orientedPhi_lt_one_of_lt_phiCriticalProb {p : unitInterval}
    (hp : (p : ℝ) < orientedPhiCriticalProb) :
    ∃ S : Finset (Vertex 1), (0 : Vertex 1) ∈ S ∧ orientedPhi p 0 S < 1 := by
  have hne : (Subtype.val '' {p : unitInterval |
      ∃ S : Finset (Vertex 1), (0 : Vertex 1) ∈ S ∧ orientedPhi p 0 S < 1}).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have : orientedPhiCriticalProb = 0 := by rw [orientedPhiCriticalProb, h, Real.sSup_empty]
    have := p.property.1
    linarith
  obtain ⟨_, ⟨p', ⟨S, hoS, hS⟩, rfl⟩, hpp'⟩ := exists_lt_of_lt_csSup hne hp
  exact ⟨S, hoS, (monotone_orientedPhi 0 S (show p ≤ p' from hpp'.le)).trans_lt hS⟩

private theorem orientedArm_decay_of_lt_phiCriticalProb {p : unitInterval}
    (hp : (p : ℝ) < orientedPhiCriticalProb) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      percolation (latticeGraph 1) p (orientedArm 0 n) ≤ ENNReal.ofReal (Real.exp (-(c * n))) := by
  obtain ⟨S, h0, hS⟩ := exists_orientedPhi_lt_one_of_lt_phiCriticalProb hp
  exact exists_percolation_orientedArm_le_exp_of_orientedPhi_lt_one
    (hp.trans_le orientedPhiCriticalProb_mem_Icc.2) h0 hS

private theorem orientedPercolationProb_eq_zero_of_lt_phiCriticalProb {p : unitInterval}
    (hp : (p : ℝ) < orientedPhiCriticalProb) : orientedPercolationProb p = 0 := by
  obtain ⟨c, hc, h⟩ := orientedArm_decay_of_lt_phiCriticalProb hp
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-(c * n)))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc)))
  refine le_antisymm (ge_of_tendsto' ht fun n => ?_) zero_le
  rw [orientedPercolationProb_eq]
  exact (measure_mono (Set.iInter_subset _ n)).trans (h n)

private theorem orientedPhiCriticalProb_le_criticalProb :
    orientedPhiCriticalProb ≤ orientedCriticalProb := by
  by_contra h
  rw [not_le] at h
  let q := (orientedCriticalProb + orientedPhiCriticalProb) / 2
  have h0 : 0 ≤ orientedCriticalProb := sSup_image_val_nonneg _
  have h1 := orientedPhiCriticalProb_mem_Icc.2
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hq1 : q ≤ 1 := by dsimp [q]; linarith
  have hlt : q < orientedPhiCriticalProb := by dsimp [q]; linarith
  have hgt : orientedCriticalProb < q := by dsimp [q]; linarith
  let p : unitInterval := ⟨q, hq0, hq1⟩
  have hle : q ≤ orientedCriticalProb :=
    le_sSup_image_val (s := {p : unitInterval | orientedPercolationProb p = 0}) (p := p)
      (orientedPercolationProb_eq_zero_of_lt_phiCriticalProb hlt)
  exact (not_le_of_gt hgt) hle

/-- The finite-set threshold equals the oriented percolation threshold. -/
theorem orientedPhiCriticalProb_eq : orientedPhiCriticalProb = orientedCriticalProb :=
  le_antisymm orientedPhiCriticalProb_le_criticalProb orientedCriticalProb_le_phiCriticalProb

/-- Oriented arm probabilities decay exponentially below criticality, uniformly in the start. -/
theorem exists_percolation_orientedArm_le_exp {p : unitInterval}
    (hp : (p : ℝ) < orientedCriticalProb) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : Vertex 1) (n : ℕ),
      percolation (latticeGraph 1) p (orientedArm x n) ≤ ENNReal.ofReal (Real.exp (-(c * n))) := by
  rw [← orientedPhiCriticalProb_eq] at hp
  obtain ⟨c, hc, h⟩ := orientedArm_decay_of_lt_phiCriticalProb hp
  exact ⟨c, hc, fun x n => (percolation_orientedArm_eq p x n).trans_le (h n)⟩

end FPPCurvature.Oriented

namespace FPPCurvature

/-- The probability of oriented reachability to level `n` decays exponentially below criticality. -/
theorem measure_orientedReach_level_le (p : unitInterval) (hp : (p : ℝ) < orientedCriticalProb) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      setBernoulli (Set.univ : Set (Edge 1)) p
          {S | ∃ x : Vertex 1, Relation.ReflTransGen (orientedOpenStep S) 0 x ∧
            x.1 + x.2 0 = (n : ℤ)} ≤
        ENNReal.ofReal (Real.exp (-(c * n))) := by
  obtain ⟨c, hc, h⟩ := Oriented.exists_percolation_orientedArm_le_exp hp
  exact ⟨c, hc, fun n => (Oriented.setBernoulli_orientedReach_level_eq p n).trans_le (h 0 n)⟩

/-- Above the oriented threshold, the probability of infinite oriented reachability is positive. -/
theorem orientedPercolationProb_pos_of_lt {p : unitInterval}
    (hp : orientedCriticalProb < (p : ℝ)) : 0 < orientedPercolationProb p := by
  rw [← Oriented.orientedPhiCriticalProb_eq] at hp
  exact Oriented.orientedPercolationProb_pos_of_phiCriticalProb_lt hp

end FPPCurvature
