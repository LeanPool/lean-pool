/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSelectorGeneratorLaw

/-! # Native Selector Sharp Upper -/

@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology ContDiff

namespace C201.AppendixB.Selector.Common
open SpeedChange.OneSided _root_.C201.AppendixB.Selector.Cells
variable {ι : Type} [Fintype ι]
namespace Restart
open _root_.C201.AppendixB.Path
variable [Nonempty ι] (R : Recipe ι)

/-- The clock is independent of the model sample, which is started in
the speed-tilted stationary probability measure. Time is in clock units. -/
structure Realizes (m K : ℝ) (T : Plane) : Prop where
  probability : IsProbabilityMeasure R.ν
  stationary : ∀ t, MeasurePreserving (process R t) R.ν R.ν
  initial :
    ∀ g : Pt → ℝ,
      Measurable g →
        (∫ x, g (origin x) ∂R.ν) =
          ∫ z, R.S.density z * g (projectPt z) ∂liftLaw.prod selectorIntervalHaar
  paths : ∀ x, Continuous (X R · x)
  adapted : ∀ t, Measurable[filtration R t] (X R t)
  projected : ∀ t x, projectPt (X R t x) = location R t x
  restartLaw : Markov R
  dynkin :
    ∀ (θ : CellVector →L[ℝ] ℝ) (l : ℝ) (o : CoverPt),
      Martingale
        (fun t x =>
          test θ l o (X R t x) -
            ∫ u in 0..(t : ℝ), operator R (test θ l o) (X R u.toNNReal x))
        (filtration R) R.ν
  regular :
    ContDiff ℝ ∞ R.S.density ∧
      ContDiff ℝ ∞ R.S.current ∧ ∀ i j, ContDiff ℝ ∞ (fun x => R.S.mobility x i j)
  elliptic : ∀ x, 0 < R.S.density x ∧ (R.S.mobility x).PosDef ∧ R.S.fluxDivergence x = 0
  normalization : (∫ z, R.S.density z ∂liftLaw.prod selectorIntervalHaar) = 1
  mobility : (∫ x, R.M (origin x) (.inl 0) (.inl 0) ∂R.ν) = m
  entropy : (∫ x, fluxCost (R.M (origin x)) (R.v (origin x)) ∂R.ν) ≤ K
  first : corr R 1 = T.1
  second : corr R 2 = T.2

theorem from_witness {m K : ℝ} {T : Plane} (a : PhysicalWitness m K T) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (Q : Recipe I), Realizes Q m K T := by
  obtain
    ⟨I, f, n, D, J, σ, smooth, ell, k, p, γ, hγ, h₁, h₂, hν, hstat, _, ds, cs, ms, ep, hn, hm,
      hc⟩ :=
    a
  let Q : Recipe I := ⟨D, J, σ, smooth, ell, k, p, γ, hγ⟩
  refine
    ⟨I, f, n, Q, hν, hstat, ?_, X_cont Q, X_ad Q, X_proj Q, physical_markov Q hν, fun θ l =>
      generator_law Q θ l hν, ⟨ds, cs, ms⟩, ep, hn, Q.actual_mean.trans hm,
      Q.actual_rate.trans_le hc, (corr_exact Q 1).trans h₁, (corr_exact Q 2).trans h₂⟩
  intro g hg
  simp_rw [Q.lift_rho]
  exact Cells.expectation D k p γ g hg

theorem generator_upper_uniform {r E : ℝ} (hr : 0 < r) (hr4 : r < 4) (hE : 0 < E) :
    ∃ δ : ℝ,
      0 < δ ∧
        ∀ m : ℝ,
          0 < m →
            m < δ →
              ∀ T : Plane,
                dist (normalized m T) (1, r) < δ →
                  ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (Q : Recipe I),
                    Realizes Q m (m * ((lowerFrontier r).toReal + E)) T := by
  obtain ⟨δ, hδ, H⟩ := stationary_upper_uniform hr hr4 hE
  exact ⟨δ, hδ, fun m hm hu T h => from_witness (H m hm hu T h)⟩
end Restart
end C201.AppendixB.Selector.Common
