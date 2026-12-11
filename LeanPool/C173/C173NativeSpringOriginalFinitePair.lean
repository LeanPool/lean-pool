/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringNativePairReadback
import Mathlib.Data.Fin.VecNotation

/-! # C173 Native Spring Original Finite Pair -/

public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace C173.SpringBridge

open C173.Pathwise C173.RootDensity

/-- The exact finite two-bump contraction on the true sixteen-site
harmonic path window. Covariance, centering and joint Gaussianity are
produced from the original law, not supplied by the caller. -/
theorem actual_original_harmonic_bridge_pair
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (a b c p q r s v : Horizon (H : ℝ))
    (hab : (a : ℝ) ≤ b) (hbc : (b : ℝ) ≤ c) (hsep : (c : ℝ) ≤ p)
    (hpq : (p : ℝ) ≤ q) (hqr : (q : ℝ) ≤ r) :
    let Y (t : Horizon (H : ℝ)) (ω : Ω) := Call34.observe (path.stateSegment H ω) t
    let U := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) Y a b c
    let V := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) Y p q r
    let B₁ := brightBridgeCovariance α T a b c
    let B₂ := brightBridgeCovariance α T p q r
    (∫ w, (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P]) * (Y s w) ^ 2 * (Y v w) ^ 2 ∂P) =
      4 * ((B₁ (s : ℝ)) ^ 2 * (B₂ (v : ℝ)) ^ 2 + (B₁ (v : ℝ)) ^ 2 * (B₂ (s : ℝ)) ^ 2) := by
  let d : Fin 8 → Horizon (H : ℝ) := ![a, b, c, p, q, r, s, v]
  let Y (j : Fin 8) (ω : Ω) := Call34.observe (path.stateSegment H ω) (d j)
  let t (j : Fin 8) := (d j : ℝ)
  obtain ⟨g, hCov⟩ := actual_bright_finite_window_covariance G h16 hα hκ hT path hind hH d
  have hMean (j : Fin 8) : (∫ w, Y j w ∂P) = 0 :=
    actual_bright_finite_window_mean_zero G h16 hα hκ hT path hind hH d j
  exact actual_physical_bright_bridge_pair_readback α T t Y 0 1 2 3 4 5 6 7
    g hCov hMean hab hbc hsep hpq hqr

end C173.SpringBridge
