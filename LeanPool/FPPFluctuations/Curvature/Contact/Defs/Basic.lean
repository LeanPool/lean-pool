/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorContact.Defs
public import LeanPool.FPPFluctuations.Lattice.CorRate.Defs

/-! Strip costs, contact mass bounds and rate flatness for the planar campaign. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- `D_N(i,j) = d(s_i, z_j)` (pl:293–296, `b:D`) in chart `k` (`k = 0`: the strip of pl:293 with the
face verticals deleted; `k = ±1`: the oblique strips of pl:298–303). -/
noncomputable def stripCost (k N : ℤ) (ω : Config 1) (i j : ℤ) : ℝ≥0∞ :=
  corTime k 0 N ω (corVtx k 0 i) (corVtx k N j)

/-- `(cts_a)` (pl:386–389, `c:bound`): for every `κ > 0` the contact mass `J(h)` of every system of
offers of pl:345–356 (`c:lip` with `mv - κ`), in every chart and strip length, is at most
`C exp(C h / (log (2 + h))^a)` for `h ≥ 1`, with `C` depending only on `κ` (and the law). -/
def ContactBound (P : Measure (Config 1)) (μ : PtNorm 1) (a : ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ C : ℝ, 0 < C ∧ ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
    ∀ (S T : Finset ℤ) (G H f : ℤ → ℝ),
      corOrderedOffers S T G H (corVertical μ k - κ) →
      (∀ x y : ℤ, |f x - f y| ≤ (corVertical μ k - κ) * |(x : ℝ) - y|) →
      ∀ h : ℝ, 1 ≤ h →
        corContactMass P k N S T G H f h ≤
          ENNReal.ofReal (C * Real.exp (C * h / Real.log (2 + h) ^ a))

/-- `(R_K)` (pl:508–511, `r:flat`): uniformly in the direction (chart `k`, rational direction `z`),
for all large integers `s`, the rate `I_v` of pl:497–501 has secant slopes at most `(log s)^{-K}` on
`[0, 1/s]` (and is finite there). -/
def RateFlat (P : Measure (Config 1)) (μ : PtNorm 1) (K : ℝ) : Prop :=
  ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ k : ℤ, |k| ≤ 1 → ∀ z : {z : Vertex 1 // z ≠ 0},
    ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 / (s : ℝ) →
      corRate P μ k z y < ⊤ ∧
      corRate P μ k z y ≤ corRate P μ k z x + ((Real.log s ^ (-K) * (y - x) : ℝ) : EReal)

end FPPCurvature
