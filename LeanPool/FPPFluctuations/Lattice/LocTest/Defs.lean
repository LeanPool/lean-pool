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
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPFluctuations.Lattice.Classical.Bump
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Space.Point
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Space.PtNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Square-restricted passage times and the local certificates for lattice FPP. -/

@[expose] public section

open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance

/-- The test square `p + [−C_* R, C_* R]²` (lattice.tex eq. `erasebox` l.167–169). -/
def InTestSquare (Cs : ℝ) (p : Vertex 1) (R : ℝ) (x : Vertex 1) : Prop :=
  |((x.1 - p.1 : ℤ) : ℝ)| ≤ Cs * R ∧ |((x.2 0 - p.2 0 : ℤ) : ℝ)| ≤ Cs * R

/-- The passage time through walks inside the test square (and, if `strip`, inside `Σ_N`). -/
noncomputable def squareTime (Cs : ℝ) (p : Vertex 1) (R : ℝ) (N : ℤ) (strip : Bool)
    (ω : Config 1) (u v : Vertex 1) : ℝ≥0∞ :=
  ⨅ (γ : (latticeGraph 1).Walk u v)
    (_ : (∀ z ∈ γ.support, InTestSquare Cs p R z) ∧ (strip = true → IsStripWalk 0 N γ)),
    (walkCost ω γ : ℝ≥0∞)

/-- **The local tests** at `p` and radius `R` (lattice.tex §2.3 l.164–180; aperture.tex
l.168–175, with exponent `a_*` in place of `0.6`), certified inside the test square, hence
determined by its edges. The `T⁺` tests of the drafts are replaced, in the regime `ν({τ_*}) < 1/2`,
by the heavy-edge test (4) (threshold `v`, density `θ`). Points are compared in Euclidean distance;
"in strip" means in `Σ_N = [0, N] × ℤ`.
(1) square-restricted free times between points of `B(p, 2R)` are within `R^{a_*}` of `μ`;
(2) self-avoiding walks inside the square from `B(p, 2R)` with at least `R^{a_*}` edges cost more
than `c₁` per edge (Kesten certificate: localizes (1) and bounds geodesic lengths);
(3) square-and-strip times: `≤ C(|y−x| + R^{a_*})` on `B(p, 2R)`; within `C R^{0.85}` of `μ` on
`B(p, R)` if `N ≥ R^{0.9}`; and `≤ μ(y − x) + C R^{a_*} log R` for chords of `B(p, R)` with
`|y − x| ≥ R/C` and absolute slope at most two (aperture.tex l.175);
(4) self-avoiding walks inside the square from `B(p, 2R)` with at least `R^{a_*}` edges have at
least `θ` heavy edges (weight `≥ v`) per edge. -/
def LocGood (μ : PtNorm 1) (v : ℝ≥0) (θ aS C c₁ Cs : ℝ) (N : ℤ) (p : Vertex 1) (R : ℝ)
    (ω : Config 1) : Prop :=
  (∀ x y : Vertex 1, ‖point x - point p‖ ≤ 2 * R → ‖point y - point p‖ ≤ 2 * R →
      |(squareTime Cs p R N false ω x y).toReal - μ.val (point y - point x)| ≤ R ^ aS) ∧
  (∀ x y : Vertex 1, ‖point x - point p‖ ≤ 2 * R → ∀ γ : (latticeGraph 1).Walk x y,
      γ.IsPath → (∀ z ∈ γ.support, InTestSquare Cs p R z) → R ^ aS ≤ γ.length →
        c₁ * γ.length < walkCost ω γ) ∧
  (∀ x y : Vertex 1, ‖point x - point p‖ ≤ 2 * R → ‖point y - point p‖ ≤ 2 * R →
      InStrip 0 N x → InStrip 0 N y →
        (squareTime Cs p R N true ω x y).toReal ≤ C * (‖point y - point x‖ + R ^ aS) ∧
        (‖point x - point p‖ ≤ R → ‖point y - point p‖ ≤ R → R ^ (0.9 : ℝ) ≤ N →
          |(squareTime Cs p R N true ω x y).toReal - μ.val (point y - point x)| ≤
            C * R ^ (0.85 : ℝ)) ∧
        (‖point x - point p‖ ≤ R → ‖point y - point p‖ ≤ R → R ≤ C * ‖point y - point x‖ →
          |((y.2 0 - x.2 0 : ℤ) : ℝ)| ≤ 2 * |((y.1 - x.1 : ℤ) : ℝ)| →
          (squareTime Cs p R N true ω x y).toReal ≤
            μ.val (point y - point x) + C * R ^ aS * Real.log R) ∧
        squareTime Cs p R N true ω x y < ⊤) ∧
  (∀ x y : Vertex 1, ‖point x - point p‖ ≤ 2 * R → ∀ γ : (latticeGraph 1).Walk x y,
      γ.IsPath → (∀ z ∈ γ.support, InTestSquare Cs p R z) → R ^ aS ≤ γ.length →
        θ * γ.length ≤ heavyCount v ω γ)

/-- Regularity above `l` (lattice.tex l.180; aperture.tex l.173): the tests hold at every dyadic
radius `R = 2^k ≥ l`. -/
def RegAbove (μ : PtNorm 1) (v : ℝ≥0) (θ aS C c₁ Cs : ℝ) (N : ℤ) (p : Vertex 1) (l : ℝ)
    (ω : Config 1) : Prop :=
  ∀ k : ℕ, l ≤ (2 : ℝ) ^ k → LocGood μ v θ aS C c₁ Cs N p ((2 : ℝ) ^ k) ω

end FPPLattice
