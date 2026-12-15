/-
Copyright (c) 2026 Ming-Chih Kao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ming-Chih Kao
-/
-- Modified for Lean Pool to use the pool module system and pinned dependencies.

module

public import TauCeti.Probability.Distributions.StudentT.Basic

/- Mathematics: G. Taraldsen, "Validity of the Behrens–Fisher solution",
   arXiv:2611.06987 v2 (2026). -/

/-!
# Definitions for Taraldsen's plug-in inequality and the Behrens–Fisher fiducial interval

We work with real-valued location errors (Taraldsen's `E = ℝ`). The remark after Theorem 1
allows any measurable, nonnegative, positively homogeneous loss `N`, including asymmetric
losses. The two-sided case uses `N = |·|`. Kao's Lean formalization applies the theorem to
`N x = max x 0` to obtain the one-sided lower bound with a threshold truncated at zero.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BehrensFisher

variable {ι : Type*} [Fintype ι]

/-- Taraldsen's "norm" hypotheses: `N` is measurable, `N ≥ 0`, and `N (a x) = a N x` for `a > 0`. -/
structure PosHom (N : ℝ → ℝ) : Prop where
  measurable : Measurable N
  nonneg : ∀ x, 0 ≤ N x
  hom : ∀ a x, 0 < a → N (a * x) = a * N x

/-- The weighted geometric mean `G(c) = ∏ i, c i ^ w i`. -/
noncomputable def geomMean (w c : ι → ℝ) : ℝ := ∏ i, c i ^ w i

/-- **The concentration condition** (Taraldsen §2) for a random vector `X` with law `μ` on `ℝ^k`
and probability vector `w`: for every `c ∈ (0,∞)^k`, `G(c) · ∑ X_i` is more concentrated
(Birnbaum peakedness, display (4)) than `∑ c_i X_i`, i.e.
`pr(N(∑ c_i X_i) ≤ t) ≤ pr(N(G(c) ∑ X_i) ≤ t)` for all `t ≥ 0`. -/
def Concentration (N : ℝ → ℝ) (μ : Measure (ι → ℝ)) (w : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
  ∀ c : ι → ℝ, (∀ i, 0 < c i) → ∀ t : ℝ, 0 ≤ t →
    μ {x | N (∑ i, c i * x i) ≤ t} ≤ μ {x | N (geomMean w c * ∑ i, x i) ≤ t}

/-- The smallest admissible threshold, Taraldsen's (3)/(5):
`d*(s) = inf {t ≥ 0 : pr(N(∑ s_i T_i) ≤ t) ≥ a}`, where `T` has law `ν` on `ℝ^k`. -/
noncomputable def threshold (N : ℝ → ℝ) (ν : Measure (ι → ℝ)) (a : ℝ≥0∞)
    (s : ι → ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ a ≤ ν {T | N (∑ i, s i * T i) ≤ t}}

/-! ## The Behrens–Fisher (Fisher 1935, Sukhatme, James 1959) fiducial interval -/

/-- The law of `(T_1, …, T_k)`, independent with `T_i ~ t_{ν_i}`. -/
noncomputable def studentTVec (ν : ι → ℕ) : Measure (ι → ℝ) :=
  Measure.pi fun i => TauCeti.Probability.studentTMeasure (ν i)

/-- **The fiducial half-width** `d*(s)`: for `0 < ε < 1`, the `(1-ε)`-quantile of
`|∑ s_i T_i|`, with `T_i ~ t_{ν_i}` independent (Taraldsen (3) with `X_i/S_i` the Student pivots).
For `ε ≥ 1` the half-width is zero, since every nonnegative threshold qualifies.
The two-sided fiducial interval for `θ = ∑ a_i μ_i` is `∑ a_i xbar_i ± d*(S)`,
`S_i = |a_i| s_i / √n_i`. -/
noncomputable def fiducialHalfWidth (ν : ι → ℕ) (ε : ℝ) (s : ι → ℝ) : ℝ :=
  threshold (fun x => |x|) (studentTVec ν) (ENNReal.ofReal (1 - ε)) s

/-- The one-sided width used in Kao's Lean formalization. For `0 < ε < 1`, it is the
`(1-ε)`-quantile of `∑ s_i T_i`, truncated at `0`.
For `0 < ε ≤ 1/2` the quantile is nonnegative, so the truncation has no effect.
Then `∑ a_i xbar_i - d₊(S)` is the one-sided fiducial lower bound for `θ`. -/
noncomputable def fiducialUpperWidth (ν : ι → ℕ) (ε : ℝ) (s : ι → ℝ) : ℝ :=
  threshold id (studentTVec ν) (ENNReal.ofReal (1 - ε)) s

end BehrensFisher
