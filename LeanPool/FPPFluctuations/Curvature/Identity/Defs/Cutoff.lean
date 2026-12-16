/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Problem

/-! Labels, cutoffs, and neighboring displaced minima (pl:3367–3385). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- `V(b) = min(M_A, M_B + b)` (i:C). -/
noncomputable def lagMin (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem) (ω : Config 1)
    (b : ℝ) : EReal :=
  min (levelMin μ t L pr .A ω) (levelMin μ t L pr .B ω + (b : EReal))

/-- `C_i(y) = min(D_i^A(y), D_i^B(y) + b)` (i:C). -/
noncomputable def classMin (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem) (ω : Config 1)
    (i : ℕ) (b : ℝ) (y : ℤ) : EReal :=
  min (arrival μ t L pr .A ω i y) (arrival μ t L pr .B ω i y + (b : EReal))

/-- The cutoff at cut `0`: halfway between `max I_A` and `min I_B`, rounded down (pl:3372). -/
def initCutoff (pr : LayerProblem) : ℤ :=
  (Option.getD (pr.grp .A).max 0 + Option.getD (pr.grp .B).min 0) / 2

/-- Label one at height `y` of cut `i` and lag `b` (i:C, pl:3369, pl:3372):
`D_i^A(y) < D_i^B(y) + b` for `i ≥ 1`, `y ≤` the initial cutoff at `i = 0`. -/
def LabelOne (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem) (ω : Config 1) (i : ℕ) (b : ℝ)
    (y : ℤ) : Prop :=
  (i = 0 ∧ y ≤ initCutoff pr) ∨
    (i ≠ 0 ∧ arrival μ t L pr .A ω i y < arrival μ t L pr .B ω i y + (b : EReal))

/-- The displacement `d α_i(y)` applied at a site of label one. -/
noncomputable def labelShift (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem)
    (ω : Config 1) (i : ℕ) (b : ℝ) (y : ℤ) : ℤ := by
  classical
  exact if LabelOne μ t L pr ω i b y then (d : ℤ) else 0

/-- The cutoff `z_i(b)`: the last height of label one (pl:3372), `±∞` allowed; the initial cutoff
at `i = 0`. -/
noncomputable def cutoff (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem) (ω : Config 1)
    (i : ℕ) (b : ℝ) : EReal :=
  if i = 0 then (((initCutoff pr : ℤ) : ℝ) : EReal)
  else sSup {z : EReal | ∃ y : ℤ, LabelOne μ t L pr ω i b y ∧ z = ((y : ℝ) : EReal)}

/-- The truncation of the coupling (pl:3380): `|z| > n³` becomes the corresponding infinity. -/
noncomputable def truncCut (n : ℕ) (z : EReal) : EReal :=
  if (((n : ℝ) ^ 3 : ℝ) : EReal) < z then ⊤
  else if z < ((-(n : ℝ) ^ 3 : ℝ) : EReal) then ⊥ else z

/-- `P_i(b) = min_y (C_i(y) + H_i(y − d α_i(y)))` (pl:3378). -/
noncomputable def dispMin (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem) (ω : Config 1)
    (i : ℕ) (b : ℝ) : EReal :=
  ⨅ y : ℤ, classMin μ t L pr ω i b y +
    continuation μ t L pr ω i (y - labelShift μ t L d pr ω i b y)

/-- The modified layer field `KTilde_i^{z_i(b)}` of the sample (pl:3380), with the cutoff
truncated at `n³`. -/
noncomputable def lagModField (μ : PtNorm 1) (t : ℝ) (L d n : ℕ) (pr : LayerProblem)
    (ω : RSample) (i : ℕ) (b : ℝ) : Config 1 :=
  modLayer L t d i (truncCut n (cutoff μ t L pr (primaryField ω) i b))
    (primaryField ω) (auxField ω)

/-- `V_i^+(b) = P_{i+1}(b)` (i:plus). -/
noncomputable def vPlus (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem) (ω : RSample)
    (i : ℕ) (b : ℝ) : EReal :=
  dispMin μ t L d pr (primaryField ω) (i + 1) b

/-- `V_i^-(b) = min_{y,w} (C_i(y) + KTilde_i^{z_i(b)}(y − d α_i(y), w) + H_{i+1}(w))` (i:minus). -/
noncomputable def vMinus (μ : PtNorm 1) (t : ℝ) (L d n : ℕ) (pr : LayerProblem) (ω : RSample)
    (i : ℕ) (b : ℝ) : EReal :=
  ⨅ (y : ℤ) (w : ℤ), classMin μ t L pr (primaryField ω) i b y +
    layerKernel μ t L i (lagModField μ t L d n pr ω i b)
      (y - labelShift μ t L d pr (primaryField ω) i b y) w +
    continuation μ t L pr (primaryField ω) (i + 1) w

/-- `D_i^*(b) = V_i^+(b) − V_i^-(b)` (i:star). -/
noncomputable def dStar (μ : PtNorm 1) (t : ℝ) (L d n : ℕ) (pr : LayerProblem) (ω : RSample)
    (i : ℕ) (b : ℝ) : ℝ :=
  (vPlus μ t L d pr ω i b).toReal - (vMinus μ t L d n pr ω i b).toReal

end FPPCurvature
