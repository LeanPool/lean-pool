/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Cutoff
public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Site contributions, lexicographic optimizers, and the reference coefficient (pl:3443–3473,
3531–3541).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- A site `o = (iL, jd)`, recorded by its indices `(i, j)`. -/
abbrev Site : Type := ℕ × ℤ

/-- `J_o = [jd, (j+1)d) ∩ ℤ`. -/
def siteCell (d : ℕ) (j : ℤ) : Finset ℤ := Finset.Ico (j * d) ((j + 1) * d)

/-- `b_L = (log n)^{B₀} Q_L` (pl:3443). -/
noncomputable def lagWindow (μ : PtNorm 1) (t : ℝ) (B₀ : ℝ) (n L : ℕ) : ℝ :=
  Real.log n ^ B₀ * scaleR μ L t

/-- The retained sites `𝒪` (i:sites, pl:3445): `n^{1−h₀/16} ≤ iL < N/2`, `|jd| ≤ n³/2`. -/
noncomputable def siteSet (h₀ : ℝ) (n L d m : ℕ) : Finset Site := by
  classical
  exact (Finset.range m ×ˢ Finset.Icc (-((n : ℤ) ^ 3)) ((n : ℤ) ^ 3)).filter fun o =>
    (n : ℝ) ^ (1 - h₀ / 16) ≤ (o.1 * L : ℝ) ∧ (o.1 * L : ℝ) < (m * L : ℝ) / 2 ∧
      |(o.2 * d : ℝ)| ≤ (n : ℝ) ^ 3 / 2

/-- Conditions 1–3 of pl:3449–3456 at site `o` and lag `b`. -/
def ContribOK (μ : PtNorm 1) (t : ℝ) (L d n : ℕ) (pr : LayerProblem) (bL : ℝ) (ω : RSample)
    (o : Site) (b : ℝ) : Prop :=
  (∃ z ∈ siteCell d o.2,
      cutoff μ t L pr (primaryField ω) o.1 b = ((z : ℝ) : EReal) ∧
      (∀ y : ℤ, arrival μ t L pr .A (primaryField ω) o.1 y ≠
        arrival μ t L pr .B (primaryField ω) o.1 y + (b : EReal)) ∧
      (∀ y : ℤ, arrival μ t L pr .A (primaryField ω) (o.1 + 1) y ≠
        arrival μ t L pr .B (primaryField ω) (o.1 + 1) y + (b : EReal)) ∧
      arrival μ t L pr .A (primaryField ω) o.1 z + continuation μ t L pr (primaryField ω) o.1 z ≤
        levelMin μ t L pr .A (primaryField ω) + (bL : EReal) ∧
      arrival μ t L pr .B (primaryField ω) o.1 (z + 1) +
          continuation μ t L pr (primaryField ω) o.1 (z + 1) ≤
        levelMin μ t L pr .B (primaryField ω) + (bL : EReal)) ∧
  ∃ r rp rm : ℝ, lagMin μ t L pr (primaryField ω) b = (r : EReal) ∧
    vPlus μ t L d pr ω o.1 b = (rp : EReal) ∧ vMinus μ t L d n pr ω o.1 b = (rm : EReal) ∧
    |rp - r| ≤ bL ∧ |rm - r| ≤ bL

/-- `R_o(v) = D_i^*(Δ + v)` under conditions 1–3, else `0` (pl:3458). -/
noncomputable def siteR (μ : PtNorm 1) (t : ℝ) (L d n : ℕ) (pr : LayerProblem) (bL : ℝ)
    (ω : RSample) (o : Site) (v : ℝ) : ℝ := by
  classical
  exact if ContribOK μ t L d n pr bL ω o (levelGap μ t L pr (primaryField ω) + v) then
    dStar μ t L d n pr ω o.1 (levelGap μ t L pr (primaryField ω) + v) else 0

/-- `X_o = d⁻¹ ∫_{−b_L}^{b_L} R_o` (i:X). -/
noncomputable def siteX (μ : PtNorm 1) (t : ℝ) (L d n : ℕ) (pr : LayerProblem) (bL : ℝ)
    (ω : RSample) (o : Site) : ℝ :=
  (d : ℝ)⁻¹ * ∫ v in (-bL)..bL, siteR μ t L d n pr bL ω o v

/-- `X_o^abs = d⁻¹ ∫_{−b_L}^{b_L} |R_o|` (i:X). -/
noncomputable def siteXabs (μ : PtNorm 1) (t : ℝ) (L d n : ℕ) (pr : LayerProblem) (bL : ℝ)
    (ω : RSample) (o : Site) : ℝ :=
  (d : ℝ)⁻¹ * ∫ v in (-bL)..bL, |siteR μ t L d n pr bL ω o v|

/-- A layered walk across the whole problem, from cut `0` to cut `m`. -/
structure FullWalk (L m : ℕ) where
  /-- Starting height at cut zero. -/
  y₀ : ℤ
  /-- Finishing height at cut `m`. -/
  y₁ : ℤ
  /-- Lattice walk between the given source and terminal heights. -/
  walk : (latticeGraph 1).Walk (cutSite L 0 y₀) (cutSite L m y₁)
  layered : IsLayeredWalk L 0 m walk

/-- The height of the transition site of a layered walk at cut `c` (the vertex at which its layer
index first reaches `c`; the final vertex if it never does). -/
def walkCutHeight (L : ℕ) (c : ℤ) {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) : ℤ :=
  (p.getVert (p.darts.findIdx fun d => decide (c ≤ layerOf L ⟨d.edge, d.edge_mem⟩))).2 0

/-- The priced value `D_0^J(y₀) + A(π) + H_m(y₁)` of a full walk for class `J`. -/
noncomputable def fullValue (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem) (J : Cls)
    (ω : Config 1) (W : FullWalk L pr.m) : EReal :=
  arrival μ t L pr J ω 0 W.y₀ + ((kernelCost μ t ω W.walk : ℝ) : EReal) +
    ((-((pr.q - deriv (slopeCost μ) t) * W.y₁) : ℝ) : EReal)

/-- A lexicographic optimizer for class `J` (pl:3464): ordinary minimal value, then minimal
secondary cost (transitions and prices carry no secondary cost). -/
def IsLexOptimal (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem) (J : Cls) (ω : RSample)
    (W : FullWalk L pr.m) : Prop :=
  fullValue μ t L pr J (primaryField ω) W = levelMin μ t L pr J (primaryField ω) ∧
    ∀ W' : FullWalk L pr.m,
      fullValue μ t L pr J (primaryField ω) W' = levelMin μ t L pr J (primaryField ω) →
        walkCost (secondaryField ω) W.walk ≤ walkCost (secondaryField ω) W'.walk

/-- `Y_o` (i:Y, pl:3466–3473): the selected walks have their first common cut at `i + 1`, and the
`A` walk has height in `J_o` at cut `i`. -/
noncomputable def siteY (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem) (ω : RSample)
    (o : Site) : ℝ := by
  classical
  exact if ∃ WA WB : FullWalk L pr.m, IsLexOptimal μ t L pr .A ω WA ∧
      IsLexOptimal μ t L pr .B ω WB ∧
      (∀ c : ℕ, c ≤ o.1 → walkCutHeight L c WA.walk ≠ walkCutHeight L c WB.walk) ∧
      walkCutHeight L (o.1 + 1) WA.walk = walkCutHeight L (o.1 + 1) WB.walk ∧
      walkCutHeight L o.1 WA.walk ∈ siteCell d o.2 then 1 else 0

/-- `Λ_o = X_o^abs + Y_o` (i:Y). -/
noncomputable def siteLambda (μ : PtNorm 1) (t : ℝ) (L d n : ℕ) (pr : LayerProblem) (bL : ℝ)
    (ω : RSample) (o : Site) : ℝ :=
  siteXabs μ t L d n pr bL ω o + siteY μ t L d pr ω o

/-- The reference problem of i:goal (pl:3531): `q = p`, `m = M`, singletons `0, ⌊W⌋`, prices `0`. -/
noncomputable def refProblem (μ : PtNorm 1) (t ζ : ℝ) (k : ℕ) : LayerProblem where
  m := respLayers ζ k
  q := deriv (slopeCost μ) t
  grp := fun J => match J with
    | .A => {0}
    | .B => {⌊scaleW μ ((k : ℝ) ^ 20) t⌋}
  price := fun _ _ => 0

/-- `κ_{n,t} = Σ_{ō} E XBar_ō` (i:coefficient, pl:3540–3541). -/
noncomputable def responseCoeff (F : Measure ℝ≥0) (μ : PtNorm 1) (t : ℝ)
    (h₀ B₀ : ℝ) (k : ℕ) : ℝ :=
  ∑ o ∈ siteSet h₀ (k ^ 20) ((k ^ 19)) (respShift μ k t) (respLayers (h₀ / 100) k),
    ∫ ω, siteX μ t ((k ^ 19)) (respShift μ k t) (k ^ 20) (refProblem μ t (h₀ / 100) k)
      (lagWindow μ t B₀ (k ^ 20) ((k ^ 19))) ω o ∂sampleLaw F

end FPPCurvature
