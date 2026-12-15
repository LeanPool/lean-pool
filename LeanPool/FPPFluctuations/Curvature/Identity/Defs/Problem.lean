/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Layers
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.IsC1HolderOnCircle
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Fields
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Layer kernels, arrivals, continuations, and class minima (pl:3347–3360). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The two classes of starts. -/
inductive Cls
  | A
  | B
  deriving DecidableEq

/-- The data of one comparison problem of h:sec (pl:2989, pl:2992, pl:3014–3018): the number of
layers `m`, the tilt `q`, the groups `I_J` and the prices `f_J`. Pure data, no hypotheses; the
common data (`μ, t, L, d, n`) are separate arguments. -/
structure LayerProblem where
  /-- Number of layers between the starting and terminal cuts. -/
  m : ℕ
  /-- Coefficient in the linear price for transverse displacement. -/
  q : ℝ
  /-- Permitted starting heights for each source class. -/
  grp : Cls → Finset ℤ
  /-- Starting price assigned to each height in a source class. -/
  price : Cls → ℤ → ℝ

/-- The linear price `h(p) z₁ + p z₂` subtracted from a crossing of displacement `z` (i:K). -/
noncomputable def kernelPrice (μ : PtNorm 1) (t : ℝ) (z : Vertex 1) : ℝ :=
  dualSlopeCost μ (deriv (slopeCost μ) t) * z.1 + deriv (slopeCost μ) t * z.2 0

/-- `K_i(y, w) = D_L^{(i)}(y, w) − L h(p) − p (w − y)` (i:K, pl:3347), in the field `ω`. -/
noncomputable def layerKernel (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i : ℤ) (ω : Config 1) (y w : ℤ) :
    EReal :=
  (layeredTime L i (i + 1) ω y w : EReal) - ((kernelPrice μ t (vtx L (w - y)) : ℝ) : EReal)

/-- The kernel cost of a walk piece: cost minus the linear price of its displacement. -/
noncomputable def kernelCost (μ : PtNorm 1) (t : ℝ) (ω : Config 1) {u v : Vertex 1}
    (π : (latticeGraph 1).Walk u v) : ℝ :=
  (walkCost ω π : ℝ) - kernelPrice μ t (v - u)

/-- Arrivals `D_i^J` (i:D, pl:3352–3353): `D_0^J(y) = f_J(y) + δ y` on `I_J`, `+∞` elsewhere,
`D_{i+1}^J(w) = min_y (D_i^J(y) + K_i(y, w))`; `δ = q − p`. -/
noncomputable def arrival (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem) (J : Cls)
    (ω : Config 1) : ℕ → ℤ → EReal
  | 0 => fun y => by
      classical
      exact if y ∈ pr.grp J then
        ((pr.price J y + (pr.q - deriv (slopeCost μ) t) * y : ℝ) : EReal) else ⊤
  | i + 1 => fun w => ⨅ y : ℤ, arrival μ t L pr J ω i y + layerKernel μ t L i ω y w

/-- Continuations counted from the end: `contFromEnd k = H_{m−k}` (i:H, pl:3354–3355). -/
noncomputable def contFromEnd (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem) (ω : Config 1) :
    ℕ → ℤ → EReal
  | 0 => fun y => ((-((pr.q - deriv (slopeCost μ) t) * y) : ℝ) : EReal)
  | k + 1 => fun y =>
      ⨅ w : ℤ, layerKernel μ t L ((pr.m : ℤ) - (k + 1)) ω y w + contFromEnd μ t L pr ω k w

/-- Continuations `H_i` (i:H, pl:3354–3355): `H_m(y) = −δ y`,
`H_i(y) = min_w (K_i(y, w) + H_{i+1}(w))`. -/
noncomputable def continuation (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (ω : Config 1) (i : ℕ) (y : ℤ) : EReal :=
  contFromEnd μ t L pr ω (pr.m - i) y

/-- `M_J = min_y (D_0^J(y) + H_0(y))` (i:level, pl:3359; the same at every cut). -/
noncomputable def levelMin (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem) (J : Cls)
    (ω : Config 1) : EReal :=
  ⨅ y : ℤ, arrival μ t L pr J ω 0 y + continuation μ t L pr ω 0 y

/-- `Δ = M_A − M_B` (i:level, pl:3360). -/
noncomputable def levelGap (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem) (ω : Config 1) : ℝ :=
  (levelMin μ t L pr .A ω).toReal - (levelMin μ t L pr .B ω).toReal

/-- (CG-DEFS) The kernel price is the tangent line of d:tangent, by g:dual. -/
theorem kernelPrice_eq_tangentLine_of_inputs
    (h_secondDiff_le_rpow_and_isC1HolderOnCircle : ∀ (F : Measure ℝ≥0)
      [IsProbabilityMeasure F] (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
      (_hε' : ε < 1 / 2),
      (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, 0 < u → u ≤ 1 →
        secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε)) ∧
      IsC1HolderOnCircle μ (1 / 2 - ε) ∧
      (∀ t : ℝ, DifferentiableAt ℝ (slopeCost μ) t) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
        |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ C * |s - t| ^ ((1 : ℝ) / 2 - ε))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t : ℝ) (_ht : |t| ≤ 5 / 4) (z : Vertex 1) :
    kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z := by
  have hd := (h_secondDiff_le_rpow_and_isC1HolderOnCircle F hU P hP μ hμ (1 / 4)
    (by norm_num) (by norm_num)).2.2.1 t
  have hc := slopeCost_convexOn μ
  have hdual : dualSlopeCost μ (deriv (slopeCost μ) t) =
      slopeCost μ t - deriv (slopeCost μ) t * t := by
    unfold dualSlopeCost
    apply ciInf_eq_of_forall_ge_of_forall_gt_exists_lt
    · intro s
      rcases lt_trichotomy s t with hst | rfl | hts
      · have hs := hc.slope_le_deriv (mem_univ _) (mem_univ _) hst hd
        rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hst)] at hs
        linarith only [hs]
      · exact le_rfl
      · have hs := hc.deriv_le_slope (mem_univ _) (mem_univ _) hts hd
        rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hts)] at hs
        linarith only [hs]
    · intro w hw
      exact ⟨t, hw⟩
  rw [kernelPrice, tangentLine, hdual]
  ring

/-- The layer kernel is measurable in the weight field. -/
theorem measurable_layerKernel (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i y w : ℤ) :
    Measurable (fun ω : Config 1 => layerKernel μ t L i ω y w) := by
  simp only [layerKernel, sub_eq_add_neg]
  exact (measurable_layeredTime L i (i + 1) y w).coe_ereal_ennreal.add_const _

/-- (CG-DEFS) Measurability of the arrays. -/
theorem measurable_arrival (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem) (J : Cls) (i : ℕ)
    (y : ℤ) : Measurable (fun ω : Config 1 => arrival μ t L pr J ω i y) := by
  induction i generalizing y with
  | zero => exact measurable_const
  | succ i ih =>
    simp only [arrival]
    exact Measurable.iInf fun w => (ih w).add (measurable_layerKernel μ t L i w y)

private theorem measurable_contFromEnd (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (k : ℕ) (y : ℤ) : Measurable (fun ω : Config 1 => contFromEnd μ t L pr ω k y) := by
  induction k generalizing y with
  | zero => exact measurable_const
  | succ k ih =>
    simp only [contFromEnd]
    exact Measurable.iInf fun w =>
      (measurable_layerKernel μ t L ((pr.m : ℤ) - (k + 1)) y w).add (ih w)

/-- (CG-DEFS) -/
theorem measurable_continuation (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem) (i : ℕ)
    (y : ℤ) : Measurable (fun ω : Config 1 => continuation μ t L pr ω i y) :=
  measurable_contFromEnd μ t L pr (pr.m - i) y

/-- (CG-DEFS) -/
theorem measurable_levelMin (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem) (J : Cls) :
    Measurable (fun ω : Config 1 => levelMin μ t L pr J ω) :=
  Measurable.iInf fun y => (measurable_arrival μ t L pr J 0 y).add
    (measurable_continuation μ t L pr 0 y)

end FPPCurvature
