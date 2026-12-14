/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Option walks and their values (pl:3482–3494, 4249). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The kind of an option at a site of layer `i` (i:options, pl:3482–3489; extended cutoffs of
m:optional, pl:4249): the layer-`i` field (`none`: the original layer; `some z`: the modified layer
`KTilde_i^z` with cutoff `z : EReal`, so `z = ⊤` (translate everything) and `z = ⊥` (translate
  nothing)
are representable), displacement `−d` at cut `i`, at cut `i + 1`. -/
structure OptionKind where
  /-- Optional cut value carried by this walk kind. -/
  cut : Option EReal
  /-- Whether the middle walk starts at the displaced height on the first cut. -/
  dispCut : Bool
  /-- Whether the suffix starts at the displaced height on the next cut. -/
  dispNext : Bool

/-- The kinds allowed at a site of cell `J_o` (Definition i:options, items 1–3): finite cutoffs in
the cell only. -/
def OptionKind.IsAdmissible (cell : Finset ℤ) (κ : OptionKind) : Prop :=
  (κ.cut = none ∧ κ.dispCut = false) ∨
    (∃ z ∈ cell, κ.cut = some ((z : ℝ) : EReal) ∧ κ.dispNext = false)

/-- The kinds of m:optional (pl:4249): Definition i:options at any layer with cutoffs extended to
`|z| ≤ n³` and both infinities. -/
def OptionKind.IsExtAdmissible (n : ℕ) (κ : OptionKind) : Prop :=
  (κ.cut = none ∧ κ.dispCut = false) ∨
    (∃ z : EReal, κ.cut = some z ∧ κ.dispNext = false ∧
      (z = ⊤ ∨ z = ⊥ ∨ ∃ y : ℤ, |(y : ℝ)| ≤ (n : ℝ) ^ 3 ∧ z = ((y : ℝ) : EReal)))

/-- Translating the cutoff of an option kind by `Δ` (identification by integer translation;
`±∞` are fixed). -/
noncomputable def OptionKind.shift (Δ : ℤ) (κ : OptionKind) : OptionKind :=
  { κ with cut := κ.cut.map (· + ((Δ : ℝ) : EReal)) }

/-- The field of layer `i` used by an option kind. -/
noncomputable def OptionKind.field (L : ℕ) (t : ℝ) (d : ℕ) (i : ℤ) (κ : OptionKind)
    (ω aux : Config 1) : Config 1 :=
  match κ.cut with
  | none => ω
  | some z => modLayer L t d i z ω aux

/-- The displacement `d` or `0`. -/
def boolShift (d : ℕ) (e : Bool) : ℤ := if e then (d : ℤ) else 0

/-- An option walk at layer `i` of kind `κ`: an ordinary prefix to cut `i`, a piece across layer
`i` (in the field of `κ`) entering at the displaced height, an ordinary suffix from cut `i + 1`
entering at the displaced height. -/
structure OptionWalk (L d m i : ℕ) (κ : OptionKind) where
  /-- Starting height at cut zero. -/
  y₀ : ℤ
  /-- Height reached by the prefix at the designated cut `i`. -/
  y₁ : ℤ
  /-- Height reached by the middle walk at cut `i + 1`. -/
  y₂ : ℤ
  /-- Terminal height at cut `m`. -/
  y₃ : ℤ
  /-- Prefix from cut zero to cut `i`, before applying the first displacement. -/
  pre : (latticeGraph 1).Walk (cutSite L 0 y₀) (cutSite L i y₁)
  /-- Walk crossing the distinguished layer from its possibly displaced entrance. -/
  mid : (latticeGraph 1).Walk (cutSite L i (y₁ - boolShift d κ.dispCut)) (cutSite L (i + 1) y₂)
  /-- Suffix beginning after the optional displacement on cut `i + 1`. -/
  post : (latticeGraph 1).Walk (cutSite L (i + 1) (y₂ - boolShift d κ.dispNext)) (cutSite L m y₃)
  pre_layered : IsLayeredWalk L 0 i pre
  mid_layered : IsLayeredWalk L i (i + 1) mid
  post_layered : IsLayeredWalk L (i + 1) m post

/-- The priced value of an option walk for class `J` (pl:3489): prices `D_0^J, H_m` at the ends,
kernel cost on each piece, displacements free. -/
noncomputable def optionValue (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem) (J : Cls)
    (ω aux : Config 1) {i : ℕ} {κ : OptionKind} (W : OptionWalk L d pr.m i κ) : EReal :=
  arrival μ t L pr J ω 0 W.y₀ + ((kernelCost μ t ω W.pre : ℝ) : EReal) +
    ((kernelCost μ t (κ.field L t d i ω aux) W.mid : ℝ) : EReal) +
    ((kernelCost μ t ω W.post : ℝ) : EReal) + ((-((pr.q - deriv (slopeCost μ) t) * W.y₃) : ℝ) :
    EReal)

/-- The tested walks at `o` (i:short, pl:3494): options of finite value at most `M_J + 4 b_L`,
with `M_J` finite (an unavailable option or class is never short). -/
def IsShortOption (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem) (bL : ℝ) (J : Cls)
    (ω aux : Config 1) {i : ℕ} {κ : OptionKind} (W : OptionWalk L d pr.m i κ) : Prop :=
  ∃ v M : ℝ, optionValue μ t L d pr J ω aux W = (v : EReal) ∧ levelMin μ t L pr J ω = (M : EReal) ∧
    v ≤ M + 4 * bL

/-- The minimal priced value of options of kind `κ` with exit height `y` at cut `i` and exit
height `w` at cut `i + 1`: `D_i^J(y) + K^κ_i(y − d e, w) + H_{i+1}(w − d e')`. -/
noncomputable def optionMin (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem) (J : Cls)
    (ω aux : Config 1) (i : ℕ) (κ : OptionKind) (y w : ℤ) : EReal :=
  arrival μ t L pr J ω i y +
    layerKernel μ t L i (κ.field L t d i ω aux) (y - boolShift d κ.dispCut) w +
    continuation μ t L pr ω (i + 1) (w - boolShift d κ.dispNext)

/-- The height of an option walk at cut `c` (`c ≤ i`: on the prefix; `c > i`: on the suffix). -/
def OptionWalk.cutHeight {L d m i : ℕ} {κ : OptionKind} (W : OptionWalk L d m i κ) (c : ℕ) : ℤ :=
  if c ≤ i then walkCutHeight L c W.pre else walkCutHeight L c W.post

/-- Between cuts `c₁ < i` and `c₂ > i + 1` the option walk uses only edges of `E`. -/
def OptionWalk.InRegion {L d m i : ℕ} {κ : OptionKind} (W : OptionWalk L d m i κ) (c₁ c₂ : ℕ)
    (E : Set (Edge 1)) : Prop :=
  (∀ e ∈ W.pre.darts, (c₁ : ℤ) ≤ layerOf L ⟨e.edge, e.edge_mem⟩ → ⟨e.edge, e.edge_mem⟩ ∈ E) ∧
  (∀ e ∈ W.mid.darts, (⟨e.edge, e.edge_mem⟩ : Edge 1) ∈ E) ∧
  (∀ e ∈ W.post.darts, layerOf L ⟨e.edge, e.edge_mem⟩ < (c₂ : ℤ) → ⟨e.edge, e.edge_mem⟩ ∈ E)

/-- Lexicographic arrival: the least secondary cost of a prefix to `(c, y)` attaining `D_c^J(y)`. -/
noncomputable def secArrival (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem) (J : Cls)
    (ω : RSample) (c : ℕ) (y : ℤ) : EReal :=
  ⨅ (y₀ : ℤ) (π : (latticeGraph 1).Walk (cutSite L 0 y₀) (cutSite L c y))
    (_ : IsLayeredWalk L 0 c π ∧
      arrival μ t L pr J (primaryField ω) 0 y₀ +
          ((kernelCost μ t (primaryField ω) π : ℝ) : EReal) =
        arrival μ t L pr J (primaryField ω) c y),
    ((walkCost (secondaryField ω) π : ℝ) : EReal)

/-- Lexicographic continuation: the least secondary cost of a suffix from `(c, w)` attaining
`H_c(w)`. -/
noncomputable def secContinuation (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (ω : RSample) (c : ℕ) (w : ℤ) : EReal :=
  ⨅ (y₁ : ℤ) (π : (latticeGraph 1).Walk (cutSite L c w) (cutSite L pr.m y₁))
    (_ : IsLayeredWalk L c pr.m π ∧
      ((kernelCost μ t (primaryField ω) π : ℝ) : EReal) +
          ((-((pr.q - deriv (slopeCost μ) t) * y₁) : ℝ) : EReal) =
        continuation μ t L pr (primaryField ω) c w),
    ((walkCost (secondaryField ω) π : ℝ) : EReal)

private theorem measurable_optionKind_field (L : ℕ) (t : ℝ) (d : ℕ) (i : ℤ)
    (κ : OptionKind) : Measurable (fun ω : RSample => κ.field L t d i (primaryField ω) (auxField ω))
    := by
  cases hcut : κ.cut with
  | none => simpa only [OptionKind.field, hcut] using measurable_primaryField
  | some z =>
    simp only [OptionKind.field, hcut]
    refine Measurable.of_eval fun e => ?_
    unfold modLayer
    split
    · split
      · exact measurable_primaryField.eval
      · split
        · exact measurable_auxField.eval
        · exact measurable_primaryField.eval
    · exact measurable_primaryField.eval

/-- (CG-DEFS) -/
theorem measurable_optionMin (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem) (J : Cls)
    (i : ℕ) (κ : OptionKind) (y w : ℤ) :
    Measurable (fun ω : RSample => optionMin μ t L d pr J (primaryField ω) (auxField ω) i κ y w) :=
  (((measurable_arrival μ t L pr J i y).comp measurable_primaryField).add
    ((measurable_layerKernel μ t L i (y - boolShift d κ.dispCut) w).comp
      (measurable_optionKind_field L t d i κ))).add
    ((measurable_continuation μ t L pr (i + 1) (w - boolShift d κ.dispNext)).comp
      measurable_primaryField)

end FPPCurvature
