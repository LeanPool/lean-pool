/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
public import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Channel

/-! Witnesses, prescribed rows and their decomposition in the exchange construction. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The priced prefix cost of a full walk up to its transition at cut `c` (pl:4708): the initial
price `f_J(y₀) + δ y₀` plus the kernel cost of the prefix (physical units). -/
noncomputable def witPrefix (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem) (J : Cls)
    (ω : Config 1) (W : FullWalk L pr.m) (c : ℤ) : ℝ :=
  pr.price J W.y₀ + (pr.q - deriv (slopeCost μ) t) * W.y₀ +
    kernelCost μ t ω (W.walk.take (cutIndex L c W.walk))

/-- The priced suffix cost of a full walk from its transition at cut `c`, with the terminal price
`H_m(y₁) = −δ y₁` (pl:4709). -/
noncomputable def witSuffix (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem) (ω : Config 1)
    (W : FullWalk L pr.m) (c : ℤ) : ℝ :=
  kernelCost μ t ω (W.walk.drop (cutIndex L c W.walk)) - (pr.q - deriv (slopeCost μ) t) * W.y₁

/-- `c₀`: the suffix cost of `π_A` from the central cut `o.1` with terminal price (pl:4707). -/
noncomputable def witC0 (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem) (o : Site)
    (ω : RSample) (π : Cls → FullWalk L pr.m) : ℝ :=
  witSuffix μ t L pr (primaryField ω) (π .A) o.1

/-- `x_J(c) = prefix cost of π_J to cut c including price − M_J + c₀` (pl:4709, physical). -/
noncomputable def witX (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem) (o : Site)
    (ω : RSample) (π : Cls → FullWalk L pr.m) (J : Cls) (c : ℤ) : ℝ :=
  witPrefix μ t L pr J (primaryField ω) (π J) c - (levelMin μ t L pr J (primaryField ω)).toReal +
    witC0 μ t L pr o ω π

/-- `z_J(c) = suffix cost of π_J from cut c including price − c₀` (pl:4710, physical). -/
noncomputable def witZ (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem) (o : Site)
    (ω : RSample) (π : Cls → FullWalk L pr.m) (J : Cls) (c : ℤ) : ℝ :=
  witSuffix μ t L pr (primaryField ω) (π J) c - witC0 μ t L pr o ω π

/-- `y_J(c)`: the scaled height `P(v − o)/W_r` of the transition vertex of `π_J` at cut `c`. -/
noncomputable def witY (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem) (o : Site) (r : ℝ)
    (π : Cls → FullWalk L pr.m) (J : Cls) (c : ℤ) : ℝ :=
  scaledY μ t (siteVertex L d o) r (cutPoint L c (π J).walk)

/-- The approaching walks of pl:4686 as ordinary full walks: `π_J` has slack at most `ρQ` for
class `J`, its transition vertex at the central cut is within `ρW` of the site's line, and `π_A`,
`π_B` share no edge before the central transition. -/
def IsApproachWitness (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem) (o : Site)
    (ρQ ρW : ℝ) (ω : RSample) (π : Cls → FullWalk L pr.m) : Prop :=
  (∀ J : Cls, fullValue μ t L pr J (primaryField ω) (π J) ≤
      levelMin μ t L pr J (primaryField ω) + (ρQ : EReal) ∧
    |lineOffset t 0 (cutPoint L o.1 (π J).walk - siteVertex L d o)| ≤ ρW) ∧
  ∀ x ∈ (π .A).walk.darts, ∀ x' ∈ (π .B).walk.darts, x.edge = x'.edge →
    (o.1 : ℤ) ≤ layerOf L ⟨x.edge, x.edge_mem⟩

/-- The class of a curve index: `0 ↦ A`, `1 ↦ B`. -/
def clsOf (l : Fin 2) : Cls := if l = 0 then .A else .B

/-- The scaled end heights `s_A = −1`, `s_B = 1` at `u = −1` (pl:4728). -/
def sideHeight : Cls → ℝ
  | .A => -1
  | .B => 1

/-- Start times of the four rows of Figure fig:four (`[−2,−1], [−1,−1/2], [1/2,1], [1,2]`). -/
noncomputable def rowStart : Fin 4 → ℝ := ![-2, -1, 1 / 2, 1]

/-- Lengths (in scaled time) of the four rows. -/
noncomputable def rowLength : Fin 4 → ℝ := ![1, 1 / 2, 1 / 2, 1]

/-- The initial cut of row `i` about the site `o`. -/
noncomputable def rowCut (L : ℕ) (r : ℝ) (o : Site) (i : Fin 4) : ℤ := scaledCut L r o (rowStart i)

/-- The number of layers of row `i` (`ℓ L = α r`). -/
noncomputable def rowLayers (L : ℕ) (r : ℝ) (i : Fin 4) : ℕ := ⌊rowLength i * r / L⌋₊

/-- The base height of row `i`: the site of the initial cut of the row nearest to the slope-`t`
line through the site (v:sec's given point `x₀`). -/
noncomputable def rowBase (t : ℝ) (L d : ℕ) (r : ℝ) (o : Site) (i : Fin 4) : ℤ :=
  o.2 * d + round (t * (((rowCut L r o i - o.1 : ℤ) : ℝ) * L))

/-- The scaled offset of the row's base point from the site's line ("a common shift at most
`1/W_r`", pl:4775). Curves in v:sec's coordinates are the target heights minus this shift. -/
noncomputable def rowShift (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (r : ℝ) (o : Site) (i : Fin 4) : ℝ :=
  lineOffset t 0 (cutSite L (rowCut L r o i) (rowBase t L d r o i) - siteVertex L d o) / scaleW μ r
  t

/-- Linear interpolation `a + s (b − a)`. -/
def lerp (a b s : ℝ) : ℝ := a + s * (b - a)

/-- **The four prescribed crossings of Figure fig:four** for one assignment, as v:sec's
conclusions (a)–(b) (`ChannelPrescribes`, G2a) in the field `ω` (coordinates of the site `o`):
rows `0, 1` carry one curve per class (index `l`, class `clsOf l`), rows `2, 3` one curve. The row
data are the end heights `y₁ J` (at `u = −2`), `y₂ J` (at `u = −1/2`), `y₃` (at `u = 1/2`), `y₄` (at
`u = 2`) and the physical offsets `−x₁ J`, `x₂ J`, `z₃`, `−z₄` (divided by `Q_r`); gains `S i`, cap
`Hs`, accuracy `εv`, boxes `box i`. -/
def RowsPrescribed (μ : PtNorm 1) (t r : ℝ) (L d : ℕ) (o : Site) (S : Fin 4 → ℝ) (Hs εv : ℝ)
    (box : Fin 4 → Set (Vertex 1)) (y₁ x₁ y₂ x₂ : Cls → ℝ) (y₃ z₃ y₄ z₄ : ℝ) (ω : Config 1) :
    Prop :=
  ChannelPrescribes μ t r 1 (S 0) Hs εv L (rowCut L r o 0) (rowLayers L r 0) (rowBase t L d r o 0)
      (fun l a => lerp (y₁ (clsOf l)) (sideHeight (clsOf l)) a - rowShift μ t L d r o 0)
      (fun l => -x₁ (clsOf l) / scaleR μ r t) (box 0) ω ∧
  ChannelPrescribes μ t r (1 / 2) (S 1) Hs εv L (rowCut L r o 1) (rowLayers L r 1)
      (rowBase t L d r o 1)
      (fun l a => lerp (sideHeight (clsOf l)) (y₂ (clsOf l)) (2 * a) - rowShift μ t L d r o 1)
      (fun l => x₂ (clsOf l) / scaleR μ r t) (box 1) ω ∧
  ChannelPrescribes μ t r (1 / 2) (S 2) Hs εv L (rowCut L r o 2) (rowLayers L r 2)
      (rowBase t L d r o 2) (c := 1)
      (fun _ a => lerp y₃ 0 (2 * a) - rowShift μ t L d r o 2)
      (fun _ => z₃ / scaleR μ r t) (box 2) ω ∧
  ChannelPrescribes μ t r 1 (S 3) Hs εv L (rowCut L r o 3) (rowLayers L r 3) (rowBase t L d r o 3)
      (c := 1) (fun _ a => lerp 0 y₄ a - rowShift μ t L d r o 3)
      (fun _ => -z₄ / scaleR μ r t) (box 3) ω

/-- **The deterministic frame of y:sec at the assignment `(e, f)`** (pl:4763–4778, "Assume for now
that (a)–(b) of that proposition hold"): the input `z` satisfies `MatchInput` with approaching
witnesses `πw g` in each sample `g`; the changed pair `z'` agrees with `z` off the change region and
is below it; `ζ` gives an admissible completion; in the assignment `(e, f)` of the changed and
completed pair the four rows are prescribed with the data of Figure fig:four (rows 1 and 4 from the
witnesses of sample `e`, rows 2 and 3 from those of sample `f`); and the change is confined to the
selected boxes (pl:4433 "a change of weights, confined to a specified union of boxes", pl:4463
"Change only edges with both endpoints there in those layers", pl:4815; AUD-P4c P3): the changeable
edges of the box of row `i` lie in the layers of row `i` and in `|y| < D − 1` about the site of
sample `e`, and the primary field of the assignment of the changed pair agrees with that of the
unchanged pair (same completion) at every edge outside the boxes' changeable edges. -/
def MatchFrame (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ : ℝ) (pr : LayerProblem)
    (c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ) (S : Fin 4 → ℝ) (Hs εv : ℝ)
    (box : Fin 4 → Set (Vertex 1)) (r : ℕ) (o ō : Site)
    (πw : (g : Bool) → Cls → FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m)
    (z z' ζ : PairSample) (e f : Bool) : Prop :=
  MatchInput μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b r o ō z ∧
  (∀ g : Bool, IsApproachWitness μ t (k ^ 19) (respShift μ k t)
      (pairProblem pr (refProblem μ t (h₀ / 100) k) g) (pairSite o ō g)
      (Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl * scaleR μ (k ^ 19 : ℕ) t)
      (Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl * scaleW μ (k ^ 19 : ℕ) t) (sampleOf g z) (πw g)) ∧
  (∀ c, c ∉ pairRegion (changeRegion t r (scaleW μ r t) D (siteVertex (k ^ 19) (respShift μ k t) o))
      (siteShift (k ^ 19) (respShift μ k t) o ō) → z' c = z c) ∧
  (∀ c, z' c ≤ z c) ∧
  AdmissibleCompletion μ t k h₀ pr c₁ uStar ε Cε lam Z D h r o ō
    (completion (scaledBox t r (scaleW μ r t) h D (siteVertex (k ^ 19) (respShift μ k t) o))
      (siteShift (k ^ 19) (respShift μ k t) o ō) z' ζ) ∧
  RowsPrescribed μ t r (k ^ 19) (respShift μ k t) (pairSite o ō e) S Hs εv box
    (fun J => witY μ t (k ^ 19) (respShift μ k t) (pairProblem pr (refProblem μ t (h₀ / 100) k) e)
      (pairSite o ō e) r (πw e) J (scaledCut (k ^ 19) r (pairSite o ō e) (-2)))
    (fun J => witX μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e)
      (pairSite o ō e) (sampleOf e z) (πw e) J (scaledCut (k ^ 19) r (pairSite o ō e) (-2)))
    (fun J => witY μ t (k ^ 19) (respShift μ k t) (pairProblem pr (refProblem μ t (h₀ / 100) k) f)
      (pairSite o ō f) r (πw f) J (scaledCut (k ^ 19) r (pairSite o ō f) (-1 / 2)))
    (fun J => witX μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) f)
      (pairSite o ō f) (sampleOf f z) (πw f) J (scaledCut (k ^ 19) r (pairSite o ō f) (-1 / 2)))
    (witY μ t (k ^ 19) (respShift μ k t) (pairProblem pr (refProblem μ t (h₀ / 100) k) f)
      (pairSite o ō f) r (πw f) .A (scaledCut (k ^ 19) r (pairSite o ō f) (1 / 2)))
    (witZ μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) f)
      (pairSite o ō f) (sampleOf f z) (πw f) .A (scaledCut (k ^ 19) r (pairSite o ō f) (1 / 2)))
    (witY μ t (k ^ 19) (respShift μ k t) (pairProblem pr (refProblem μ t (h₀ / 100) k) e)
      (pairSite o ō e) r (πw e) .A (scaledCut (k ^ 19) r (pairSite o ō e) 2))
    (witZ μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e)
      (pairSite o ō e) (sampleOf e z) (πw e) .A (scaledCut (k ^ 19) r (pairSite o ō e) 2))
    (primaryField (assignment (scaledBox t r (scaleW μ r t) 1 D
      (siteVertex (k ^ 19) (respShift μ k t) o)) (siteShift (k ^ 19) (respShift μ k t) o ō) e f
      (completion (scaledBox t r (scaleW μ r t) h D (siteVertex (k ^ 19) (respShift μ k t) o))
        (siteShift (k ^ 19) (respShift μ k t) o ō) z' ζ))) ∧
  (∀ i : Fin 4, ∀ x ∈ edgesWithin (k ^ 19) (box i),
    x ∈ layerBand (k ^ 19) (rowCut (k ^ 19) r (pairSite o ō e) i)
        (rowCut (k ^ 19) r (pairSite o ō e) i + rowLayers (k ^ 19) r i) ∧
      |relHeight t (siteVertex (k ^ 19) (respShift μ k t) (pairSite o ō e)) (edgeMidpoint x)| <
        (D - 1) * scaleW μ r t) ∧
  (∀ x : Edge 1, (∀ i : Fin 4, x ∉ edgesWithin (k ^ 19) (box i)) →
    primaryField (assignment (scaledBox t r (scaleW μ r t) 1 D
        (siteVertex (k ^ 19) (respShift μ k t) o)) (siteShift (k ^ 19) (respShift μ k t) o ō) e f
        (completion (scaledBox t r (scaleW μ r t) h D (siteVertex (k ^ 19) (respShift μ k t) o))
          (siteShift (k ^ 19) (respShift μ k t) o ō) z' ζ)) x =
      primaryField (assignment (scaledBox t r (scaleW μ r t) 1 D
        (siteVertex (k ^ 19) (respShift μ k t) o)) (siteShift (k ^ 19) (respShift μ k t) o ō) e f
        (completion (scaledBox t r (scaleW μ r t) h D (siteVertex (k ^ 19) (respShift μ k t) o))
          (siteShift (k ^ 19) (respShift μ k t) o ō) z ζ)) x)

/-- The priced prefix of an option walk up to vertex `i` of its ordinary prefix. -/
noncomputable def optPrefix (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem) (J : Cls)
    (ω : Config 1) {i : ℕ} {κ : OptionKind} (W : OptionWalk L d pr.m i κ) (j : ℕ) : ℝ :=
  pr.price J W.y₀ + (pr.q - deriv (slopeCost μ) t) * W.y₀ + kernelCost μ t ω (W.pre.take j)

/-- The priced suffix of an option walk from vertex `j` of its ordinary suffix. -/
noncomputable def optSuffix (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem) (ω : Config 1)
    {i : ℕ} {κ : OptionKind} (W : OptionWalk L d pr.m i κ) (j : ℕ) : ℝ :=
  kernelCost μ t ω (W.post.drop j) - (pr.q - deriv (slopeCost μ) t) * W.y₃

/-- Row `i` of an assignment is crossed by the walk piece `p` between its first and its last box
visit, with visits in the sense of G2a's `VisitsBox` (layer-copy incidence, pl:4441; AUD-P3 P15).
Visits are recorded by DARTS (AUD-P4c P4): `VisitsBox` of a walk holds iff one of its darts visits,
  so
the segment `p[a, b]` (vertex indices `a < b`) runs from the tail of the first visiting dart (index
`a`) to the head of the last visiting dart (index `b − 1`): its first and its last dart visit the
  box,
no dart before `a` and none from `b` on visits it (so the first box vertex may be `p.getVert (a +
  1)`;
the extra end steps are part of the segment). The segment is a layered walk of the row's interval of
layers `i₀ ≤ ι < i₀ + ℓ`. Its reduced cost is at most `(−S_i + H_*) Q_r` (y:comp), and it follows
  the
curve `fc` with offset `bc` as in v:force (`ChannelPrescribes` (b), strengthened by P15): it
  starts by
scaled time `εv`, ends after `α − εv`, stays within `εv` of the curve at EVERY vertex, and costs at
least `(−S_i + bc − εv) Q_r`. -/
def RowSegment (μ : PtNorm 1) (t r α : ℝ) (L : ℕ) (i₀ : ℤ) (ℓ : ℕ) (y₀ : ℤ) (Si Hs εv : ℝ)
    (fc : ℝ → ℝ) (bc : ℝ) (box : Set (Vertex 1)) (ω : Config 1) {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (a b : ℕ) : Prop :=
  a < b ∧ b ≤ p.length ∧
  IsLayeredWalk L i₀ (i₀ + ℓ) ((p.drop a).take (b - a)) ∧
  VisitsBox L box ((p.drop a).take (b - a)) ∧
  VisitsBox L box ((p.drop a).take 1) ∧ VisitsBox L box ((p.drop (b - 1)).take 1) ∧
  ¬ VisitsBox L box (p.take a) ∧ ¬ VisitsBox L box (p.drop b) ∧
  segmentReduced μ t ω p a b ≤ (-Si + Hs) * scaleR μ r t ∧
  channelTime L r i₀ (p.getVert a) ≤ εv ∧ α - εv ≤ channelTime L r i₀ (p.getVert b) ∧
  (∀ m, a ≤ m → m ≤ b →
    |channelHeight μ t r L i₀ y₀ (p.getVert m) - fc (channelTime L r i₀ (p.getVert m))| ≤ εv) ∧
  (-Si + bc - εv) * scaleR μ r t ≤ segmentReduced μ t ω p a b

/-- **The decomposition of y:hit** (pl:4806–4824) of an option walk `W` at the assignment field
`ω`: rows `0, 1` are visited by the ordinary prefix (box segments `[a₀, b₀] ≤ [a₁, b₁]`) following
the curve of index `l` (the incoming index), rows `2, 3` by the ordinary suffix (`[a₂, b₂] ≤ [a₃,
  b₃]`)
following the single curve; curves, offsets, lengths `α` and layer counts as in `RowsPrescribed`
  with the
same row data. -/
def IsRowDecomposition (μ : PtNorm 1) (t r : ℝ) (L d : ℕ) (o : Site) (S : Fin 4 → ℝ)
    (Hs εv : ℝ) (box : Fin 4 → Set (Vertex 1)) (y₁ x₁ y₂ x₂ : Cls → ℝ) (y₃ z₃ y₄ z₄ : ℝ)
    (ω : Config 1) {m i : ℕ} {κ : OptionKind} (W : OptionWalk L d m i κ) (l : Fin 2)
    (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ) : Prop :=
  b₀ ≤ a₁ ∧ b₂ ≤ a₃ ∧
  RowSegment μ t r 1 L (rowCut L r o 0) (rowLayers L r 0) (rowBase t L d r o 0) (S 0) Hs εv
    (fun a => lerp (y₁ (clsOf l)) (sideHeight (clsOf l)) a - rowShift μ t L d r o 0)
    (-x₁ (clsOf l) / scaleR μ r t) (box 0) ω W.pre a₀ b₀ ∧
  RowSegment μ t r (1 / 2) L (rowCut L r o 1) (rowLayers L r 1) (rowBase t L d r o 1) (S 1)
    Hs εv
    (fun a => lerp (sideHeight (clsOf l)) (y₂ (clsOf l)) (2 * a) - rowShift μ t L d r o 1)
    (x₂ (clsOf l) / scaleR μ r t) (box 1) ω W.pre a₁ b₁ ∧
  RowSegment μ t r (1 / 2) L (rowCut L r o 2) (rowLayers L r 2) (rowBase t L d r o 2) (S 2)
    Hs εv
    (fun a => lerp y₃ 0 (2 * a) - rowShift μ t L d r o 2) (z₃ / scaleR μ r t) (box 2) ω W.post
    a₂ b₂ ∧
  RowSegment μ t r 1 L (rowCut L r o 3) (rowLayers L r 3) (rowBase t L d r o 3) (S 3) Hs εv
    (fun a => lerp 0 y₄ a - rowShift μ t L d r o 3) (-z₄ / scaleR μ r t) (box 3) ω W.post a₃ b₃

/-- `IsRowDecomposition` with the row data of the frame (witnesses of samples `e` and `f`, as in
`MatchFrame`). -/
def IsFrameDecomposition (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ : ℝ) (pr : LayerProblem) (r : ℕ)
    (o ō : Site)
    (πw : (g : Bool) → Cls → FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m)
    (z : PairSample) (S : Fin 4 → ℝ) (Hs εv : ℝ) (box : Fin 4 → Set (Vertex 1)) (e f : Bool)
    (ω : Config 1) {m i : ℕ} {κ : OptionKind} (W : OptionWalk (k ^ 19) (respShift μ k t) m i κ)
    (l : Fin 2) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ) : Prop :=
  IsRowDecomposition μ t r (k ^ 19) (respShift μ k t) (pairSite o ō e) S Hs εv box
    (fun J => witY μ t (k ^ 19) (respShift μ k t) (pairProblem pr (refProblem μ t (h₀ / 100) k) e)
      (pairSite o ō e) r (πw e) J (scaledCut (k ^ 19) r (pairSite o ō e) (-2)))
    (fun J => witX μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e)
      (pairSite o ō e) (sampleOf e z) (πw e) J (scaledCut (k ^ 19) r (pairSite o ō e) (-2)))
    (fun J => witY μ t (k ^ 19) (respShift μ k t) (pairProblem pr (refProblem μ t (h₀ / 100) k) f)
      (pairSite o ō f) r (πw f) J (scaledCut (k ^ 19) r (pairSite o ō f) (-1 / 2)))
    (fun J => witX μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) f)
      (pairSite o ō f) (sampleOf f z) (πw f) J (scaledCut (k ^ 19) r (pairSite o ō f) (-1 / 2)))
    (witY μ t (k ^ 19) (respShift μ k t) (pairProblem pr (refProblem μ t (h₀ / 100) k) f)
      (pairSite o ō f) r (πw f) .A (scaledCut (k ^ 19) r (pairSite o ō f) (1 / 2)))
    (witZ μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) f)
      (pairSite o ō f) (sampleOf f z) (πw f) .A (scaledCut (k ^ 19) r (pairSite o ō f) (1 / 2)))
    (witY μ t (k ^ 19) (respShift μ k t) (pairProblem pr (refProblem μ t (h₀ / 100) k) e)
      (pairSite o ō e) r (πw e) .A (scaledCut (k ^ 19) r (pairSite o ō e) 2))
    (witZ μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e)
      (pairSite o ō e) (sampleOf e z) (πw e) .A (scaledCut (k ^ 19) r (pairSite o ō e) 2))
    ω W l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃

/-- The edges of the two preserved bands `[−3/8, −1/4]`, `[1/4, 3/8]` (y:bands, pl:4842) about the
site `o` (layer edges, by layer index). -/
def InBands (L : ℕ) (r : ℝ) (o : Site) (x : Edge 1) : Prop :=
  ¬ IsJoiningVertical L x ∧
    ((scaledCut L r o (-3 / 8) ≤ layerOf L x ∧ layerOf L x < scaledCut L r o (-1 / 4)) ∨
      (scaledCut L r o (1 / 4) ≤ layerOf L x ∧ layerOf L x < scaledCut L r o (3 / 8)))

end FPPCurvature
