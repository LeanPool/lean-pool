/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Encounter
public import LeanPool.FPPFluctuations.Curvature.Exchange.Decide.Match
public import LeanPool.FPPFluctuations.Curvature.Exchange.Swap.Geometry
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Fresh
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import Mathlib.Algebra.Order.Round

/-! Regions, assumptions and conclusions for the exchange construction (pl:4627–4704). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The identification of the neighbourhoods of `o` (sample `false`) and `ō` (sample `true`) by
integer translation (pl:4629): `a = ō − o` in physical coordinates. -/
def siteShift (L d : ℕ) (o ō : Site) : Vertex 1 :=
  vtx (((ō.1 : ℤ) - o.1) * L) ((ō.2 - o.2) * d)

/-- The problem of sample `e` (pl:4627): `pr` for `e = false`, the reference problem for `e = true`.
-/
def pairProblem (pr ref : LayerProblem) (e : Bool) : LayerProblem := if e then ref else pr

/-- The site of sample `e`: `o` for `e = false`, `ō` for `e = true`. -/
def pairSite (o ō : Site) (e : Bool) : Site := if e then ō else o

/-- The cut at scaled time `u` about the site `o` at radius `r` (pl:4630, "dyadic times are cuts",
pl:4641): `o.1 + ⌊u r / L⌋`. -/
noncomputable def scaledCut (L : ℕ) (r : ℝ) (o : Site) (u : ℝ) : ℤ :=
  (o.1 : ℤ) + ⌊u * r / L⌋

/-- The index of the transition vertex of a layered walk at cut `c` (the vertex used by G1a's
`walkCutHeight`). -/
def cutIndex (L : ℕ) (c : ℤ) {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) : ℕ :=
  p.darts.findIdx fun x => decide (c ≤ layerOf L ⟨x.edge, x.edge_mem⟩)

/-- The transition vertex of a layered walk at cut `c`. -/
def cutPoint (L : ℕ) (c : ℤ) {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) : Vertex 1 :=
  p.getVert (cutIndex L c p)

/-- y:Z (pl:4669–4672) at the site `o` and radius `r` on the shells selected by `sel`:
`Z_I ≤ Z χ(h_I, r)^λ` for every shell `I` of l:shell about the cut `o.1` (layer offsets, reference
line of slope `t` through the site, `h_I = |I| L`), and on the layer following the central cut also
for every modified version of Definition i:options (kinds admissible at `J_o`). -/
def ShellTestOn (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (Nstar c₁ uStar ε Cε lam Z r : ℝ)
    (sel : ℤ × ℤ → Prop) (o : Site) (ω : RSample) : Prop :=
  (∀ I ∈ shellIntervals (shellCount L Nstar), sel I →
    intervalZ μ t (((o.2 * d : ℤ) : ℝ) - t * ((o.1 : ℝ) * L)) L (o.1 + I.1) (o.1 + I.2) c₁ uStar ε
        Cε (primaryField ω) ≤
      ENNReal.ofReal (Z * chiRatio (((I.2 - I.1 : ℤ) : ℝ) * L) r ^ lam)) ∧
  (sel (0, 1) → ∀ κ : OptionKind, κ.IsAdmissible (siteCell d o.2) →
    intervalZ μ t (((o.2 * d : ℤ) : ℝ) - t * ((o.1 : ℝ) * L)) L o.1 (o.1 + 1) c₁ uStar ε Cε
        (κ.field L t d o.1 (primaryField ω) (auxField ω)) ≤
      ENNReal.ofReal (Z * chiRatio (L : ℝ) r ^ lam))

/-- The shells inside the hole `|u| ≤ h` (pl:4673): both ends within `h r` of the central cut. -/
def InHole (L : ℕ) (h r : ℝ) (I : ℤ × ℤ) : Prop :=
  (|(I.1 : ℝ)| * L ≤ h * r) ∧ (|(I.2 : ℝ)| * L ≤ h * r)

/-- Item 1 of pl:4677: every option minimum at `o` is at least `M_J − ρ` for its class. -/
def OptionFloor (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem) (o : Site) (ρ : ℝ)
    (ω : RSample) : Prop :=
  ∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell d o.2) → ∀ y w : ℤ,
    levelMin μ t L pr J (primaryField ω) ≤
      optionMin μ t L d pr J (primaryField ω) (auxField ω) o.1 κ y w + (ρ : EReal)

/-- Item 2 of pl:4678 (the estimates of l:ends, pl:3740–3744, in the field `ω`): every site of
`[−R, R]²` in a layer connects from the initial face and to the final face of its layer at the
rounded heights of its slope-`t` line, with reduced cost `≤ ρQ` and line offset `≤ ρW`. -/
def LayerEndsAt (μ : PtNorm 1) (t : ℝ) (L : ℕ) (R ρQ ρW : ℝ) (ω : Config 1) : Prop :=
  ∀ (i : ℤ) (v : Vertex 1), |(v.1 : ℝ)| ≤ R → |(v.2 0 : ℝ)| ≤ R → i * L ≤ v.1 →
    v.1 ≤ (i + 1) * L →
    (∃ π : (latticeGraph 1).Walk (cutSite L i (round ((v.2 0 : ℝ) - t * (v.1 - i * L)))) v,
      IsLayeredWalk L i (i + 1) π ∧
      reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ ρQ ∧
      ∀ x ∈ π.support, |lineOffset t ((v.2 0 : ℝ) - t * v.1) x| ≤ ρW) ∧
    (∃ π : (latticeGraph 1).Walk v
        (cutSite L (i + 1) (round ((v.2 0 : ℝ) + t * ((i + 1) * L - v.1)))),
      IsLayeredWalk L i (i + 1) π ∧
      reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ ρQ ∧
      ∀ x ∈ π.support, |lineOffset t ((v.2 0 : ℝ) - t * v.1) x| ≤ ρW)

/-- Item 3 of pl:4680: every ordinary walk of slack at most `Q_r` (one scaled unit) for either
class that visits `|y| ≤ 1` at a cut in `|u| ≤ 1/16` stays in `|y| ≤ D₁` on `|u| ≤ 8`; there its
subwalks have absolute reduced cost at most `D₁ Q_r` and its transverse changes over scaled time
differences `v ≤ 1` are at most `D₁ (v + L/r)^{1/20}` (`α = 1/20`). -/
def CenterBound (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem) (o : Site) (r D₁ : ℝ)
    (ω : RSample) : Prop :=
  ∀ (J : Cls) (W : FullWalk L pr.m),
    fullValue μ t L pr J (primaryField ω) W ≤
      levelMin μ t L pr J (primaryField ω) + ((scaleR μ r t : ℝ) : EReal) →
    (∃ c : ℕ, |scaledU (siteVertex L d o) r (cutPoint L c W.walk)| ≤ 1 / 16 ∧
      |scaledY μ t (siteVertex L d o) r (cutPoint L c W.walk)| ≤ 1) →
    (∀ i : ℕ, i ≤ W.walk.length → |scaledU (siteVertex L d o) r (W.walk.getVert i)| ≤ 8 →
      |scaledY μ t (siteVertex L d o) r (W.walk.getVert i)| ≤ D₁) ∧
    (∀ i j : ℕ, i ≤ j → j ≤ W.walk.length →
      |scaledU (siteVertex L d o) r (W.walk.getVert i)| ≤ 8 →
      |scaledU (siteVertex L d o) r (W.walk.getVert j)| ≤ 8 →
        |segmentReduced μ t (primaryField ω) W.walk i j| ≤ D₁ * scaleR μ r t) ∧
    (∀ i j : ℕ, i ≤ W.walk.length → j ≤ W.walk.length →
      |scaledU (siteVertex L d o) r (W.walk.getVert i)| ≤ 8 →
      |scaledU (siteVertex L d o) r (W.walk.getVert j)| ≤ 8 → ∀ v : ℝ, v ≤ 1 →
      |scaledU (siteVertex L d o) r (W.walk.getVert j) - scaledU (siteVertex L d o) r
      (W.walk.getVert i)| ≤ v →
        |scaledY μ t (siteVertex L d o) r (W.walk.getVert j) -
            scaledY μ t (siteVertex L d o) r (W.walk.getVert i)| ≤
          D₁ * (v + L / r) ^ (1 / 20 : ℝ))

/-- The hypotheses of y:sec on ONE original sample `ω` with problem `pr` at site `o` and radius
`r` (pl:4669–4692): y:Z on all shells (with the central modifications); attainment of the
lexicographic minimizers and finiteness of `M_J`; items 1–3 (option floor, l:ends on the ordinary
and the central modified fields, the center bound with `D₁`), with `o(1)` the polylogarithmic
multiple `Pₙ = C_pl (log n)^{B_pl}` of `Q_L` or `W_L`; approaching walks (G1b's encounter at
`o`, `R* = 0`); test (a) as G1b's `RadiusSharesEdges` at `(σ, τ) = (ξ, 1/16)` and test (b) as
`RadiusDiameter` at `(ξ', b/10)`, `T₀ = 4`, range `D₀`, at the radius index `ρ = 2^j` of the dyadic
  radius
`r = 2^j L` (the binding instantiation of G1b's adapter, PL-G1b P32; `natCast_two_pow_mul`
  identifies `ρ L`
with the `r` of `radiiExps`/`markRadii`; for `r ∈ markRadii h₀ k` the exponent `j` exists and is
  unique). Both
tests are taken for the problem of this sample (faces `0, pr.m`, prices `problemInitPrice`,
  `problemFinalPrice`,
problem `0` = class `A`, problem `1` = class `B`). Sizes `L = k¹⁹`, `d = respShift μ k t`, `n =
  k²⁰`,
`N_* = 4 n^{101/100}`. -/
def SampleInput (μ : PtNorm 1) (t : ℝ) (k : ℕ) (pr : LayerProblem)
    (c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ ξ ξ' b : ℝ) (r : ℕ) (o : Site) (ω : RSample) : Prop :=
  ShellTestOn μ t (k ^ 19) (respShift μ k t) (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) c₁ uStar ε Cε
      lam Z r (fun _ => True) o ω ∧
  (∀ J : Cls, (∃! W : FullWalk (k ^ 19) pr.m, IsLexOptimal μ t (k ^ 19) pr J ω W) ∧
    levelMin μ t (k ^ 19) pr J (primaryField ω) ≠ ⊥ ∧
    levelMin μ t (k ^ 19) pr J (primaryField ω) ≠ ⊤) ∧
  OptionFloor μ t (k ^ 19) (respShift μ k t) pr o
    (Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl * scaleR μ (k ^ 19 : ℕ) t) ω ∧
  LayerEndsAt μ t (k ^ 19) (((k : ℝ) ^ 20) ^ 4)
    (Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl * scaleR μ (k ^ 19 : ℕ) t)
    (Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl * scaleW μ (k ^ 19 : ℕ) t) (primaryField ω) ∧
  (∀ κ : OptionKind, κ.IsAdmissible (siteCell (respShift μ k t) o.2) →
    LayerEndsAt μ t (k ^ 19) (((k : ℝ) ^ 20) ^ 4)
      (Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl * scaleR μ (k ^ 19 : ℕ) t)
      (Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl * scaleW μ (k ^ 19 : ℕ) t)
      (κ.field (k ^ 19) t (respShift μ k t) o.1 (primaryField ω) (auxField ω))) ∧
  CenterBound μ t (k ^ 19) (respShift μ k t) pr o r D₁ ω ∧
  IsEncounter μ t (k ^ 19) 0 pr.m (problemInitPrice μ t pr) (problemFinalPrice μ t pr)
    (Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl) 0 o.1 (o.2 * respShift μ k t) (primaryField ω) ∧
  ∃ j : ℕ, r = 2 ^ j * k ^ 19 ∧
    RadiusSharesEdges μ t (k ^ 19) 0 pr.m (problemInitPrice μ t pr) (problemFinalPrice μ t pr)
      ξ D₀ (1 / 16) 4 (2 ^ j) (siteVertex (k ^ 19) (respShift μ k t) o) (primaryField ω) ∧
    RadiusDiameter μ t (k ^ 19) 0 pr.m (problemInitPrice μ t pr) (problemFinalPrice μ t pr)
      ξ' D₀ (b / 10) 4 (2 ^ j) (siteVertex (k ^ 19) (respShift μ k t) o) (primaryField ω)

/-- **Attainment of the arrays** of problem `pr` in the sample `ω` (pl:4675: "Require attainment
including secondary minimizations, as holds almost surely under product laws, fixed interchanges and
changes of bounded density"; AUD-P4d P4): for each class `J`, every arrival `D_c^J(y)` at a cut
`1 ≤ c ≤ m` is finite and attained by a layered prefix whose secondary cost is the lexicographic
arrival `secArrival`; every continuation `H_c(w)`, `c ≤ m`, is finite and attained by a layered
suffix whose secondary cost is `secContinuation`. -/
def ArraysAttained (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem) (ω : RSample) : Prop :=
  (∀ (J : Cls) (c : ℕ), 1 ≤ c → c ≤ pr.m → ∀ y : ℤ,
    ∃ (a : ℝ) (y₀ : ℤ) (π : (latticeGraph 1).Walk (cutSite L 0 y₀) (cutSite L c y)),
      arrival μ t L pr J (primaryField ω) c y = (a : EReal) ∧
      IsLayeredWalk L 0 c π ∧
      arrival μ t L pr J (primaryField ω) 0 y₀ +
          ((kernelCost μ t (primaryField ω) π : ℝ) : EReal) = (a : EReal) ∧
      secArrival μ t L pr J ω c y = ((walkCost (secondaryField ω) π : ℝ) : EReal)) ∧
  (∀ c : ℕ, c ≤ pr.m → ∀ w : ℤ,
    ∃ (a : ℝ) (y₁ : ℤ) (π : (latticeGraph 1).Walk (cutSite L c w) (cutSite L pr.m y₁)),
      continuation μ t L pr (primaryField ω) c w = (a : EReal) ∧
      IsLayeredWalk L c pr.m π ∧
      ((kernelCost μ t (primaryField ω) π : ℝ) : EReal) +
          ((-((pr.q - deriv (slopeCost μ) t) * y₁) : ℝ) : EReal) = (a : EReal) ∧
      secContinuation μ t L pr ω c w = ((walkCost (secondaryField ω) π : ℝ) : EReal))

/-- **The hypotheses of y:main** on the input pair `z` (pl:4669–4692): `SampleInput` in both
original samples (problem `pr` at `o` in sample `false`, the reference problem at `ō` in sample
`true`), and y:Z (all shells, central modifications) in the four assignments before changes, with
the original holes. The swap region is `𝒞_r = {|u| ≤ 1, |y| ≤ D}` about `o`. -/
def MatchInput (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ : ℝ) (pr : LayerProblem)
    (c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b : ℝ) (r : ℕ) (o ō : Site) (z : PairSample) :
    Prop :=
  (∀ e : Bool, SampleInput μ t k (pairProblem pr (refProblem μ t (h₀ / 100) k) e)
      c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ ξ ξ' b r (pairSite o ō e) (sampleOf e z)) ∧
  (∀ e f : Bool,
    ShellTestOn μ t (k ^ 19) (respShift μ k t) (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) c₁ uStar ε
      Cε lam Z r (fun _ => True) (pairSite o ō e)
      (assignment (scaledBox t r (scaleW μ r t) 1 D (siteVertex (k ^ 19) (respShift μ k t) o))
        (siteShift (k ^ 19) (respShift μ k t) o ō) e f z)) ∧
  ∀ e : Bool, ArraysAttained μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e) (sampleOf
  e z)

/-- **Admissible completion** (pl:4673–4675) of the changed and completed pair `y`: in all four
assignments (modifications included) y:Z holds on the shells inside `|u| ≤ h`, and the
lexicographic minimizers exist uniquely with finite minima ("Require attainment including secondary
minimizations"). -/
def AdmissibleCompletion (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ : ℝ) (pr : LayerProblem)
    (c₁ uStar ε Cε lam Z D h : ℝ) (r : ℕ) (o ō : Site) (y : PairSample) : Prop :=
  ∀ e f : Bool,
    ShellTestOn μ t (k ^ 19) (respShift μ k t) (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) c₁ uStar ε
        Cε lam Z r (InHole (k ^ 19) h r) (pairSite o ō e)
        (assignment (scaledBox t r (scaleW μ r t) 1 D (siteVertex (k ^ 19) (respShift μ k t) o))
          (siteShift (k ^ 19) (respShift μ k t) o ō) e f y) ∧
    (∀ J : Cls,
      (∃! W : FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e).m,
        IsLexOptimal μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e) J
          (assignment (scaledBox t r (scaleW μ r t) 1 D (siteVertex (k ^ 19) (respShift μ k t) o))
            (siteShift (k ^ 19) (respShift μ k t) o ō) e f y) W) ∧
      levelMin μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e) J
          (primaryField (assignment (scaledBox t r (scaleW μ r t) 1 D
            (siteVertex (k ^ 19) (respShift μ k t) o)) (siteShift (k ^ 19) (respShift μ k t) o ō)
            e f y)) ≠ ⊥ ∧
      levelMin μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e) J
          (primaryField (assignment (scaledBox t r (scaleW μ r t) 1 D
            (siteVertex (k ^ 19) (respShift μ k t) o)) (siteShift (k ^ 19) (respShift μ k t) o ō)
            e f y)) ≠ ⊤) ∧
    ArraysAttained μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e)
      (assignment (scaledBox t r (scaleW μ r t) 1 D (siteVertex (k ^ 19) (respShift μ k t) o))
        (siteShift (k ^ 19) (respShift μ k t) o ō) e f y)

/-- Confinement of the i:short family of problem `pr` at site `o` in the sample `ω` (pl:4646), in
the form of hypothesis `hconf` of i:equal (`siteVector_eq_of_matched`): every option of value at
most `M_J + 4 b_L` passes the window heights `W₁` at cut `c₁`, `W₂` at cut `c₂`, and uses only edges
of `E` in between. -/
def ShortConfined (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem) (bL : ℝ) (o : Site)
    (c₁ c₂ : ℕ) (W₁ W₂ : Set ℤ) (E : Set (Edge 1)) (ω : RSample) : Prop :=
  ∀ (J : Cls) (κ : OptionKind), κ.IsAdmissible (siteCell d o.2) →
    ∀ W : OptionWalk L d pr.m o.1 κ,
      IsShortOption μ t L d pr bL J (primaryField ω) (auxField ω) W →
        W.cutHeight c₁ ∈ W₁ ∧ W.cutHeight c₂ ∈ W₂ ∧ W.InRegion c₁ c₂ E

/-- The window heights `𝒲_± = {u = ±h, |y| ≤ b}` (pl:4639) about `o` at the cut `o.1 + σ s`,
`s = ⌊h r / L⌋`, in the coordinates of sample `false` (heights on that cut). -/
def windowHeights (t : ℝ) (L d : ℕ) (o : Site) (r h b W : ℝ) (σ : ℤ) : Set ℤ :=
  {y | |relHeight t (siteVertex L d o) ((((o.1 : ℤ) + σ * ⌊h * r / L⌋₊ : ℤ) : ℝ) * L, (y : ℝ))| ≤ b
  * W}

/-- **Conclusions (i)–(ii) of y:main** (pl:4655–4662) for the input `z` and the changed and
completed pair `y`, at the assignment `(e, f)`: (i) confinement in the form of i:equal's `hconf`
(windows at the cuts `site e ∓ s`, heights within `b W_r` of the center, region `|y| < D/2`) and the
drop `|M_J^{ef} − (M_J^e − S_* Q_r)| ≤ Q_r`; (ii) the arrays (primary and secondary arrivals at the
left window, continuations at the right window) of `(e, f)` match those of sample `f` before
changes, up to additive real constants. -/
def MatchConclusionAt (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ B₀ : ℝ) (pr : LayerProblem)
    (D h b Sstar : ℝ) (r : ℕ) (o ō : Site) (z y : PairSample) (e f : Bool) : Prop :=
    ShortConfined μ t (k ^ 19) (respShift μ k t) (pairProblem pr (refProblem μ t (h₀ / 100) k) e)
        (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) (pairSite o ō e)
        ((pairSite o ō e).1 - ⌊h * r / (k ^ 19 : ℕ)⌋₊) ((pairSite o ō e).1 + ⌊h * r / (k ^ 19 :
        ℕ)⌋₊)
        ((· + if e then (ō.2 - o.2) * respShift μ k t else 0) ''
          windowHeights t (k ^ 19) (respShift μ k t) o r h b (scaleW μ r t) (-1))
        ((· + if e then (ō.2 - o.2) * respShift μ k t else 0) ''
          windowHeights t (k ^ 19) (respShift μ k t) o r h b (scaleW μ r t) 1)
        ((if e then edgeShift (siteShift (k ^ 19) (respShift μ k t) o ō) else Equiv.refl _) ''
          {x | |relHeight t (siteVertex (k ^ 19) (respShift μ k t) o) (edgeMidpoint x)| <
            D / 2 * scaleW μ r t})
        (assignment (scaledBox t r (scaleW μ r t) 1 D (siteVertex (k ^ 19) (respShift μ k t) o))
          (siteShift (k ^ 19) (respShift μ k t) o ō) e f y) ∧
    (∀ J : Cls,
      |(levelMin μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e) J
          (primaryField (assignment (scaledBox t r (scaleW μ r t) 1 D
            (siteVertex (k ^ 19) (respShift μ k t) o)) (siteShift (k ^ 19) (respShift μ k t) o ō)
            e f y))).toReal -
        ((levelMin μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e) J
          (primaryField (sampleOf e z))).toReal - Sstar * scaleR μ r t)| ≤ scaleR μ r t) ∧
    (∀ J : Cls,
      ArraysMatchOn (windowHeights t (k ^ 19) (respShift μ k t) o r h b (scaleW μ r t) (-1))
        (fun y' => arrival μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) f) J
          (primaryField (sampleOf f z)) ((pairSite o ō f).1 - ⌊h * r / (k ^ 19 : ℕ)⌋₊)
          (y' + if f then (ō.2 - o.2) * respShift μ k t else 0))
        (fun y' => arrival μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e) J
          (primaryField (assignment (scaledBox t r (scaleW μ r t) 1 D
            (siteVertex (k ^ 19) (respShift μ k t) o)) (siteShift (k ^ 19) (respShift μ k t) o ō)
            e f y)) ((pairSite o ō e).1 - ⌊h * r / (k ^ 19 : ℕ)⌋₊)
          (y' + if e then (ō.2 - o.2) * respShift μ k t else 0)) ∧
      ArraysMatchOn (windowHeights t (k ^ 19) (respShift μ k t) o r h b (scaleW μ r t) (-1))
        (fun y' => secArrival μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) f) J
          (sampleOf f z) ((pairSite o ō f).1 - ⌊h * r / (k ^ 19 : ℕ)⌋₊)
          (y' + if f then (ō.2 - o.2) * respShift μ k t else 0))
        (fun y' => secArrival μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e) J
          (assignment (scaledBox t r (scaleW μ r t) 1 D
            (siteVertex (k ^ 19) (respShift μ k t) o)) (siteShift (k ^ 19) (respShift μ k t) o ō)
            e f y) ((pairSite o ō e).1 - ⌊h * r / (k ^ 19 : ℕ)⌋₊)
          (y' + if e then (ō.2 - o.2) * respShift μ k t else 0))) ∧
    ArraysMatchOn (windowHeights t (k ^ 19) (respShift μ k t) o r h b (scaleW μ r t) 1)
      (fun y' => continuation μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) f)
        (primaryField (sampleOf f z)) ((pairSite o ō f).1 + ⌊h * r / (k ^ 19 : ℕ)⌋₊)
        (y' + if f then (ō.2 - o.2) * respShift μ k t else 0))
      (fun y' => continuation μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e)
        (primaryField (assignment (scaledBox t r (scaleW μ r t) 1 D
          (siteVertex (k ^ 19) (respShift μ k t) o)) (siteShift (k ^ 19) (respShift μ k t) o ō)
          e f y)) ((pairSite o ō e).1 + ⌊h * r / (k ^ 19 : ℕ)⌋₊)
        (y' + if e then (ō.2 - o.2) * respShift μ k t else 0)) ∧
    ArraysMatchOn (windowHeights t (k ^ 19) (respShift μ k t) o r h b (scaleW μ r t) 1)
      (fun y' => secContinuation μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) f)
        (sampleOf f z) ((pairSite o ō f).1 + ⌊h * r / (k ^ 19 : ℕ)⌋₊)
        (y' + if f then (ō.2 - o.2) * respShift μ k t else 0))
      (fun y' => secContinuation μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e)
        (assignment (scaledBox t r (scaleW μ r t) 1 D
          (siteVertex (k ^ 19) (respShift μ k t) o)) (siteShift (k ^ 19) (respShift μ k t) o ō)
          e f y) ((pairSite o ō e).1 + ⌊h * r / (k ^ 19 : ℕ)⌋₊)
        (y' + if e then (ō.2 - o.2) * respShift μ k t else 0))

/-- Conclusions (i)–(ii) of y:main for all four assignments. -/
def MatchConclusion (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ B₀ : ℝ) (pr : LayerProblem)
    (D h b Sstar : ℝ) (r : ℕ) (o ō : Site) (z y : PairSample) : Prop :=
  ∀ e f : Bool, MatchConclusionAt μ t k h₀ B₀ pr D h b Sstar r o ō z y e f

/-- **The output of y:main at one input pair** (pl:4698–4704, rule 8): the tests `Test` (measurable,
probability `≥ 1 − η` in the product law, functions of the weights of the four intervals
`1/2 ≤ |u| ≤ 2` of both samples), the change `T` (supported on the primary coordinates of the four
intervals in `|y| < D − 1` of both samples, decreasing, reading only its support, density `≤ C_T`)
and the measurable witness event `E` on input × fresh randomness: on passing inputs satisfying
`MatchInput` the fresh probability of `E` is at least `p_*`, and on `E` the conclusions (i)–(ii)
hold for every admissible completion. -/
def IsMatchChange (F : Measure ℝ≥0) (μ : PtNorm 1) (t : ℝ) (k : ℕ)
    (h₀ B₀ : ℝ) (pr : LayerProblem) (c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h η pstar : ℝ)
    (CT : ℝ≥0∞) (Sstar : ℝ) (r : ℕ) (o ō : Site) (Test : Set PairSample)
    (T : LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1)
      (pairRegion (changeRegion t r (scaleW μ r t) D (siteVertex (k ^ 19) (respShift μ k t) o))
        (siteShift (k ^ 19) (respShift μ k t) o ō)) CT)
    (E : Set (PairSample × Fresh)) : Prop :=
  MeasurableSet Test ∧ ENNReal.ofReal (1 - η) ≤ pairLaw F Test ∧
  IsDeterminedOutside
    (pairRegion {c | ((1 : ℝ) / 2 * r ≤ |(edgeMidpoint c.2).1 -
        ((siteVertex (k ^ 19) (respShift μ k t) o).1 : ℝ)| ∧
      |(edgeMidpoint c.2).1 - ((siteVertex (k ^ 19) (respShift μ k t) o).1 : ℝ)| ≤ 2 * r)}
      (siteShift (k ^ 19) (respShift μ k t) o ō))ᶜ Test ∧
  T.IsDecreasing ∧
  T.ReadsOutside (pairRegion (changeRegion t r (scaleW μ r t) D
    (siteVertex (k ^ 19) (respShift μ k t) o)) (siteShift (k ^ 19) (respShift μ k t) o ō))ᶜ ∧
  MeasurableSet E ∧
  (∀ z ∈ Test, MatchInput μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b r o ō z →
    ENNReal.ofReal pstar ≤ freshLaw {u | (z, u) ∈ E}) ∧
  ∀ z u, (z, u) ∈ E → z ∈ Test →
    MatchInput μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b r o ō z →
    ∀ ζ : PairSample,
      AdmissibleCompletion μ t k h₀ pr c₁ uStar ε Cε lam Z D h r o ō
        (completion (scaledBox t r (scaleW μ r t) h D (siteVertex (k ^ 19) (respShift μ k t) o))
          (siteShift (k ^ 19) (respShift μ k t) o ō) (T.toFun (z, u)) ζ) →
      MatchConclusion μ t k h₀ B₀ pr D h b Sstar r o ō z
        (completion (scaledBox t r (scaleW μ r t) h D (siteVertex (k ^ 19) (respShift μ k t) o))
          (siteShift (k ^ 19) (respShift μ k t) o ō) (T.toFun (z, u)) ζ)

end FPPCurvature
