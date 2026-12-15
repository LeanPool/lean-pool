/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Decide.Exterior
public import LeanPool.FPPFluctuations.Curvature.Exchange.Decide.Interval
public import LeanPool.FPPFluctuations.Curvature.Exchange.Decide.Opportunity
public import LeanPool.FPPFluctuations.Curvature.Exchange.List.BlockPick
public import LeanPool.FPPFluctuations.Curvature.Exchange.Swap.Mass
public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
public import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Channel

/-! The interval, decision and opportunity events and the selected list for x:sec. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The statistic of the shell `I` (layer offsets about the site's cut) in sample `e` of the pair
`z` (x:test, pl:4947–4950): `Z_I` of the primary field, and on the layer following the central cut
(`I = (0, 1)`) also the maximum over the modified versions of i:options. Sites: `o` in sample
`false`, `ō` in sample `true`; reference lines through the site of each sample. -/
noncomputable def shellStat (μ : PtNorm 1) (t : ℝ) (k : ℕ) (c₁ uStar ε Cε : ℝ) (o ō : Site)
    (I : ℤ × ℤ) (e : Bool) (z : PairSample) : ℝ≥0∞ :=
  intervalZ μ t ((((pairSite o ō e).2 * respShift μ k t : ℤ) : ℝ) -
      t * (((pairSite o ō e).1 : ℝ) * (k ^ 19 : ℕ))) (k ^ 19)
      ((pairSite o ō e).1 + I.1) ((pairSite o ō e).1 + I.2) c₁ uStar ε Cε
      (primaryField (sampleOf e z)) ⊔
    ⨆ (κ : OptionKind) (_ : I = (0, 1) ∧ κ.IsAdmissible (siteCell (respShift μ k t) (pairSite o ō
    e).2)),
      intervalZ μ t ((((pairSite o ō e).2 * respShift μ k t : ℤ) : ℝ) -
          t * (((pairSite o ō e).1 : ℝ) * (k ^ 19 : ℕ))) (k ^ 19)
        (pairSite o ō e).1 ((pairSite o ō e).1 + 1) c₁ uStar ε Cε
        (κ.field (k ^ 19) t (respShift μ k t) (pairSite o ō e).1 (primaryField (sampleOf e z))
          (auxField (sampleOf e z)))

/-- The swap regions `𝒞_l = {|u| ≤ 1, |y| ≤ D}` at the radii `l` (x:sec item 1, pl:4935). -/
noncomputable def swapRegion (μ : PtNorm 1) (t : ℝ) (k : ℕ) (D : ℝ) (o : Site) (l : ℕ) :
    Set RCoord :=
  scaledBox t l (scaleW μ l t) 1 D (siteVertex (k ^ 19) (respShift μ k t) o)

/-- **`E(I, r)`** (x:test, pl:4947–4950): `Z_I ≤ Z χ(h_I, r)^λ` in both samples after every subset
of
the swaps `σ_l`, `l ∈ 𝒟`, `l ≤ r` (modified versions included at the central layer). -/
noncomputable def intervalTest (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ c₁ uStar ε Cε lam Z D : ℝ)
    (o ō : Site) (I : ℤ × ℤ) (r : ℕ) : Set PairSample :=
  arrangementTest (shellStat μ t k c₁ uStar ε Cε o ō I)
    (ENNReal.ofReal (Z * chiRatio (((I.2 - I.1 : ℤ) : ℝ) * (k ^ 19 : ℕ)) r ^ lam))
    (markRadii h₀ k) (swapRegion μ t k D o) (siteShift (k ^ 19) (respShift μ k t) o ō) r

/-- The shells of l:shell about the center (`N_* = 4 n^{101/100}`). -/
noncomputable def centerShells (k : ℕ) : Finset (ℤ × ℤ) :=
  shellIntervals (shellCount (k ^ 19) (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)))

/-- **`E_r`** (x:split, pl:4952): all shells pass `E(I, r)`. -/
noncomputable def shellTest (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ c₁ uStar ε Cε lam Z D : ℝ)
    (o ō : Site) (r : ℕ) : Set PairSample :=
  {z | ∀ I ∈ centerShells k, z ∈ intervalTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō I r}

/-- **`A_r`** (x:split): the shells inside `|u| ≤ h`. -/
noncomputable def innerTest (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ c₁ uStar ε Cε lam Z D h : ℝ)
    (o ō : Site) (r : ℕ) : Set PairSample :=
  {z | ∀ I ∈ centerShells k, InHole (k ^ 19) h r I →
    z ∈ intervalTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō I r}

/-- **`B_r`** (x:split): the other shells. -/
noncomputable def outerTest (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ c₁ uStar ε Cε lam Z D h : ℝ)
    (o ō : Site) (r : ℕ) : Set PairSample :=
  {z | ∀ I ∈ centerShells k, ¬ InHole (k ^ 19) h r I →
    z ∈ intervalTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō I r}

/-- The four intervals y:four at radius `r` as shells (layer offsets): `[−2,−1], [−1,−1/2],
[1/2,1], [1,2]` (members of l:shell for dyadic `r/L`). -/
noncomputable def fourShells (L r : ℕ) : Finset (ℤ × ℤ) :=
  {(-(2 * (r / L) : ℤ), -((r / L : ℕ) : ℤ)), (-((r / L : ℕ) : ℤ), -((r / (2 * L) : ℕ) : ℤ)),
    (((r / (2 * L) : ℕ) : ℤ), ((r / L : ℕ) : ℤ)), (((r / L : ℕ) : ℤ), (2 * (r / L) : ℤ))}

/-- **`P_r`** (x:guard, pl:5007): `E(I, s)` for the four intervals `I` at `r` and every `s ∈ 𝒟`
with `s ≥ 2^B r`. -/
noncomputable def guardTest (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ c₁ uStar ε Cε lam Z D : ℝ)
    (B : ℕ) (o ō : Site) (r : ℕ) : Set PairSample :=
  {z | ∀ s ∈ markRadii h₀ k, 2 ^ B * r ≤ s → ∀ I ∈ fourShells (k ^ 19) r,
    z ∈ intervalTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō I s}

/-- The hole `ℋ_r` of both samples (pl:4632, x:G). -/
noncomputable def holeRegion (μ : PtNorm 1) (t : ℝ) (k : ℕ) (D h : ℝ) (o ō : Site) (r : ℕ) :
    Set (Bool × RCoord) :=
  pairRegion (scaledBox t r (scaleW μ r t) h D (siteVertex (k ^ 19) (respShift μ k t) o))
    (siteShift (k ^ 19) (respShift μ k t) o ō)

/-- **`J_r`** (pl:4979–4983): `matchJoint` with the views of i:sec — confinement of i:short in the
form of i:equal's `hconf` (windows at the cuts `site e ∓ s`, `s = ⌊h r/L⌋`, heights within `b W_r`,
region `|y| < D/2`), primary and secondary arrivals at the left window and continuations at the
  right
window (heights in the coordinates of sample `false`), and `Δ`. -/
noncomputable def successTest (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ B₀ : ℝ) (pr : LayerProblem)
    (D h b : ℝ) (o ō : Site) (r : ℕ) : Set PairSample :=
  matchJoint (ι := Cls)
    (scaledBox t r (scaleW μ r t) 1 D (siteVertex (k ^ 19) (respShift μ k t) o))
    (siteShift (k ^ 19) (respShift μ k t) o ō)
    (fun e ω => ShortConfined μ t (k ^ 19) (respShift μ k t)
      (pairProblem pr (refProblem μ t (h₀ / 100) k) e) (lagWindow μ t B₀ (k ^ 20) (k ^ 19))
      (pairSite o ō e)
      ((pairSite o ō e).1 - ⌊h * r / (k ^ 19 : ℕ)⌋₊) ((pairSite o ō e).1 + ⌊h * r / (k ^ 19 : ℕ)⌋₊)
      ((· + if e then (ō.2 - o.2) * respShift μ k t else 0) ''
        windowHeights t (k ^ 19) (respShift μ k t) o r h b (scaleW μ r t) (-1))
      ((· + if e then (ō.2 - o.2) * respShift μ k t else 0) ''
        windowHeights t (k ^ 19) (respShift μ k t) o r h b (scaleW μ r t) 1)
      ((if e then edgeShift (siteShift (k ^ 19) (respShift μ k t) o ō) else Equiv.refl _) ''
        {x | |relHeight t (siteVertex (k ^ 19) (respShift μ k t) o) (edgeMidpoint x)| <
          D / 2 * scaleW μ r t}) ω)
    (fun e J ω y => arrival μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e) J
      (primaryField ω) ((pairSite o ō e).1 - ⌊h * r / (k ^ 19 : ℕ)⌋₊)
      (y + if e then (ō.2 - o.2) * respShift μ k t else 0))
    (fun e J ω y => secArrival μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e) J ω
      ((pairSite o ō e).1 - ⌊h * r / (k ^ 19 : ℕ)⌋₊)
      (y + if e then (ō.2 - o.2) * respShift μ k t else 0))
    (fun e ω y => continuation μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e)
      (primaryField ω) ((pairSite o ō e).1 + ⌊h * r / (k ^ 19 : ℕ)⌋₊)
      (y + if e then (ō.2 - o.2) * respShift μ k t else 0))
    (fun e ω y => secContinuation μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e)
      ω ((pairSite o ō e).1 + ⌊h * r / (k ^ 19 : ℕ)⌋₊)
      (y + if e then (ō.2 - o.2) * respShift μ k t else 0))
    (fun e ω => levelGap μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e)
      (primaryField ω))
    (windowHeights t (k ^ 19) (respShift μ k t) o r h b (scaleW μ r t) (-1))
    (windowHeights t (k ^ 19) (respShift μ k t) o r h b (scaleW μ r t) 1) (scaleR μ r t)

/-- **`G_r = A_r ∩ G_r^0`** (x:G, pl:4984–4988). -/
noncomputable def exchangeDecision (F : Measure ℝ≥0) (μ : PtNorm 1)
    (t : ℝ) (k : ℕ) (h₀ B₀ : ℝ) (pr : LayerProblem) (c₁ uStar ε Cε lam Z D h b : ℝ)
    (o ō : Site) (r : ℕ) : Set PairSample :=
  decisionSet F (holeRegion μ t k D h o ō r)
    (innerTest μ t k h₀ c₁ uStar ε Cε lam Z D h o ō r)
    (successTest μ t k h₀ B₀ pr D h b o ō r)

/-- The exterior arrays of each individual sample after the change match those before it
(item (b) of `K_r`, pl:5025). -/
def ArraysKept (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ : ℝ) (pr : LayerProblem) (h b : ℝ)
    (o ō : Site) (r : ℕ) (z z' : PairSample) : Prop :=
  ∀ e : Bool, ∀ J : Cls,
    ArraysMatchOn (windowHeights t (k ^ 19) (respShift μ k t) o r h b (scaleW μ r t) (-1))
      (fun y => arrival μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e) J
        (primaryField (sampleOf e z)) ((pairSite o ō e).1 - ⌊h * r / (k ^ 19 : ℕ)⌋₊)
        (y + if e then (ō.2 - o.2) * respShift μ k t else 0))
      (fun y => arrival μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e) J
        (primaryField (sampleOf e z')) ((pairSite o ō e).1 - ⌊h * r / (k ^ 19 : ℕ)⌋₊)
        (y + if e then (ō.2 - o.2) * respShift μ k t else 0)) ∧
    ArraysMatchOn (windowHeights t (k ^ 19) (respShift μ k t) o r h b (scaleW μ r t) (-1))
      (fun y => secArrival μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e) J
        (sampleOf e z) ((pairSite o ō e).1 - ⌊h * r / (k ^ 19 : ℕ)⌋₊)
        (y + if e then (ō.2 - o.2) * respShift μ k t else 0))
      (fun y => secArrival μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e) J
        (sampleOf e z') ((pairSite o ō e).1 - ⌊h * r / (k ^ 19 : ℕ)⌋₊)
        (y + if e then (ō.2 - o.2) * respShift μ k t else 0)) ∧
    ArraysMatchOn (windowHeights t (k ^ 19) (respShift μ k t) o r h b (scaleW μ r t) 1)
      (fun y => continuation μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e)
        (primaryField (sampleOf e z)) ((pairSite o ō e).1 + ⌊h * r / (k ^ 19 : ℕ)⌋₊)
        (y + if e then (ō.2 - o.2) * respShift μ k t else 0))
      (fun y => continuation μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e)
        (primaryField (sampleOf e z')) ((pairSite o ō e).1 + ⌊h * r / (k ^ 19 : ℕ)⌋₊)
        (y + if e then (ō.2 - o.2) * respShift μ k t else 0)) ∧
    ArraysMatchOn (windowHeights t (k ^ 19) (respShift μ k t) o r h b (scaleW μ r t) 1)
      (fun y => secContinuation μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e)
        (sampleOf e z) ((pairSite o ō e).1 + ⌊h * r / (k ^ 19 : ℕ)⌋₊)
        (y + if e then (ō.2 - o.2) * respShift μ k t else 0))
      (fun y => secContinuation μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e)
        (sampleOf e z') ((pairSite o ō e).1 + ⌊h * r / (k ^ 19 : ℕ)⌋₊)
        (y + if e then (ō.2 - o.2) * respShift μ k t else 0))

/-- **`K_r`** (pl:5023–5026) for the change `T` at radius `r`: after the change `G_r^0` and `P_r`
hold, and the exterior arrays of each sample are kept. -/
def changeSuccess (F : Measure ℝ≥0) (μ : PtNorm 1) (t : ℝ) (k : ℕ)
    (h₀ B₀ : ℝ) (pr : LayerProblem) (c₁ uStar ε Cε lam Z D h b : ℝ) (B : ℕ) (o ō : Site) (r : ℕ)
    {S : Set (Bool × RCoord)} {CT : ℝ≥0∞}
    (T : LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1) S CT) :
    Set (PairSample × Fresh) :=
  {q | T.toFun q ∈ decisionExterior F (holeRegion μ t k D h o ō r)
      (innerTest μ t k h₀ c₁ uStar ε Cε lam Z D h o ō r) (successTest μ t k h₀ B₀ pr D h b o ō r) ∧
    T.toFun q ∈ guardTest μ t k h₀ c₁ uStar ε Cε lam Z D B o ō r ∧
    ArraysKept μ t k h₀ pr h b o ō r q.1 (T.toFun q)}

/-- **`L_r`** (x:op, pl:5029): `A_r ∩ B_r ∩ P_r ∩ {P_T(K_r) ≥ p_*/2}`. -/
noncomputable def exchangeOpportunity (F : Measure ℝ≥0) (μ : PtNorm 1)
    (t : ℝ) (k : ℕ) (h₀ B₀ : ℝ) (pr : LayerProblem) (c₁ uStar ε Cε lam Z D h b : ℝ) (B : ℕ)
    (pstar : ℝ) (o ō : Site) (r : ℕ) {S : Set (Bool × RCoord)} {CT : ℝ≥0∞}
    (T : LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1) S CT) : Set PairSample :=
  opportunity (innerTest μ t k h₀ c₁ uStar ε Cε lam Z D h o ō r)
    (outerTest μ t k h₀ c₁ uStar ε Cε lam Z D h o ō r)
    (guardTest μ t k h₀ c₁ uStar ε Cε lam Z D B o ō r)
    (changeSuccess F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b B o ō r T) (ENNReal.ofReal pstar)

/-- The weight `Λ_o` of sample `e`'s problem at its site (i:Y), as an `ℝ≥0∞` weight. -/
noncomputable def pairWeight (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ B₀ : ℝ) (pr : LayerProblem)
    (e : Bool) (o : Site) (ω : RSample) : ℝ≥0∞ :=
  ENNReal.ofReal (siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20)
    (pairProblem pr (refProblem μ t (h₀ / 100) k) e) (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) ω o)

/-- The pair measure `𝔪` of x:measure (pl:4928) for the problem `pr`: sites `𝒪` of `pr`,
`𝒪Bar` of the reference problem, weights `Λ_o ΛBar_ō`. -/
noncomputable def exchangeMass (F : Measure ℝ≥0) (μ : PtNorm 1) (t : ℝ)
    (k : ℕ) (h₀ B₀ : ℝ) (pr : LayerProblem) (G : Site → Site → PairSample → ℝ≥0∞) : ℝ≥0∞ :=
  pairMass F (siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m)
    (siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) (respLayers (h₀ / 100) k))
    (pairWeight μ t k h₀ B₀ pr false) (pairWeight μ t k h₀ B₀ pr true) G

open Classical in
/-- **The typical set `𝒰`** (x:typical, pl:5036–5047) at the site pair `(o, ō)`: attainment in both
original samples; at every radius where `E_r` passes both original samples are confined (`conf` of
`J_r` with `f = e`); `E_r` fails at most at a fraction `δ_*` of `𝒟`; and among the radii passing
`E_r`, the hypotheses of y:main (`MatchInput`) fail at most at a fraction `δ_*`. -/
def TypicalAt (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ B₀ : ℝ) (pr : LayerProblem)
    (c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h δstar : ℝ) (o ō : Site) (z : PairSample) :
    Prop :=
  (∀ e : Bool, ∀ J : Cls,
    (∃! W : FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e).m,
      IsLexOptimal μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e) J (sampleOf e z) W)
      ∧
    levelMin μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e) J
      (primaryField (sampleOf e z)) ≠ ⊥ ∧
    levelMin μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e) J
      (primaryField (sampleOf e z)) ≠ ⊤) ∧
  (∀ r ∈ markRadii h₀ k, z ∈ shellTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō r →
    ∀ e : Bool, ShortConfined μ t (k ^ 19) (respShift μ k t)
      (pairProblem pr (refProblem μ t (h₀ / 100) k) e) (lagWindow μ t B₀ (k ^ 20) (k ^ 19))
      (pairSite o ō e)
      ((pairSite o ō e).1 - ⌊h * r / (k ^ 19 : ℕ)⌋₊) ((pairSite o ō e).1 + ⌊h * r / (k ^ 19 : ℕ)⌋₊)
      ((· + if e then (ō.2 - o.2) * respShift μ k t else 0) ''
        windowHeights t (k ^ 19) (respShift μ k t) o r h b (scaleW μ r t) (-1))
      ((· + if e then (ō.2 - o.2) * respShift μ k t else 0) ''
        windowHeights t (k ^ 19) (respShift μ k t) o r h b (scaleW μ r t) 1)
      ((if e then edgeShift (siteShift (k ^ 19) (respShift μ k t) o ō) else Equiv.refl _) ''
        {x | |relHeight t (siteVertex (k ^ 19) (respShift μ k t) o) (edgeMidpoint x)| <
          D / 2 * scaleW μ r t}) (sampleOf e z)) ∧
  (((markRadii h₀ k).filter fun r => z ∉ shellTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō r).card : ℝ) ≤
    δstar * (markRadii h₀ k).card ∧
  (((markRadii h₀ k).filter fun r => z ∈ shellTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō r ∧
      ¬ MatchInput μ t k h₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b r o ō z).card : ℝ) ≤
    δstar * (markRadii h₀ k).card

/-- `Z_{o,ō} = X_o XBar_ō`-exchange difference `X_o YBar_ō − Y_o XBar_ō` (pl:5148). -/
noncomputable def pairZ (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ B₀ : ℝ) (pr : LayerProblem)
    (o ō : Site) (z : PairSample) : ℝ :=
  siteX μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k ^ 19))
      (sampleOf false z) o *
    siteY μ t (k ^ 19) (respShift μ k t) (refProblem μ t (h₀ / 100) k) (sampleOf true z) ō -
  siteY μ t (k ^ 19) (respShift μ k t) pr (sampleOf false z) o *
    siteX μ t (k ^ 19) (respShift μ k t) (k ^ 20) (refProblem μ t (h₀ / 100) k)
      (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) (sampleOf true z) ō
/-- The layers of the four intervals y:four at `r` in both samples: `½ r ≤ |v₁ − o₁| ≤ 2r`
(the support of the input tests of y:main and of the guard, x:protect). -/
noncomputable def annulusRegion (μ : PtNorm 1) (t : ℝ) (k : ℕ) (o ō : Site) (r : ℕ) :
    Set (Bool × RCoord) :=
  pairRegion {c | (1 : ℝ) / 2 * r ≤ |(edgeMidpoint c.2).1 -
        ((siteVertex (k ^ 19) (respShift μ k t) o).1 : ℝ)| ∧
      |(edgeMidpoint c.2).1 - ((siteVertex (k ^ 19) (respShift μ k t) o).1 : ℝ)| ≤ 2 * r}
    (siteShift (k ^ 19) (respShift μ k t) o ō)

/-- The two tests x:safe (pl:5013): `P_r`, and the fresh probability that `P_r` fails after `T`
is at most `p_*/2`. -/
noncomputable def guardSafe (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ c₁ uStar ε Cε lam Z D : ℝ)
    (B : ℕ) (pstar : ℝ) (o ō : Site) (r : ℕ) {S : Set (Bool × RCoord)} {CT : ℝ≥0∞}
    {F : Measure ℝ≥0}
    (T : LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1) S CT) : Set PairSample :=
  guardTest μ t k h₀ c₁ uStar ε Cε lam Z D B o ō r ∩
    {z | freshLaw {u | T.toFun (z, u) ∉ guardTest μ t k h₀ c₁ uStar ε Cε lam Z D B o ō r} ≤
      ENNReal.ofReal pstar / 2}

/-- The vector y:vector `(X_o, X_o^abs, Y_o, Λ_o)` of sample `e` (problem `pr` at `o` for `e =
false`,
the reference problem at `ō` for `e = true`), in physical units. -/
noncomputable def pairVector (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ B₀ : ℝ) (pr : LayerProblem)
    (o ō : Site) (e : Bool) (ω : RSample) : ℝ × ℝ × ℝ × ℝ :=
  (siteX μ t (k ^ 19) (respShift μ k t) (k ^ 20) (pairProblem pr (refProblem μ t (h₀ / 100) k) e)
      (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) ω (pairSite o ō e),
    siteXabs μ t (k ^ 19) (respShift μ k t) (k ^ 20) (pairProblem pr (refProblem μ t (h₀ / 100) k)
    e)
      (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) ω (pairSite o ō e),
    siteY μ t (k ^ 19) (respShift μ k t) (pairProblem pr (refProblem μ t (h₀ / 100) k) e) ω
      (pairSite o ō e),
    siteLambda μ t (k ^ 19) (respShift μ k t) (k ^ 20) (pairProblem pr (refProblem μ t (h₀ / 100) k)
    e)
      (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) ω (pairSite o ō e))

open Classical in
/-- **The typical set `𝒰`** of x:typical (pl:5036–5047) at the site pair `(o, ō)` with `δ_* =
1/200`:
`TypicalAt`, and the tests of y:main (`Test r`) and x:safe each fail at a fraction at most `δ_*`
of `𝒟`. -/
def TypicalSet (F : Measure ℝ≥0) (μ : PtNorm 1) (t : ℝ) (k : ℕ)
    (h₀ B₀ : ℝ) (pr : LayerProblem) (c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h : ℝ) (B : ℕ)
    (pstar : ℝ) (o ō : Site) (Test : ℕ → Set PairSample) {CT : ℝ≥0∞}
    (T : (r : ℕ) → LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1)
      (pairRegion (changeRegion t r (scaleW μ r t) D (siteVertex (k ^ 19) (respShift μ k t) o))
        (siteShift (k ^ 19) (respShift μ k t) o ō)) CT) : Set PairSample :=
  {z | TypicalAt μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ D ξ ξ' b h (1 / 200) o ō z ∧
    (((markRadii h₀ k).filter fun r => z ∉ Test r).card : ℝ) ≤ 1 / 200 * (markRadii h₀ k).card ∧
    (((markRadii h₀ k).filter fun r =>
        z ∉ guardSafe μ t k h₀ c₁ uStar ε Cε lam Z D B pstar o ō r (T r)).card : ℝ) ≤
      1 / 200 * (markRadii h₀ k).card}

/-- The radii `𝒟` in decreasing order. -/
noncomputable def sortedRadii (h₀ : ℝ) (k : ℕ) : List ℕ :=
  (markRadii h₀ k).sort (fun a b => b ≤ a)

/-- The number `J = ⌊|𝒟|/(2B)⌋` of complete blocks of `2B` radii (pl:5133). -/
noncomputable def listLength (h₀ : ℝ) (k B : ℕ) : ℕ := (markRadii h₀ k).card / (2 * B)

/-- The `j`-th radius of the list selected by `s` (pl:5133): entry `blockPick B s j` of decreasing
`𝒟`;
`0` past the end of the list (never used: `j < J`). -/
noncomputable def pickedRadius (h₀ : ℝ) (k B : ℕ) (s : Fin (listLength h₀ k B) → Fin B) (j : ℕ) : ℕ
:=
  if hj : j < listLength h₀ k B then (sortedRadii h₀ k).getD (blockPick B s ⟨j, hj⟩) 0 else 0

end FPPCurvature
