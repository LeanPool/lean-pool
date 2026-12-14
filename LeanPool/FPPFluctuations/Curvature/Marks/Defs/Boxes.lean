/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Channel
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Fresh
public import Mathlib.Data.Nat.Pairing

/-! Candidate boxes, the original-weight tests and the rule for gluing changes along curves. -/

@[expose] public section

namespace FPPCurvature

open CurvatureVariance FPPLattice
open scoped NNReal

/-- The cut index of division `j` when the channel `i₀ ≤ ι < i₀ + ℓ` is cut into `K` short intervals
(v:small, pl:4453; all divisions are at cuts when `K ∣ ℓ`). -/
def shortCut (i₀ : ℤ) (ℓ K j : ℕ) : ℤ := i₀ + ((j * (ℓ / K) : ℕ) : ℤ)

/-- The length `s = αr/K` of a short interval, in columns. -/
def shortLen (L ℓ K : ℕ) : ℕ := ℓ / K * L

/-- The first column of the middle quarter of short interval `j`. -/
def boxLo (L : ℕ) (i₀ : ℤ) (ℓ K j : ℕ) : ℤ :=
  shortCut i₀ ℓ K j * L + ((3 * shortLen L ℓ K / 8 : ℕ) : ℤ)

/-- The last column of the middle quarter of short interval `j`. -/
def boxHi (L : ℕ) (i₀ : ℤ) (ℓ K j : ℕ) : ℤ :=
  shortCut i₀ ℓ K j * L + ((5 * shortLen L ℓ K / 8 : ℕ) : ℤ)

/-- The physical transverse offset `P(v − x₀)` from the given point `x₀ = (i₀L, y₀)`. -/
def chanOffset (t : ℝ) (L : ℕ) (i₀ y₀ : ℤ) (v : Vertex 1) : ℝ :=
  lineOffset t 0 (v - cutSite L i₀ y₀)

/-- The box of the candidate `(j, g)` (pl:4462–4466): the middle quarter of short interval `j`,
within physical transverse distance `R = D₁ w` of the grid line `P = g ⌊w⌋`. -/
def candidateBox (t : ℝ) (L : ℕ) (i₀ y₀ : ℤ) (ℓ K j : ℕ) (g : ℤ) (w R : ℝ) : Set (Vertex 1) :=
  {v | boxLo L i₀ ℓ K j ≤ v.1 ∧ v.1 ≤ boxHi L i₀ ℓ K j ∧
    |chanOffset t L i₀ y₀ v - g * ⌊w⌋| ≤ R}

/-- The rounded site of the grid line `P = g ⌊w⌋` on column `col` (the rounded central sites on the
faces of a box, pl:4483). -/
noncomputable def gridSite (t : ℝ) (L : ℕ) (i₀ y₀ : ℤ) (g : ℤ) (w : ℝ) (col : ℤ) : Vertex 1 :=
  vtx col (y₀ + round (t * ((col - i₀ * L : ℤ) : ℝ) + g * ⌊w⌋))

/-- The strength event of a box (pl:4483–4485): a layered crossing of the box, using only box
edges, between the rounded central sites of its two faces, of reduced cost at most `−h`
(the source's `h = H_i Q_s`). A decreasing event determined by the box edges. -/
def strengthEvent (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₀ y₀ : ℤ) (ℓ K j : ℕ) (g : ℤ) (w R h : ℝ) :
    Set (Config 1) :=
  {ω | ∃ p : (latticeGraph 1).Walk (gridSite t L i₀ y₀ g w (boxLo L i₀ ℓ K j))
        (gridSite t L i₀ y₀ g w (boxHi L i₀ ℓ K j)),
      IsLayeredWalk L (shortCut i₀ ℓ K j) (shortCut i₀ ℓ K (j + 1)) p ∧
      (∀ d ∈ p.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈
        edgesWithin L (candidateBox t L i₀ y₀ ℓ K j g w R)) ∧
      reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ -h}

/-- (v:boxlow) for one box (pl:4490–4492): every layered walk of short interval `j` between two box
sites (excursions outside the box allowed) has reduced cost at least `−B`, `B = B_i Q_s`. -/
def BoxLow (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₀ y₀ : ℤ) (ℓ K j : ℕ) (g : ℤ) (w R B : ℝ)
    (ω : Config 1) : Prop :=
  ∀ z ∈ candidateBox t L i₀ y₀ ℓ K j g w R, ∀ z' ∈ candidateBox t L i₀ y₀ ℓ K j g w R,
    ∀ p : (latticeGraph 1).Walk z z',
      IsLayeredWalk L (shortCut i₀ ℓ K j) (shortCut i₀ ℓ K (j + 1)) p →
      -B ≤ reducedCost μ t (deriv (slopeCost μ) t) ω p

/-- The grid indices of the candidates of one short interval: grid lines `P = g⌊w⌋` with
`|g⌊w⌋| ≤ (D + 1/2) W` (O_D(K) candidates, pl:4463). -/
noncomputable def candGrid (w W D : ℝ) : Finset ℤ :=
  (Finset.Icc (-⌈(D + 1) * W⌉) ⌈(D + 1) * W⌉).filter fun g => |(g : ℝ) * ⌊w⌋| ≤ (D + 1 / 2) * W

/-- All candidates `(j, g, i)`: short interval `j < K`, grid line `g`, strength `i` (`0` = strength
1,
`1` = strength 2) (pl:4499: "all O_D(K²) candidate changes"). -/
noncomputable def channelCands (K : ℕ) (w W D : ℝ) : Finset (ℕ × ℤ × Fin 2) :=
  Finset.range K ×ˢ candGrid w W D ×ˢ (Finset.univ : Finset (Fin 2))

/-- The original-weight tests of v:sec (pl:4469–4480) in one environment, with polylog factor `PK`,
lower constant `c₁`, box radius `R = D₁ w`, short units `Qs = Q_s`, `w = W_s`, and the function
`Qm m = Q_{ms}`. -/
def ChannelOldTests (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₀ : ℤ) (ℓ : ℕ) (y₀ : ℤ) (K : ℕ)
    (D c₁ PK w R Qs : ℝ) (Qm : ℕ → ℝ) (W : ℝ) (ω : Config 1) : Prop :=
  -- item 1: connections from anchors near each candidate line to every box site and on
  (∀ j < K, ∀ g ∈ candGrid w W D, ∀ z ∈ candidateBox t L i₀ y₀ ℓ K j g w R,
    (∀ a : ℤ, |chanOffset t L i₀ y₀ (vtx (shortCut i₀ ℓ K j * L) a) - g * ⌊w⌋| ≤ (2 * D + 3) * w →
      ∃ p : (latticeGraph 1).Walk (vtx (shortCut i₀ ℓ K j * L) a) z,
        IsLayeredWalk L (shortCut i₀ ℓ K j) (shortCut i₀ ℓ K (j + 1)) p ∧
        (∀ v ∈ p.support, |chanOffset t L i₀ y₀ v - g * ⌊w⌋| ≤ PK * w) ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ PK * Qs) ∧
    (∀ b : ℤ,
      |chanOffset t L i₀ y₀ (vtx (shortCut i₀ ℓ K (j + 1) * L) b) - g * ⌊w⌋| ≤ (2 * D + 3) * w →
      ∃ p : (latticeGraph 1).Walk z (vtx (shortCut i₀ ℓ K (j + 1) * L) b),
        IsLayeredWalk L (shortCut i₀ ℓ K j) (shortCut i₀ ℓ K (j + 1)) p ∧
        (∀ v ∈ p.support, |chanOffset t L i₀ y₀ v - g * ⌊w⌋| ≤ PK * w) ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ PK * Qs)) ∧
  -- item 2 (v:old): segments within `m` successive short intervals with an endpoint in `|y| ≤ D+1`
  (∀ m j₀ : ℕ, 1 ≤ m → j₀ + m ≤ K → ∀ (u v : Vertex 1) (p : (latticeGraph 1).Walk u v),
    IsLayeredWalk L (shortCut i₀ ℓ K j₀) (shortCut i₀ ℓ K (j₀ + m)) p →
    (|chanOffset t L i₀ y₀ u| ≤ (D + 1) * W ∨ |chanOffset t L i₀ y₀ v| ≤ (D + 1) * W) →
    c₁ * |lineOffset t 0 (v - u)| / Qm m - PK * Qm m ≤
      reducedCost μ t (deriv (slopeCost μ) t) ω p)

/-- The field after a choice `A` of candidates: on the changeable edges of the box of `c ∈ A` the
weights of the singly changed field `ω' c`, elsewhere the input `ω` (pl:4499–4501: "product
conditioning on the chosen events", each candidate with its own fresh randomness). -/
noncomputable def gluedField (t : ℝ) (L : ℕ) (i₀ y₀ : ℤ) (ℓ K : ℕ) (w R : ℝ)
    (ω : Config 1) (ω' : ℕ × ℤ × Fin 2 → Config 1) (A : Finset (ℕ × ℤ × Fin 2)) : Config 1 := by
  classical
  exact fun e =>
    if h : ∃ c ∈ A, e ∈ edgesWithin L (candidateBox t L i₀ y₀ ℓ K c.1 c.2.1 w R) then
      ω' h.choose e
    else ω e

/-- The grid line nearest the curve `f` at the midpoint of short interval `j` (pl:4462). -/
noncomputable def nearestGrid (α : ℝ) (K j : ℕ) (f : ℝ → ℝ) (w W : ℝ) : ℤ :=
  round (f ((2 * j + 1) * α / (2 * K)) * W / ⌊w⌋)

/-- The tube-restricted minimum `U_j` (pl:4503–4505): the infimum of scaled-free reduced costs of
layered walks from the first anchor of curve `f` to its anchor at division `j`, all of whose sites
satisfy `|y − f(a)| ≤ δ₀/10` (`⊤` if there is none). -/
noncomputable def tubeMin (μ : PtNorm 1) (t r α δ₀ : ℝ) (L : ℕ) (i₀ : ℤ) (ℓ : ℕ) (y₀ : ℤ)
    (K j : ℕ) (f : ℝ → ℝ) (ω : Config 1) : EReal :=
  ⨅ (p : (latticeGraph 1).Walk (channelAnchor μ t r L i₀ y₀ 0 (f 0))
      (channelAnchor μ t r L i₀ y₀ (j * α / K) (f (j * α / K))))
    (_ : IsLayeredWalk L i₀ (shortCut i₀ ℓ K j) p ∧
      ∀ v ∈ p.support, |channelHeight μ t r L i₀ y₀ v - f (channelTime L r i₀ v)| ≤ δ₀ / 10),
    ((reducedCost μ t (deriv (slopeCost μ) t) ω p : ℝ) : EReal)

/-- The candidates chosen along one curve for the first `j` short intervals, given the strengths. -/
noncomputable def curveChoice (α : ℝ) (K : ℕ) (f : ℝ → ℝ) (w W : ℝ) (str : List (Fin 2)) :
    Finset (ℕ × ℤ × Fin 2) :=
  ((List.finRange str.length).map fun j : Fin str.length => ((j : ℕ), nearestGrid α K (j : ℕ) f w W,
  str.get j)).toFinset

/-- The strength rule (pl:4524–4527) along one curve with target slope `σ = (−S + b) Q`:
strengths for the first `j` intervals, chosen recursively: strength 1 (`0`) for interval `j` iff
`U_j ≤ σ j / K` in the field changed in the earlier intervals. -/
noncomputable def strengthRule (μ : PtNorm 1) (t r α δ₀ : ℝ) (L : ℕ) (i₀ : ℤ) (ℓ : ℕ) (y₀ : ℤ)
    (K : ℕ) (f : ℝ → ℝ) (w R W σ : ℝ) (ω : Config 1) (ω' : ℕ × ℤ × Fin 2 → Config 1) :
    ℕ → List (Fin 2)
  | 0 => []
  | j + 1 =>
    let prev := strengthRule μ t r α δ₀ L i₀ ℓ y₀ K f w R W σ ω ω' j
    prev ++ [if tubeMin μ t r α δ₀ L i₀ ℓ y₀ K j f
        (gluedField t L i₀ y₀ ℓ K w R ω ω' (curveChoice α K f w W prev)) ≤
        ((σ * j / K : ℝ) : EReal) then 0 else 1]

/-- A choice of candidates in the list of v:sec (pl:4500): candidates with pairwise disjoint
changeable edge sets and at most two per short interval. -/
def IsChannelChoice (t : ℝ) (L : ℕ) (i₀ y₀ : ℤ) (ℓ K : ℕ) (w R W D : ℝ)
    (A : Finset (ℕ × ℤ × Fin 2)) : Prop :=
  A ⊆ channelCands K w W D ∧
    (A : Set (ℕ × ℤ × Fin 2)).PairwiseDisjoint
      (fun c => edgesWithin L (candidateBox t L i₀ y₀ ℓ K c.1 c.2.1 w R)) ∧
    ∀ j : ℕ, (A.filter fun c => c.1 = j).card ≤ 2

/-- The hypotheses "tests and joint success" of pl:4503 for one environment: the old tests, and for
every candidate the singly changed field `ω' c` is below `ω`, equal to it off the box edges, in the
strength event of its strength and satisfies (v:boxlow) for its strength. -/
def ChannelSuccess (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₀ : ℤ) (ℓ : ℕ) (y₀ : ℤ) (K : ℕ)
    (D c₁ PK w R Qs W H₁ B₁ B₂ : ℝ) (Qm : ℕ → ℝ) (ω : Config 1)
    (ω' : ℕ × ℤ × Fin 2 → Config 1) : Prop :=
  ChannelOldTests μ t L i₀ ℓ y₀ K D c₁ PK w R Qs Qm W ω ∧
  ∀ c ∈ channelCands K w W D,
    ω' c ≤ ω ∧
    (∀ e ∉ edgesWithin L (candidateBox t L i₀ y₀ ℓ K c.1 c.2.1 w R), ω' c e = ω e) ∧
    ω' c ∈ strengthEvent μ t L i₀ y₀ ℓ K c.1 c.2.1 w R ((if c.2.2 = 0 then H₁ else 20 * B₁) * Qs) ∧
    BoxLow μ t L i₀ y₀ ℓ K c.1 c.2.1 w R ((if c.2.2 = 0 then B₁ else B₂) * Qs) (ω' c)

/-- The choice made by the strength rule for all curves of the data (pl:4524–4527): for each curve
`l`, the candidates nearest the curve with the strengths of the rule at target `(−S + b_l) Q`. -/
noncomputable def channelChoice (μ : PtNorm 1) (t r α δ₀ : ℝ) (L : ℕ) (i₀ : ℤ) (ℓ : ℕ) (y₀ : ℤ)
    (K : ℕ) (w R W S : ℝ) {c : ℕ} (f : Fin c → ℝ → ℝ) (b : Fin c → ℝ) (ω : Config 1)
    (ω' : ℕ × ℤ × Fin 2 → Config 1) : Finset (ℕ × ℤ × Fin 2) :=
  Finset.univ.biUnion fun l => curveChoice α K (f l) w W
    (strengthRule μ t r α δ₀ L i₀ ℓ y₀ K (f l) w R W ((-S + b l) * scaleR μ r t) ω ω' K)

/-- CM-GLUE: candidate changes with disjoint supports, each reading only its own set, glued with
fresh slices `u (Nat.pair c n)`, form one local change of density the product of densities. -/
def freshSlice (c : ℕ) (u : Fresh) : Fresh := fun n => u (Nat.pair c n)

end FPPCurvature
