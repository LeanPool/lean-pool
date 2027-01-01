/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Wind.Chart
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Momentum.Defs
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Shape
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.ACT.Cert

/-! # Good tints, spots and prisms -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

open scoped Classical in
/-- Common laser profile. `q` is slack, `h` bin width, `δ` y-share,
`w` weight of X in bin selection (`w = 0` means the rigid variant). -/
structure Tint where
  /-- The real slack parameter `q`. -/
  q : ℝ
  /-- The real bin width parameter `h`. -/
  h : ℝ
  /-- The real `y`-share parameter `δ`. -/
  δ : ℝ
  /-- The weight of `X` in bin selection, where zero gives the rigid variant. -/
  w : ℝ

open scoped Classical in
/-- The proposition that a tint `T` has `0 < h ≤ q`, `0 < δ ≤ q`, `q ≤ 1/10^6`, `0 ≤ w`, and `δ ≤ q
* h` when `w = 0`. -/
structure Tint.Good (T : Tint) : Prop where
  h_pos : 0 < T.h
  h_le : T.h ≤ T.q
  δ_pos : 0 < T.δ
  δ_le : T.δ ≤ T.q
  q_le : T.q ≤ 1 / 10^6
  w_nonneg : 0 ≤ T.w
  rig : T.w = 0 → T.δ ≤ T.q * T.h

open scoped Classical in
/-- Momentum window, group tag and two-level scores. -/
structure Spot (ι γ : Type) where
  /-- The set of momenta forming the window of the spot. -/
  D : Set (Mom ι)
  /-- The group tag in `γ` of the spot. -/
  tag : γ
  /-- The first-level real score function on momenta. -/
  s : Mom ι → ℝ
  /-- The second-level real score function on momenta. -/
  t : Mom ι → ℝ

open OAI.NumberTheory.RankCircuits.Momentum OAI.NumberTheory.RankCircuits.Spectrum

open scoped Classical in
/-- The proposition that a spot has compact region `X.D`, a cell as the preimage of its interior,
and continuous functions `X.s` and `X.t`. -/
structure Spot.Good {γ : Type} (X : Spot ι γ) : Prop where
  compact : IsCompact X.D
  cell : IsCell (mom ι ⁻¹' interior X.D)
  cs : Continuous X.s
  ct : Continuous X.t

open scoped Classical in
/-- The predicate that `ENNReal.ofReal r` is less than the measure `Λ` of the preimage under `mom ι`
of the interior of the region of `X`. -/
def Spot.Offers {γ : Type} (X : Spot ι γ) (r : ℝ) : Prop :=
  ENNReal.ofReal r < Λ (Space ι) (mom ι ⁻¹' interior X.D)

open scoped Classical in
/-- Single rectangular component of a score degeneration, before binning.
`χ` for binning (see `Trace`). -/
structure Facet (G : Grouping A) where
  /-- The chunk giving the matrix product shape of the facet. -/
  c : Chunk
  /-- The real number attached to each slot of the chunk. -/
  r : c.Slot → ℝ
  /-- The face `χ` used for binning. -/
  χ : Face ι
  /-- The spot tagged by a group in `G.X` for each column and lane. -/
  x : c.Col → c.Lane → Spot ι G.X
  /-- The spot tagged by a group in `G.Y` for each row and column. -/
  y : c.Row → c.Col → Spot ι G.Y
  /-- The spot tagged by a group in `G.Z` for each row and lane. -/
  z : c.Row → c.Lane → Spot ι G.Z

namespace Facet

variable (G : Grouping A)

open scoped Classical in
/-- The proposition that an `X` spot is good and offers `r`, covers its tag, lies in the shell `|p
none - 1| ≤ 2 * T.q`, and satisfies aiming and rigidity conditions. -/
structure GoodX (T : Tint) (χ : Face ι) (r : ℝ) (X : Spot ι G.X) : Prop extends X.Good where
  money : X.Offers r
  cover : ∀ p ∈ X.D, G.CoverX X.tag p
  shell : ∀ p ∈ X.D, |p none - 1| ≤ 2*T.q
  aim : 0 < T.w → ∀ p ∈ X.D, |χ p - T.w| ≤ T.w * T.h/2
  rig : T.w = 0 → ∀ p ∈ X.D, |p none - 1| ≤ T.h/2

open scoped Classical in
/-- The proposition that a `Y` spot is good and offers `r`, covers its tag, lies in the shell `|p
none - T.δ| ≤ T.q * T.δ`, and satisfies `|χ p - 1| ≤ T.h / 2`. -/
structure GoodY (T : Tint) (χ : Face ι) (r : ℝ) (Y : Spot ι G.Y) : Prop extends Y.Good where
  money : Y.Offers r
  cover : ∀ p ∈ Y.D, G.CoverY Y.tag p
  shell : ∀ p ∈ Y.D, |p none - T.δ| ≤ T.q*T.δ
  aim : ∀ p ∈ Y.D, |χ p - 1| ≤ T.h/2

open scoped Classical in
/-- The proposition that a `Z` spot is good, has region in the interior of the cover set of its tag,
lies in the shell `|p none - 1| ≤ 2 * T.q`, and satisfies a rigidity bound. -/
structure GoodZ (T : Tint) (Z : Spot ι G.Z) : Prop extends Z.Good where
  cover : Z.D ⊆ interior {p | G.CoverZ Z.tag p}
  shell : ∀ p ∈ Z.D, |p none - 1| ≤ 2*T.q
  rig : T.w = 0 → ∀ p ∈ Z.D, |p none - (1+T.δ)| ≤ T.h/2

variable {G} (F : Facet G)

open scoped Classical in
/-- In particular all matching sums land, with scores adding. -/
structure Good (T : Tint) : Prop where
  wet : F.c.Wet F.r T.q
  gx : ∀ i j, GoodX G T F.χ (F.r (F.c.x i j)) (F.x i j)
  gy : ∀ r i, GoodY G T F.χ (F.r (F.c.y r i)) (F.y r i)
  gz : ∀ r j, GoodZ G T (F.z r j)
  edge : ∀ r i j, G.E (F.x i j).tag (F.y r i).tag (F.z r j).tag
  exact_match : ∀ r i j, ∀ p ∈ (F.x i j).D, ∀ q ∈ (F.y r i).D,
    p+q ∈ (F.z r j).D ∧
    (F.x i j).s p + (F.y r i).s q = (F.z r j).s (p+q) ∧
    (F.x i j).t p + (F.y r i).t q = (F.z r j).t (p+q)

open scoped Classical in
/-- The real number `∑ i, ∑ j, F.r (F.c.x i j)`. -/
def fuel : ℝ := ∑ i, ∑ j, F.r (F.c.x i j)

end Facet

open scoped Classical in
/-- Assembly for `Light` (see `Prism.Valid`). -/
structure Prism (A : Problem ι) where
  /-- The grouping of the problem `A` used by the prism. -/
  G : Grouping A
  /-- The common laser profile of the prism. -/
  T : Tint
  /-- The finite type indexing the facets. -/
  K : Type
  [finite : Finite K]
  /-- The facet over the grouping `G` for each index in `K`. -/
  F : K → Facet G

open scoped Classical in
attribute [instance] Prism.finite

open scoped Classical in
/-- Across facets: compatibility of the `χ`, and strict lex score gap on
off-match sums (even at window boundaries). Claim may use nearly `log 2 / h`
(anticipating bin count) times total X rates. -/
structure Prism.Valid (P : Prism A) (claim : ℝ) : Prop where
  tint : P.T.Good
  range : A.Range ((1-P.T.q)*P.T.δ) ((1+P.T.q)*P.T.δ)
  grouping : P.G.Valid
  facet : ∀ k, (P.F k).Good P.T
  chi : ∀ a b c i j r i' r' j',
    P.G.E ((P.F a).x i j).tag ((P.F b).y r i').tag ((P.F c).z r' j').tag →
    (P.F a).χ = (P.F c).χ ∧ (P.F b).χ = (P.F c).χ
  select : ∀ a b c i j r i' r' j',
    let X := (P.F a).x i j
    let Y := (P.F b).y r i'
    let Z := (P.F c).z r' j'
    P.G.E X.tag Y.tag Z.tag →
    ∀ p ∈ X.D, ∀ q ∈ Y.D, p + q ∈ Z.D →
      X.s p + Y.s q ≤ Z.s (p+q) →
      X.s p + Y.s q = Z.s (p+q) ∧
       (X.t p + Y.t q ≤ Z.t (p+q) →
         a = c ∧ b = c ∧ HEq i i' ∧ HEq r r' ∧ HEq j j')
  payoff : claim * P.T.h ≤
    (1 - 1000*P.T.q) * Real.log 2 * ∑ᶠ k, (P.F k).fuel

open scoped Classical in
/-- The statement that some prism `P` of the problem `A` is valid for the claim `claim`. -/
def Light (A : Problem ι) (claim : ℝ) := ∃ P : Prism A, P.Valid claim

end OAI.NumberTheory.EllipticRank.Apex
