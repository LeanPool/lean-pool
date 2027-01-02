/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Route.Carriage
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Book.Tight
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close

/-!
# Canals between slots

Families of slot pairs that link two positions, with their ratio, depth and rent.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep

open Growth NSA Tally HX HX.Obj Square Square.Curve Meter

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck} {q : Sweep k I}

open scoped Classical in
/-- A family `J` of slot pairs `(s a, t a)` linking `q.s i` to `q.s j` at the prime `p` and exponent
`n`, with disjoint lower ends. -/
structure Canal (q : Sweep k I) (i j : I) where
  /-- The lit prime `p` of the canal. -/
  p : HPrime
  /-- The internal natural exponent `n` of the pairings. -/
  n : ℕˢ
  lit : k.Lit p
  /-- The small index object of the slot pairs. -/
  J : NSA.Obj.{0}
  small : k.g.Small J
  /-- The legal lower slot of each pair, radially below `q.s i`. -/
  s : J → Slot
  /-- The legal upper slot of each pair, radially below `q.s j`. -/
  t : J → Slot
  ls : Legal s
  lt : Legal t
  low (a) : (s a).RadSub (q.s i)
  high (a) : (t a).RadSub (q.s j)
  pair (a) : z.Pairing (s a) (t a) p n
  apart : Pairwise fun a b => (s a).Apart (s b)

namespace Canal
variable {i j : I} (c : q.Canal i j)

open scoped Classical in
/-- The ratio `p ^ n` of the canal. -/
def ratio := c.p.num ^ c.n
open scoped Classical in
theorem pos : 0 < c.ratio := lt_of_lt_of_le zero_lt_one (one_le_num_pow ..)

open scoped Classical in
/-- The depth of the arc from the slot `q.s i` to the slot `q.s j` at the canal's prime. -/
def depth := arcDepth z c.p (q.s i) (q.s j)

open scoped Classical in
theorem bounds : 0 ≤ c.depth ∧ k.g.Mod c.depth :=
  arcDepth_bounds c.lit (q.good i) (q.good j)

open scoped Classical in
theorem entry (a) : k.Arc c.p c.n (q.s i) (q.s j) (c.s a) (c.t a) :=
  ⟨c.pair a,c.lit,c.low a,c.high a,q.good i,q.good j⟩

open scoped Classical in
theorem before {a b} (h : (c.s a).b ≤ (c.s b).a) :
    (c.t a).b ≤ (c.t b).a := by
  rw [(c.pair a).right,(c.pair b).left]
  exact mul_le_mul_of_nonneg_left h c.pos.le

open scoped Classical in
attribute [legal] ls lt
open scoped Classical in
attribute [instance] small
open scoped Classical in
instance : z.G.Small c.J := c.small.mono (by xtrop)

open scoped Classical in
/-- The lens of the `a`-th pair of slots at the canal's prime. -/
abbrev node (a) := z.Lens (c.s a) (c.t a) c.p

open scoped Classical in
@[legal] theorem legal_node : Legal c.node := by unfold node; legal

open scoped Classical in
/-- The carriage at `i` with limits those of `q.s j` divided by the ratio, with the low states of
the entries. -/
def left : q.Carriage i c.p c.node where
  left := (q.s j).a / c.ratio
  right := (q.s j).b / c.ratio
  order := by xtrop only [c.pos]
  lit := c.lit
  state a := (c.entry a).low
  fits a := by
    have h := HB.subset.mp (((c.t a).le_def _).mp (c.high a).le).1
    change (q.s j).a ≤ (c.t a).a ∧ (c.t a).b ≤ (q.s j).b at h
    rw [(c.pair a).left,(c.pair a).right] at h
    exact ⟨(div_le_iff₀' c.pos).mpr h.1,(le_div_iff₀' c.pos).mpr h.2⟩
  span a := (c.s a).lt
  apart := c.apart
  depth := c.depth
  nonneg := c.bounds.1
  matches_depth _ := rfl
  view_ok := by unfold Arc.low; simp only; legal
  l_ok := by change Legal (fun a => (c.s a).a); legal
  r_ok := by change Legal (fun a => (c.s a).b); legal

open scoped Classical in
/-- The carriage at `j` with limits those of `q.s i` multiplied by the ratio, with the high states
of the entries. -/
def right : q.Carriage j c.p c.node where
  left := c.ratio * (q.s i).a
  right := c.ratio * (q.s i).b
  order := by xtrop only [c.pos]
  lit := c.lit
  state a := (c.entry a).high
  fits a := by
    change _ ≤ (c.t a).a ∧ (c.t a).b ≤ _
    rw [(c.pair a).left,(c.pair a).right]
    have h := HB.subset.mp (((c.s a).le_def _).mp (c.low a).le).1
    exact ⟨mul_le_mul_of_nonneg_left h.1 c.pos.le,mul_le_mul_of_nonneg_left h.2 c.pos.le⟩
  span a := (c.t a).lt
  apart := fun _ _ ne => (c.apart ne).imp (fun h => c.before h) (fun h => c.before h)
  depth := c.depth
  nonneg := c.bounds.1
  matches_depth _ := rfl
  view_ok := by unfold Arc.high; simp only; legal
  l_ok := by change Legal (fun a => (c.t a).a); legal
  r_ok := by change Legal (fun a => (c.t a).b); legal

open scoped Classical in
theorem sync (a) : (c.left.state a).feed = (c.right.state a).feed :=
  (c.entry a).sync

variable (u : q.Run) (d : I → q.game.D)
variable (A : q.Template i) (B : q.Template j)

open scoped Classical in
/-- The product of the two weights times the cargo of the left and right carriages at `r`. -/
def value (r) :=
  q.α i * q.α j * Run.cargo A B c.left c.right r

open scoped Classical in
/-- The product of the weights, twice the sum of the radii, and the depth times the sum of the two
losses. -/
def rent :=
  q.α i * q.α j * (2 * (q.r i + q.r j)) *
    (c.depth * u.loss d A + c.depth * u.loss d B)

open scoped Classical in
theorem ship (pd : u.Paid) (ne : q.group i ≠ q.group j)
    {r} (hi : q.r i ≤ r) (hj : q.r j ≤ r) :
    c.value A B r ≤ₐ[k.g.v]
      (q.α i * u.take c.left + q.α j * u.take c.right + c.rent u d A B).val :=
  u.ship d A B c.left c.right (by legal) pd ne c.sync hi hj

end Canal

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep
