/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Press.Net

/-! # Patterns of local requests -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

/-- Sites `S`, supplies `A` for a stamp transaction. -/
structure Market where
  /-- The finite alphabet of sites of the market. -/
  S : Alphabet
  /-- The finite alphabet of supplies of the market. -/
  A : Alphabet
  /-- The two endpoint sites of each supply, selected by a Boolean. -/
  endpt : A → Bool → S
  /-- The positive rational cost of each supply. -/
  cost : A → ℚ
  pos : ∀ a, 0 < cost a
  size : 2 ≤ Fintype.card S.ty
  connected (x : S) (P : S → Prop) : P x → (∀ a, P (endpt a false) → P (endpt a true)) → ∀ y, P y
  /-- A positive rational parameter `ε` of the market. -/
  ε : ℚ
  εpos : 0 < ε

/-- Market and index sets for a layer. -/
structure Shape where
  /-- The market of sites and supplies underlying the shape. -/
  market : Market
  /-- The alphabet of box bases per old base, that is, of boxes per pack. -/
  R : Alphabet  -- box bases per old base (i.e. boxes per pack)
  /-- The alphabet of new bases per old base. -/
  L : Alphabet  -- new bases per old
  /-- The alphabet of nodes per cell. -/
  C : Alphabet  -- nodes per cell
  /-- The alphabet of cable labels (tags). -/
  T : Alphabet  -- cable labels (tags)

/-- Sites. -/
@[oom_inline] abbrev Shape.S (g : Shape) := g.market.S

/-- Supplies. -/
@[oom_inline] abbrev Shape.A (g : Shape) := g.market.A

/-- Layout at a box: which of the pack's positions is the box taking, and which site gets
each body (old gate) and exit (old cable pin)? -/
structure Layout (g : Shape) (k : ℕ) (D : Type) where
  /-- The Boolean predicate marking which positions of the pack the box takes. -/
  active : Vec k → Bool
  /-- The site assigned to the body (old gate) at each position. -/
  body : Vec k → g.S
  /-- The site assigned to each exit (old cable pin) at each position and port. -/
  exit : Vec k → Port D → g.S

/-- How to route a cable: stay internal to a cell (`none`), or emit (along indicated
direction); also mark with tag. -/
@[oom_inline] abbrev Trace (g : Shape) (D' : Type) := Option D' × g.T

/-- Routing indicated locally at box; for old pins, meaningful at active positions. -/
structure Routes (g : Shape) (k : ℕ) (D D' : Type) where
  /-- The trace routing each old pin, given by position and port. -/
  old : Vec k → Port D → Trace g D'
  /-- The trace routing each supply of the shape. -/
  supply : g.A → Trace g D'

/-- Base for new-lane family of boxes. -/
@[oom_inline] abbrev BoxBase (g : Shape) (B : Type) := B × g.R

/-- Base for new-lane family of cells. -/
@[oom_inline] abbrev CellBase (g : Shape) (B : Type) := B × g.L

/-- House one market transaction. -/
@[oom_inline] abbrev Box (g : Shape) (B Y : Type) := BoxBase g B × Y

/-- New position. -/
@[oom_inline] abbrev Cell (g : Shape) (B Y : Type) := CellBase g B × Y

/-- A regrouping and route plan (one per mode); each cell pulls a fixed family of nodes (box
× site). -/
structure Plan (g : Shape) (k : ℕ) (D D' B Y : Type) where
  /-- The regrouped port graph on cell bases used by this plan. -/
  graph : Frame D' (CellBase g B) Y
  /-- The family of nodes (box base, lane and site) that each cell base pulls. -/
  pull : CellBase g B → g.C → BoxBase g B × Y × g.S
  /-- The routing indicated locally at each box base. -/
  routes : BoxBase g B → Routes g k D D'

/-- Layout partitioning positions among boxes; plans for two modes. -/
structure Pattern (g : Shape) (k : ℕ) (D D' B Y : Type) where
  /-- The layout of each box base. -/
  layout : BoxBase g B → Layout g k D
  /-- The box of the pack that owns each position over each base. -/
  owner : B → Vec k → g.R
  /-- The regrouping and route plan for each of the two modes. -/
  plan : Bool → Plan g k D D' B Y

variable {g : Shape} {k : ℕ} {D D' B Y : Type}

/-- Which node a cell pulls (for a given index). -/
def Plan.pullNode [AddCommGroup Y] (a : Plan g k D D' B Y)
    (z : Cell g B Y × g.C) : Box g B Y × g.S :=
  let t := a.pull z.1.1 z.2
  ((t.1, t.2.1 + z.1.2), t.2.2)

/-- Which box owns a position. -/
def Pattern.box (p : Pattern g k D D' B Y) (z : B × Y × Vec k) : Box g B Y :=
  ((z.1, p.owner z.1 z.2.2), z.2.1)

/-- A cable address. -/
@[oom_inline] abbrev At (g : Shape) (D' B Y : Type) := Cell g B Y × Trace g D'

/-- Where opposite pin would be from here (`t` false here at source). -/
def shift [AddCommGroup Y] (f : Frame D' (CellBase g B) Y) (t : Bool)
    (v : At g D' B Y) : At g D' B Y :=
  (v.2.1.elim v.1 (fun d => f.send (d, t) v.1), v.2)

namespace Pattern

variable (p : Pattern g k D D' B Y) (m : Bool) (host : Box g B Y → g.S → Cell g B Y)

/-- Address of old pin in routing. -/
def oldAt (z : B × Y × Vec k) (d : Port D) : At g D' B Y :=
  (host (p.box z) ((p.layout (p.box z).1).exit z.2.2 d),
   ((p.plan m).routes (p.box z).1).old z.2.2 d)

/-- Address of supply pin in routing. -/
def supplyAt (b : Box g B Y) (a : g.A) (t : Bool) : At g D' B Y :=
  (host b (g.market.endpt a t), ((p.plan m).routes b.1).supply a)

/-- Source addresses for old and supply cables. -/
def srcBoth : ((B × Y × Vec k) × D) ⊕ (Box g B Y × g.A) → At g D' B Y
  | .inl (z, d) => p.oldAt m host z (d, false)
  | .inr (b, a) => p.supplyAt m host b a false

/-- Given `host` assigning nodes to cells: pulls respect hosts; addresses at both cable ends
agree up to shift (`old` for old cables and `supply` for supplies); source address
identifies cable. -/
structure Hosted [AddCommGroup Y] (f : Frame D B (Y × Vec k)) : Prop where
  place (u) : let x := (p.plan m).pullNode u; host x.1 x.2 = u.1
  old (z d) :
    p.oldAt m host (f.send (d, false) z) (d, true) =
      shift (p.plan m).graph false (p.oldAt m host z (d, false))
  supply (b a) :
    p.supplyAt m host b a true = shift (p.plan m).graph false (p.supplyAt m host b a false)
  inject : Function.Injective (p.srcBoth m host)

/-- Layout partitions positions (each active at its owner box only). Both plans arrange a
good frame on cells, a bijective pull of nodes and consistent routing of cables. -/
structure Valid [AddCommGroup Y] (f : Frame D B (Y × Vec k)) : Prop where
  partition (b r i) : (p.layout (b, r)).active i ↔ r = p.owner b i
  graph (m : Bool) : (p.plan m).graph.Good
  bij (m : Bool) : Function.Bijective (p.plan m).pullNode
  hosted (m : Bool) : ∃ h, p.Hosted m h f

end Pattern

end OAI.NumberTheory.HeckeWeil.Flats.Press
