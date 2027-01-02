/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Dynamo.Sight
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Freeze.Aboard
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SPD.HChamber
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Freeze.Boarding
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Freeze.Money
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Flags.UI
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Leaf.Normal
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tunnel.Stand

/-! # Cruises over panoramas -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square Tunnel Dynamo Crystal.Deck

/-- A cruise on `z`: a course, a history and a time. -/
structure Cruise (z : Archive) where
  /-- The course of the cruise. -/
  C : Course z
  /-- The history of the cruise. -/
  h : Hist
  /-- The real time of the cruise. -/
  t : ℝˢ

/-- The type of panels over the ports of `z.E`. -/
abbrev Pano (z : Archive) := HPanel (Port z.E)
/-- The type of chambers over the ports of `z.E`. -/
abbrev Pano3 (z : Archive) := HChamber (Port z.E)

namespace Cruise
variable {z : Archive} (R : Cruise z) {s : Slot}

/-- The retirement of the cruise's history. -/
abbrev k := R.h.retire

/-- A cruise is valid for the bay `a` when its history is OK, `a` has the duet, its time is at most
`2 * W^3`, and it is ready. -/
structure Valid (a : Bay) : Prop where
  ok : R.h.OK
  has : a.Has R.h R.C.duet
  time : |R.t| ≤ 2 * W^3
  ready : Ready z.E R.t R.C.gamma

/-- The pair of clocks `R.t + p.a` and `R.t + p.b`. -/
def clocks (p : Pano z) : Clocks :=
  ipair (R.t + p.a) (R.t + p.b)

theorem clocks_a (p : Pano z) : ifst (R.clocks p) = R.t + p.a := by simp [clocks]
theorem clocks_b (p : Pano z) : isnd (R.clocks p) = R.t + p.b := by simp [clocks]

theorem Valid.center {R : Cruise z} {a} (h : R.Valid a) {p : Pano z} (n : NS p) :
    Center (R.clocks p) := by
  rw [Center,clocks_a,clocks_b]
  trop only [h.time,n.pan_a.bounded,n.pan_b.bounded]

/-- Acceptable sail. -/
def Accepts (p : Pano z) (v : Move) : Prop :=
  NS p ∧ Aboard R.k p.c v

/-- The chamber `x` has sailed `v`: it is nonstandard and aboard `v` at the cruise's retirement. -/
def Sailed (x : Pano3 z) (v : Move) : Prop :=
  NS x ∧ Aboard R.k x.panel.c v

/-- The move obtained by plying at the cruise's retirement from `p.c`. -/
def tack (p : Pano z) : Move := ply R.k p.c

theorem accepts {p : Pano z} (n : NS p) : R.Accepts p (R.tack p) :=
  ⟨n,aboard_ply n.pan_c⟩

theorem sailed {x : Pano3 z} (n : NS x) : R.Sailed x (R.tack x.panel) :=
  ⟨n,aboard_ply n.ch_panel.pan_c⟩

/-- The standard panel `⟨-1, 1, 1⟩` on the ports of `z.E`. -/
def polar (z : Archive) : Pano z := std (⟨-1,1,1⟩ : Panel (Port z.E))

variable [z.Ukulele] [z.Printer]

/-- The point of `z.Z` obtained as the twin of the cruise's history, duet and clocks. -/
def pair (p : Pano z) : z.Z.Pt :=
  z.harp.twin z.seed R.h R.C.duet (R.clocks p)

/-- The motion of the pair of `p` by the tack of `p`. -/
def bow (p : Pano z) : z.Z.Pt :=
  z.motion (R.tack p) (R.pair p)

/-- The point of the pool obtained by looking through the low slot `l` at the chamber `x` and move
`v`. -/
def look (l : Low s) (x : Pano3 z) (v : Move) : (z.Pool s).Pt :=
  z.look l (std true) R.h R.C.duet (R.clocks x.panel) x.theta v

/-- The geometric properties of the cruise: looks are isometric to chambers and midpoints are
preserved up to monetary precision. -/
structure Geometry : Prop where
  /-- Chamber isometry, through any remote Low slot. -/
  looks {s : Slot} (l : Low s) {x v y w} :
    R.Sailed x v → R.Sailed y w →
    ((R.look l x v).d (R.look l y w)).val =ₐ[2] hdist x y
  /-- Midpoint through monetary precision. -/
  half {s : Slot} (l : Low s) {x v y w b u} :
    R.Sailed x v → R.Sailed y w → R.Sailed b u →
    x.chord y (1/2) = b →
    Close ((R.look l x v).seg (R.look l y w) (1/2)) (R.look l b u)
  /-- UI in Sharp at unsheared canonical sails. -/
  ui {p q} : NS p → NS q → (R.bow p).UI (R.bow q)
  /-- Anti in Sharp, just one raw pair (no sailing). -/
  anti (x : ℝ) :
    (R.pair 0).tail (R.pair (polar _)) (topS.ofReal x) =ₐ[2]
      topS.ofReal (Normal.tail (Real.sqrt 2) x)

theorem Valid.node {R : Cruise z} {a} (h : R.Valid a) {p : Pano z} (n : NS p) :
    z.Node (.all R.k) (R.pair p) :=
  (z.harp.fired_activate_all z.seed h.ok ((centered_both _ _).mpr (h.center n))).output

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Cruise
