/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofRR.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.Calibration.PixelService
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.Cal
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.NeutralTensor
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.NeutralLinear

/-!
# Calibration on profile pixels at matched cones

The starting calibration concerns only a unary matched pair (and identical labels).
Here we transfer it to the cones actually used in translation: the full simultaneous
matching, with offsets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn

open Sheet Cones
open scoped Quaternion

/-- Fixed vertical markers, reference calibration, profiles and test parameters. -/
structure Bank where
  /-- The tower used by the bank. -/
  T : Tower
  [laws : T.Laws]
  [levels : T.Levels]
  /-- The bridge structure on the tower `T`. -/
  [bridge : T.Bridge]
  /-- The coefficient system of the vertical side. -/
  W : Coh
  /-- The coordinate structure on `W`. -/
  [coords : W.Coords]
  [complete : W.TorComplete]
  /-- The good set of primes. -/
  Ps : GoodSet
  [regular : W.RRegular Ps]
  /-- The quaternion group parameter used for phases and profiles. -/
  G : QGroup
  /-- The finite set of vertical markers. -/
  y : Finset ℕ
  /-- The real constant bounding the phase data in `valid`. -/
  K : ℝ
  /-- The vertical phase data of the reference calibration. -/
  v : PhaseV T W Ps G
  /-- The tests for the tower into `W.N`. -/
  Y : Tests T W.N
  good (p) : p ∈ Ps → T.E.Good p
  valid : v.Valid y 1 K
  masks : v.Masks y
  tests : Y.Good
  cal : v.Calibration Y y 1
  /-- The box fixing the test parameters. -/
  B : Box
  /-- The real width parameter of the bank. -/
  w : ℝ
  /-- The lower profile, at most `g`. -/
  f : Profile G
  /-- The upper profile, at most the profile of the box. -/
  g : Profile G
  le : f ≤ g
  le_top : g ≤ B.profile
  /-- The nonnegative real parameter `e` of the bank. -/
  e : ℝ
  /-- The real slope bound, at least `B.nuHi`. -/
  L : ℝ
  nonneg : 0 ≤ e
  slope : B.nuHi ≤ L

attribute [scoped instance] Bank.laws Bank.levels Bank.bridge Bank.coords Bank.complete
    Bank.regular

/-- Phase approximation on the pixel. -/
def Bank.Close (b : Bank) (q : ℍ) (ε : ℝ) : Prop :=
  ∀ z, b.f z < b.g z → ‖z.s - q‖ ≤ ε

/-- A calibration target: a set of slots with a signed, valid pairing and room for it. -/
structure Target (b : Bank) where
  /-- The set of slots of the target. -/
  z : Finset ℕ
  /-- The signed pairing on the dyadic points, valid on the markers and slots. -/
  p : Pairing b.T.E.dyadic
  room : VMark.Room .E b.y z
  valid : p.Valid b.y z
  signed : p.Signed

namespace Target

variable {b : Bank} (x : Target b)

/-- The union of the bank's axes and the target slots. -/
abbrev axes := b.y ∪ x.z
/-- The constant cone event for the pairing. -/
abbrev ev := Event.coneConst x.p.s b.e b.L
/-- The tail domain of the event. -/
abbrev tail := x.ev.tail x.axes b.B x.p
/-- The generating pen of the event slot. -/
abbrev F := (b.v.eventSlot x.z b.B b.w x.p x.ev).gen

/-- The event kernel cuts of the target. -/
abbrev X := b.v.eventKer x.z b.B b.w x.p x.ev
/-- The pre-kernel at the target's box and weight. -/
abbrev pre := b.v.preKer x.z b.B b.w
/-- The prefix cuts for the profile `f`. -/
abbrev l := x.pre b.f
/-- The prefix cuts for the profile `g`. -/
abbrev r := x.pre b.g

/-- The rank `rk X l r` of the target's cone and prefix cuts. -/
abbrev rank := rk x.X x.l x.r
/-- The Gram width of the cone and prefix cuts against the tests. -/
abbrev H := gram x.F b.Y.g x.X x.l x.r
/-- The calibration layer between the prefix cuts `l` and `r`. -/
abbrev layer := Calibration.layer x.F b.Y.g x.l x.r

/-- `i` belongs to the pairing support and is paired with `j`. -/
structure Pair (i j : ℕ) : Prop where
  mem : i ∈ x.p.s
  mate : x.p.j i = j

/-- A width lying in the domain of the axes and legal for the event. -/
structure Spot (a : HMat ℕ) : Prop where
  dp : a.DP x.axes
  legal : x.ev.Legal b.B x.p a

/-- The calibration law at a target: fineness, support, pixel comparison, homogeneity and deficit
bounds. -/
structure Law : Prop where
  fine : x.F.Fine
  supp : x.F.supp = x.axes
  dom : x.F.dom = x.tail
  pixel : Pixel x.F x.X x.l x.r
  homogeneous {a i j} : x.Pair i j → x.Spot a →
    x.rank a = a.diagonal i * (x.H a).diagonal i + a.diagonal j * (x.H a).diagonal j
  bound {a i j q ε} : x.Pair i j → x.Spot a → j % 8 = 0 →
    (∃ t, ∀ g, x.p.tag i g = g + t) →
    b.Close q ε →
    Conservation.deficit (x.H a) i j q ≤ ε ^ 2 * (x.layer a).diagonal j

end Target
end OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn
