/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.C.Build.Base
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.C.Support.Task
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.C.Tasks
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.Focus
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Specialization

/-!
# Crossing test context and vertical interface

A pin is a vertical system set up to test one axis: all other widths
frozen.
We separate out a single-box interaction ("port") supplied by
calibration. It is phrased without any crossings.

The `VerticalTheory` then links two horizontal rails via a shuttle,
using a witness for the two-box phase condition.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Braid

open Sheet

section
/-- The data of a crossing setup: tests, a constant, a prime, a duration and an event. -/
structure Setup (T : Tower) (W : Coh) [W.Coords] (P : GoodSet) where
  /-- The tests of the crossing setup. -/
  Y : Tests T W.N
  /-- The real constant `K` of the setup. -/
  K : ℝ
  /-- The prime of the setup. -/
  p : Nat.Primes
  /-- The real duration `d` of the setup. -/
  d : ℝ
  /-- The event at the place given by the prime `p`. -/
  ω : (W.place p).Ev

variable {T : Tower} {W : Coh} [W.Coords] {P : GoodSet}

namespace Setup
variable (Γ : Setup T W P)

/-- The calibration input holds, the prime lies in `P` and the duration is positive. -/
structure Valid : Prop extends PhaseV.CalibrationInput P Γ.Y Γ.K where
  mem : Γ.p ∈ P
  pos : 0 < Γ.d

/-- A valid setup that also has a motor. -/
structure Run : Prop extends Γ.Valid where
  motor : Motor Γ.d Γ.ω Γ.Y.c

theorem Valid.good_p {Γ : Setup T W P} (h : Γ.Valid) : T.E.Good Γ.p :=
  h.primes .E Γ.p h.mem

/-- The place of the setup's prime. -/
abbrev place : W.Place := W.place Γ.p

section
variable [W.RRegular P]

/-- A pin: a finite axis set, a marker phase, a distinguished axis `y`, a frozen width `D` and a
weight `w`. -/
structure Pin (_Γ : Setup T W P) where
  /-- The finite axis set of the pin. -/
  S : Finset ℕ
  /-- The marker phase of the pin. -/
  v : PhaseV T W P ⊤
  /-- The distinguished axis of the pin. -/
  y : ℕ
  /-- The frozen width of the pin. -/
  D : HMat ℕ
  /-- The real weight of the pin. -/
  w : ℝ

namespace Pin
variable {Γ} (s : Γ.Pin)

/-- A pin over a running setup with valid axes, `y` among them, a prepared marker and fixed positive
other widths. -/
structure Valid [T.CoreBridge] : Prop extends Γ.Run where
  axes : PhaseV.Axes s.S
  memY : s.y ∈ s.S
  prep : s.v.Prepared s.S Γ.K Γ.Y
  fixed : s.D.DP (s.S.erase s.y)

/-- The vertical pencil of the pin reduced at the place and sliced along the axis `y` at width `D`.
-/
def vertPen (B : Box) : Pen T W.C :=
  ((s.v.vertical B s.w).red Γ.place Γ.d).slice {s.y} s.D

/-- The cable obtained from the pin's vertical pencil. -/
def cable (B : Box) : Cable T W.C :=
  Cable.fromPen {s.y} (s.vertPen B)

/-- The width matrix with `c` on the pin axis added to the frozen width `D`. -/
def width (c : Widths) : HMat ℕ :=
  diag {s.y} c + s.D

/-- The marker phase of the pin at width `s.width c`. -/
abbrev phase (c : Widths) : PhaseRF W P ⊤ := s.v.phase (s.width c)

/-- Also the cable object on the positive grid. -/
abbrev obj (B : Box) (c : Widths) : W.C.Ob :=
  Γ.place.red Γ.d ((s.phase c).fam.S B s.w)

/-- The specialized vertical packet of label `g` on the pin axis at box `B`. -/
def pkt (B : Box) (g : T.E.dyadic) (c : Widths) : W.C.Cut :=
  (s.phase c).fam.specPacket Γ.p Γ.d (s.v.q.axes (s.width c) s.y) B s.w g 1

/-- The projection of the pin's object onto the packet `s.pkt B g c`. -/
abbrev proj (B : Box) (g : T.E.dyadic) (c : Widths) : W.C.Arr :=
  (s.obj B c).proj (s.pkt B g c)

/-- The localization arrow of the pin's phase for the mask `m`. -/
abbrev loc (B : Box) (m : Mask) (c : Widths) : W.C.Arr :=
  (s.phase c).loc Γ.p Γ.d B s.w (Z.s ⁻¹' m)

/-- At some positive width the pin's phase has a witness for the pair of states `a`, `b` on the box.
-/
def Lit (B : Box) (a b : Z ⊤) : Prop :=
  ∃ c, Above 0 c ∧ (s.phase c).Witness Γ.ω Γ.d B s.w a b

end Pin
end

/-- High packet label maps to low packet label by Frobenius,
on some zone in focus. -/
structure Adjacent (lo hi : T.E.dyadic → T.E.dyadic) : Prop where
  injective : Function.Injective lo
  sector (j) : ∃ S : Zone Γ.p, Γ.ω.focus ∈ S ∧ S.Sends 1 (hi j) (lo j)

section
variable [T.CoreBridge] [W.RRegular P]

/-- The line object on the axis `z` at the setup's place and duration. -/
abbrev horiz (z : ℕ) := line T W Γ.p Γ.d z

/-- The projection of the horizontal line onto its packet of label `g`. -/
abbrev hproj (z : ℕ) (g : T.E.dyadic) (c : Widths) : W.C.Arr :=
  ((Γ.horiz z).obj c).proj (hPkt T W Γ.p Γ.d z g c)

/-- For every valid pin and suitable `z` there are, at all large widths, valid ports on every mask
with small cost. -/
structure HasPorts : Prop where
  offer {s : Γ.Pin} (hs : s.Valid) (B : Box) {z : ℕ} (hz : z % 8 = 0) :
    ∀ᶠ b : ℚ in Filter.atTop, ∃ f : Mask → Port T W.C,
      (∀ m, MeasurableSet m → (f m).Valid Γ.place Γ.d b {s.y,z} (s.cable B * Γ.horiz z)) ∧
      SmallCost f Γ.ω Γ.Y.c b {s.y,z} s.y z ∧
      ∀ {c}, Above b c → ∀ {m}, MeasurableSet m → ∀ g,
        ((f m).q c).ker ≤ ((s.proj B g c ⊚ s.loc B m c) * Γ.hproj z g c).ker

/-- Every lit pair of states on a valid pin yields a valid, visible shuttle linked to the two
horizontal rails. -/
structure HasShuttle : Prop where
  get {s : Γ.Pin} (hs : s.Valid) {B : Box} {a b : Z ⊤} (hw : s.Lit B a b)
      {lo hi} (ha : Γ.Adjacent lo hi)
      {x z : ℕ} (hx : x % 8 = 0) (hz : z % 8 = 0)
      {L H : Rail T W.C T.E.dyadic}
      (hl : L.Horizontal Γ.d Γ.ω x lo) (hh : H.Horizontal Γ.d Γ.ω z hi) :
    ∃ S : Shuttle T W.C T.E.dyadic,
      S.Valid Γ.d Γ.ω s.y ∧ S.Visible Γ.ω s.y a.s b.s ∧
      Linked Γ.d Γ.ω Γ.Y.c s.y x S L Prod.fst ∧
      Linked Γ.d Γ.ω Γ.Y.c s.y z S H Prod.snd

end
end Setup
end

/-- The property that every crossing setup has ports. -/
class PriceTheory : Prop where
  setup {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [W.Coords] [W.TorComplete] [W.Scaled]
    {P : GoodSet} [W.RRegular P] (Γ : Setup T W P) :
    Γ.HasPorts

/-- The property that setups with ports have shuttles. -/
class VerticalTheory : Prop where
  setup {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [W.Coords] [W.TorComplete] [W.Scaled]
    {P : GoodSet} [W.RRegular P] (Γ : Setup T W P) :
    Γ.HasPorts → Γ.HasShuttle

/-- The property that every valid setup can be run. -/
class MotorTheory : Prop where
  setup {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [W.Coords] [W.TorComplete] [W.Scaled]
    {P : GoodSet} [W.RRegular P] (Γ : Setup T W P) :
    Γ.Valid → Γ.Run

end OAI.NumberTheory.BSD.RADCOM.Braid
