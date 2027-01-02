/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Paired.Anti.Clash
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Paired.Chamber.Expand
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.Walls
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.Match
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Specialization

/-!
# Setting up a player in a chamber

Notation for the proof of `AntiTheory`.

* `Seat` picks the pair and spectator diagonals. Normalized widths.
* `Leg` also picks the chamber and phase (including the Gaussian
  action with sign). Physical widths.
* Player in this leg:
  - Vertical pen over a tail `lane`, horizontal bundle at fixed width.
  - Its cut is the two-active-pair event kernel plus the wall image.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Paired

open SF
open scoped Quaternion

/-- Active pair and spectator diagonals. -/
structure Seat (p : Finset Pos) where
  /-- The ordered pair of active positions under test. -/
  pin : Pin p
  /-- The width matrix `y` of the seat. -/
  y : HMat ℕ
  /-- The width matrix `z` of the seat. -/
  z : HMat ℕ

variable {p : Finset Pos}

namespace Seat
variable (s : Seat p)

/-- The vertical width matrix: `a` times the identity on the `y` axes of the pair, plus the seat
matrix `s.y`. -/
def Y (a : ℚ) : HMat ℕ :=
  a • HMat.diagId (yAxes s.pin.pair) + s.y

/-- The horizontal width matrix: `b` times the identity on the `z` axes of the pair, plus the seat
matrix `s.z`. -/
def Z (b : ℚ) : HMat ℕ :=
  b • HMat.diagId (zAxes s.pin.pair) + s.z

/-- The vertical width at parameter `101`. -/
abbrev first := s.Y 101
/-- The vertical width at parameter `wide`. -/
abbrev last := s.Y wide

/-- The first vertical width advanced by `copies` steps of the direction `s.pin.vy (-qi)`. -/
def middle := s.first + (copies : ℚ) • s.pin.vy (-qi)

/-- The horizontal width at `100` reduced by three steps of the direction `s.pin.vz q`. -/
def short (q : ℍ) := s.Z 100 - (3 : ℚ) • s.pin.vz q

/-- The quaternion row with entry `1` at axis `pin.y.a` and `q` at axis `pin.x.a`. -/
def row (q : ℍ) : QRow ℕ :=
  QMat.unitRow s.pin.y.a + QMat.scalar q * QMat.unitRow s.pin.x.a

/-- The `volume` of the matrix `s.y + s.z` with respect to the remaining positions of the seat. -/
def vol := volume s.pin.rest (s.y + s.z)

/-- The difference of `f` at `u + s.Z 100` and at `u + s.short q`. -/
def bill (q : ℍ) (f : HMat ℕ → ℝ) (u) :=
  f (u + s.Z 100) - f (u + s.short q)

/-- The mixed derivative of `f` in direction `q` at the width `s.last + s.Z 100`. -/
def signal (q : ℍ) (f : HMat ℕ → ℝ) :=
  s.pin.mixed q f (s.last + s.Z 100)

/-- The matrices `y` and `z` of the seat are split over the remaining positions, and every position
of `p` has source color `M`. -/
structure OK : Prop where
  split : Split s.pin.rest s.y s.z
  color {x} : x ∈ p → x.src = .M

end Seat

/-- The type of dyadic torsion points of the auxiliary curve, used as sites. -/
abbrev Site := Curve.aux.dyadic

/-- `mate` is the negative of the chosen Gaussian rotation. -/
structure Gaussian (s : Seat p) (E : Curve) (q : ℍ) (mate : Site → Site) : Prop where
  sign : q = -qi ∨ q = qi
  perm : Function.Bijective mate
  wall (g : ℕ → Site) :
    E.Matches .M (zAxes s.pin.pair) (s.row q)
      ((g s.pin.y.a - mate (g s.pin.x.a) : Site).val)
      (fun i => (g i).val)

variable {T : Tower} {W : Coh} [W.Coords]
  {P : GoodSet} [W.RRegular P]

/-- A player setup: a seat on `p`, a chamber, a quaternion phase `q` and a mate involving sites. -/
structure Leg (v : VMark T .M W P) (p : Finset Pos) (m : Matchup T W Site) where
  /-- The seat of pair and spectator widths. -/
  seat : Seat p
  /-- The chamber fixing the physical width scales. -/
  k : Chamber
  /-- The quaternion phase. -/
  q : ℍ
  /-- The map sending each site to its mate. -/
  mate : Site → Site

namespace Leg

variable {v : VMark T .M W P} {m : Matchup T W Site} (L : Leg v p m)

/-- Base of the vertical lane. -/
def base := L.k.s • (1/2 : ℚ) • L.seat.first

/-- Vertical lane above half the first width. -/
def lane : Set (HMat ℕ) :=
  {u | (u - L.base).PD (yAxes p)}

/-- Horizontal target and shortened widths. -/
def target := L.k.c • L.seat.Z 100

/-- The short horizontal width of the seat for phase `L.q`, scaled by `L.k.c`. -/
def short := L.k.c • L.seat.short L.q

/-- The vertical rank: box mass times `L.k.s ^ p.card` times the `y` volume of the seat. -/
def yRank : ℝ :=
  L.k.B.mass * (L.k.s : ℝ)^p.card * volY L.seat.pin.rest L.seat.y

/-- The horizontal rank: `L.k.c ^ p.card` times the `z` volume of the seat times `100^2`. -/
def zRank : ℝ :=
  (L.k.c : ℝ)^p.card * volZ L.seat.pin.rest L.seat.z * 100^2

/-- Vertical pen in lane. -/
def vertical : Pen T W.C := (v.vertical L.k.B 1).over L.lane

/-- The vertical pen reduced at the place of `m.p` with duration `m.d`. -/
def vert : Pen T W.C := L.vertical.red (W.place m.p) m.d

/-- The reduced horizontal bundle at width `c`. -/
def axisH (_L : Leg v p m) (c : HMat ℕ) : W.C.Ob :=
  (W.place m.p).red m.d (W.horiz T.E c)

/-- Arena pen at horizontal width c. -/
def split (c : HMat ℕ) := L.vert.tensR (L.axisH c)

/-- The arrow by which the wall element of step `3 * L.k.c` acts from the short width toward the
target. -/
def stroke : W.C.Arr :=
  W.actAt T.E m.p m.d L.short L.target
    (LitMult.wall T.E .M (L.seat.row L.q) 0 (3 * L.k.c))

/-- The identity of the vertical object at `u` tensored with the horizontal stroke. -/
def wall (u) := (L.vert.obj u).id * L.stroke

/-- The family of vertical packet cuts on axis `i` at width `u`, indexed by sites and a real
parameter. -/
def vPacket (u : HMat ℕ) (i : ℕ) : Site → ℝ → W.C.Cut :=
  (v.q.rf u).specPacket m.p m.d (v.q.axes u i) L.k.B 1

/-- The family of horizontal packet cuts on axis `i` at the target width. -/
def hPacket (i : ℕ) : Site → ℝ → W.C.Cut :=
  W.hdyAt T.E .M m.p m.d L.target i

/-- The gaze formed by the two vertical packets at the pair positions, with the mate map and scale
`L.k.s`. -/
def vGaze (u : HMat ℕ) : Gaze W.C Site :=
  ⟨L.vPacket u L.seat.pin.x.b, L.vPacket u L.seat.pin.y.b, L.mate, L.k.s⟩

/-- The gaze formed by the two horizontal packets at the pair positions, with the mate map and scale
`L.k.c`. -/
def hGaze : Gaze W.C Site :=
  ⟨L.hPacket L.seat.pin.x.a, L.hPacket L.seat.pin.y.a, L.mate, L.k.c⟩

variable [T.CoreBridge]

/-- The real function of widths obtained by pairing the chamber readings along the seat pin. -/
def reading : HMat ℕ → ℝ := (L.k.readings v p).pair L.seat.pin

/-- The chamber event for the chosen pair of positions. -/
def event := L.k.event L.seat.pin.pair

/-- The event slot of `v` for the `z` axes, the box `L.k.B`, the pairing of `p` and the event. -/
def slot := v.eventSlot (zAxes p) L.k.B 1 (pairing p) L.event

/-- The event kernel of `v` for the same data as `slot`. -/
def generic := v.eventKer (zAxes p) L.k.B 1 (pairing p) L.event

/-- The slot reduced at the place of `m.p` with duration `m.d`. -/
def slotRed := L.slot.red (W.place m.p) m.d

/-- The specialization of the generic event kernel through the slot at the place of `m.p`. -/
def kernel := L.slot.spec (W.place m.p) m.d L.generic

/-- Event kernel, sliced at horizontal width c. -/
def cut (c u : HMat ℕ) := L.kernel (u + c)

/-- Canonical player in this leg. -/
def player : Player m where
  vert := L.vertical
  horiz := W.horiz T.E L.target
  up := L.vGaze m.finish
  across := L.hGaze
  cut u := L.cut L.target u ⊔ (L.wall u).im

/-- The standing hypotheses on a setup: a good chamber and seat, a Gaussian mate, a prime in `P`,
and the prescribed matchup widths. -/
structure Ready (K : ℝ) : Prop where
  ses : Session v p K
  seat : L.seat.OK
  k : L.k.Good
  gauss : Gaussian L.seat T.E L.q L.mate
  prime : m.p ∈ P
  pos : 0 < m.d
  mid : m.mid = L.k.s • L.seat.middle
  finish : m.finish = L.k.s • L.seat.last

end Leg
end OAI.NumberTheory.BSD.RADCOM.Paired
