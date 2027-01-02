/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Move
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Estimate

/-!
# The vertical-horizontal pair

Inputs for the forcing argument. These abbreviate the situation at
one vertical box; the horizontal bundle is the unary literal in the
application.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal

open OAI.NumberTheory.HeckeWeil.AR Sheet

/-- Horizontal bundle with packet kernels. -/
structure Wing (W : Coh) (E : Curve) where
  /-- The ambient object of the horizontal bundle. -/
  amb : W.C.Ob
  /-- The packet kernel cuts indexed by a point and a real parameter. -/
  pkt : E.Point KB → ℝ → W.G.Cut

variable {W : Coh} [W.Zonal] {E : Curve}

namespace Wing
variable (H : Wing W E)

/-- The generic-fibre object of the horizontal ambient object. -/
abbrev gen := W.η.ob H.amb

/-- The specialization at depth `z` of the cut `X` of the horizontal ambient object at the place
`p`. -/
abbrev spec (p : Nat.Primes) (z : ℝ) (X : W.G.Cut) := (W.place p).spec z H.amb X

/-- The reduction at depth `z` of the horizontal ambient object at the place `p`. -/
abbrev red (p : Nat.Primes) (z : ℝ) := (W.place p).red z H.amb

/-- Hypotheses on the horizontal packets of width `c`: a bundle of rank `c` with regular antitone
packets, size and lightness bounds, and contact. -/
structure Laws (c : ℝ) : Prop where
  pos : 0 < c
  bundle : W.Bundle H.amb
  rank : H.gen.rk = c
  reg (P z) : W.Reg H.amb (H.pkt P z)
  anti (P) : Antitone (H.pkt P)
  size (P z) : H.gen.codim (H.pkt P z) ≤ max z 0
  light (m : Move E) {e : ℝ} : 0 < e → e < c →
    Light H.amb c m (fun n => H.pkt (m.point n) e)
  contact {p} : E.Good p → ∀ {F : NF} (s : Sector F (some p)) {P Q l δ e D},
    P ∈ E.rational F → Q ∈ E.rational F → 0 < l → E.contact s.lift (P-Q) = l →
    0 < δ → 0 < e → D = δ * l →
    W.part s.zone (H.red p D) (H.spec p D (H.pkt Q (e+δ))) ≤ H.spec p D (H.pkt P e)
  interpolate {p} : E.Good p →
    ∀ {F : NF} (s : Sector F (some p)) {k : ℕ} {R} {P : Fin k → E.Point KB} {l z d e D : ℝ} {X},
    R ∈ E.rational F → (∀ i, P i ∈ E.rational F) → 0 < l →
    Cloud R P s.lift l → 0 < z → z < d → d < k * e → 0 < e → D = d * l →
    X ≤ (H.red p D).full → (∀ i, X ≤ H.spec p D (H.pkt (P i) e)) →
    W.part s.zone (H.red p D) X ≤
      (W.place p).power ((d-z)*l) (H.red p D) ⊔ H.spec p D (H.pkt R z)

end Wing

/-- Pair of bundles for the diagonal argument. -/
structure Duo (W : Coh) [W.Zonal] (E : Curve) where
  /-- The good set of primes for the pair. -/
  Ps : GoodSet
  /-- The box of the diagonal argument. -/
  B : Box
  /-- The real parameter `a` at which the laws and lightness are required. -/
  a : ℝ
  /-- The real constant `c` of the pair. -/
  c : ℝ
  /-- The vertical bundle, with prefix and packet kernels. -/
  V : Kite W E
  /-- The horizontal bundle with packet kernels. -/
  H : Wing W E
  v : V.Laws Ps B a
  light : V.Light B a
  h : H.Laws c

namespace Duo
variable (D : Duo W E)

/-- The product of the vertical and horizontal ambient objects. -/
abbrev amb := D.V.amb * D.H.amb
/-- The generic-fibre object of the product ambient object. -/
abbrev gen := W.η.ob D.amb

/-- The product cut of a vertical cut `X` and a horizontal cut `Y`. -/
abbrev cross (X Y : W.G.Cut) := D.V.gen.qprod X D.H.gen Y

/-- The product of the vertical age cut at `u` with the full horizontal cut. -/
def flag (u : ℝ) := D.V.age u * D.H.gen.full
/-- The product cut of the vertical packet at depth `y` and the horizontal packet at depth `z`, both
at `P`. -/
def dual (P : E.Point KB) (y z : ℝ) := D.cross (D.V.pkt P y) (D.H.pkt P z)

/-- The product of the vertical join of age `u` and packet at depth `y` with the horizontal packet
at depth `z`. -/
def rect (u : ℝ) (P : E.Point KB) (y z : ℝ) :=
  D.cross (D.V.age u ⊔ D.V.pkt P y) (D.H.pkt P z)

/-- The length `D.B.nuHi * D.a + D.c`. -/
abbrev L := D.B.nuHi * D.a + D.c
/-- The closed interval `[0, D.B.h]`. -/
abbrev region := Set.Icc 0 D.B.h

/-- The `Forcing` property of the flag and the dual packet cuts at dyadic points. -/
def Forces : Prop :=
  Forcing D.B D.a D.c D.flag (fun i : E.dyadic => D.dual i.val)

/-- The diagonal bound `DiagBound` for the product flag and the rectangle cuts at dyadic points. -/
def Result : Prop :=
  DiagBound D.B D.a D.c (fun _ => True) len D.gen.full D.flag
    (fun u (i : E.dyadic) => D.rect u i.val)

end Duo

/-- Every vertical-horizontal pair satisfies the forcing property. -/
class ForceTheory : Prop where
  forces {W : Coh} [W.Zonal] {E : Curve} (D : Duo W E) : D.Forces

/-- Every pair uniform on a box of positive height satisfies the diagonal bound. -/
class DuoTheory : Prop where
  result {W : Coh} [W.Zonal] {E : Curve} (D : Duo W E) :
    D.V.Uniform D.B → 0 < D.B.h → D.Result

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
