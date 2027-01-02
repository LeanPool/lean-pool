/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Witt.Box
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Tape.Maps
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.Image
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.BuildEm

/-!
# Model realization and β
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Tape

open OAI.NumberTheory.HeckeWeil AR Ent OAI.NumberTheory.RankCircuits
open Witt hiding shift

variable {M : WeightPlan}

/-- Realization of the positive model in entropy geometry. -/
structure Model (p : Nat.Primes) (G : Geo M.scale) [ProjLaw G] where
  /-- The map sending positions of a digit into the entropy geometry at its register. -/
  send {D : Digit p M} : D.Pos → Em G D.reg
  dist_send {D : Digit p M} (x y : D.Pos) :
    dist (send x) (send y) ^ 2 = PosLat.d2 x y
  len_send {D : Digit p M} (x : D.Pos) : len (send x) = PosLat.len x
  mono {D : Digit p M} : Monotone (send (D := D))
  bot (D : Digit p M) : send (⊥ : D.Pos) = 0
  inf {D : Digit p M} (x y : D.Pos) : send (x ⊓ y) = send x ⊓ send y
  sup {D : Digit p M} (x y : D.Pos) : send (x ⊔ y) = send x ⊔ send y
  shift {D : Digit p M} (x : D.Pos) {t : ℝ} (ht : 0 ≤ t) :
    send (PosLat.shift x t) = shift (send x) t
  prod {D E : Digit p M} (x : D.Pos) (y : E.Pos) :
    send (x.prod y) = send x ⊞ₑ send y
  pull (D : Digit p M) {E : Digit p M} (f : RHom D.reg E.reg) (y : E.Pos) :
    send (Digit.Pos.pull D f y) = pull 0 f.val (send y)

variable {p : Nat.Primes} {G : Geo M.scale} [ProjLaw G]

lemma Model.nonneg (m : Model p G) {D : Digit p M} (x : D.Pos) : 0 ≤ m.send x :=
  (m.bot D).ge.trans (m.mono bot_le)

lemma Model.congr (m : Model p G) {D : Digit p M} {x y : D.Pos}
    (h : PosLat.Same x y) : m.send x = m.send y :=
  (m.mono h.1).antisymm (m.mono h.2)

variable {K : Type} [Field K] [NumberField K]

/-- Local branch kernel on a tape. -/
def Model.beta (m : Model p G) (σ : K →+* Cp p) (d : Dim M) (N : Modulus)
    (B : Box) (t : ℝ) : Em G (label K d N) :=
  let b := B.h * lg p + t / B.nuLo + 1
  Ent.pull 0 (digit K d N p b) (m.send (box σ d b B t))

end OAI.NumberTheory.BSD.RADCOM.Tape
