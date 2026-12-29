/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.ANG.Realm
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.ANG.Slice

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind

variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {m : ℕ} [NeZero m]

def Colorful {A : Type} (x : E.Ω → A) : Prop :=
  ∃ k, Typed k x

namespace Split

variable {k : Sector ι} {f : Face ι} (s : Split k f)

abbrev kind (m : ℕ) [NeZero m] : Studio.Kind ι :=
  { m := m, l := s.l, r := s.r }

def pad (x : E.Ω → ZMod m) : E.Ω → ZMod m × ZMod m :=
  E.lex.split (s.kind m) x

def L (x : E.Ω → ZMod m) : E.Ω → ZMod m := Prod.fst ∘ s.pad x

def R (x : E.Ω → ZMod m) : E.Ω → ZMod m := Prod.snd ∘ s.pad x

end Split

def trim : List (Face ι) → Sector ι → (E.Ω → ZMod m) → (E.Ω → ZMod m)
  | [], _, x => x
  | f :: t, k, x =>
    match slice k f with
    | .all .. => trim t k x
    | .none .. => 0
    | .split s => trim t s.l (s.L x)

def origin {A : Type} (x : E.Ω → A) : Sector ι := Classical.epsilon (Typed · x)

/-- Projection to a sector. Use on colorful signals.
Compatible with renaming; additive modulo transparency. -/
def proj (k : Sector ι) (x : E.Ω → ZMod m) : E.Ω → ZMod m :=
  trim k.faces.toList (origin x) x

end OAI.NumberTheory.EllipticRank.ANG
