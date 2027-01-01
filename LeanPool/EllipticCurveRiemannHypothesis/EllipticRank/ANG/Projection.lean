/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.ANG.Realm
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.ANG.Slice

/-! # Projection of signals onto sector halves -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind

variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {m : ℕ} [NeZero m]

/-- The predicate that `x` is `Typed k` for some sector `k`. -/
def Colorful {A : Type} (x : E.Ω → A) : Prop :=
  ∃ k, Typed k x

namespace Split

variable {k : Sector ι} {f : Face ι} (s : Split k f)

/-- The studio kind with modulus `m` and left and right sectors `s.l` and `s.r`. -/
abbrev kind (m : ℕ) [NeZero m] : Studio.Kind ι :=
  { m := m, l := s.l, r := s.r }

/-- The splitting of `x : E.Ω → ZMod m` into a pair of signals via `E.lex.split (s.kind m)`. -/
def pad (x : E.Ω → ZMod m) : E.Ω → ZMod m × ZMod m :=
  E.lex.split (s.kind m) x

/-- The first component of `s.pad x`. -/
def L (x : E.Ω → ZMod m) : E.Ω → ZMod m := Prod.fst ∘ s.pad x

/-- The second component of `s.pad x`. -/
def R (x : E.Ω → ZMod m) : E.Ω → ZMod m := Prod.snd ∘ s.pad x

end Split

/-- The signal obtained by trimming `x` along a list of faces from the sector `k`, passing to the
left half at each split and giving `0` when a face misses. -/
def trim : List (Face ι) → Sector ι → (E.Ω → ZMod m) → (E.Ω → ZMod m)
  | [], _, x => x
  | f :: t, k, x =>
    match slice k f with
    | .all .. => trim t k x
    | .none .. => 0
    | .split s => trim t s.l (s.L x)

/-- A sector for which `x` is typed, chosen by `Classical.epsilon`. -/
def origin {A : Type} (x : E.Ω → A) : Sector ι := Classical.epsilon (Typed · x)

/-- Projection to a sector. Use on colorful signals.
Compatible with renaming; additive modulo transparency. -/
def proj (k : Sector ι) (x : E.Ω → ZMod m) : E.Ω → ZMod m :=
  trim k.faces.toList (origin x) x

end OAI.NumberTheory.EllipticRank.ANG
