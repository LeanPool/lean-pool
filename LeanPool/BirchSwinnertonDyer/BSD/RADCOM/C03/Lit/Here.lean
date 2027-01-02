/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Loc.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Core
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.Sector

/-!
# Here systems: arithmetic systems viewed only through places

`W : Coh`, `[W.Here]`: includes Core. `W.place r` for all rational
places including infinity, weight one, extended.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

/-- A core coherent structure with an extended place of weight one at every rational place, pairwise
coprime. -/
class Here (W : Coh) extends W.Core where
  /-- The chosen place of `W` for each rational place. -/
  places : RP → W.Place
  weight (r) : (places r).weight = 1
  extended (r) : (places r).Extended
  coprime {r q} : r ≠ q → (places r).Coprime (places q)

variable (W : Coh) [W.Here]

/-- The place of `W` at the rational place `r`. -/
abbrev place (r : RP) : W.Place := Here.places r

@[simp] lemma place_weight (r) : (W.place r).weight = 1 := Here.weight _
lemma extended (r) : (W.place r).Extended := Here.extended _
lemma coprime {r q} (h : r ≠ q) : (W.place r).Coprime (W.place q) :=
  Here.coprime h

namespace Map

variable {W} {V : Coh} [V.Here]

/-- The map specializes the places at every rational place. -/
class Here (F : W.Map V) : Prop where
  places (r) : F.SpecPlaces (W.place r) (V.place r)

lemma place (F : W.Map V) [F.Here] (r) :
    F.SpecPlaces (W.place r) (V.place r) :=
  Here.places _

end Map
end OAI.NumberTheory.BSD.RADCOM.Coh
