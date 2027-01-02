/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Compare.Foil
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Market.Price
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Market.Gets
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Dusk.Axes
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Dusk.Branch
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Dusk.Down.Trees
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Dusk.ExtendAPI

/-!
# Tags on packets for angular comparison

The local observation consequences supplied with each packet:
complete availability outside the wedge, branch tests available
everywhere on the band.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum
open OAI.NumberTheory.RankCircuits Momentum Dusk NumberField Filter

variable {p : Nat.Primes} {F : Type} [Field F] [NumberField F] {Ω Ω' : Type}

/-- Dusk ledger availability attached to one entry `f`.

`cone`: outside this cone all digit tests are available.
`band`: here or outside `cone`, all order-`m` branch tests are available. -/
structure Paid (D : Deck) (σ : F →+* Cp p) (m : ℕ) (cone band : Set Fan.Base)
    (x : Clock → Ledger D.S p Ω) (f : Ω → 𝓞 F) : Prop where
  axes (k : ℕ) {h} (i : Licit h)
    (a : ∀ᵐ q ∂Λ Fan.Base, 0 < h q → q ∉ cone) :
    Gets horizon x (axes D.frm p 0 f k h)
  branch {h} (i : Licit h)
    (a : ∀ᵐ q ∂Λ Fan.Base, 0 < h q → q ∈ cone → q ∈ band) :
    Gets horizon x (branch D.frm σ 0 f m h)

namespace Paid
variable {D : Deck} {σ : F →+* Cp p} {m : ℕ} {cone band : Set Fan.Base}
  {x y : Clock → Ledger D.S p Ω} {f : Ω → 𝓞 F}

lemma more (h : Paid D σ m cone band x f)
    (g : ∀ᶠ j in horizon, ∃ z, y j = x j + z) :
    Paid D σ m cone band y f where
  axes k _ i a := (h.axes k i a).more g
  branch i a := (h.branch i a).more g

variable [IsGalois ℚ F]
variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

lemma pre (h : Paid D σ m cone band x f) (g : Ω' → Ω) :
    Paid D σ m cone band (fun j => pre g (x j)) (f ∘ g) where
  axes k _ i a := (pre_axes D.frm p g 0 f k i) ▸ (h.axes k i a).pre g
  branch i a := ((branchLaw D.frm σ).pre g 0 f m i) ▸ (h.branch i a).pre g

end Paid
end OAI.NumberTheory.BSD.RADCOM.Rostrum
