/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.Coords
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.Neutral
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Book.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.SepCat
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Lift.Receiver
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Lift.SectorData

/-! # Literature readiness -/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Lift
open OAI.NumberTheory.HeckeWeil.AR
open scoped ENNReal

/-- Properties of the systems produced at the receiver and outer limit stages. -/
structure LitReady (D₀ : ℕ → ℕ) (W : Coh) [W.Coords] : Prop where
  dense : W.Dense
  trimmed : W.Trimmed
  torComplete : W.TorComplete
  formComplete : W.FormComplete
  scaled : W.Scaled
  bookable : W.Bookable
  sep : Sep.CatSep D₀ W.N

namespace Receiver

variable {W : Coh} [W.Zonal] {L : Type*} [RankLat L] {h : L → ℝ≥0∞}
variable (R : Receiver W h)

/-- The pair intersection data at a sector are computed by projected co-intersections. -/
def MatchesPart {p : Nat.Primes} {F : NF} (s : Sector F (some p))
    (δ : ℝ → L → L → ℝ) : Prop :=
  let v := W.place (some p)
  ∀ ⦃t : ℝ⦄ ⦃x y⦄, 0 < t → h x ≠ ⊤ → h y ≠ ⊤ →
  δ t x y = t * total L -
    W.charge (W.part s.zone (v.red t R.obj)
      (v.spec t R.obj (R.cut x) ⊔ v.spec t R.obj (R.cut y))) / s.weight

/-- Compatible with sector data. -/
def InTune (δ : SectorData L) : Prop :=
  ∀ p F s, R.MatchesPart s (δ p F s)

end Receiver

end OAI.NumberTheory.BSD.RADCOM.C04.Lift
