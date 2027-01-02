/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.Translation
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.TransferAPI
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Exact.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Book.Defs

/-! # Final stage of the mixed system argument -/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C15

/-- Additional stage hypotheses. -/
structure Final (T : Tower) (W : Coh) [W.Here] (Ps : GoodSet) (a : ℕ) : Prop where
  pos : 0 < a
  sat : W.IsoSat W.place
  book : W.Bookable
  scalars : Nonempty (W.Linear ℂ)
  good {p} : p ∈ Ps → T.E.Good p
  good_aux {p} : p ∈ Ps → Curve.aux.Good p

/-- Proposition class: a final mixed system yields rational points with no nontrivial integral
relation. -/
class Stage : Prop where
  points {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
      {W : Coh} [W.Coords] [W.TorComplete] [W.Scaled]
      (Ps : GoodSet) [W.RRegular Ps]
      {a : ℕ} (M : Mix T W a) [M.Core] [M.Energy] [M.Transfer] [M.Translates Ps] :
    Final T W Ps a →
      ∃ P : Fin a → T.E.Point ℚ, ∀ v : Fin a → ℤ, (∑ i, v i • P i) = 0 → v = 0

end OAI.NumberTheory.BSD.RADCOM.C15
