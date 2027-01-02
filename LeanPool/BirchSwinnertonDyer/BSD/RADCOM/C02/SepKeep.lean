/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.SepCat
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Trim.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.Neutral
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
# Separating test in limits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep

open Filter Sheet

universe u

/-- The statement that categorical separation is preserved by strong maps of coherent data. -/
class Keep : Prop where
  strong {W T : Coh} [W.Core] [T.Core] [W.C.Linear ℚ] [T.C.Linear ℚ]
    (F : Coh.Strong W T) {d : ℕ → ℕ} :
    CatSep d W.N → CatSep d T.N

/-- The statement that categorical separation passes through limits followed by trimmed strong maps.
-/
class LimitKeep : Prop where
  limitTrim {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
    {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core]
    {T : Coh} [T.Core] [T.Dense] [T.Trimmed]
    [∀ i, (W i).C.Linear ℚ] [T.C.Linear ℚ]
    (L : Coh.Limit U W V) (F : Coh.Strong T V) [F.Trim] {d : ℕ → ℕ} :
    (∀ᶠ i in U, CatSep d (W i).N) → CatSep d T.N

end OAI.NumberTheory.BSD.RADCOM.Sep
