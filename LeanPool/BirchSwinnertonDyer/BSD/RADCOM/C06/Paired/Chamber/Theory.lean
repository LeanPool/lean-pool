/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Paired.Chamber.Reading
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.Neutral
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.NarrowLinear
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.FreeUl

/-! # Chamber theory -/

namespace OAI.NumberTheory.BSD.RADCOM.Paired

open SF

/-- Asymptotics of chamber readings. -/
public class StageTheory : Prop where
  stage {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} {P : GoodSet}
    [W.Coords] [W.Dense] [W.Trimmed] [W.Monster] [W.TorComplete] [W.Scaled]
    [W.RRegular P] {h : Color} {v : VMark T h W P} {p : Finset Pos} {K : ℝ}
    {U : Ultrafilter ℕ} [FreeUl U] {k : ℕ → Chamber} :
    Session v p K → Chamber.Shrinks U k →
      Series (fun i => (k i).readings v p) U ∧
      ∃ F : Pen T W.N, Displays (fun i => (k i).readings v p) U F

/-- The inert-prime estimate. Here all horizontal marks have color M,
the auxiliary curve. -/
public class AntiTheory : Prop where
  test {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} {P : GoodSet}
    [W.Coords] [W.Dense] [W.Trimmed] [W.Monster] [W.TorComplete] [W.Scaled]
    [W.RRegular P] {v : VMark T .M W P} {p : Finset Pos} {K : ℝ}
    {k k' : Chamber} {q : Nat.Primes}
    (σ : Pin p) {A : HMat ℕ} :
    Session v p K → k.Good → k'.Good →
    k.Double k' q → q ∈ P → q.val % 4 = 3 →
    Sound (k.readings v p) → Sound (k'.readings v p) →
    Fit σ.rest A → Anti (k.readings v p) (k'.readings v p) σ A

end OAI.NumberTheory.BSD.RADCOM.Paired
