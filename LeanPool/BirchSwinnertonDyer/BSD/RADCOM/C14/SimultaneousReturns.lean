/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C15.Stage
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.Restore
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Returns

/-! # Simultaneous returns theorem -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Mix

/-- Proposition class: under the stated hypotheses simultaneous returns exist at a rate `R > C` for
posts on each lane. -/
class ReturnsThm : Prop where
  simultaneous {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [W.Coords] [W.TorComplete] [W.Scaled]
    {Ps : GoodSet} [W.RRegular Ps]
    {a : ℕ} (M : Mix T W a)
    [M.Core] [M.Energy] [M.Transfer] [M.Translates Ps] [M.Restores]
    (cfg : C15.Final T W Ps a)
    {p : Nat.Primes} (hp : p ∈ Ps) (C : ℝ)
    (post : Fin a → Post a) (dir : ∀ i, (post i).lane.1 = i) :
    ∃ R > C, ∃ c : Fin a → ℤ, ∀ i,
      C * R < (c i : ℝ)^2 ∧ M.Returns (W.place p) R (c i) (post i)

end OAI.NumberTheory.BSD.RADCOM.Mix
