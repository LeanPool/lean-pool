/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C15.Found
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Compare.Goal
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C15.Stage

/-! # Comparison and support theorems -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Mix

/-- Proposition class: a final system has a threshold rate beyond which twin posts are comparable at
every good prime. -/
class ComparisonThm : Prop where
  comparison {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [W.Coords] [W.TorComplete] [W.Scaled]
    (Ps : GoodSet) [W.RRegular Ps]
    {a : ℕ} (M : Mix T W a) [M.Core] [M.Energy] [M.Transfer] [M.Translates Ps] :
    C15.Final T W Ps a →
    ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ p ∈ Ps, ∀ (c : ℚ) {l h : Post a}, l.Twin h →
      M.Comparable (W.place p) R c l h

/-- Proposition class: comparability and propagation along posts give support for the mixed system.
-/
class SupportThm : Prop where
  support {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [W.Coords] [W.TorComplete] [W.Scaled]
    (Ps : GoodSet) [W.RRegular Ps]
    {a : ℕ} (M : Mix T W a) [M.Core] [M.Energy] [M.Transfer] [M.Translates Ps]
    {v : W.Place} {R : ℝ} {c : ℚ} {f k l h : Post a} :
    C15.Final T W Ps a →
    0 < R → l.Apart h →
    M.Comparable v R c l h →
    M.Propagated v R c f k l h →
    M.SupportedAt f R c

end OAI.NumberTheory.BSD.RADCOM.Mix
