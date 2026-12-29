/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Enlarge.Gray
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Enlarge.Result

public section
namespace OAI.NumberTheory.BSD.RADCOM.Enlarge
open OAI.NumberTheory.HeckeWeil.G C02

class Transfer : Prop where
  extend {F : Frame} [Copies F] [Full F] {S : Signals F}
      {τ : Type} {α : τ → Type} [∀ t, Fintype (α t)] {σ : Type 1} [Nonempty σ]
      {D₀ : ℕ → ℕ} {req : τ → Sep.Request} {r : σ → Meter S τ}
      {pt : ∀ a, Paint (r a).W α}
      (h : Ready D₀ req r pt)
      {k : Fixed r} (hr : k.Raises pt)
      (p : Plant k D₀ req)
      (g : Grove r p.D) (fixed : ∀ L, k.has (g.y L))
      (calibrate : ∀ t, g.apex (twig F p.D t) = p.seed t)
      (s : ∀ a, Gray g a) (recipes : Recipes s) :
    Nonempty (Result D₀ r pt)

end OAI.NumberTheory.BSD.RADCOM.Enlarge
