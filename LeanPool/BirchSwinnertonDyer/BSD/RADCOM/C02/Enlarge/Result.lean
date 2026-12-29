/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Enlarge.Ready
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Enlarge.Exhibit
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.RoomSep
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Window.Defs

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.Enlarge
open OAI.NumberTheory.HeckeWeil.G C02

variable {F : Frame} [Copies F] {S : Signals F}
  {τ : Type} {α : τ → Type} {σ : Type 1}

structure Result (D₀ : ℕ → ℕ) (r : σ → Meter S τ) (pt : ∀ a, Paint (r a).W α) where
  D : τ → Slots
  T : Signals (Exp.frame F D)
  rooms : σ → Room T
  expand : Expansion r rooms
  center (a) : TrivialCenter (rooms a).W
  windows (a) : (rooms a).W.Windows
  clear : Clear rooms
  sep : RoomSep D₀ rooms
  compares (Δ : (σ → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) :
    TestDiff Δ → ComparesBoxes r pt Δ c → Compares rooms Δ c

class EnlargeAPI : Prop where
  enlarge {F : Frame} [Copies F] [Full F] {S : Signals F}
    {τ : Type} {α : τ → Type} [∀ t, Fintype (α t)] {σ : Type 1} [Nonempty σ]
    {D₀ : ℕ → ℕ} {req : τ → Sep.Request} {r : σ → Meter S τ}
    {pt : ∀ a, Paint (r a).W α} :
    Ready D₀ req r pt → Nonempty (Result D₀ r pt)

end OAI.NumberTheory.BSD.RADCOM.Enlarge
