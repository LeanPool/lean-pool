/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Graph.Has
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Window.RevStage
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Casting.Power
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.Prim

/-! # Goal statement for casting graphs -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Graph

open OAI.NumberTheory.HeckeWeil.G

/-- Incoming graph data presented over arbitrary places. Each named
finite absolute value can calibrate where active. -/
class CastGoal : Prop where
  get {F : NF} {P : Type} {ν : P → ℝ} {v : P → F → ℝ} {active}
      {S : Stage ν} (h : S.Refined) (graphs : Has F v active S)
      {W : Coh} [W.Strict] [W.G.Linear ℚ] (q : P → W.Place)
      (wt : ∀ a, (q a).weight = ν a)
      (supply : C03.Casting.Supply (S.rev h.windows) (fun a => (q a).shift)) :
    ∃ π : W.Prim F, ∀ a (_ha : active a) (p : Nat.Primes) (w : Abs (some p)),
      (∀ x : F, w.abs x = v a x) → π.ScaleReads w (q a)

end OAI.NumberTheory.BSD.RADCOM.Graph
