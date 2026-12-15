/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.AntiSelfDual.DiracBlock
public import LeanPool.ExoticFourSphere.Yamabe.Index.SymbolData

/-!
# Index: Round Symbol
-/

namespace ExoticFourSphere

open scoped Yamabe.NormedInstances

@[expose] public noncomputable section

namespace Yamabe.Index
open Manifolds Monopole

/-- Real scalar adjoint augmented anti-self-dual symbol. -/
@[implicit_reducible] def scalarSymbol : SymbolData (AntiSelfDual.Target ℝ) (AntiSelfDual.Source
  ℝ) :=
  (AntiSelfDual.block SpinGaugeGroup.rot 1 (Gram.std ℝ)
    ⟨fun x y => real_inner_comm y x, fun {_} => real_inner_self_pos.mpr⟩
    (fun _ _ _ => rfl)).flip

end Yamabe.Index

end

end ExoticFourSphere
