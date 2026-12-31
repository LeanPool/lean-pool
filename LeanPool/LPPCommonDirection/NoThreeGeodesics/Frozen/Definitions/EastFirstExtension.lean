/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import Mathlib.Data.List.OfFn
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.ExtendableEnvironment
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeEast
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.LatticeNorth
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.SemiInfiniteGeodesics

/-! # East first extension -/

@[expose] public section

open LPPDifferentiability

namespace LPP.NoThreeGeodesics

/-- `π^{u,σ}(ω)`, Section 6.2, `eq:family`: preserve `σ` and then test
extendability of the entire current trace with an east step; otherwise take north.
There is no value on environments where `σ` is not extendable. -/
noncomputable def eastFirstExtension {u : Lattice} {d : ℕ × ℕ}
    (σ : Path u d) (ω : ExtendableEnvironment σ) : ℕ → Lattice := by
  classical
  let next : (Lattice × List Lattice) → Lattice × List Lattice := fun s =>
    let east : Prop := ∃ π : ℕ → Lattice,
      π ∈ 𝒢[ω.val,u] ∧ (∀ k : Fin s.2.length, π k.val = s.2[k.val]) ∧
      π s.2.length = s.1 + e₁
    let w := s.1 + if east then e₁ else e₂
    (w, s.2 ++ [w])
  let initial : Lattice × List Lattice :=
    (σ.vertex (Fin.last (d.1 + d.2)), List.ofFn σ.vertex)
  exact fun n => if hn : n < d.1 + d.2 + 1 then σ.vertex ⟨n, hn⟩
    else ((next^[n - (d.1 + d.2)]) initial).1

end LPP.NoThreeGeodesics
