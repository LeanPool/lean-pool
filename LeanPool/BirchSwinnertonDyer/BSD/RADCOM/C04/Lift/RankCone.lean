/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.LatticeDefs

/-!
# Taking limits in rank lattices

`RankCone` is the basic interface. Typically `l` is a countably incomplete ultrafilter.
The rank scaling `r` is often just 1. No slope scaling is implicit here.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

variable {ι : Type*}

/-- A limit map from a family of bounded lattices with length to a complete rank lattice.
Preserves lattice operations and reads off the limit of lengths, after a common nonnegative
length multiplier `r i` at each component. Not assumed surjective. -/
structure RankCone (l : Filter ι)
    (L : ι → Type*) [∀ i, ValLat (L i)] [∀ i, BoundedOrder (L i)]
    (M : Type*) [RankLat M]
    (r : ι → ℝ := fun _ => 1) where
  /-- The limit map from component families to the lattice `M`. -/
  lim : (∀ i, L i) → M
  nonneg : ∀ᶠ i in l, 0 ≤ r i
  tendsto_len (x) : Tendsto (fun i => r i * len (x i)) l (𝓝 (len (lim x)))
  lim_bot : lim (fun _ => ⊥) = ⊥
  lim_top : lim (fun _ => ⊤) = ⊤
  lim_inf (x y) : lim (fun i => x i ⊓ y i) = lim x ⊓ lim y
  lim_sup (x y) : lim (fun i => x i ⊔ y i) = lim x ⊔ lim y

end OAI.NumberTheory.BSD.RADCOM
