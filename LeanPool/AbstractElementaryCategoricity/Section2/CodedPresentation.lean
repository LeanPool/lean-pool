/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section2.SmallCode
public import LeanPool.AbstractElementaryCategoricity.Section2.DirectLimit

/-! # Coded presentation -/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder

/-- A directed system of allowed small models, with the transition embeddings matching
allowed pairs after transport to the ordinal presentations. -/
structure CodedPresentation {τ : Tau.{u}} {lam : Cardinal.{u}} (c : SmallCode τ lam) where
  /-- The coherent directed system to be represented by models with bounded carriers. -/
  system : DirectedSystem τ
  /-- The chosen small representative of each stage. -/
  rep : system.ι → SmallModel τ lam
  rep_mem : ∀ i, rep i ∈ c.model
  /-- The isomorphism identifying a stage with its bounded representative. -/
  iso : ∀ i, (system.obj i).carrier ≃[τ] ↥(rep i).domain
  pair_spec : ∀ {i j} (hij : system.rel i j),
    ∃ p : SmallPair τ lam, p ∈ c.pair ∧ p.small = rep i ∧ p.big = rep j ∧
      ∃ (eSmall : (system.obj i).carrier ≃[τ] ↥p.small.domain)
        (eBig : (system.obj j).carrier ≃[τ] ↥p.big.domain),
        p.incl.comp eSmall.toEmbedding = eBig.toEmbedding.comp (system.map hij)

end
end AEC
