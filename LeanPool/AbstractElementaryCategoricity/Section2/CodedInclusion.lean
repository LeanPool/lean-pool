/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section2.CodedPresentation

/-! # Coded inclusion -/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder

/-- A decoded strong inclusion: a coded presentation of the large model, a directed
subfamily presenting the small model, and the direct-limit embedding between them. -/
@[ext]
structure CodedInclusion {τ : Tau.{u}} {lam : Cardinal.{u}} (c : SmallCode τ lam) where
  /-- The presentation of the target model by a directed system of code representatives. -/
  big : CodedPresentation c
  /-- The presentation of the source model by a directed system of code representatives. -/
  small : CodedPresentation c
  /-- The direct limit of the target presentation. -/
  bigLimit : DirectLimit big.system
  /-- The direct limit of the source presentation. -/
  smallLimit : DirectLimit small.system
  /-- The map from stages of the source presentation to those of the target presentation. -/
  embedIndex : small.system.ι → big.system.ι
  embedIndex_rel : ∀ {i j} (_hij : small.system.rel i j),
    big.system.rel (embedIndex i) (embedIndex j)
  /-- The stage embedding of the `i`-th small model into its image in the large system. -/
  stage : ∀ i, Language.Embedding τ (small.system.obj i).carrier
    (big.system.obj (embedIndex i)).carrier
  stage_comm : ∀ {i j} (hij : small.system.rel i j),
    (big.system.map (embedIndex_rel hij)).comp (stage i) = (stage j).comp (small.system.map hij)
  subpair : ∀ i, ∃ p : SmallPair τ lam, p ∈ c.pair ∧ p.small = small.rep i ∧
    p.big = big.rep (embedIndex i) ∧
    ∃ (eSmall : (small.system.obj i).carrier ≃[τ] ↥p.small.domain)
      (eBig : (big.system.obj (embedIndex i)).carrier ≃[τ] ↥p.big.domain),
      p.incl.comp eSmall.toEmbedding = eBig.toEmbedding.comp (stage i)
  /-- The embedding of the source limit into the target limit induced by the stage maps. -/
  induced : Language.Embedding τ smallLimit.obj.carrier bigLimit.obj.carrier
  induced_comm : ∀ i,
    induced.comp (smallLimit.canon i) =
      (bigLimit.canon (embedIndex i)).comp (stage i)

end
end AEC
