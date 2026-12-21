/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.SemProduct
public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part3SwapInv
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part3SwapHead
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part3SwapTail

/-!
- result: Definition 10.3 (products of copies of p₀)
- source: source/openai-tex/build/sections/10-geometry.tex:111-112
- step: binary symmetry of products inside a size-λ₀ section: the last two entries of a product of
  copies of p₀ may be exchanged (Proposition 6.12, "Binary products are symmetric").
- excerpt: aec.tex 3963 "Products are permutation invariant, so independence is a property of the
  underlying finite set."; 2688 (Proposition 6.12) "Binary products are symmetric, with the
  indicated permutation of coordinates. Finite products associate, are permutation invariant, and
  commute with coordinate projections."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): the only non-formal step of the permutation clause
  `infra_10_3_sem_perm`; every other permutation is assembled from it there (a snoc witness depends
  only on the set of earlier entries). Open: the paper takes it from Proposition 6.12's symmetry
  clause (proved in the general single-model scheme, `proposition_6_12`,
  AEC/Section6/ProductTied.lean). Using it needs a bridge from `SemProductIn` over size-λ₀ models
  to `IsProductTied` over `(singleModelDataOfCategorical K).scheme` objects at level λ₀ (λ₀ in
  the tail of Proposition 6.12 for σ = ℵ₀); no such bridge exists yet.
- note: REPAIR OF STUB DECOMPOSITION (Dec 15, split): assembled from `infra_10_3_swap_inv` (reading
  off the last two snoc steps), `infra_10_3_swap_head` (`l ++ [z]` is a product, by the witness for
  `z`) and `infra_10_3_swap_tail` (the symmetry content: `y` is outside a size-λ₀ model holding `l`
  and `z`).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_10_3_sem_perm_swap (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed) (hreal : D.RealizesStrong) :
    ∀ (S : Model K.τ) (fS : Language.Embedding K.τ D.M0.carrier S.carrier)
      (l : List S.carrier) (y z : S.carrier),
      K.Mem S → K.Strong fS → Model.card S = D.lam0 →
      D.SemProductIn S fS (l ++ [y, z]) → D.SemProductIn S fS (l ++ [z, y]) := by
  intro S fS l y z hS hfS hSc h
  have h' : D.SemProductIn S fS ((l ++ [y]) ++ [z]) := by simpa using h
  obtain ⟨hly, hz, hw⟩ := infra_10_3_swap_inv K D S fS (l ++ [y]) z h'
  have hw' := hw (by simp)
  obtain ⟨hl, hy, -⟩ := infra_10_3_swap_inv K D S fS l y hly
  have hlz := infra_10_3_swap_head K D S fS l y z hl hz hw'
  have hw2 := infra_10_3_swap_tail K D hD0 hreal S fS l y z hS hfS hSc hly hz hw'
  have h2 : D.SemProductIn S fS ((l ++ [z]) ++ [y]) :=
    MinimalData.SemProductIn.snoc _ _ hlz hy hw2
  simpa using h2

end
end AEC
