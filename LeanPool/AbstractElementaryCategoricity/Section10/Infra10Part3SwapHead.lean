/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.SemProduct
public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport

/-!
- result: Definition 10.3 (products of copies of p₀)
- source: source/openai-tex/build/sections/10-geometry.tex:111-112
- step: the first entry of a swapped pair: if `z` is outside a size-λ₀ model holding the copy of
  M₀, `xs` and `y`, then `xs ++ [z]` is a product of copies of p₀ (the same amalgam witnesses it).
- excerpt: aec.tex 3963 "Products are permutation invariant, so independence is a property of the
  underlying finite set."; 2688 (Proposition 6.12) "Binary products are symmetric, with the
  indicated permutation of coordinates."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): formal step of `infra_10_3_sem_perm_swap`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_10_3_swap_head (K : AbstractElementaryClass.{u}) (D : MinimalData K)
    (M : Model K.τ) (f : Language.Embedding K.τ D.M0.carrier M.carrier)
    (xs : List M.carrier) (y z : M.carrier) :
    D.SemProductIn M f xs → D.realizes M f z →
      (∃ (W : Model K.τ) (h : Language.Embedding K.τ M.carrier W.carrier)
        (B : Model K.τ) (d0 : Language.Embedding K.τ D.M0.carrier B.carrier)
        (dW : Language.Embedding K.τ B.carrier W.carrier),
        K.Mem W ∧ K.Mem B ∧ K.Strong h ∧ K.Strong d0 ∧ K.Strong dW ∧
        Model.card B = D.lam0 ∧ h.comp f = dW.comp d0 ∧
        (∀ w ∈ (xs ++ [y]), ∃ d, dW d = h w) ∧ ∀ d, dW d ≠ h z) →
      D.SemProductIn M f (xs ++ [z]) := by
  intro hxs hz hw
  obtain ⟨W, h, B, d0, dW, hW, hB, hh, hd0, hdW, hBc, hc, hmem, hout⟩ := hw
  exact MinimalData.SemProductIn.snoc xs z hxs hz
    ⟨W, h, B, d0, dW, hW, hB, hh, hd0, hdW, hBc, hc,
      fun w hw' => hmem w (List.mem_append_left _ hw'), hout⟩

end
end AEC
