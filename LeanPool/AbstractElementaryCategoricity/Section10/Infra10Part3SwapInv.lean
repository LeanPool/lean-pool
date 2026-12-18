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
- step: inversion of the last step of a product of copies of p₀: a product `xs ++ [x]` comes from a
  product `xs`, a realization `x` of p₀, and (for nonempty `xs`) the amalgam witness that `x` is
  outside a size-λ₀ model holding the copy of M₀ and `xs`.
- excerpt: aec.tex 3963 "Products are permutation invariant, so independence is a property of the
  underlying finite set."; 2688 (Proposition 6.12) "Binary products are symmetric, with the
  indicated permutation of coordinates."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): formal step of `infra_10_3_sem_perm_swap` (reading
  off Proposition 6.12's construction of `SemProductIn`).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_10_3_swap_inv (K : AbstractElementaryClass.{u}) (D : MinimalData K)
    (M : Model K.τ) (f : Language.Embedding K.τ D.M0.carrier M.carrier)
    (xs : List M.carrier) (x : M.carrier) :
    D.SemProductIn M f (xs ++ [x]) →
      D.SemProductIn M f xs ∧ D.realizes M f x ∧
      (xs ≠ [] → ∃ (W : Model K.τ) (h : Language.Embedding K.τ M.carrier W.carrier)
        (B : Model K.τ) (d0 : Language.Embedding K.τ D.M0.carrier B.carrier)
        (dW : Language.Embedding K.τ B.carrier W.carrier),
        K.Mem W ∧ K.Mem B ∧ K.Strong h ∧ K.Strong d0 ∧ K.Strong dW ∧
        Model.card B = D.lam0 ∧ h.comp f = dW.comp d0 ∧
        (∀ w ∈ xs, ∃ d, dW d = h w) ∧ ∀ d, dW d ≠ h x) := by
  intro h
  generalize hl : xs ++ [x] = L at h
  cases h with
  | nil => simp at hl
  | single a ha =>
    rcases xs with _ | ⟨b, t⟩
    · simp only [List.nil_append, List.cons.injEq, and_true] at hl
      subst hl
      exact ⟨MinimalData.SemProductIn.nil, ha, fun hne => absurd rfl hne⟩
    · simp at hl
  | snoc ys y hys hy hw =>
    obtain ⟨h1, h2⟩ := List.append_inj' hl rfl
    simp only [List.cons.injEq, and_true] at h2
    subst h1
    subst h2
    exact ⟨hys, hy, fun _ => hw⟩

end
end AEC
