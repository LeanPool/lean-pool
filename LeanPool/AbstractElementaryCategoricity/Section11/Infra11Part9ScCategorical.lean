/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Theorem119

/-!
- result: Theorem 11.9 (Classification with prescribed basis maps), second assertion, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:548
- step: the first assertion with a root isomorphism gives categoricity of G_L at the level.
- excerpt: aec.tex 4413 "In particular G_L is categorical at these levels."
- note: REPAIR OF STUB DECOMPOSITION: split of `infra_11_9_second` along aec.tex 4424 and 4492-4496
  (Dec 15). The chosen nonroot pieces of two systems uniform at μ both have cardinality μ, so
  bijections between them exist. Proved (Dec 15): apply the first assertion to e_∅ and such
  bijections.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_11_9_sc_categorical (K : AbstractElementaryClass.{u})
    (D : MinimalData K) {n : ℕ} {L : Set (Finset (Fin n))} {μ : Cardinal.{u}}
    (h1 : ClassifyExtend D n L μ)
    (hroot : ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
      X.UniformAt μ → Y.UniformAt μ →
      ∃ e0 : (X.vertex ∅).carrier ≃[K.τ] (Y.vertex ∅).carrier,
        ∀ a, e0 (PX.copy ∅ a) = PY.copy ∅ a) :
    GLCategoricalAt D n L μ := by
  intro X Y PX PY hX hY
  obtain ⟨e0, he0⟩ := hroot X Y PX PY hX hY
  have hcard : ∀ s (hs : s ∈ L), #(X.piece s hs) = #(Y.piece s hs) := fun s hs => by
    rw [X.piece_card, Y.piece_card, hX.2 s hs, hY.2 s hs]
  let e : ∀ s (hs : s ∈ L), s ≠ ∅ → X.piece s hs ≃ Y.piece s hs := fun s hs _ =>
    Classical.choice (Cardinal.eq.mp (hcard s hs))
  obtain ⟨f, hbij, -, -⟩ := h1 X Y PX PY hX hY e0 he0 e
  exact ⟨f, hbij⟩

end
end AEC
