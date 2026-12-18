/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.TiledTesting

/-!
- result: Lemma 12.5 (Testing on rationally tiled parameter orders)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:306-309
- step: categoricity in unboundedly many cardinals, from the thresholds of the stabilized
  K-diagrams (needed to compare diagrams at different query sizes).
- excerpt: aec.tex 4746 "Diagrams on any particular set-sized query can be evaluated in a
  sufficiently large eligible padded presentation, as in Proposition 4.8."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_5_raw`; read off
  `StableDiagram.categoricity`/`above`; not a new hypothesis.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_5_cat (K : AbstractElementaryClass.{u}) (D : StableDiagram K) :
    CategoricalUnbounded K := by
  refine ⟨fun κ => ⟨D.t (max κ aleph0), ?_, D.categoricity _ (le_max_right _ _)⟩⟩
  exact (le_max_left κ aleph0).trans
    (le_add_self.trans (D.above (max κ aleph0) (le_max_right _ _)).le)

end
end AEC
