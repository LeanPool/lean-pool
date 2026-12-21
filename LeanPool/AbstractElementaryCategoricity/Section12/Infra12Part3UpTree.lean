/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.UpperTree
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3TreeZorn
public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3TreeOut

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:119-121
- step: the tree of branch worlds and the reference chain of height ε < µ⁺ with invariant (14) and
  opposite comparisons at every splitting node, by transfinite recursion: the root X⁻, successor
  stages from the return transport and the plus-child boundary extension, limit stages from unions.
- excerpt: aec.tex 4698 "We construct a binary tree of branch worlds C_η in G_L, for η ∈ ≤ε2, and a
  single increasing reference chain (R_i: i ≤ ε) in that scheme."; 4706 "Start with C_∅ = R_0 = X⁻
  and the identity boundary map. Suppose the objects at level i have been constructed."; 4716 "Thus
  the invariant persists. No assertion that a limit inclusion is itself a step of shape Q is
  needed. At its next successor stage a fresh step of that shape is available over the union by
  categoricity."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): piece of `infra_12_3_act_upper` (split (a)–(h) of
  its file note). This is the recursion that combines stages (c) `infra_12_3_up_return`, (d)
  `infra_12_3_up_plus` and (e) `infra_12_3_up_limit`; they enter as hypotheses so that each stage
  is its own node. Split (Dec 15, REPAIR OF STUB DECOMPOSITION) into (t0) the stages StrictTree
  (Section12/StrictTree.lean: coherent trees of strict height ℓ, restriction, agreement, top-level
  data), (t1) `infra_12_3_tree_succ`, (t2) `infra_12_3_tree_limit`, (t3) the recursion
  `infra_12_3_tree_zorn` with `infra_12_3_tree_root`, `infra_12_3_tree_extend`,
  `infra_12_3_tree_union`, and (t4) `infra_12_3_tree_out` with this assembly.
-/
@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_3_up_tree (K : AbstractElementaryClass.{u}) (D : MinimalData K)
    (SD : StableDiagram K) {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}}
    {α β : Type u} {X : GeometricSystem K m L} (PX : X.IsPointed D) (hX : X.UniformAt μ)
    (f : α → (X.vertex Finset.univ).carrier) (ch0 : BranchChildren D SD Q μ β PX f)
    (hret : ReturnTransport D SD Q μ PX f ch0)
    (hplus : ∀ {C : GeometricSystem K m L} {PC : C.IsPointed D}
      {f' : α → (C.vertex Finset.univ).carrier}, C.UniformAt μ →
      ∀ (ch : BranchChildren D SD Q μ β PC f'), PlusBoundaryExt ch)
    (hlim : ChainUnionAt D m L μ) (tailEpsilon : Ordinal.{u})
      (htailEpsilon : tailEpsilon.card < μ) :
    ∃ Tr : BranchTree K D L Q μ tailEpsilon β X f, Tr.Splits SD := by
  obtain ⟨T⟩ := infra_12_3_tree_zorn K D SD PX hX f ch0 hret hplus hlim tailEpsilon htailEpsilon
  exact infra_12_3_tree_out T

end
end AEC
