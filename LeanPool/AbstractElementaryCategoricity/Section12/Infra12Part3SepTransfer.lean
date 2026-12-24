/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section4.StableDiagram

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:183-188
- step: (g4) arrow preservation of diagrams: a difference of stable diagrams of two lists is
  carried by strong embeddings of their models into one model ("Arrow preservation of diagrams
  carries this distinction to the leaves, and j_η preserves it").
- excerpt: aec.tex 4718 "At a leaf, apply the induction hypothesis once more ... Obtain a full
  isomorphism j_η: C_η ≃ R_ε. Let A be the list of all reference images of the splitting tests. Its
  length is at most χ, since there were at most χ splitting nodes and each test had length at most
  σ."; 4720 "For two different leaves, use their first splitting node. The associated test has the
  same image in A on both branches, whereas its comparison with the images of f is opposite. Arrow
  preservation of diagrams carries this distinction to the leaves, and j_η preserves it in R_ε.
  Consequently the 2^ε lists j_η(f_η) lie in different orbits over A."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_separate` (count of
  leaves, count of parameters, first splitting node, transfer of a difference along strong maps,
  reading a working-scheme diagram equality at the top vertex, the node-to-leaf arrow, and the
  assembly); no hypothesis beyond `infra_12_3_up_separate`'s own.
-/
@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_3_sep_transfer (K : AbstractElementaryClass.{u}) (SD : StableDiagram K)
    {M0 M1 N : Model K.τ} (h0 : K.Mem M0) (h1 : K.Mem M1) (hN : K.Mem N)
    {γ : Type u} {σ : Cardinal.{u}} (hγ : #γ ≤ σ) (hσ : ℵ₀ ≤ σ)
    (c0 : SD.t σ ≤ Model.card M0) (c1 : SD.t σ ≤ Model.card M1)
    (x0 : γ → M0.carrier) (x1 : γ → M1.carrier)
    (g0 : Language.Embedding K.τ M0.carrier N.carrier)
    (g1 : Language.Embedding K.τ M1.carrier N.carrier)
    (hg0 : K.Strong g0) (hg1 : K.Strong g1)
    (hdiff : ¬ SD.same hγ h0 h1 c0 c1 x0 x1) :
    ∃ cN : SD.t σ ≤ Model.card N,
      ¬ SD.same hγ hN hN cN cN (fun k => g0 (x0 k)) (fun k => g1 (x1 k)) := by
  have cN : SD.t σ ≤ Model.card N := c0.trans (Cardinal.mk_le_of_injective g0.injective)
  refine ⟨cN, fun hsame => hdiff ?_⟩
  have a0 := SD.of_strong hγ h0 hN c0 cN x0 _ g0 hσ hg0 (fun k => rfl)
  have a1 := SD.of_strong hγ h1 hN c1 cN x1 _ g1 hσ hg1 (fun k => rfl)
  exact SD.trans hγ h0 hN h1 c0 cN c1 _ _ _ (SD.trans hγ h0 hN hN c0 cN cN _ _ _ a0 hsame)
    (SD.symm hγ h1 hN c1 cN _ _ a1)

end
end AEC
