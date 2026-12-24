/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.UpperTree
public import LeanPool.AbstractElementaryCategoricity.Section11.Results
public import LeanPool.AbstractElementaryCategoricity.Section11.GLSchemeBase
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part9ScRootIso
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part9ScCategorical
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part9Remaining
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10StrongPart
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10OrbitBound

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:78-80
- step: (a) levels and scale: the working scheme G_L on a (categoricity by Theorem 11.9, working
  package by Proposition 11.7) with its presentation, at strong-limit levels; for every infinite σ
  < µ a scale χ < µ with χ^σ = χ above the template labels, and ε least with 2^ε > χ, 2^ε < µ.
- excerpt: aec.tex 4692 "Its categoricity is supplied by Theorem 11.9; after refining the levels,
  Proposition 11.7 supplies its working package."; 4696 "Choose an infinite cardinal σ < µ bounding
  the lengths of the lists. Enlarge a cardinal χ < µ so that χ^σ = χ, it bounds the relevant labels
  and parameter-orbit constants, so that Lemma 6.1 gives at most χ orbits of σ-lists over χ
  parameters. Choose µ closed far enough that all the following tree costs are below it. Let ε be
  the least infinite cardinal with 2^ε > χ."
- note: REPAIR OF STUB DECOMPOSITION (Dec 15): piece of `infra_12_3_act_upper` (split (a)–(h) of
  its file note). INTERPRETATION: the scale is `TreeScale` of Claim 11.10 (same choice, aec.tex
  4490); "closed far enough" is a strong limit in an eligible subclass of the scheme's levels.
- note: proved (Dec 15): `infra_11_9_remaining` (Theorem 11.9) with `infra_11_9_sc_root_iso` gives
  `GLCategoricalAt` (`infra_11_9_sc_categorical`); `proposition_11_7` gives the working package and
  the faces (`GLSchemeBase`); levels are the strong limits of its eligible class above the template
  labels (`infra_11_10_strong_part`); the scale is `exists_treeScale_of_strongLimit`.
-/
@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_3_up_scale (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    {m : ℕ} {L : Set (Finset (Fin m))} (hL : Admissible m L) :
    ∃ (W : WorkingScheme K (glShape m)) (_ : IsWorkingPackage W) (_Gb : GLSchemeBase W D m L)
      (Pd : TermPresentationData W) (T : Set Cardinal.{u}),
      EligibleSubclass Set.univ T ∧ T ⊆ W.eligible ∧ ∀ μ ∈ T, μ.IsStrongLimit ∧
        ∀ σ : Cardinal.{u}, ℵ₀ ≤ σ → σ < μ →
          ∃ sc : TreeScale μ, sc.σ = σ ∧ #(Σ v, Pd.fs.Lab v) + σ < sc.χ := by
  classical
  obtain ⟨T9, hT9, h9⟩ := infra_11_9_remaining K D hD hD0 hls0 hL
  obtain ⟨Tr, hTr, hroot⟩ := infra_11_9_sc_root_iso K D hD hD0 hls0 hL
  have hcat : ∀ μ ∈ T9 ∩ Tr, GLCategoricalAt D m L μ := fun μ hμ =>
    infra_11_9_sc_categorical K D (h9 μ hμ.1).1 (hroot μ hμ.2)
  obtain ⟨W, hpack, hTW, hne, face, huni, hreal, hperm, harr⟩ :=
    proposition_11_7 K D hD hD0 hls0 hL Set.univ (T9 ∩ Tr) (hT9.inter hTr) hcat
  let Gb : GLSchemeBase W D m L := ⟨face, fun μ hμ X => (huni μ hμ X).1, hreal, hperm, harr⟩
  obtain ⟨Pd⟩ := hpack.presentations.exists_data
  have hWu : EligibleSubclass Set.univ W.eligible := hTW.trans (hT9.inter hTr)
  have hT2 := hWu.tail (Order.succ #(Σ v, Pd.fs.Lab v))
  refine ⟨W, hpack, Gb, Pd, _, (infra_11_10_strong_part hT2).trans hT2,
    fun μ hμ => hμ.1.1, fun μ hμ => ⟨hμ.2, fun σ hσ hσμ => ?_⟩⟩
  have hlabμ : #(Σ v, Pd.fs.Lab v) < μ := Order.succ_le_iff.mp hμ.1.2
  exact exists_treeScale_of_strongLimit hμ.2 σ hσ hσμ _
    (add_lt_of_lt (hσ.trans hσμ.le) hlabμ hσμ)

end
end AEC
