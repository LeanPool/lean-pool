/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section4.BoundedDiagramLift

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:90-94
- step: (b4) reindexing: a difference of bounded diagrams persists under a bijective reindexing of
  the lists (used to read the failing occurrence list as f followed by the upper test).
- excerpt: aec.tex 4690 "choose bounded lists f from X⁻ and d⁻ from the proper vertices of Y⁻
  witnessing failure ... All occurrences from the lower layer may be included in f; all the
  remaining occurrences lie in these upper proper vertices."
- note: proved (Dec 15) from `StableDiagram.same_relevel` along the inverse reindexing. Split (Dec
  15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_failing` (split into minus child,
  image witness, plus child, reindexing, failing lists and assembly); no hypothesis beyond
  `infra_12_3_up_failing`'s own.
-/
@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_3_fail_reindex {K : AbstractElementaryClass.{u}} (SD : StableDiagram K)
    {σ : Cardinal.{u}} {α γ : Type u} {M N : Model K.τ} (hα : #α ≤ σ) (hγ : #γ ≤ σ)
    (hσ : aleph0 ≤ σ) (hM : K.Mem M) (hN : K.Mem N)
    (hMc : SD.t σ ≤ Model.card M) (hNc : SD.t σ ≤ Model.card N)
    (hMl : SD.t (ls K) ≤ Model.card M) (hNl : SD.t (ls K) ≤ Model.card N)
    (xs : α → M.carrier) (ys : α → N.carrier) (e : γ ≃ α)
    (hns : ¬ SD.same hα hM hN hMc hNc xs ys) :
    ¬ SD.same hγ hM hN hMc hNc (fun c => xs (e c)) (fun c => ys (e c)) := by
  intro hs
  apply hns
  have hc : ∀ {P : Model K.τ}, SD.t σ ≤ Model.card P → SD.t (ls K) ≤ Model.card P →
      SD.t (max σ (ls K)) ≤ Model.card P := fun h1 h2 => by
    rcases le_total σ (ls K) with h | h
    · rw [max_eq_right h]; exact h2
    · rw [max_eq_left h]; exact h1
  have := SD.same_relevel hγ hσ hσ (le_max_left _ _) (le_max_left _ _) (le_max_right _ _) hM hN
    hMc hNc (hc hMc hMl) (hc hNc hNl) hMc hNc _ _ hs hα e.symm
  simpa using this

end
end AEC
