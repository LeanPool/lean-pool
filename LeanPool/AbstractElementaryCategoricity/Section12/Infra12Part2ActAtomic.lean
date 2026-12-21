/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.BoundaryMatch
public import LeanPool.AbstractElementaryCategoricity.Section4.Prop43BAF

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:499-501
- step: equal bounded K-diagrams preserve every atomic formula and its negation (equalities,
  function values, relations) on the matched tuples.
- excerpt: aec.tex 4786 "The union map is onto and preserves every atomic formula and its negation,
  because any finite tuple occurs in a stage."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_succ_active` (fewer-axis
  lifting on one common class `infra_12_2_act_fewer`, top cardinality `infra_12_2_act_card`, the
  empty match `infra_12_2_act_match_empty`, the forward step `infra_12_2_act_forward`, the backward
  step `infra_12_2_act_backward`, the alternating chain `infra_12_2_act_chain`, the union map
  `infra_12_2_act_unionmap` with atomic preservation `infra_12_2_act_atomic`, and the assembly); no
  hypothesis beyond `infra_12_2_succ_active`'s own.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_2_act_atomic {K : AbstractElementaryClass.{u}} (SD : StableDiagram K)
    {σ : Cardinal.{u}} {α : Type u} {M N : Model K.τ} (hα : #α ≤ σ) (hσ : aleph0 ≤ σ)
    (hls : ls K ≤ σ) (hM : K.Mem M) (hN : K.Mem N)
    (hMc : SD.t σ ≤ Model.card M) (hNc : SD.t σ ≤ Model.card N)
    (xs : α → M.carrier) (ys : α → N.carrier) (hs : SD.same hα hM hN hMc hNc xs ys) :
    (∀ {k : ℕ} (f : K.τ.Functions k) (is : Fin k → α) (j : α),
      Language.Structure.funMap f (fun i => xs (is i)) = xs j ↔
        Language.Structure.funMap f (fun i => ys (is i)) = ys j) ∧
    ∀ {k : ℕ} (R : K.τ.Relations k) (is : Fin k → α),
      Language.Structure.RelMap R (fun i => xs (is i)) ↔ Language.Structure.RelMap R (fun i =>
        ys (is i)) := by
  obtain ⟨A, ι, ρ, hA, hAc, hι, hρ, hhit, -⟩ :=
    SD.exists_common_hull hα hσ le_rfl hls hM hN hMc hNc hMc hNc xs ys hs ∅ (by simp)
  choose c hc using hhit
  have hxs : ∀ i, xs i = ι (c i) := fun i => (hc i).1.symm
  have hys : ∀ i, ys i = ρ (c i) := fun i => (hc i).2.symm
  refine ⟨fun f is j => ?_, fun R is => ?_⟩
  · have h1 := ι.map_fun f (fun i => c (is i))
    have h2 := ρ.map_fun f (fun i => c (is i))
    simp only [Function.comp_def] at h1 h2
    simp only [hxs, hys]
    rw [← h1, ← h2, ι.injective.eq_iff, ρ.injective.eq_iff]
  · have h1 := ι.map_rel R (fun i => c (is i))
    have h2 := ρ.map_rel R (fun i => c (is i))
    simp only [Function.comp_def] at h1 h2
    simp only [hxs, hys]
    rw [h1, h2]

end
end AEC
