/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.DeletionComparison
import LeanPool.AbstractElementaryCategoricity.Section9.DeletionPrescription
import LeanPool.AbstractElementaryCategoricity.Section5.EligibleSubclassFamily

/-!
- result: Theorem 9.3 (Finite marked systems)
- source: source/openai-tex/build/sections/09-marked-boundaries.tex:215-219
- step: Next apply an earlier projection P: $ C_{n} → C_{k} $ to both layers of (X ≤ Y, b).
- excerpt: Next apply an earlier projection P: $ C_{n} → C_{k} $ to both layers of (X ≤ Y, b). The
  marginal of b over P X is the required type, by Proposition 9.1. We must verify all-domination of
  P Y over P X + b. ... The projected pair is thus all-dominated as required. ... Composing
  elementary axis deletions proves the assertion for every $ P_{s}. $
- note: the inductive step for the elementary axis deletions. The deletions of the axes of
  `C₁ = C₀^b` (over `C₀`) give, at sufficiently closed levels of the next increment
  `C₂ = C₁^b`, the deletions of the old axes of `C₂` (over `C₁`): delete the axis in both layers
  of the axis pair of an object of `C₂` and cover the projected marked pair by the increment
  `C₀ → C₁`. The levels are fixed before `C₂` is built (text.md:4, "imposed for each fixed finite
  iteration depth").
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}}

open CubeScheme in
/-- **Theorem 9.3, deleting an old axis.** If every axis of `C₁ = C₀^b` has an elementary
deletion onto `C₀`, then at sufficiently closed levels every old axis of the next increment
`C₂ = C₁^b` has an elementary deletion onto `C₁`. -/
theorem infra_9_3_deletion_succ [CategoricalUnbounded K] {W : WorkingScheme K oneVertexShape}
    {r : StationaryPrescription K _ W} {n : ℕ} {L : Type u}
    {C₀ : CubeScheme K n} {C₁ : CubeScheme K (n + 1)}
    {p₀ : StationaryPrescription K _ C₀.W} {p₁ : StationaryPrescription K _ C₁.W}
    (marked₀ : C₀.IsMarked) (it₀ : IteratedIncrement W r n C₀ p₀)
    (marked₁ : C₁.IsMarked) (it₁ : IteratedIncrement W r (n + 1) C₁ p₁)
    (step₀ : Increment C₀ C₁ p₀) (lift₀ : step₀.lower.toSchemeProjection.LiftsPrescription p₁ p₀)
    (kd₀ : MarkKinds C₀ (L ⊕ ULift.{u} ℕ)) (hkd₀ : MarkKinds.LabelDetermined kd₀)
    (del : ∀ i : Fin (n + 1), AxisDeletion C₁ C₀ i p₁ p₀ (kindSucc step₀ kd₀) kd₀) :
    ∃ T, EligibleSubclass C₁.W.eligible T ∧
      ∀ (C₂ : CubeScheme K (n + 2)) (p₂ : StationaryPrescription K _ C₂.W)
        (step₁ : Increment C₁ C₂ p₁), C₂.IsMarked → IteratedIncrement W r (n + 2) C₂ p₂ →
        step₁.lower.toSchemeProjection.LiftsPrescription p₂ p₁ → C₂.W.eligible ⊆ T →
        ∀ i : Fin (n + 1), Nonempty (AxisDeletion C₂ C₁ i.castSucc p₂ p₁
          (kindSucc step₁ (kindSucc step₀ kd₀)) (kindSucc step₀ kd₀)) := by
  let R := C₁.W.eligible
  obtain ⟨U, hU, lowerReflect⟩ := step₀.lower.toSchemeProjection.reflects_sameLevel
    marked₁.package marked₀.package step₀.lower_comparison R marked₁.eligible
  obtain ⟨V, hV, pointed⟩ := pointedLevels marked₁ p₁ it₁.commutesWithIso
  have axis (i : Fin (n + 1)) := (del i).pairLevels marked₁.package marked₀.package R
    marked₁.eligible
  have reflAxis (i : Fin (n + 1)) := (del i).toSchemeProjection.reflects_sameLevel
    marked₁.package marked₀.package (del i).comparison R marked₁.eligible
  choose T hT ready using axis
  choose F hF reflect using reflAxis
  let Z (j : ULift.{u} (Fin (n + 1))) := T j.down ∩ F j.down
  have hZ := EligibleSubclass.iInter (T := Z) (fun j => (hT j.down).inter (hF j.down))
  refine ⟨(⋂ j, Z j) ∩ (U ∩ V), hZ.inter (hU.inter hV), ?_⟩
  intro C₂ p₂ step₁ marked₂ it₂ lift₁ sub i
  let G : DeletionSquare (del i) step₀ step₁ it₁ :=
    ⟨marked₁.package, marked₀.package, fun h => ready i _ ((Set.mem_iInter.mp (sub h).1 ⟨i⟩).1) _⟩
  have rp (μ) (hμ : μ ∈ C₂.W.eligible) := reflect i μ ((Set.mem_iInter.mp (sub hμ).1 ⟨i⟩).2)
  exact ⟨{ toSchemeProjection := G.projection
           face := G.face
           edge := G.edge
           comparison := G.comparison marked₂ (fun μ hμ => pointed μ (sub hμ).2.2) rp
           lifts := G.lifts lift₁ lift₀ it₀.commutesWithIso rp (fun μ hμ =>
             lowerReflect μ (sub hμ).2.1)
           images := fun A => G.images A marked₀ hkd₀
           retained := fun A => G.retained A marked₀ hkd₀ }⟩

end
end AEC
