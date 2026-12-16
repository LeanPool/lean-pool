/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block

/-!
# Helpers for `offerCost_local`: the completions of a world that agrees with another on the
coordinate set

Source: Part V, Section 9.3 and (9.8). Let `x'` be a world that has the physical weights of `x` on
the retained
edges of the completion `offer m c`, the inputs of `x` for every label of an alternative completion,
and, for the labels
of the primary completion, the arrays and private copies of `x` at the locations in a region `J` of
the end windows
(`Compat`). Then

* the primary completion of `x'` agrees with that of `x` on all inputs located in `J`
(`merge_primary`), because every
  edge located in `J` is retained by the alternative completion;
* the alternative completion of `x'` has the same physical weights and the same inputs for every
grid label other than
  that of `G` (`offer_phys`, `offer_label`), and agrees with that of `x` on all inputs located in
  `J`
  (`merge_offer`).
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.Strict.Improvement.OfferCostLocalAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The hypotheses of `offerCost_local` on the world `x'`: it takes the inputs of `x` on the
retained edges and for all
labels of the alternatives, and the inputs of `x` at the locations in `J` for the primary labels. -/
structure Compat (π : RoadPair P g n) (L : ℕ) (m : ℤ) (c : Fin 4) (J : Set Plane)
    (x x' : World π.U BlockLabel) : Prop where
  /-- The physical weights on the retained edges. -/
  phys : ∀ e : Edge, e ∈ retainedEdges g n L (.offer m c) → x'.1 e = x.1 e
  /-- The inputs of the labels of the alternatives. -/
  lab : ∀ ℓ : BlockLabel, ℓ.1 ≠ Completion.primary → x'.2 ℓ = x.2 ℓ
  /-- The private arrays of the primary labels located in `J`. -/
  arr : ∀ ℓ : BlockLabel, ℓ.1 = Completion.primary → ∀ i : π.U.Index, π.U.location i ∈ J →
    (x'.2 ℓ).1 i = (x.2 ℓ).1 i
  /-- The private copies of the primary labels located in `J`. -/
  cpy : ∀ ℓ : BlockLabel, ℓ.1 = Completion.primary → ∀ e : Edge, edgeMidpoint e ∈ J →
    (x'.2 ℓ).2 e = (x.2 ℓ).2 e
  /-- Every edge located in `J` is retained by the alternative. -/
  retained : ∀ e : Edge, edgeMidpoint e ∈ J → e ∈ retainedEdges g n L (.offer m c)

variable {π : RoadPair P g n} {L : ℕ} {m : ℤ} {c : Fin 4} {J : Set Plane} {x x' : World π.U
BlockLabel}

theorem offer_ne_primary : (Completion.offer m c) ≠ Completion.primary := fun h =>
Completion.noConfusion h

/-- The primary completion of `x'` agrees with that of `x` on every input located in `J`. -/
theorem merge_primary (h : Compat π L m c J x x') :
    mergeWorld J (completionWorld π L .primary x) (completionWorld π L .primary x') =
      completionWorld π L .primary x' := by
  classical
  refine Prod.ext (funext fun e => ?_) (funext fun ℓ => Prod.ext (funext fun i => ?_) (funext fun e
  => ?_))
  · by_cases hm : edgeMidpoint e ∈ J
    · by_cases he : e ∈ retainedEdges g n L .primary
      · have := h.phys e (h.retained e hm)
        simp [mergeWorld, completionWorld, mixConfig, hm, he, this]
      · have := h.cpy (.primary, none) rfl e hm
        simp [mergeWorld, completionWorld, mixConfig, hm, he, this]
    · simp [mergeWorld, hm]
  · by_cases hm : π.U.location i ∈ J
    · have := h.arr (.primary, some ℓ) rfl i hm
      simp [mergeWorld, completionWorld, completionLabel, hm, this]
    · simp [mergeWorld, hm]
  · by_cases hm : edgeMidpoint e ∈ J
    · have := h.cpy (.primary, some ℓ) rfl e hm
      simp [mergeWorld, completionWorld, completionLabel, hm, this]
    · simp [mergeWorld, hm]

/-- The alternative completion of `x'` has the physical weights of that of `x`. -/
theorem offer_phys (h : Compat π L m c J x x') :
    (completionWorld π L (.offer m c) x').1 = (completionWorld π L (.offer m c) x).1 := by
  classical
  funext e
  by_cases he : e ∈ retainedEdges g n L (.offer m c)
  · simp [completionWorld, mixConfig, he, h.phys e he]
  · have := h.lab (.offer m c, none) (by simp)
    simp [completionWorld, mixConfig, he, this]

/-- The alternative completion of `x'` gives every grid road except `G` the inputs of that of `x`.
-/
theorem offer_label (h : Compat π L m c J x x') {ℓ : Bool × ℤ} (hℓ : ℓ ≠ (false, 0)) :
    (completionWorld π L (.offer m c) x').2 ℓ = (completionWorld π L (.offer m c) x).2 ℓ := by
  change x'.2 (completionLabel (.offer m c) ℓ) = x.2 (completionLabel (.offer m c) ℓ)
  rw [completionLabel_offer_of_ne m c hℓ]
  exact h.lab _ (by simp)

/-- The alternative completion of `x'` agrees with that of `x` on every input located in `J`. -/
theorem merge_offer (h : Compat π L m c J x x') :
    mergeWorld J (completionWorld π L (.offer m c) x) (completionWorld π L (.offer m c) x') =
      completionWorld π L (.offer m c) x' := by
  classical
  have hp := offer_phys h
  refine Prod.ext (funext fun e => ?_) (funext fun ℓ => Prod.ext (funext fun i => ?_) (funext fun e
  => ?_))
  · by_cases hm : edgeMidpoint e ∈ J
    · simp [mergeWorld, hp]
    · simp [mergeWorld, hm]
  · by_cases hm : π.U.location i ∈ J
    · by_cases hℓ : ℓ = (false, 0)
      · subst hℓ
        have := h.arr (.primary, some (false, 0)) rfl i hm
        simp [mergeWorld, completionWorld, completionLabel, hm, this]
      · simp [mergeWorld, offer_label h hℓ]
    · simp [mergeWorld, hm]
  · by_cases hm : edgeMidpoint e ∈ J
    · by_cases hℓ : ℓ = (false, 0)
      · subst hℓ
        have := h.cpy (.primary, some (false, 0)) rfl e hm
        simp [mergeWorld, completionWorld, completionLabel, hm, this]
      · simp [mergeWorld, offer_label h hℓ]
    · simp [mergeWorld, hm]

end AhlbergHoffman.Strict.Improvement.OfferCostLocalAux
