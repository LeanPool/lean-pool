/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.Morita.Defs
public import LeanPool.TopologyByExample.Theorems.Morita.ChibaPrzymusinskiRudin.Lemma3
public import LeanPool.TopologyByExample.Theorems.Morita.BImpliesC

/-!
# Assembling Morita's conjecture M(b) from three statements

This file shows that Morita's conjecture M(b)
(`OpenProblems.SetTheoreticFlagship.MoritaConjectureB`), and hence M(c), follows from three
statements:

* `MoritaPTheorem`: the product of a normal Morita P-space with a metrizable space is normal;
* `BaloghSpaces`: for every cardinal `κ ≥ ℵ₁` there is a normal `T₁` Morita P-space with a
  nonshrinking ω₁-cover for `κ`;
* `CprDichotomy`: a normal `T₁` space in the hypothesis class of M(b) is either metrizable or has
  an increasing ω₁-sequence of sets `A α` and a point in the closure of their union but in the
  closure of none of them.

Given such an `X` that is not metrizable, Balogh's space `Z` for `κ = max #X ℵ₁` is a test space
(by `MoritaPTheorem`), so `X × Z`, hence `Z × X`, is normal, contradicting
`not_normalSpace_prod_of_nonshrinking`.

## Main results

* `TopologyByExample.Morita.moritaConjectureB_of`
* `TopologyByExample.Morita.moritaConjectureC_of`

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Set TopologicalSpace
open scoped Cardinal

namespace TopologyByExample.Morita

/-- CPR Proposition 1 combined with the facts that a space in the hypothesis class is paracompact,
perfectly normal and has normal product with the modified Bing space: the dichotomy. -/
def CprDichotomy : Prop :=
  ∀ (X : Type) [TopologicalSpace X], NormalSpace X → T1Space X →
    (∀ (Y : Type) [TopologicalSpace Y], NormalSpace Y → T1Space Y →
      (∀ (M : Type) [TopologicalSpace M], MetrizableSpace M → NormalSpace (Y × M)) →
      NormalSpace (X × Y)) →
    MetrizableSpace X ∨ ∃ A : Omega1 → Set X, Monotone A ∧
      ∃ y, y ∈ closure (⋃ α, A α) ∧ ∀ α, y ∉ closure (A α)

/-- Morita's conjecture M(b) follows from Morita's theorem on P-spaces, Balogh's spaces and the
CPR dichotomy. -/
theorem moritaConjectureB_of (hP : MoritaPTheorem) (hB : BaloghSpaces) (hD : CprDichotomy) :
    OpenProblems.SetTheoreticFlagship.MoritaConjectureB := by
  intro X _ hN hT hX
  rcases hD X hN hT hX with hM | ⟨A, hA, y, hy, hy'⟩
  · exact hM
  set κ : Cardinal.{0} := max #X ℵ₁
  obtain ⟨Z, _, hZ1, hZN, hZP, ⟨C⟩⟩ := hB κ (le_max_right _ _)
  have hXZ : NormalSpace (X × Z) := hX Z hZN hZ1 fun M _ hM ↦ hP Z hZN hZP M hM
  exact absurd ((Homeomorph.prodComm X Z).normalSpace)
    (not_normalSpace_prod_of_nonshrinking (le_max_right _ _) (le_max_left _ _) C A hA y hy hy')

/-- Morita's conjecture M(c) follows from Morita's theorem on P-spaces, Balogh's spaces and the
CPR dichotomy. -/
theorem moritaConjectureC_of (hP : MoritaPTheorem) (hB : BaloghSpaces) (hD : CprDichotomy) :
    OpenProblems.SetTheoreticFlagship.MoritaConjectureC :=
  Morita.moritaConjectureC_of_moritaConjectureB (moritaConjectureB_of hP hB hD)

end TopologyByExample.Morita
