/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.Morita.Pairs

/-!
# Morita P-spaces, nonshrinking ω₁-covers, and two statements

This file fixes the shared interfaces for the second half of the argument for Morita's conjecture
M(b).

* `IsMoritaPSpace Z`: `Z` is a P-space in the sense of K. Morita. For every set `I` and every family
  `U σ` of open sets indexed by finite sequences `σ` of elements of `I`, increasing along prefixes,
  there are closed sets `F σ ⊆ U σ` such that for every infinite sequence `ψ`, if the sets
  `U (ψ 0, …, ψ (n - 1))` cover `Z`, so do the sets `F (ψ 0, …, ψ (n - 1))`. Finite sequences are
  lists, the order is the prefix order `List.IsPrefix` (written `σ <+: τ`), and the initial segment
  of length `n` of `ψ : ℕ → I` is `List.ofFn fun i : Fin n => ψ i`.
* `NonshrinkingCover κ Z`: an increasing open cover `W μ` (`μ < ω₁`) of `Z`, continuous at limit
  stages (every point of `W μ` lies in some `W (succ ν)` with `ν < μ`), such that no family of at
  most `κ` closed sets, each inside some `W μ`, covers `Z`.
* `BaloghSpaces`: the statement that for every cardinal `κ ≥ ℵ₁` there is a normal `T₁` Morita
  P-space with a nonshrinking ω₁-cover for `κ` (Z. Balogh's theorem).
* `MoritaPTheorem`: the statement that the product of a normal Morita P-space with a metrizable
  space is normal (one direction of K. Morita's characterization).

The last two are statements only; nothing here proves them.

## References

* K. Morita, Products of normal spaces with metric spaces, Math. Ann. 154 (1964) 365–382.
* Z. Balogh, Nonshrinking open covers and K. Morita's duality conjectures, Topology Appl. 115
  (2001) 333–341, Definition 2.2 (the form of the P-space condition used here).

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Set
open scoped Cardinal

namespace TopologyByExample.Morita

/-- `Z` is a Morita P-space: for every family `U σ` of open sets indexed by finite sequences
(lists) of elements of a set `I`, increasing along the prefix order, there are closed sets
`F σ ⊆ U σ` such that whenever the sets `U` along the initial segments of an infinite sequence
`ψ` cover `Z`, so do the sets `F` along the same initial segments. -/
def IsMoritaPSpace (Z : Type) [TopologicalSpace Z] : Prop :=
  ∀ (I : Type) (U : List I → Set Z), (∀ σ, IsOpen (U σ)) → (∀ σ τ, σ <+: τ → U σ ⊆ U τ) →
    ∃ F : List I → Set Z, (∀ σ, IsClosed (F σ) ∧ F σ ⊆ U σ) ∧
      ∀ ψ : ℕ → I, (⋃ n, U (List.ofFn fun i : Fin n => ψ i)) = univ →
        (⋃ n, F (List.ofFn fun i : Fin n => ψ i)) = univ

/-- An increasing open cover of `Z` indexed by `ω₁`, continuous at limit stages, that has no
cover by at most `κ` closed sets each contained in some member. -/
structure NonshrinkingCover (κ : Cardinal.{0}) (Z : Type) [TopologicalSpace Z] where
  /-- The members of the cover. -/
  W : Omega1 → Set Z
  /-- Every member is open. -/
  isOpen : ∀ μ, IsOpen (W μ)
  /-- The cover is increasing. -/
  mono : Monotone W
  /-- The members cover `Z`. -/
  cover : ⋃ μ, W μ = univ
  /-- Continuity at limits: every point of `W μ` lies in `W (succ ν)` for some `ν < μ`. -/
  cont : ∀ x μ, x ∈ W μ → ∃ ν < μ, x ∈ W (Order.succ ν)
  /-- No family of at most `κ` closed sets, each inside some member, covers `Z`. -/
  noRefine : ∀ (ι : Type) (F : ι → Set Z), #ι ≤ κ → (∀ i, IsClosed (F i)) →
    (∀ i, ∃ μ, F i ⊆ W μ) → ⋃ i, F i ≠ univ

/-- Statement of Balogh's theorem, in the form proved in §§1–4 of his paper: for every cardinal
`κ ≥ ℵ₁` there is a normal `T₁` Morita P-space with a nonshrinking ω₁-cover for `κ` (clause (a)
of his Theorem 1 then follows by `MoritaPTheorem`). -/
def BaloghSpaces : Prop :=
  ∀ κ : Cardinal.{0}, ℵ₁ ≤ κ → ∃ (Z : Type) (_ : TopologicalSpace Z), T1Space Z ∧
    NormalSpace Z ∧ IsMoritaPSpace Z ∧ Nonempty (NonshrinkingCover κ Z)

/-- Statement of (one direction of) Morita's theorem: the product of a normal Morita P-space with
a metrizable space is normal. -/
def MoritaPTheorem : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z], NormalSpace Z → IsMoritaPSpace Z → ∀ (M : Type)
    [TopologicalSpace M], TopologicalSpace.MetrizableSpace M → NormalSpace (Z × M)

end TopologyByExample.Morita
