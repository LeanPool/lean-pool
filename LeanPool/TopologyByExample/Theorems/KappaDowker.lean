/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.OpenProblems.SetTheoreticFlagship
public import LeanPool.TopologyByExample.Theorems.KappaDowker.Cardinals
public import LeanPool.TopologyByExample.Theorems.KappaDowker.Closed
public import LeanPool.TopologyByExample.Theorems.KappaDowker.Normal
public import LeanPool.TopologyByExample.Theorems.KappaDowker.Reduction
public import LeanPool.TopologyByExample.Theorems.KappaDowker.Transfer

/-!
# Morita's conjecture M(a): the Atsuji–Rudin theorem

Problem TBE-OP-0019 asks whether a normal `T₁` space `X` must be discrete when `X × Y` is normal
for every normal `T₁` space `Y`. The answer is yes, by a theorem of Atsuji and Rudin.

Atsuji showed that if `X` has a non-isolated point `p`, and `κ` is the least cardinality of a set
accumulating at `p` and not containing it, then `X × Y` is not normal for any space `Y` carrying a
κ-Dowker family: a decreasing family `(D_α)_{α < κ}` of closed sets with empty intersection that
admits no open expansion with empty intersection. Rudin constructed, for every infinite cardinal
`κ`, a normal Hausdorff space with such a family. Here Rudin's space lives in `Type 1`; it is
small, so it is transported to `Type`.

## Main results

* `TopologyByExample.KappaDowker.exists_kappaDowker`: for every infinite `κ : Cardinal.{0}`
  there is a normal `T₁` space in `Type` with a κ-Dowker family.
* `TopologyByExample.OpenProblems.Solutions.TbeOp0019.proved`: the problem's statement.

## References and sources

* K. Morita, "Some problems on normality of products of spaces", Fourth Prague Topological
  Symposium, 1976, Part B (1977), 296–297 (the question).
* M. Atsuji, "On normality of the product of two spaces", ibid., 25–27 (the reduction).
* M. E. Rudin, "κ-Dowker spaces", Czechoslovak Math. J. 28 (1978), 324–326 (the spaces).

These three were read directly. Rudin's construction generalises her 1971 Dowker space
(Fund. Math. 73), which was not read directly: it was followed through the library's
formalization in `TopologyByExample.Spaces.RudinPart01` and `TopologyByExample.Spaces.RudinPart02`
and a summary. Accordingly, `TbeOp0019.Basic` and `TbeOp0019.Normal` are adapted from those
files, and `Cardinals`, `Limit`, `Closed` and `Cone` generalise their lemmas. Chiba,
Przymusiński and Rudin's 1986 paper on Morita's conjectures was not consulted.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Cardinal

namespace TopologyByExample.KappaDowker

/-- **Rudin.** For every infinite cardinal `κ` there is a normal `T₁` space in `Type` with a
κ-Dowker family indexed by the initial ordinal of `κ`. -/
theorem exists_kappaDowker (κ : Cardinal.{0}) (hκ : ℵ₀ ≤ κ) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (D : κ.ord.ToType → Set Y),
      NormalSpace Y ∧ T1Space Y ∧ IsKappaDowkerFamily D := by
  obtain ⟨P⟩ := Params.nonempty κ hκ
  exact exists_small_of_small.{0} (isKappaDowkerFamily_D P)

end TopologyByExample.KappaDowker

namespace TopologyByExample.OpenProblems.Solutions.TbeOp0019

open TopologyByExample.KappaDowker

/-- **Atsuji–Rudin.** A normal `T₁` space whose product with every normal `T₁` space is normal is
discrete. -/
theorem proved : SetTheoreticFlagship.MoritaConjectureA := by
  intro X _ _ _ hprod
  refine discreteTopology_of_forall_normal_prod.{0, 0} fun κ hκ ↦ ?_
  obtain ⟨Y, _, D, hN, hT, hD⟩ := exists_kappaDowker κ hκ
  exact ⟨Y, inferInstance, D, hD, hprod Y hN hT⟩

end TopologyByExample.OpenProblems.Solutions.TbeOp0019
