/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Endpoint
public import LeanPool.ABCConjecture.Cost.Stack
import LeanPool.ABCConjecture.ScaleBounds

/-! # Stack Tensor -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data

open OAI.NumberTheory.ABC
open NumberField OAI.NumberTheory.Transcendence.Tensor
open Fintype (card)
open Real (log)

variable {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ)

/-- A tuple of starting coordinates indexed by the transport columns. -/
abbrev MinusN := Fin σ.n → d.Minus
/-- A tuple of ending coordinates indexed by the transport columns. -/
abbrev PlusN := Fin σ.n → d.Plus
/-- A tuple of transport indices indexed by the transport columns. -/
abbrev DN := Fin σ.n → d.D

/-- M holds tag (label and alternative), transport row and probe column. -/
abbrev MLeg := Fin σ.N × d.Alt × d.DN × d.Col

/-- Masks at A, transport column at L, M leg as above, masks at T. -/
abbrev Base := d.MinusN × d.DN × d.MLeg × d.PlusN

/-- Indices of a stack. Keep probe row at T as well. -/
abbrev X := d.Base × d.Row

/-- The placement of the base tensor coordinates at the three starting sites. -/
def baseLayout : Layout Plane d.Base :=
  (Layout.atom σ.scene.A _).prod
    ((Layout.atom σ.scene.L _).prod
      ((Layout.atom σ.scene.M _).prod (.atom σ.scene.T _)))

/-- Extend the base layout by placing the remaining coordinates at the terminal site. -/
def layout : Layout Plane d.X :=
  d.baseLayout.prod (.atom σ.scene.T _)

/-- A probe contribution inserted into each tag. -/
abbrev Blocks := Fin σ.N → d.Alt → Matrix d.Row d.Col (𝓞 K)

/-- Stack at M. Coefficients vanish unless the masks match; on matching
masks they are transport coefficient times probe contribution. -/
def stack (z : d.Blocks) : d.X → 𝓞 K :=
  fun ((a, x, (i, l, y, c), b), r) =>
    if a = d.minus ∘ x ∧ b = d.plus ∘ y then
      (∏ j, d.R i j (y j) (x j)) * z i l r c
    else 0

/-- Differences from the first probe, stacked over the first j labels. -/
def old (j : ℕ) : d.Blocks :=
  fun i l => if i.val < j then d.probe i d.first - d.probe i l else 0

/-- Singleton tag at a given target and the first alternative. -/
def spike (target : Fin σ.N) (z : Matrix d.Row d.Col (𝓞 K)) : d.Blocks :=
  fun i l => if i = target ∧ l = d.first then z else 0

/-- Tensor accumulating probe differences. -/
def U (j : ℕ) : d.X → 𝓞 K :=
  d.stack (d.old j)

/-- Tensor holding the first probe at the target. -/
def C (target : Fin σ.N) : d.X → 𝓞 K :=
  d.stack (d.spike target (d.probe target d.first))

/-- Reference price: mask wires AL and MT, transport wire LM,
and probe-row wire MT (here use row rather than column dimension). -/
def P : ℝ :=
  dist σ.scene.A σ.scene.L * log (card d.MinusN) +
  dist σ.scene.L σ.scene.M * log (card d.DN) +
  dist σ.scene.M σ.scene.T * log (card d.PlusN) +
  dist σ.scene.M σ.scene.T * log (card d.Row)

/-! ## Basic lemmas -/

/-- Entry rule after embedding into K or reducing. -/
lemma map_stack_apply {A : Type} [CommRing A] (f : 𝓞 K →+* A)
    (z : d.Blocks) (a x i l y c b r) :
    (f ∘ d.stack z) ((a, x, (i, l, y, c), b), r) =
      if a = d.minus ∘ x ∧ b = d.plus ∘ y then
        (∏ j, f (d.R i j (y j) (x j))) * f (z i l r c)
      else 0 := by
  simp only [Function.comp_apply, stack, apply_ite f, map_mul, map_prod, map_zero]

/-- Identity transport matrices, to import some layout / size
calculations which don't use the matrices. -/
def skeleton : Cost.Data K σ :=
  { d with
    toLooseProbeData := d.toProbeData.toLooseProbeData
    R := fun _ _ => 1
    det_ne := by simp
    small := by
      intro i j y x
      have := d.h_pos i
      have := σ.zeta_pos
      have hl : |((1 : Matrix d.D d.D ℤ) y x : ℝ)| ≤ 1 := by
        rw [Matrix.one_apply]
        split <;> simp
      exact hl.trans (Real.one_le_exp (by positivity)) }

lemma layout_supp : d.layout.supp ⊆ σ.scene.sites :=
  d.skeleton.layout_supp

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data
