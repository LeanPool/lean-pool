/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Reflection.Mirror.WidthLaw
public import LeanPool.ExtendedRiemannHypothesis.TensorRate.Patch
public import LeanPool.ExtendedRiemannHypothesis.TensorRate.PriceLaws
public import LeanPool.ExtendedRiemannHypothesis.TensorRate.CopyLaw
public import LeanPool.ExtendedRiemannHypothesis.TensorRate.Placement
-- For widths of finite sets and their submodularity (`Rates.wid`):
public import LeanPool.ExtendedRiemannHypothesis.TensorRate.FlatLaw

/-!
# Widths: discharging `WidthLaw` via TensorRate

Uses the same pair and triple calculation as `TensorRate.Rates.wid_laws`
(`TensorRate.FlatLaw`), here globally.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

open scoped Classical in
private def rates {K X : Type} [Field K] (correspondence : PriceCorrespondence)
    (p : Price K X) : Rates K X :=
  ⟨_, @PriceCorrespondence.rates correspondence K X _ p⟩

open scoped Classical in
private lemma eq_width {K X I : Type} [Field K] [Finite I]
    (correspondence : PriceCorrespondence) (p : Price K X)
    (A : Finset X) (f : I → X) (hf : Set.range f = A) :
    wid p A = p.width f :=
  (rates correspondence p).wid_eq id f hf

open scoped Classical in
/-- Our width API follows from TensorRate. -/
theorem widLaw_of_rates (correspondence : PriceCorrespondence) (placements : Placements)
    (copyBound : LabelCopyBound) (tri : TriangleWidthLaw) (fl : FlatLaw) : WidthLaw where
  eq_width := eq_width correspondence
  mono p := (rates correspondence p).wid_mono id
  submod := by
    intro K X _ dec
    cases Subsingleton.elim (show DecidableEq X from fun _ _ => Classical.propDecidable _) dec
    intro p A B h
    exact (rates correspondence p).wid_submodular copyBound id h
  pair p x y := by
    rw [eq_width correspondence p _ (cond · x y) (by ext; simp [or_comm, eq_comm])]
    exact (@Placements.rules placements _ _ _ (rates correspondence p)).width_pair _ _
  triple p x y z := by
    rw [eq_width correspondence p _ ![x,y,z] (by ext; simp [eq_comm]; tauto),
      le_div_iff₀' (by norm_num : (0:ℝ) < 2)]
    exact tri (rates correspondence p) ![x,y,z]
  flat p C hC f hf A hA := by
    let g (x : A) : C := ⟨x, hA x.property⟩
    have hw := fl (rates correspondence p) C hC (fun x => f x)
      (fun x y => hf x x.property y y.property) g
    have : Finset.univ.image (fun x => (g x).val) = A := by simp [g]
    rw [this] at hw
    rw [eq_width correspondence p _ (f ∘ (Subtype.val : A → Plane)) (by simp [Set.range_comp])]
    exact hw

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
