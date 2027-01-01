/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Price.Defs
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Layout.Basic
public import Mathlib.Data.EReal.Operations

/-! # Score sector definitions -/

@[expose] public section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S I K X Y : Type}

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

open scoped Classical in
/-- Same histogram at every site, i.e., at each site independently
the tuples of local labels differ at most by permutation. -/
def SameHist (L : Layout S X) (x y : I → X) : Prop :=
  ∀ s, ∃ e : Equiv.Perm I, ∀ i, L.rel s (x i) (y (e i))

open scoped Classical in
/-- Additive score invariant on each multi-histogram. Holds for
sums of local real-valued scores. -/
def IsScore (L : Layout S X) (w : X → ℝ) : Prop :=
  ∀ ⦃I : Type⦄ [Fintype I] ⦃x y : I → X⦄,
    L.SameHist x y → ∑ i, w (x i) = ∑ i, w (y i)

end OAI.NumberTheory.Transcendence.Tensor.Layout

namespace OAI.NumberTheory.RankCircuits.ScoreSector

open scoped Classical in
/-- A sector trial on layout `L` is a finite layout with rows of words,
i.e., labels told locally how to fill a power of `L`. -/
structure Trial (L : Layout S X) where
  /-- The finite nonempty index type of the words. -/
  I : Type
  [fintypeI : Fintype I]
  [nonemptyI : Nonempty I]
  /-- The finite type on which the words are defined. -/
  A : Type
  [finiteA : Finite A]
  /-- The layout of `S` on the type `A`. -/
  M : Layout S A
  /-- The word in `X` for each letter of `A` and index, local by `loc`. -/
  word : A → I → X
  loc (i : I) : M.Local L (fun a => word a i)

namespace Trial

open scoped Classical in
attribute [instance] Trial.fintypeI Trial.nonemptyI Trial.finiteA

variable {L : Layout S X} (t : Trial L)

open scoped Classical in
/-- Length, always positive. -/
def len : ℕ := Fintype.card t.I

open scoped Classical in
/-- Total score function on rows. -/
def score (w : X → ℝ) (a : t.A) : ℝ := ∑ i, w (t.word a i)

open scoped Classical in
/-- Trial tensor induced from a tensor. -/
def read [CommMonoid K] (T : X → K) (a : t.A) : K := ∏ i, T (t.word a i)

open scoped Classical in
/-- The defining admissibility condition for a sector trial:
the total score doesn't depend on the row. -/
def Flat (w : X → ℝ) : Prop := ∀ a b, t.score w a = t.score w b

open scoped Classical in
/-- The histograms of the letters in the row are row-independent. -/
def Hist : Prop := ∀ a b, L.SameHist (t.word a) (t.word b)

open scoped Classical in
/-- Per-copy value of a trial: price of the trial tensor using
`P.real`, plus score (use any nonzero row), normalized by length.
Only for use on nonzero trials (`real` defaults to zero otherwise). -/
def payoff [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} (P : Price W v)
    (w : X → ℝ) (T : X → K) (a : t.A) : ℝ :=
  (P.real t.M (t.read T) + t.score w a) / t.len

open scoped Classical in
/-- Change placement. -/
def map {S' : Type} (f : S → S') : Trial (L.map f) where
  I := t.I
  A := t.A
  M := t.M.map f
  word := t.word
  loc i := (t.loc i).map f

end Trial
end OAI.NumberTheory.RankCircuits.ScoreSector

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.RankCircuits.ScoreSector

open scoped Classical in
/-- Sector price of a scored tensor on a layout (not necessarily
finite). Supremum over nonzero flat trials, of price plus total
score divided (as a whole) by length. -/
def sector [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    (P : Price W v) (L : Layout S X) (w : X → ℝ) (T : X → K) : EReal :=
  ⨆ (t : Trial L) (_ : t.Flat w) (a : t.A) (_ : t.read T a ≠ 0),
    (t.payoff P w T a : EReal)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open scoped Classical in
attribute [irreducible] OAI.NumberTheory.ExtendedRiemannHypothesis.Price.sector
