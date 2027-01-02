/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.World.Word
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Chart.ColumnBox
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Chart.PressureDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Linear.Defs

/-! # Laws of scalar word families -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

variable {C : Sheet}

namespace Chart

/-- Integrality of scalars. -/
def Scalars {S : Shell C} (c : Chart S ℝ) (K : Type*) [Field K] [C.Linear K] : Prop :=
  ∀ ⦃A⦄, S.Ok A → ∀ a : K, c.Integral A A ((S.η A).sca a)

end Chart

namespace C11

/-- A correction coefficient: a real function of probe tuples for every word index set. -/
structure Corr (U : Type) where
  /-- The real value assigned to each tuple of probes. -/
  val {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] : (I → U) → ℝ

instance {U : Type} : Zero (Corr U) := ⟨⟨fun _ => 0⟩⟩

variable [C.Tensor] {U : Type} {W : C.Ob}

/-- The coefficient value on a column, scaled by the number of column indices. -/
def Corr.on {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (c : Corr U)
    (p : I → U) (A : (W.word I).Col) : ℝ :=
  Nat.card A.I * c.val p

/-- Visibility sets; no closedness assumed until final limit. -/
structure Vis (W : C.Ob) where
  /-- The predicate saying which cuts are visible for a given word column. -/
  mem {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] :
    (W.word I).Col → C.Cut → Prop

/-- The set of visible elements of the lattice of a column. -/
def Vis.lat {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (v : Vis W)
    (A : (W.word I).Col) : Set A.total.Lat :=
  {x | v.mem A x.val}

/-- Visibility contains all regular elements, lies below the full cut and satisfies closure
properties. -/
structure Vis.Valid (v : Vis W) (w : Words W U) : Prop where
  reg {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {p : I → U} {A : (W.word I).Col} {x} : (w.chart p).Reg A x → v.mem A x
  le {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : (W.word I).Col} {x} : v.mem A x → x ≤ A.total.full
  inf {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : (W.word I).Col} {x y} : v.mem A x → v.mem A y → v.mem A (x ⊓ y)
  sup {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : (W.word I).Col} {x y} : v.mem A x → v.mem A y → v.mem A (x ⊔ y)

namespace Words

variable (w : Words W U)

/-- Every word chart has scalars in the field `K`. -/
def Scalars (K : Type*) [Field K] [C.Linear K] : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : I → U), (w.chart p).Scalars K

/-- Every word chart has total degree zero on every column. -/
def ZeroTotal : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : I → U) (A : (W.word I).Col), (w.chart p).d A = 0

/-- All regular degrees of the word charts are nonpositive. -/
def Nonpos : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : I → U) {A : (W.word I).Col} {x}, (w.chart p).Reg A x → (w.chart p).deg A x ≤ 0

variable [C.Length] [C.Rectangle]

/-- Laws of a word family: each chart is lawful, regularity is independent of probes, and
compatibility with renaming and splitting. -/
structure Law : Prop where
  law {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : I → U) : (w.chart p).Law
  columns {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : I → U) : (w.chart p).Columns
  reg {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (p q : I → U) (A : (W.word I).Col) (x) :
    (w.chart p).Reg A x ↔ (w.chart q).Reg A x
  rename' {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    (e : J ≃ I) (p : I → U) (A : (W.word J).Col) (hi) :
    ((w.chart p).D (A.repart (W.wordRename_on e) hi)).Same ((w.chart (p ∘ e)).D A)
  boxed' {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {K : Type} [Fintype K] [DecidableEq K] [Nonempty K]
    (e : J ⊕ K ≃ I) (p : I → U) (hi) :
    (w.chart (p ∘ e ∘ Sum.inl)).Boxed (w.chart (p ∘ e ∘ Sum.inr)) (w.chart p)
      (columnBox (W.wordSplit_on e) hi)

/-- The zero probe has zero degree on regular elements and behaves as a spectator under splitting.
-/
structure Spectator [Zero U] : Prop where
  zero {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : (W.word I).Col} {x} : (w.chart (I := I) 0).Reg A x → (w.chart (I := I) 0).deg A x = 0
  cyl' {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {K : Type} [Fintype K] [DecidableEq K] [Nonempty K]
    (e : J ⊕ K ≃ I) (p : I → U) (hi) :
    p ∘ e ∘ Sum.inr = 0 →
    (w.chart (p ∘ e ∘ Sum.inl)).Cyl (w.chart (I := K) 0) (w.chart p)
      (columnBox (W.wordSplit_on e) hi)

end Words
end C11
end OAI.NumberTheory.BSD.RADCOM
