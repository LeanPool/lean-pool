/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Print.Goal

/-!
# Ordinary lattice diagonal charts

In the local realization of a printer we use a square frame and its
dual to present an apartment of ordinary points, via column scores.
Everything may vary along setup indices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Print

open Stamp OAI.NumberTheory.HeckeWeil G AR T MeasureTheory Filter
open scoped Topology

variable {I : Type 1} [Nonempty I] {K τ : Type} [Field K] [CharZero K]
    {S : Setup K I} {D : Decor τ} {A : Rows I}

open scoped Classical in
/-- A diagonal chart. -/
structure Rot (K : Type) (A : Rows I) where
  /-- Right columns. -/
  right : ∀ i, Matrix (A i) (A i) K
  /-- The left square matrix of the diagonal chart at each index. -/
  left : ∀ i, Matrix (A i) (A i) K

namespace Rot

open scoped Classical in
/-- Eventually the rotation `g` has left and right matrices inverse to each other in the given
sense, with uniformly bounded entries. -/
def Valid (S : Setup K I) (g : Rot K A) : Prop :=
  ∃ B : ℝ, ∀ᶠ i in S.u,
    (∀ [DecidableEq (A i)], (g.left i).transpose * g.right i = 1) ∧
    (∀ j k, (S.C i).scalar (g.right i j k) ≤ ↑B) ∧
    (∀ j k, (S.C i).scalar (g.left i j k) ≤ ↑B)

open scoped Classical in
/-- A real number for each row value at each setup index. -/
abbrev Levels (A : Rows I) := ∀ i, A i → ℝ

open scoped Classical in
/-- The levels `b` are eventually uniformly bounded along `S.u`. -/
def Bdd (S : Setup K I) (b : Levels A) : Prop :=
  ∃ B : ℝ, ∀ᶠ i in S.u, ∀ j, |b i j| ≤ B

open scoped Classical in
/-- The generator with score function `b i`, matrix `M i` and a single-atom view at `0`. -/
abbrev array (M : ∀ i, Matrix (A i) (A i) K) (b : Levels A) (i : I) :
    Gen K (A i) where
  X := A i
  view := .atom 0 _
  sep := fun _ _ h => h _ rfl
  s := b i
  hs := .site 0 fun _ _ h => congrArg _ (h rfl)
  mat := M i

variable (F : Printer S D) (g : Rot K A)

open scoped Classical in
/-- The left deck built from `g.left` with negated levels. -/
abbrev l (b : Levels A) := F.deck A (array g.left (-b))
open scoped Classical in
/-- The right deck built from `g.right` with levels `b`. -/
abbrev r (b : Levels A) := F.deck A (array g.right b)

open scoped Classical in
/-- The point of the right deck with levels `b`. -/
abbrev pt (b : Levels A) := F.point (g.r F b)

open scoped BigOperators

open scoped Classical in
/-- The properties of the chart: decks with bounded levels are aligned, with contraction and
displacement given by averages over levels. -/
structure Laws : Prop where
  align {b} : Bdd S b → (F.bare A).Align (g.l F b) (g.r F b)
  R {b c} {J : ℝ} : Bdd S b → Bdd S c → 0 < J →
    Tendsto (fun i => 𝔼 j, Real.exp ((c i j - b i j) / J)) S.u
      (𝓝 ((F.bare A).R (g.l F b) (g.r F c) J))
  displ {b c} (hb : Bdd S b) (hc : Bdd S c)
      (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun i => 𝔼 j, f (c i j - b i j)) S.u
      (𝓝 (∫ t, f t ∂(AR.displ (g.pt F b) (g.pt F c))))

end Rot

open scoped Classical in
/-- Diagonal charts are priced exactly on compatible printers. -/
class LatticeGoal : Prop where
  rot {I : Type 1} [Nonempty I] {K τ : Type} [Field K] [CharZero K]
      {S : Setup K I} {D : Decor τ} {A : Rows I}
      {s : Spec S} {r : Ribbon s D} {F : Printer S D} [F.Works]
      (test : F.Tested r) (g : Rot K A) :
    g.Valid S → g.Laws F

end OAI.NumberTheory.BSD.RADCOM.Print
