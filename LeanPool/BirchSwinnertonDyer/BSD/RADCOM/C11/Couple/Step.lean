/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.GVal.Step
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Couple.Pi
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.LinkCols
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Extras
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Linear.Tower
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Fam.WordOps
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
# Family coupling (B₀→C₀ extended)

`OpStep` is stage C: the word families at samples and in the limit,
with matched sections using the label.

The grading-then-limit assignment on columns is exposed by `actual`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet C11EC AG

section
variable {u : Ultrafilter ℕ} {C D : Sheet}
  [C.Ab] [C.Tensor] [C.Rectangle] [C.Length] [C.Complete] [C.ProductLength]
  [D.Ab] [D.Tensor] [D.Rectangle] [D.Length] [D.Complete]
variable {F : (UP u (fun _ => C)).Map D} [F.PP] [F.Sym]
variable {β : Beta} (S : Finset TBin) [Nonempty S] (s : ℕ → Sample C β)
variable (w : Step F β) (L : Label w.l.tgt.End GVal)

/-- Grade assignments across the uplink of `w`, for single letters and for every word. -/
structure Assign where
  /-- The grade assignment for single letters, from the stage objects to the uplink target. -/
  letter : GrAssign (C := fun _ : ℕ => C) (fun n => (s n).W) w.l.tgt
  /-- The grade assignment on word objects, for each finite nonempty index type. -/
  word (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    GrAssign (C := fun _ : ℕ => C) (fun n => (s n).W.word I) (w.l.tgt.word I)

variable [C.Linear KB] [D.Linear KB]

/-- Validity of an assignment: letter and word assignments are set up and keep the label events,
with uniqueness. -/
structure Assign.Valid (A : Assign s w) : Prop where
  setup_letter : A.letter.Setup (L.gradeSel S) (fun t => t.val)
  keeps_letter (E) : A.letter.Keeps (L.event E)
  setup (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    (A.word I).Setup (L.wordSel S I) wordBin
  keeps (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (E) :
    (A.word I).Keeps ((L.power I).event E)
  unique (I : Type) [Fintype I] [DecidableEq I] [Unique I] :
    A.letter.Reindex (A.word I) (fun n => (s n).W.id) w.l.tgt.id
  product {I J K : Type}
      [Fintype I] [DecidableEq I] [Nonempty I]
      [Fintype J] [DecidableEq J] [Nonempty J]
      [Fintype K] [DecidableEq K] [Nonempty K]
      {e : I ⊕ J ≃ K} (he : GoodSplit e) :
    (A.word I).Product (A.word J) (A.word K)
      (fun n => ((s n).W.wordSplit e).inv) (w.l.tgt.wordSplit e).inv
  actual (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (ι : Type) [Finite ι]
      {U} (hu : ∀ n, U n ≤ (((s n).W.word I).cols ι).full) :
    ((w.l.word I).cols ι).Cut (fun n => (((s n).fil.power I).cols ι).cut (U n))
      ((A.word I).cut ι U)
  lower_letter (ι : Type) [Finite ι] {U}
      (h : ∀ n p, ((s n).plane.words.letter p).Reg ((s n).W.colsCol ι) (U n) ∧
        0 ≤ ((s n).plane.words.letter p).deg ((s n).W.colsCol ι) (U n)) (p) :
    (w.unc.words.letter p).Reg (w.l.tgt.colsCol ι) (A.letter.cut ι U) ∧
    0 ≤ (w.unc.words.letter p).deg (w.l.tgt.colsCol ι) (A.letter.cut ι U)
  lower (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
      (ι : Type) [Finite ι] {U}
      (h : ∀ n (p : I → _),
        ((s n).plane.words.chart p).Reg (((s n).W.word I).colsCol ι) (U n) ∧
        0 ≤ ((s n).plane.words.chart p).deg (((s n).W.word I).colsCol ι) (U n))
      (p : I → _) :
    (w.unc.words.chart p).Reg ((w.l.tgt.word I).colsCol ι) ((A.word I).cut ι U) ∧
    0 ≤ (w.unc.words.chart p).deg ((w.l.tgt.word I).colsCol ι) ((A.word I).cut ι U)

/-- Each row of the integer vector `v` is either a coprime pair or identically zero. -/
def PathRows {I : Type} (v : I × Fin 2 → ℤ) : Prop :=
  ∀ i, IsCoprime (v (i, 0)) (v (i, 1)) ∨ ∀ j, v (i, j) = 0

/-- The stage C operator step: valid word operators at samples and limit, matched through the
assignment and the label. -/
structure OpStep (A : Assign s w)
    (P : ∀ n, WordOps (s n).W) (Q : WordOps w.l.tgt) : Prop where
  assign : A.Valid S s w L

  valid (n) : (P n).Valid (s n).plane.words
  integral (n) : (P n).Integral (s n).plane.words
  unc : Q.Valid w.unc.words
  rich : Q.Rich w.cen.words

  comm (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (E) :
    (Q.point I).Comm ((L.power I).event E)

  matchAt {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {v}
      (hv : PathRows v) :
    (A.word I).MatchAt (fun n => (P n).point I) (L.wordSel S I) wordBin (Q.point I) v

  nonneg {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
      (a v) {B d V} (ht : IsTwist B d)
      (h : Large (wordBin (S := S)) v d V) (p : I → _) :
    let X := (A.word I).grSec (fun n => (P n).point I) a v B d V
    let z := (w.l.tgt.word I).colsCol V
    (w.unc.words.chart p).Reg z X ∧ (w.cen.words.chart p).Reg z X ∧
    0 ≤ (w.unc.words.chart p).deg z X

  transverse {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
      (a) {v} (hv : PathRows v) {B d V} (ht : IsTwist B d)
      (h : Large (wordBin (S := S)) v d V)
      {p : I → PProbe} (hperp : ∀ i, ∑ j, (v (i, j) : ℝ) * (p i).x j = 0) :
    let X := (A.word I).grSec (fun n => (P n).point I) a v B d V
    let z := (w.l.tgt.word I).colsCol V
    (w.unc.words.chart p).deg z X = 0 ∧ (w.cen.words.chart p).deg z X = 0

end

/-- Task class asserting the existence of a valid grade assignment. -/
class AssignTheorem : Prop where
  exists_assign {u : Ultrafilter ℕ} {C D : Sheet}
      [C.Ab] [C.Tensor] [C.Rectangle] [C.Biexact] [C.PureRects]
      [C.Length] [C.ProductLength] [C.Complete] [C.Linear KB] [C.Compatible KB]
      [D.Ab] [D.Tensor] [D.Rectangle] [D.Biexact] [D.PureRects]
      [D.Length] [D.ProductLength] [D.Complete] [D.Linear KB] [D.Compatible KB]
      [D.Linear ℂ] [D.Compatible ℂ] [D.Tower KB ℂ]
      {F : (UP u (fun _ => C)).Map D} [F.Total] [F.PP] [F.Sym]
      [F.IsEquiv] [F.LengthPreserving] [F.Linear KB]
      {β : Beta} {S : Finset TBin} [Nonempty S] {s : ℕ → Sample C β}
      {P : ∀ n, PiData (s n).W} {w : Step F β} {L : Label w.l.tgt.End GVal}
      (hu : (u : Filter ℕ) ≤ Filter.atTop) (hs : Sample.ValidSeq u S s)
      (hw : w.Valid s) (hp : PiData.ValidSeq u S s P) (hl : GradeStep S s w L) :
    ∃ A : Assign s w, A.Valid S s w L ∧
      A.letter.Detect (fun n => (P n).point) (L.gradeSel S) (fun t => t.val)

/-- Task class asserting the existence of word operators forming a valid operator step. -/
class OpStepTheorem : Prop where
  exists_op {u : Ultrafilter ℕ} {C D : Sheet}
      [C.Ab] [C.Tensor] [C.Rectangle] [C.Biexact] [C.PureRects]
      [C.Length] [C.ProductLength] [C.Complete] [C.Linear KB] [C.Compatible KB]
      [D.Ab] [D.Tensor] [D.Rectangle] [D.Biexact] [D.PureRects]
      [D.Length] [D.ProductLength] [D.Complete] [D.Linear KB] [D.Compatible KB]
      [D.Linear ℂ] [D.Compatible ℂ] [D.Tower KB ℂ]
      {F : (UP u (fun _ => C)).Map D} [F.Total] [F.PP] [F.Sym]
      [F.IsEquiv] [F.LengthPreserving] [F.Linear KB]
      {β : Beta} {S : Finset TBin} [Nonempty S] {s : ℕ → Sample C β}
      {P : ∀ n, PiData (s n).W} {w : Step F β} {L : Label w.l.tgt.End GVal}
      (hu : (u : Filter ℕ) ≤ Filter.atTop) (hs : Sample.ValidSeq u S s)
      (hw : w.Valid s) (hp : PiData.ValidSeq u S s P) (hl : GradeStep S s w L) :
    ∃ A p Q, OpStep S s w L A p Q

end OAI.NumberTheory.BSD.RADCOM.C11
