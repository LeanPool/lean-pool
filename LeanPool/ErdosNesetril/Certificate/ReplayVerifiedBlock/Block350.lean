/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RouteLiteral
public import LeanPool.ErdosNesetril.Replay.RouteScan346350
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block350.PackedCoordinates
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block350.Routes120
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block350.Routes164
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block350.Routes224
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block350.Routes304
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block350Matrix
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block350.Rows1
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block350.Rows2
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block350.Rows3
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block350.Rows4

/-! Assemble the checked gluing rows and exact coefficients of block 350. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350

open EN.Certificate.ReplayGluingRows.Block350

/-- The prepared flag used by the gluing certificates. -/
def preparedAt (i : Fin block.flags.size) :
    RootedFlag root.graph root.status (Fin (block.flags[i.val]).extensionSize) :=
  preparedFlag root block.flags[i.val] (flagsPresent i)


end EN.Certificate.ReplayFlagActions.Block350
end

/- EN.Certificate.ReplayVerifiedBlock.Block350 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block350

open EN.Certificate.ReplayGluingRows.Block350 (flagsSize)



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block : CertificateBlock :=
  { EN.Certificate.ReplayGluingRows.Block350.block with
    squares := EN.Certificate.ReplaySquareRows.Block350.block.squares }
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block350.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  EN.Certificate.ReplayFlagActions.Block350.keys (i.cast flagsSize) (j.cast flagsSize)

/-- The flags used to form the block’s rooted graph products. -/
def flags := EN.Certificate.ReplayFlagActions.Block350.preparedAt

theorem keys_eq (i j : Fin EN.Certificate.ReplayGluingRows.Block350.block.flags.size)
    (h : i ≤ j) :
    VerifiedFlagAction.gluing
      (present := EN.Certificate.ReplayGluingRows.Block350.flagsPresent) (i, j) =
      some (EN.Certificate.ReplayFlagActions.Block350.keys
        (i.cast flagsSize) (j.cast flagsSize)) := by
  have checked := EN.Certificate.ReplayFlagActions.Block350.keys_eq
    (i.cast flagsSize) (j.cast flagsSize) ((Fin.cast_le_cast flagsSize).2 h)
  rw [Fin.leftInverse_cast flagsSize i, Fin.leftInverse_cast flagsSize j] at checked
  exact checked


theorem weightsOK : ∀ s ∈ block.squares.toList, 0 ≤ s.weight := by
  have h : block.squares.toList.all (fun s => decide (0 ≤ s.weight)) = true := by
    decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp h s hs)

/-- Read the checked rational entry at indices of the block's flag list. -/
noncomputable def matrixAtFlags (i j : Fin block.flags.size) : ℚ :=
  EN.Certificate.ReplaySquareRows.Block350.matrixQ (i.cast flagsSize) (j.cast flagsSize)

theorem matrixAtFlags_eq (i j : Fin block.flags.size) :
    matrixAtFlags i j = replaySquareCoefficient block i.val j.val :=
  VerifiedFlagAction.matrixAtFlags_eq_of_size flagsSize
    EN.Certificate.ReplaySquareRows.Block350.matrixQ
    (replaySquareCoefficient block) EN.Certificate.ReplaySquareRows.Block350.matrixQ_eq i j

/-- The lookup table for canonical coefficients in this certificate block. -/
def table : CoefficientTable := replayBlockTable
    matrixAtFlags (reflectUpperKeys keys)

private theorem nonnegativeWithGluing {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (gluingBlock : CertificateBlock) (r : TypeKey) [Nonempty (Fin r.size)]
    (squares : Array WeightedSquares)
    (present : ∀ i : Fin gluingBlock.flags.size, (decodeFlag r gluingBlock.flags[i.val]).isSome)
    (q : Fin gluingBlock.flags.size → Fin gluingBlock.flags.size → ℚ)
    (lookup : Fin gluingBlock.flags.size → Fin gluingBlock.flags.size → List PatternKey)
    (hq : ∀ i j, q i j =
      replaySquareCoefficient { gluingBlock with squares := squares } i.val j.val)
    (hlookup : ∀ i j, i ≤ j → VerifiedFlagAction.gluing (present := present) (i, j) =
      some (lookup i j))
    (hweights : ∀ s ∈ squares.toList, 0 ≤ s.weight)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate (replayBlockTable q (reflectUpperKeys lookup)) (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D { gluingBlock with squares := squares } r
    (fun i => preparedFlag r gluingBlock.flags[i.val] (present i)) q lookup hq
    (fun i j hij _ => hlookup i j hij) hweights hD hmax hw

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  nonnegativeWithGluing H w D EN.Certificate.ReplayGluingRows.Block350.block root
    EN.Certificate.ReplaySquareRows.Block350.block.squares
    EN.Certificate.ReplayGluingRows.Block350.flagsPresent matrixAtFlags keys
    matrixAtFlags_eq keys_eq weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms matrixAtFlags
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ 450) : ReplayTerms :=
  replayBlockTermsSlice ReplaySquareRows.Block350.matrixQ (reflectUpperKeys
    ReplayFlagActions.Block350.keys) start count h

theorem terms_numeric : terms =
    replayBlockTerms ReplaySquareRows.Block350.matrixQ
      (reflectUpperKeys ReplayFlagActions.Block350.keys) :=
  VerifiedFlagAction.replayBlockTerms_cast flagsSize
    ReplaySquareRows.Block350.matrixQ
    ReplayFlagActions.Block350.keys

theorem termSlice_full : termSlice 0 450 (by decide) = terms := by
  rw [terms_numeric]
  exact replayBlockTermsSlice_full _ _

theorem termSlice_append (start count rest : ℕ) (h : start + (count + rest) ≤ 450) :
    termSlice start (count + rest) h =
      termSlice start count (by omega) ++ termSlice (start + count) rest (by omega) :=
  replayBlockTermsSlice_append _ _ _ _ _ h

theorem terms_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate (replayTermsTable terms) (fun K => tK K H w D) := by
  rw [terms, evaluate_replayBlockTerms]
  exact table_nonneg H w D hD hmax hw


end EN.Certificate.ReplayVerifiedBlock.Block350
end
end
