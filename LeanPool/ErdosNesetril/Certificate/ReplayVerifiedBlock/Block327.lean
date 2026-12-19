/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Replay.RowMoves326337.P000
public import LeanPool.ErdosNesetril.Replay.RowCheck326337
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block326.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block327Matrix
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock327.B0002
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock327.B0004
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock327.B0006
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock327.B0008
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block327.Rows1
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block327.Rows2
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block327.Rows3
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block327.Rows4

/-! Assemble the checked gluing rows and exact coefficients of block 327. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block327



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block327.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block327.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block327.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows032From000.Row032From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows032From000.Row033From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows032From000.Row034From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows032From000.Row035From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows032From000.Row036From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows032From000.Row037From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows032From000.Row038From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows032From000.Row039From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows040From000.Row040From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows040From000.Row041From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows040From000.Row042From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows040From000.Row043From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows040From000.Row044From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows040From000.Row045From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows040From000.Row046From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows040From000.Row047From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows048From000.Row048From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows048From000.Row049From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows048From000.Row050From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows048From000.Row051From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows048From000.Row052From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows048From000.Row053From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows048From000.Row054From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows048From000.Row055From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows056From000.Row056From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows056From000.Row057From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows056From000.Row058From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows056From000.Row059From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows056From000.Row060From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows056From000.Row061From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows056From000.Row062From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows056From000.Row063From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows064From000.Row064From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows064From000.Row065From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows064From000.Row066From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows064From000.Row067From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows064From000.Row068From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows064From000.Row069From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows064From000.Row070From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows064From000.Row071From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows072From000.Row072From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows072From000.Row073From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows072From000.Row074From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows072From000.Row075From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows072From000.Row076From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows072From000.Row077From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows072From000.Row078From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows072From000.Row079From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows080From000.Row080From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows080From000.Row081From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows080From000.Row082From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows080From000.Row083From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows080From000.Row084From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows080From000.Row085From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows080From000.Row086From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows080From000.Row087From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows088From000.Row088From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows088From000.Row089From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows088From000.Row090From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows088From000.Row091From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows088From000.Row092From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows088From000.Row093From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows088From000.Row094From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows088From000.Row095From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows096From000.Row096From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows096From000.Row097From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows096From000.Row098From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows096From000.Row099From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows096From000.Row100From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows096From000.Row101From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows096From000.Row102From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows096From000.Row103From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows104From000.Row104From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows104From000.Row105From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows104From000.Row106From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows104From000.Row107From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows104From000.Row108From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows104From000.Row109From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows104From000.Row110From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows104From000.Row111From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows112From000.Row112From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows112From000.Row113From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows112From000.Row114From000,
  EN.Certificate.ReplayGluingRows.Block327.Rows112From000.Row115From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

/-- The gluing-cell identity asserted by the stored witness. -/
abbrev gluingWitness (i j : Fin block.flags.size) : Prop :=
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j)

/-- The collection of checked gluing identities for the given flag row. -/
abbrev cellsAtRow (i : Fin block.flags.size) : Prop :=
  ∀ j, i ≤ j → gluingWitness i j

theorem cellsSlice0 : ∀ k : Fin (indexSliceWidth 116 (0 : Fin ((116 + 15) / 16))),
    cellsAtRow (indexFromSlice (0 : Fin ((116 + 15) / 16)) k) := by
  intro k
  fin_cases k
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows000From000.Row000From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows000From000.Row001From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows000From000.Row002From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows000From000.Row003From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows000From000.Row004From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows000From000.Row005From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows000From000.Row006From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows000From000.Row007From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows008From000.Row008From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows008From000.Row009From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows008From000.Row010From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows008From000.Row011From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows008From000.Row012From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows008From000.Row013From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows008From000.Row014From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows008From000.Row015From000OK

theorem cellsSlice1 : ∀ k : Fin (indexSliceWidth 116 (1 : Fin ((116 + 15) / 16))),
    cellsAtRow (indexFromSlice (1 : Fin ((116 + 15) / 16)) k) := by
  intro k
  fin_cases k
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows016From000.Row016From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows016From000.Row017From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows016From000.Row018From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows016From000.Row019From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows016From000.Row020From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows016From000.Row021From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows016From000.Row022From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows016From000.Row023From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows024From000.Row024From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows024From000.Row025From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows024From000.Row026From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows024From000.Row027From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows024From000.Row028From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows024From000.Row029From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows024From000.Row030From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows024From000.Row031From000OK

theorem cellsSlice2 : ∀ k : Fin (indexSliceWidth 116 (2 : Fin ((116 + 15) / 16))),
    cellsAtRow (indexFromSlice (2 : Fin ((116 + 15) / 16)) k) := by
  intro k
  fin_cases k
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows032From000.Row032From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows032From000.Row033From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows032From000.Row034From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows032From000.Row035From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows032From000.Row036From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows032From000.Row037From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows032From000.Row038From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows032From000.Row039From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows040From000.Row040From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows040From000.Row041From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows040From000.Row042From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows040From000.Row043From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows040From000.Row044From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows040From000.Row045From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows040From000.Row046From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows040From000.Row047From000OK

theorem cellsSlice3 : ∀ k : Fin (indexSliceWidth 116 (3 : Fin ((116 + 15) / 16))),
    cellsAtRow (indexFromSlice (3 : Fin ((116 + 15) / 16)) k) := by
  intro k
  fin_cases k
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows048From000.Row048From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows048From000.Row049From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows048From000.Row050From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows048From000.Row051From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows048From000.Row052From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows048From000.Row053From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows048From000.Row054From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows048From000.Row055From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows056From000.Row056From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows056From000.Row057From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows056From000.Row058From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows056From000.Row059From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows056From000.Row060From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows056From000.Row061From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows056From000.Row062From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows056From000.Row063From000OK

theorem cellsSlice4 : ∀ k : Fin (indexSliceWidth 116 (4 : Fin ((116 + 15) / 16))),
    cellsAtRow (indexFromSlice (4 : Fin ((116 + 15) / 16)) k) := by
  intro k
  fin_cases k
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows064From000.Row064From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows064From000.Row065From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows064From000.Row066From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows064From000.Row067From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows064From000.Row068From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows064From000.Row069From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows064From000.Row070From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows064From000.Row071From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows072From000.Row072From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows072From000.Row073From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows072From000.Row074From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows072From000.Row075From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows072From000.Row076From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows072From000.Row077From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows072From000.Row078From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows072From000.Row079From000OK

theorem cellsSlice5 : ∀ k : Fin (indexSliceWidth 116 (5 : Fin ((116 + 15) / 16))),
    cellsAtRow (indexFromSlice (5 : Fin ((116 + 15) / 16)) k) := by
  intro k
  fin_cases k
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows080From000.Row080From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows080From000.Row081From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows080From000.Row082From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows080From000.Row083From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows080From000.Row084From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows080From000.Row085From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows080From000.Row086From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows080From000.Row087From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows088From000.Row088From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows088From000.Row089From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows088From000.Row090From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows088From000.Row091From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows088From000.Row092From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows088From000.Row093From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows088From000.Row094From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows088From000.Row095From000OK

theorem cellsSlice6 : ∀ k : Fin (indexSliceWidth 116 (6 : Fin ((116 + 15) / 16))),
    cellsAtRow (indexFromSlice (6 : Fin ((116 + 15) / 16)) k) := by
  intro k
  fin_cases k
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows096From000.Row096From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows096From000.Row097From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows096From000.Row098From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows096From000.Row099From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows096From000.Row100From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows096From000.Row101From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows096From000.Row102From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows096From000.Row103From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows104From000.Row104From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows104From000.Row105From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows104From000.Row106From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows104From000.Row107From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows104From000.Row108From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows104From000.Row109From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows104From000.Row110From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows104From000.Row111From000OK

theorem cellsSlice7 : ∀ k : Fin (indexSliceWidth 116 (7 : Fin ((116 + 15) / 16))),
    cellsAtRow (indexFromSlice (7 : Fin ((116 + 15) / 16)) k) := by
  intro k
  fin_cases k
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows112From000.Row112From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows112From000.Row113From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows112From000.Row114From000OK
  · exact EN.Certificate.ReplayGluingRows.Block327.Rows112From000.Row115From000OK

theorem cellsAll : ∀ i : Fin block.flags.size, cellsAtRow i := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact cellsSlice0
  · exact cellsSlice1
  · exact cellsSlice2
  · exact cellsSlice3
  · exact cellsSlice4
  · exact cellsSlice5
  · exact cellsSlice6
  · exact cellsSlice7

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) : ∃ F G, decodeFlag root
    block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) :=
  cellsAll i j hupper


theorem flagPresent (i : Fin block.flags.size) : (decodeFlag root block.flags[i.val]).isSome := by
  obtain ⟨F, G, hF, hG, h⟩ := cellsOK i i le_rfl
  simp [hF]

/-- The flags used to form the block’s rooted graph products. -/
def flags (i : Fin block.flags.size) :
    RootedFlag root.graph root.status (Fin (block.flags[i.val]).extensionSize) :=
  (decodeFlag root block.flags[i.val]).get (flagPresent i)

theorem decode_eq (i : Fin block.flags.size) : decodeFlag root block.flags[i.val] = some (flags
    i) :=
  (Option.some_get (flagPresent i)).symm

theorem keys_eq (i j : Fin block.flags.size) (hupper : i ≤ j) :
    (flags i).replayGluing (flags j) = some (keys i j) := by
  obtain ⟨F, G, hf, hg, hkeys⟩ := cellsOK i j hupper
  rw [decode_eq i, Option.some.injEq] at hf
  rw [decode_eq j, Option.some.injEq] at hg
  rw [hf, hg]
  exact hkeys



theorem weightsOK : ∀ s ∈ block.squares.toList, 0 ≤ s.weight := by
  have h : block.squares.toList.all (fun s => decide (0 ≤ s.weight)) = true := by
    decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp h s hs)

/-- The lookup table for canonical coefficients in this certificate block. -/
def table : CoefficientTable := replayBlockTable
    EN.Certificate.ReplaySquareRows.Block327.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block327.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block327.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block327.matrixQ (reflectUpperKeys keys)
    start count h

theorem termSlice_full : termSlice 0 block.flags.size (by omega) = terms :=
  replayBlockTermsSlice_full _ _

theorem termSlice_append (start count rest : ℕ) (h : start + (count + rest) ≤ block.flags.size) :
    termSlice start (count + rest) h =
      termSlice start count (by omega) ++ termSlice (start + count) rest (by omega) :=
  replayBlockTermsSlice_append _ _ _ _ _ h

theorem terms_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate (replayTermsTable terms) (fun K => tK K H w D) := by
  rw [terms, evaluate_replayBlockTerms]
  exact table_nonneg H w D hD hmax hw


end EN.Certificate.ReplayVerifiedBlock.Block327

end
