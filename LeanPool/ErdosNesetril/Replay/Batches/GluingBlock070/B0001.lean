/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block059.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000

public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000



public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0000

public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplateBridge
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P061

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block070.Rows008From000

open EN.Certificate.ReplayGluingRows.Block070
    EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v01308 v02064;v04078 v04570 v05503 v06416;v04085 v04577 v05510 v06423;v01371 v0214\
    8;v04097 v04595 v05538 v06458;v01328 v02082;v04228 v05840 v06227 v08676;v01307 v02062;v04221 v\
    05833 v06220 v08669;v01370 v02145;v04237 v05849 v06248 v08704;v04244 v05856 v06241 v08711;v043\
    35 v06681 v06681 v09196;v04329 v06667 v06674 v09190;v04348 v06695 v06702 v09216;v02538 v02701;\
    v05420 v06220 v09519 v09643;v05427 v06227 v09526 v09650;v02550 v02680;v05434 v06241 v09533 v09\
    664;v02544 v02667;v05441 v06248 v09532 v09657"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;v01308/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0000.maskMove0 v02064/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa\
      4c1b7.MaskMoves.Part0000.maskMove35;v04078/EN.Certificate.ReplayGluingRows.Block070.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v04570/EN.Certificate.ReplayGluingRows.\
      Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v05503/EN.Certificate.Repl\
      ayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v06416/EN.Ce\
      rtificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove15\
      0;v04085/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove57 v04577/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Ma\
      skMoves.Part0000.maskMove94 v05510/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0000.maskMove113 v06423/EN.Certificate.ReplayGluingRows.Block07\
      0.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v01371/EN.Certificate.ReplayGlui\
      ngRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove0 v02148/EN.Certificat\
      e.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v04097/\
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
      ove55 v04595/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0000.maskMove92 v05538/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0000.maskMove113 v06458/EN.Certificate.ReplayGluingRows.Block070.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v01328/EN.Certificate.ReplayGluingRows.Bl\
      ock070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove0 v02082/EN.Certificate.ReplayG\
      luingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v04228/EN.Certif\
      icate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v05\
      840/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
      askMove95 v06227/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0000.maskMove117 v08676/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0001.maskMove151;v01307/EN.Certificate.ReplayGluingRows.Block070.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove0 v02062/EN.Certificate.ReplayGluingRows\
      .Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v04221/EN.Certificate.Rep\
      layGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v05833/EN.Ce\
      rtificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9\
      5 v06220/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove117 v08669/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.M\
      askMoves.Part0001.maskMove151;v01370/EN.Certificate.ReplayGluingRows.Block070.SharedRows\
      b657caa4c1b7.MaskMoves.Part0000.maskMove0 v02145/EN.Certificate.ReplayGluingRows.Block07\
      0.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v04237/EN.Certificate.ReplayGluin\
      gRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v05849/EN.Certificat\
      e.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v06248/\
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
      ove117 v08704/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.\
      Part0001.maskMove151;v04244/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c\
      1b7.MaskMoves.Part0000.maskMove61 v05856/EN.Certificate.ReplayGluingRows.Block070.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v06241/EN.Certificate.ReplayGluingRows.Bl\
      ock070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v08711/EN.Certificate.Repla\
      yGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151;v04335/EN.Cer\
      tificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 \
      v06681/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      0.maskMove99 v06681/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0000.maskMove121 v09196/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb65\
      7caa4c1b7.MaskMoves.Part0001.maskMove152;v04329/EN.Certificate.ReplayGluingRows.Block070\
      .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v06667/EN.Certificate.ReplayGluing\
      Rows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v06674/EN.Certificate\
      .ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v09190/\
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
      ove152;v04348/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.\
      Part0000.maskMove68 v06695/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0000.maskMove99 v06702/EN.Certificate.ReplayGluingRows.Block070.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v09216/EN.Certificate.ReplayGluingRows.Bl\
      ock070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152;v02538/EN.Certificate.Repla\
      yGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove14 v02701/EN.Cert\
      ificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove42;v\
      05420/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
      .maskMove79 v06220/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0000.maskMove109 v09519/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0001.maskMove137 v09643/EN.Certificate.ReplayGluingRows.Block070.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162;v05427/EN.Certificate.ReplayGluing\
      Rows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v06227/EN.Certificate\
      .ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v09526/\
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
      ove137 v09650/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.\
      Part0001.maskMove162;v02550/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c\
      1b7.MaskMoves.Part0000.maskMove17 v02680/EN.Certificate.ReplayGluingRows.Block070.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove42;v05434/EN.Certificate.ReplayGluingRows.Bl\
      ock070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v06241/EN.Certificate.Replay\
      GluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v09533/EN.Cert\
      ificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137 \
      v09664/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      1.maskMove162;v02544/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0000.maskMove20 v02667/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb65\
      7caa4c1b7.MaskMoves.Part0000.maskMove42;v05441/EN.Certificate.ReplayGluingRows.Block070.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v06248/EN.Certificate.ReplayGluingR\
      ows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v09532/EN.Certificate\
      .ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138 v09657/\
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
      ove162"

/-- The block column at an offset from column 000 in row 012. -/
noncomputable def Row012From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 012 from column 000. -/
abbrev Row012From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 12) (Row012From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row012From000Witnesses[j.val]?.getD []) (Row012From000[j.val]?.getD ([], [])).1 = true

theorem Row012From000Slice0Cell0 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0000.template27
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell1 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0000.template28
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell2 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0000.template28
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell3 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0000.template27
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell4 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0000.template28
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell5 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0000.template29
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell6 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0000.template30
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell7 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0000.template29
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell8 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0000.template30
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell9 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0000.template29
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell10 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0000.template30
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell11 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0000.template30
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell12 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0000.template31
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell13 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0000.template31
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell14 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0000.template31
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell15 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (0 : Fin ((22 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template32
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0 : ∀ j : Fin (indexSliceWidth 22 (0 : Fin ((22 + 15) / 16))),
    Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice (0 : Fin ((22 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row012From000Slice0Cell0
  · exact Row012From000Slice0Cell1
  · exact Row012From000Slice0Cell2
  · exact Row012From000Slice0Cell3
  · exact Row012From000Slice0Cell4
  · exact Row012From000Slice0Cell5
  · exact Row012From000Slice0Cell6
  · exact Row012From000Slice0Cell7
  · exact Row012From000Slice0Cell8
  · exact Row012From000Slice0Cell9
  · exact Row012From000Slice0Cell10
  · exact Row012From000Slice0Cell11
  · exact Row012From000Slice0Cell12
  · exact Row012From000Slice0Cell13
  · exact Row012From000Slice0Cell14
  · exact Row012From000Slice0Cell15

theorem Row012From000Slice1Cell0 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (1 : Fin ((22 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (1 : Fin ((22 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template33
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (1 : Fin ((22 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (1 : Fin ((22 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice1Cell1 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (1 : Fin ((22 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (1 : Fin ((22 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template33
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (1 : Fin ((22 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (1 : Fin ((22 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice1Cell2 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (1 : Fin ((22 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (1 : Fin ((22 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template32
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (1 : Fin ((22 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (1 : Fin ((22 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice1Cell3 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (1 : Fin ((22 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (1 : Fin ((22 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template33
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (1 : Fin ((22 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (1 : Fin ((22 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice1Cell4 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (1 : Fin ((22 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (1 : Fin ((22 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template32
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (1 : Fin ((22 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (1 : Fin ((22 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice1Cell5 : Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice
    (1 : Fin ((22 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 34) 12 (indexFromSlice (1 : Fin ((22 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template33
      (Row012From000Witnesses[(indexAfter (n := 34) 12 (indexFromSlice (1 : Fin ((22 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 34) 12 (indexFromSlice (1 : Fin ((22 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice1 : ∀ j : Fin (indexSliceWidth 22 (1 : Fin ((22 + 15) / 16))),
    Row012From000Claim (indexAfter (n := 34) 12 (indexFromSlice (1 : Fin ((22 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row012From000Slice1Cell0
  · exact Row012From000Slice1Cell1
  · exact Row012From000Slice1Cell2
  · exact Row012From000Slice1Cell3
  · exact Row012From000Slice1Cell4
  · exact Row012From000Slice1Cell5

theorem Row012From000Tail : ∀ j : Fin 22, Row012From000Claim (indexAfter (n := 34) 12 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row012From000Slice0
  · exact Row012From000Slice1

theorem Row012From000Check : ∀ j : Fin 34, 12 ≤ j.val + 0 → Row012From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 12) Row012From000Tail j hupper


theorem Row012From000OK (j : Fin 34) (hupper : 12 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 12).val] = some F ∧
      decodeFlag root block.flags[(Row012From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row012From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row012From000Check j hupper)



/-- The pattern keys and flag relabelings for row 013 starting at column 000. -/
noncomputable def Row013From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;v15992 v16153 v16348 v16580 v16348 v16580 v18253 v18679 v16822 v21716 v1830\
      8 v22282 v18308 v22282 v25696 v25921;v15993 v16154 v16349 v16581 v16356 v16589 v18255 v1\
      8681 v16817 v21709 v18299 v22272 v18316 v22291 v25698 v25923;v04097 v04595 v05566 v06493\
      \x3bv15995 v16157 v16353 v16586 v16357 v16591 v18259 v18686 v16825 v21721 v18314 v22289 \
      v18320 v22296 v25703 v25929;v04084 v04574 v05557 v06476;v16034 v16468 v16552 v17788 v169\
      49 v18523 v22192 v22766 v17119 v22329 v18711 v22958 v19116 v26181 v26293 v30532;v04077 v\
      04568 v05501 v06413;v16033 v16467 v16551 v17787 v16935 v18513 v22182 v22755 v17118 v2232\
      7 v18710 v22956 v19108 v26163 v26284 v30520;v04096 v04592 v05564 v06490;v16036 v16470 v1\
      6555 v17792 v16950 v18524 v22193 v22768 v17122 v22333 v18714 v22964 v19117 v26182 v2629\
      5 v30534;v16037 v16471 v16554 v17793 v16952 v18526 v22196 v22772 v17120 v22330 v18712 v2\
      2960 v19118 v26183 v26294 v30537;v16067 v16619 v16619 v17869 v17181 v18749 v22368 v2302\
      4 v17181 v22368 v18749 v23024 v19276 v26347 v26347 v30599;v16066 v16617 v16618 v17868 v1\
      7168 v18737 v22358 v23011 v17180 v22366 v18747 v23022 v19268 v26319 v26329 v30587;v1606\
      9 v16621 v16622 v17872 v17182 v18750 v22369 v23026 v17184 v22372 v18754 v23030 v19277 v2\
      6348 v26351 v30601;v05420 v06220 v07576 v07833;v16334 v16551 v18217 v18634 v17112 v1732\
      2 v20137 v20416 v24550 v25165 v27521 v28324 v24897 v25374 v29112 v29244;v16335 v16552 v1\
      8218 v18635 v17113 v17323 v20136 v20415 v24545 v25156 v27511 v28313 v24896 v25373 v2911\
      0 v29242;v05434 v06241 v07580 v07766;v16336 v16554 v18222 v18640 v17114 v17325 v20138 v2\
      0418 v24551 v25167 v27522 v28326 v24899 v25376 v29094 v29226;v05441 v06248 v07587 v07799\
      \x3bv16337 v16555 v18223 v18641 v17115 v17326 v20139 v20419 v24552 v25168 v27523 v28327 \
      v24900 v25377 v29102 v29234"

/-- Consecutive entries of Row013From000Witnesses, part 0. -/
noncomputable def Row013From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;v15992/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0001.maskMove186 v16153/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0001.maskMove219 v16348/EN.Certificate.ReplayGluingRows.Block070.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v16580/EN.Certificate.ReplayGluing\
      Rows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v16348/EN.Certificat\
      e.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v16580\
      /EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
      Move294 v18253/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0002.maskMove307 v18679/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0002.maskMove325 v16822/EN.Certificate.ReplayGluingRows.Block070.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v21716/EN.Certificate.ReplayGluingRows\
      .Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 v18308/EN.Certificate.Re\
      playGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v22282/EN.\
      Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
      400 v18308/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0003.maskMove414 v22282/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0003.maskMove430 v25696/EN.Certificate.ReplayGluingRows.Block070.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0003.maskMove443 v25921/EN.Certificate.ReplayGluingRows.Blo\
      ck070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove460;v15993/EN.Certificate.Replay\
      GluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189 v16154/EN.Cert\
      ificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 \
      v16349/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      1.maskMove249 v16581/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0002.maskMove264 v16356/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0002.maskMove280 v16589/EN.Certificate.ReplayGluingRows.Block07\
      0.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v18255/EN.Certificate.ReplayGlui\
      ngRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v18681/EN.Certific\
      ate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v168\
      17/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
      skMove341 v21709/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0002.maskMove367 v18299/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0003.maskMove388 v22272/EN.Certificate.ReplayGluingRows.Block070.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v18316/EN.Certificate.ReplayGluingRo\
      ws.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v22291/EN.Certificate.\
      ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v25698/E\
      N.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
      ve442 v25923/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0003.maskMove459;v04097/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0000.maskMove58 v04595/EN.Certificate.ReplayGluingRows.Block070.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v05566/EN.Certificate.ReplayGluingRows.Bl\
      ock070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167 v06493/EN.Certificate.Repla\
      yGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179;v15995/EN.Cer\
      tificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove18\
      6 v16157/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      001.maskMove219 v16353/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.M\
      askMoves.Part0001.maskMove249 v16586/EN.Certificate.ReplayGluingRows.Block070.SharedRows\
      b657caa4c1b7.MaskMoves.Part0002.maskMove264 v16357/EN.Certificate.ReplayGluingRows.Block\
      070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v16591/EN.Certificate.ReplayGl\
      uingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v18259/EN.Certif\
      icate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v1\
      8686/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
      maskMove324 v16825/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0002.maskMove340 v21721/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0002.maskMove366 v18314/EN.Certificate.ReplayGluingRows.Block070.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v22289/EN.Certificate.ReplayGluing\
      Rows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v18320/EN.Certificat\
      e.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v22296\
      /EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
      Move430 v25703/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0003.maskMove442 v25929/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0003.maskMove459;v04084/EN.Certificate.ReplayGluingRows.Block070.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v04574/EN.Certificate.ReplayGluingRows.\
      Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v05557/EN.Certificate.Rep\
      layGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167 v06476/EN.C\
      ertificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
      79;v16034/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part\
      0001.maskMove192 v16468/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0001.maskMove225 v16552/EN.Certificate.ReplayGluingRows.Block070.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0001.maskMove251 v17788/EN.Certificate.ReplayGluingRows.Bloc\
      k070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v16949/EN.Certificate.ReplayG\
      luingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v18523/EN.Certi\
      ficate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v\
      22192/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
      .maskMove308 v22766/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0002.maskMove326 v17119/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb65\
      7caa4c1b7.MaskMoves.Part0002.maskMove343 v22329/EN.Certificate.ReplayGluingRows.Block070\
      .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v18711/EN.Certificate.ReplayGluin\
      gRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v22958/EN.Certifica\
      te.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove401 v1911\
      6/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mas\
      kMove415 v26181/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0003.maskMove431 v26293/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa\
      4c1b7.MaskMoves.Part0003.maskMove444 v30532/EN.Certificate.ReplayGluingRows.Block070.Sha\
      redRowsb657caa4c1b7.MaskMoves.Part0003.maskMove461;v04077/EN.Certificate.ReplayGluingRow\
      s.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v04568/EN.Certificate.Re\
      playGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v05501/EN.\
      Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
      167 v06413/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0001.maskMove179;v16033/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0001.maskMove192 v16467/EN.Certificate.ReplayGluingRows.Block070.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v16551/EN.Certificate.ReplayGluingRows.Blo\
      ck070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v17787/EN.Certificate.Replay\
      GluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v16935/EN.Cert\
      ificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 \
      v18513/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      2.maskMove296 v22182/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0002.maskMove308 v22755/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0002.maskMove326 v17118/EN.Certificate.ReplayGluingRows.Block07\
      0.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v22327/EN.Certificate.ReplayGlui\
      ngRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v18710/EN.Certific\
      ate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v229\
      56/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
      skMove401 v19108/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0003.maskMove415 v26163/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0003.maskMove431 v26284/EN.Certificate.ReplayGluingRows.Block070.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445 v30520/EN.Certificate.ReplayGluingRo\
      ws.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove461;v04096/EN.Certificate.\
      ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v04592/EN\
      .Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
      e114 v05564/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0001.maskMove167 v06490/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0001.maskMove179;v16036/EN.Certificate.ReplayGluingRows.Block070.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0001.maskMove192 v16470/EN.Certificate.ReplayGluingRows.Bl\
      ock070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v16555/EN.Certificate.Repla\
      yGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v17792/EN.Cer\
      tificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove26\
      6 v16950/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      002.maskMove281 v18524/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.M\
      askMoves.Part0002.maskMove296 v22193/EN.Certificate.ReplayGluingRows.Block070.SharedRows\
      b657caa4c1b7.MaskMoves.Part0002.maskMove308 v22768/EN.Certificate.ReplayGluingRows.Block\
      070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v17122/EN.Certificate.ReplayGl\
      uingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v22333/EN.Certif\
      icate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v1\
      8714/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
      maskMove389 v22964/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0003.maskMove401 v19117/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0003.maskMove415 v26182/EN.Certificate.ReplayGluingRows.Block070.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v26295/EN.Certificate.ReplayGluing\
      Rows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444 v30534/EN.Certificat\
      e.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove461;v16037\
      /EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
      Move192 v16471/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0001.maskMove225 v16554/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0001.maskMove251 v17793/EN.Certificate.ReplayGluingRows.Block070.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v16952/EN.Certificate.ReplayGluingRows\
      .Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v18526/EN.Certificate.Re\
      playGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v22196/EN.\
      Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
      308 v22772/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0002.maskMove326 v17120/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0002.maskMove343 v22330/EN.Certificate.ReplayGluingRows.Block070.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v18712/EN.Certificate.ReplayGluingRows.Blo\
      ck070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v22960/EN.Certificate.Replay\
      GluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove401 v19118/EN.Cert\
      ificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 \
      v26183/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      3.maskMove431 v26294/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0003.maskMove444 v30537/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0003.maskMove461;v16067/EN.Certificate.ReplayGluingRows.Block07\
      0.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v16619/EN.Certificate.ReplayGlui\
      ngRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v16619/EN.Certific\
      ate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v178\
      69/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
      skMove268 v17181/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0002.maskMove282 v18749/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0002.maskMove297 v22368/EN.Certificate.ReplayGluingRows.Block070.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v23024/EN.Certificate.ReplayGluingRo\
      ws.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v17181/EN.Certificate.\
      ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v22368/E\
      N.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
      ve371 v18749/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0003.maskMove391 v23024/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0003.maskMove402 v19276/EN.Certificate.ReplayGluingRows.Block070.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v26347/EN.Certificate.ReplayGluingRows.B\
      lock070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v26347/EN.Certificate.Repl\
      ayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove446 v30599/EN.Ce\
      rtificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove46\
      2;v16066/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      001.maskMove196 v16617/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.M\
      askMoves.Part0001.maskMove229 v16618/EN.Certificate.ReplayGluingRows.Block070.SharedRows\
      b657caa4c1b7.MaskMoves.Part0001.maskMove253 v17868/EN.Certificate.ReplayGluingRows.Block\
      070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v17168/EN.Certificate.ReplayGl\
      uingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v18737/EN.Certif\
      icate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v2\
      2358/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
      maskMove309 v23011/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0002.maskMove327 v17180/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0002.maskMove345 v22366/EN.Certificate.ReplayGluingRows.Block070.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v18747/EN.Certificate.ReplayGluing\
      Rows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v23022/EN.Certificat\
      e.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v19268\
      /EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
      Move416 v26319/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0003.maskMove432 v26329/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0003.maskMove446 v30587/EN.Certificate.ReplayGluingRows.Block070.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462"

/-- Consecutive entries of Row013From000Witnesses, part 1. -/
noncomputable def Row013From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v16069/EN.Certificate.ReplayGluingRows\
      .Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v16621/EN.Certificate.Re\
      playGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v16622/EN.\
      Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
      253 v17872/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0002.maskMove268 v17182/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0002.maskMove282 v18750/EN.Certificate.ReplayGluingRows.Block070.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v22369/EN.Certificate.ReplayGluingRows.Blo\
      ck070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v23026/EN.Certificate.Replay\
      GluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v17184/EN.Cert\
      ificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 \
      v22372/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      2.maskMove371 v18754/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0003.maskMove391 v23030/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0003.maskMove402 v19277/EN.Certificate.ReplayGluingRows.Block07\
      0.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v26348/EN.Certificate.ReplayGlui\
      ngRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v26351/EN.Certific\
      ate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove446 v306\
      01/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
      skMove462;v05420/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0000.maskMove85 v06220/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa\
      4c1b7.MaskMoves.Part0001.maskMove144 v07576/EN.Certificate.ReplayGluingRows.Block070.Sha\
      redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169 v07833/EN.Certificate.ReplayGluingRow\
      s.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181;v16334/EN.Certificate.R\
      eplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v16551/EN\
      .Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
      e241 v18217/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0002.maskMove260 v18634/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0002.maskMove274 v17112/EN.Certificate.ReplayGluingRows.Block070.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v17322/EN.Certificate.ReplayGluingRows.Bl\
      ock070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v20137/EN.Certificate.Repla\
      yGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v20416/EN.Cer\
      tificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove33\
      3 v24550/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      002.maskMove354 v25165/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.M\
      askMoves.Part0002.maskMove381 v27521/EN.Certificate.ReplayGluingRows.Block070.SharedRows\
      b657caa4c1b7.MaskMoves.Part0003.maskMove395 v28324/EN.Certificate.ReplayGluingRows.Block\
      070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v24897/EN.Certificate.ReplayGl\
      uingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v25374/EN.Certif\
      icate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437 v2\
      9112/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
      maskMove452 v29244/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0003.maskMove468;v16335/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657\
      caa4c1b7.MaskMoves.Part0001.maskMove212 v16552/EN.Certificate.ReplayGluingRows.Block070.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v18218/EN.Certificate.ReplayGluing\
      Rows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v18635/EN.Certificat\
      e.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v17113\
      /EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
      Move287 v17323/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0002.maskMove301 v20136/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0002.maskMove316 v20415/EN.Certificate.ReplayGluingRows.Block070.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v24545/EN.Certificate.ReplayGluingRows\
      .Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove357 v25156/EN.Certificate.Re\
      playGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v27511/EN.\
      Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
      395 v28313/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0003.maskMove407 v24896/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0003.maskMove420 v25373/EN.Certificate.ReplayGluingRows.Block070.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0003.maskMove437 v29110/EN.Certificate.ReplayGluingRows.Blo\
      ck070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove452 v29242/EN.Certificate.Replay\
      GluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468;v05434/EN.Cert\
      ificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v\
      06241/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
      .maskMove144 v07580/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0001.maskMove170 v07766/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb65\
      7caa4c1b7.MaskMoves.Part0001.maskMove181;v16336/EN.Certificate.ReplayGluingRows.Block070\
      .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211 v16554/EN.Certificate.ReplayGluin\
      gRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v18222/EN.Certifica\
      te.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v1864\
      0/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mas\
      kMove274 v17114/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0002.maskMove287 v17325/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa\
      4c1b7.MaskMoves.Part0002.maskMove301 v20138/EN.Certificate.ReplayGluingRows.Block070.Sha\
      redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v20418/EN.Certificate.ReplayGluingRow\
      s.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v24551/EN.Certificate.R\
      eplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove356 v25167/EN\
      .Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
      e381 v27522/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0003.maskMove395 v28326/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0003.maskMove407 v24899/EN.Certificate.ReplayGluingRows.Block070.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v25376/EN.Certificate.ReplayGluingRows.Bl\
      ock070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437 v29094/EN.Certificate.Repla\
      yGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove452 v29226/EN.Cer\
      tificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468\
      \x3bv05441/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0000.maskMove86 v06248/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0001.maskMove144 v07587/EN.Certificate.ReplayGluingRows.Block070.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0001.maskMove169 v07799/EN.Certificate.ReplayGluingRows.Bloc\
      k070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181;v16337/EN.Certificate.ReplayG\
      luingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211 v16555/EN.Certi\
      ficate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v\
      18223/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
      .maskMove260 v18641/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0002.maskMove274 v17115/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb65\
      7caa4c1b7.MaskMoves.Part0002.maskMove287 v17326/EN.Certificate.ReplayGluingRows.Block070\
      .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v20139/EN.Certificate.ReplayGluin\
      gRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v20419/EN.Certifica\
      te.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v2455\
      2/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mas\
      kMove356 v25168/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0002.maskMove381 v27523/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa\
      4c1b7.MaskMoves.Part0003.maskMove395 v28327/EN.Certificate.ReplayGluingRows.Block070.Sha\
      redRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v24900/EN.Certificate.ReplayGluingRow\
      s.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v25377/EN.Certificate.R\
      eplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437 v29102/EN\
      .Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
      e452 v29234/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0003.maskMove468"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  Row013From000WitnessesChunk0 ++ Row013From000WitnessesChunk1

/-- The block column at an offset from column 000 in row 013. -/
noncomputable def Row013From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 013 from column 000. -/
abbrev Row013From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 13) (Row013From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row013From000Witnesses[j.val]?.getD []) (Row013From000[j.val]?.getD ([], [])).1 = true

theorem Row013From000Slice0Cell0 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template34
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell1 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template34
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell2 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template35
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell3 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template34
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell4 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template36
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell5 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template37
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell6 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template36
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell7 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template37
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell8 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template36
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell9 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template37
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell10 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template37
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell11 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template38
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell12 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template38
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell13 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template38
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell14 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template39
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell15 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (0 : Fin ((21 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template40
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0 : ∀ j : Fin (indexSliceWidth 21 (0 : Fin ((21 + 15) / 16))),
    Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice (0 : Fin ((21 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row013From000Slice0Cell0
  · exact Row013From000Slice0Cell1
  · exact Row013From000Slice0Cell2
  · exact Row013From000Slice0Cell3
  · exact Row013From000Slice0Cell4
  · exact Row013From000Slice0Cell5
  · exact Row013From000Slice0Cell6
  · exact Row013From000Slice0Cell7
  · exact Row013From000Slice0Cell8
  · exact Row013From000Slice0Cell9
  · exact Row013From000Slice0Cell10
  · exact Row013From000Slice0Cell11
  · exact Row013From000Slice0Cell12
  · exact Row013From000Slice0Cell13
  · exact Row013From000Slice0Cell14
  · exact Row013From000Slice0Cell15

theorem Row013From000Slice1Cell0 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (1 : Fin ((21 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (1 : Fin ((21 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template40
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (1 : Fin ((21 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (1 : Fin ((21 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice1Cell1 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (1 : Fin ((21 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (1 : Fin ((21 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template39
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (1 : Fin ((21 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (1 : Fin ((21 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice1Cell2 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (1 : Fin ((21 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (1 : Fin ((21 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template40
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (1 : Fin ((21 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (1 : Fin ((21 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice1Cell3 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (1 : Fin ((21 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (1 : Fin ((21 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template39
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (1 : Fin ((21 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (1 : Fin ((21 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice1Cell4 : Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice
    (1 : Fin ((21 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 34) 13 (indexFromSlice (1 : Fin ((21 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template40
      (Row013From000Witnesses[(indexAfter (n := 34) 13 (indexFromSlice (1 : Fin ((21 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 34) 13 (indexFromSlice (1 : Fin ((21 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice1 : ∀ j : Fin (indexSliceWidth 21 (1 : Fin ((21 + 15) / 16))),
    Row013From000Claim (indexAfter (n := 34) 13 (indexFromSlice (1 : Fin ((21 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row013From000Slice1Cell0
  · exact Row013From000Slice1Cell1
  · exact Row013From000Slice1Cell2
  · exact Row013From000Slice1Cell3
  · exact Row013From000Slice1Cell4

theorem Row013From000Tail : ∀ j : Fin 21, Row013From000Claim (indexAfter (n := 34) 13 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row013From000Slice0
  · exact Row013From000Slice1

theorem Row013From000Check : ∀ j : Fin 34, 13 ≤ j.val + 0 → Row013From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 13) Row013From000Tail j hupper


theorem Row013From000OK (j : Fin 34) (hupper : 13 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 13).val] = some F ∧
      decodeFlag root block.flags[(Row013From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row013From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row013From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block070.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block070.Rows008From000

open EN.Certificate.ReplayGluingRows.Block070
    EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v15997 v16159 v16361 v16595 v16361 v16595 v18262 v18689 v16816 v21710 v18301 v22\
    274 v18301 v22274 v25706 v25932;v04115 v04619 v05601 v06535;v15998 v16161 v16369 v16605 v1636\
    2 v16597 v18266 v18694 v16819 v21714 v18327 v22304 v18305 v22279 v25711 v25938;v04107 v04604 v\
    05592 v06518;v16039 v16474 v16564 v17802 v16943 v18530 v22199 v22774 v17113 v22336 v18717 v229\
    75 v19101 v26173 v26285 v30541;v04084 v04574 v05508 v06420;v16034 v16468 v16558 v17795 v16934 \
    v18514 v22183 v22756 v17112 v22328 v18716 v22966 v19099 v26162 v26283 v30521;v04114 v04616 v05\
    599 v06532;v16040 v16475 v16567 v17806 v16944 v18531 v22200 v22776 v17115 v22339 v18720 v2298\
    1 v19102 v26174 v26287 v30543;v16041 v16476 v16566 v17807 v16946 v18533 v22203 v22780 v17114 v\
    22337 v18718 v22977 v19103 v26175 v26286 v30546;v16071 v16630 v16630 v17882 v17175 v18764 v223\
    75 v23041 v17175 v22375 v18764 v23041 v19262 v26339 v26339 v30605;v16067 v16619 v16625 v17875 \
    v17167 v18739 v22359 v23013 v17174 v22367 v18756 v23032 v19260 v26318 v26328 v30588;v16072 v16\
    631 v16632 v17885 v17176 v18765 v22376 v23043 v17177 v22378 v18769 v23047 v19263 v26340 v2634\
    3 v30607;v05427 v06269 v07606 v07852;v16335 v16558 v18226 v18644 v17118 v17329 v20149 v20429 v\
    24545 v25158 v27528 v28332 v24889 v25365 v29123 v29255;v16340 v16564 v18232 v18651 v17119 v173\
    30 v20143 v20423 v24544 v25157 v27512 v28314 v24888 v25364 v29117 v29249;v05458 v06318 v07586 \
    v07773;v16341 v16566 v18240 v18661 v17120 v17332 v20150 v20425 v24546 v25160 v27529 v28334 v24\
    891 v25368 v29096 v29228;v05465 v06325 v07615 v07813;v16342 v16567 v18241 v18662 v17122 v1733\
    4 v20152 v20431 v24547 v25161 v27530 v28335 v24892 v25369 v29104 v29236"

/-- Consecutive entries of Row014From000Witnesses, part 0. -/
noncomputable def Row014From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;v15997/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskM\
    oves\
    .Part0001.maskMove191 v16159/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove224 v16361/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove250 v16595/EN.Certificate.ReplayGluingRows.Block070.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove265 v16361/EN.Certificate.ReplayGluingRows.Block070.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove280 v16595/EN.Certificate.ReplayGluingRows.B\
    lock070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v18262/EN.Certificate.ReplayGlui\
    ngRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v18689/EN.Certificate.Re\
    playGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v16816/EN.Certif\
    icate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v21710/E\
    N.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove366 \
    v18301/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move388 v22274/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove400 v18301/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove414 v22274/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove430 v25706/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove443 v25932/EN.Certificate.ReplayGluingRows.Block070.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove460;v04115/EN.Certificate.ReplayGluingRows.Block07\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v04619/EN.Certificate.ReplayGluingRows.\
    Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v05601/EN.Certificate.ReplayGlu\
    ingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167 v06535/EN.Certificate.R\
    eplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179;v15998/EN.Certi\
    ficate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove190 v16161/\
    EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove22\
    3 v16369/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove250 v16605/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove265 v16362/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove279 v16597/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove294 v18266/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove306 v18694/EN.Certificate.ReplayGluingRows.Block070.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove324 v16819/EN.Certificate.ReplayGluingRows.Block\
    070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v21714/EN.Certificate.ReplayGluingRo\
    ws.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove368 v18327/EN.Certificate.Replay\
    GluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v22304/EN.Certificat\
    e.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove400 v18305/EN.Ce\
    rtificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v222\
    79/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    430 v25711/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove442 v25938/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove459;v04107/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove58 v04604/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove114 v05592/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove167 v06518/EN.Certificate.ReplayGluingRows.Block070.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179;v16039/EN.Certificate.ReplayGluingRows.Bloc\
    k070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192 v16474/EN.Certificate.ReplayGluingR\
    ows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v16564/EN.Certificate.Repla\
    yGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v17802/EN.Certifica\
    te.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v16943/EN.C\
    ertificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v18\
    530/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e296 v22199/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove308 v22774/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove326 v17113/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0002.maskMove343 v22336/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0002.maskMove369 v18717/EN.Certificate.ReplayGluingRows.Block070.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0003.maskMove389 v22975/EN.Certificate.ReplayGluingRows.Block070.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove401 v19101/EN.Certificate.ReplayGluingRows.Bl\
    ock070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v26173/EN.Certificate.ReplayGluin\
    gRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v26285/EN.Certificate.Rep\
    layGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444 v30541/EN.Certifi\
    cate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove461;v04084/EN\
    .Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v0\
    4574/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve116 v05508/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove167 v06420/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove179;v16034/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove195 v16468/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove228 v16558/EN.Certificate.ReplayGluingRows.Block070.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v17795/EN.Certificate.ReplayGluingRows.Block070.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v16934/EN.Certificate.ReplayGluingRows.B\
    lock070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v18514/EN.Certificate.ReplayGlui\
    ngRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v22183/EN.Certificate.Re\
    playGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v22756/EN.Certif\
    icate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v17112/E\
    N.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 \
    v22328/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move370 v18716/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove389 v22966/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove401 v19099/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove415 v26162/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove431 v26283/EN.Certificate.ReplayGluingRows.Block070.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove444 v30521/EN.Certificate.ReplayGluingRows.Block07\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove461;v04114/EN.Certificate.ReplayGluingRows\
    .Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v04616/EN.Certificate.ReplayGlu\
    ingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v05599/EN.Certificate.R\
    eplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167 v06532/EN.Certi\
    ficate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179;v16040/\
    EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove19\
    5 v16475/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove228 v16567/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove252 v17806/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove267 v16944/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove281 v18531/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove296 v22200/EN.Certificate.ReplayGluingRows.Block070.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v22776/EN.Certificate.ReplayGluingRows.Block\
    070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v17115/EN.Certificate.ReplayGluingRo\
    ws.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v22339/EN.Certificate.Replay\
    GluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove370 v18720/EN.Certificat\
    e.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v22981/EN.Ce\
    rtificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove401 v191\
    02/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    415 v26174/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove431 v26287/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove444 v30543/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove461;v16041/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove194 v16476/EN.Certificate.ReplayGluingRows.Block070.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove227 v16566/EN.Certificate.ReplayGluingRows.Block070.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v17807/EN.Certificate.ReplayGluingRows.Blo\
    ck070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v16946/EN.Certificate.ReplayGluing\
    Rows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v18533/EN.Certificate.Repl\
    ayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v22203/EN.Certific\
    ate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v22780/EN.\
    Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v1\
    7114/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve343 v22337/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove369 v18718/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove389 v22977/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove401 v19103/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove415 v26175/EN.Certificate.ReplayGluingRows.Block070.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v26286/EN.Certificate.ReplayGluingRows.Block070.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444 v30546/EN.Certificate.ReplayGluingRows.B\
    lock070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove461;v16071/EN.Certificate.ReplayGlui\
    ngRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v16630/EN.Certificate.Re\
    playGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v16630/EN.Certif\
    icate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v17882/E\
    N.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 \
    v17175/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move282 v18764/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove297 v22375/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove309 v23041/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove327 v17175/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove345 v22375/EN.Certificate.ReplayGluingRows.Block070.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v18764/EN.Certificate.ReplayGluingRows.Block07\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v23041/EN.Certificate.ReplayGluingRows\
    .Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v19262/EN.Certificate.ReplayGl\
    uingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v26339/EN.Certificate.\
    ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v26339/EN.Cert\
    ificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove446 v30605\
    /EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove46\
    2;v16067/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove198 v16619/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove231 v16625/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove254 v17875/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove269 v17167/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove282 v18739/EN.Certificate.ReplayGluingRows.Block070.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v22359/EN.Certificate.ReplayGluingRows.Block\
    070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v23013/EN.Certificate.ReplayGluingRo\
    ws.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v17174/EN.Certificate.Replay\
    GluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v22367/EN.Certificat\
    e.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove372 v18756/EN.Ce\
    rtificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v230\
    32/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    402 v19260/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove416 v26318/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove432 v26328/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove446 v30588/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove462;v16072/EN.Certificate.ReplayGluingRows.Block070.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove198 v16631/EN.Certificate.ReplayGluingRows.Block070.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove231 v16632/EN.Certificate.ReplayGluingRows.Blo\
    ck070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v17885/EN.Certificate.ReplayGluing\
    Rows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v17176/EN.Certificate.Repl\
    ayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v18765/EN.Certific\
    ate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v22376/EN.\
    Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v2\
    3043/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve327 v17177/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove346 v22378/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove372 v18769/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove391 v23047/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove402 v19263/EN.Certificate.ReplayGluingRows.Block070.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v26340/EN.Certificate.ReplayGluingRows.Block070.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v26343/EN.Certificate.ReplayGluingRows.B\
    lock070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove446 v30607/EN.Certificate.ReplayGlui\
    ngRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462;v05427/EN.Certificate.Re\
    playGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v06269/EN.Certifi\
    cate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v07606/EN\
    .Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169 v\
    07852/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove181"

/-- Consecutive entries of Row014From000Witnesses, part 1. -/
noncomputable def Row014From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v16335/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove209 v16558/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove241 v18226/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove260 v18644/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove274 v17118/EN.Certificate.ReplayGluingRows.Block070.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v17329/EN.Certificate.ReplayGluingRows.Block070\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v20149/EN.Certificate.ReplayGluingRows.\
    Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v20429/EN.Certificate.ReplayGlu\
    ingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v24545/EN.Certificate.R\
    eplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove354 v25158/EN.Certi\
    ficate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v27528/\
    EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove39\
    5 v28332/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove407 v24889/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove420 v25365/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove437 v29123/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove452 v29255/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove468;v16340/EN.Certificate.ReplayGluingRows.Block070.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v16564/EN.Certificate.ReplayGluingRows.Block\
    070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v18232/EN.Certificate.ReplayGluingRo\
    ws.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v18651/EN.Certificate.Replay\
    GluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v17119/EN.Certificat\
    e.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v17330/EN.Ce\
    rtificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v201\
    43/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    317 v20423/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove334 v24544/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove354 v25157/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove381 v27512/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove395 v28314/EN.Certificate.ReplayGluingRows.Block070.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove407 v24888/EN.Certificate.ReplayGluingRows.Block070.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v25364/EN.Certificate.ReplayGluingRows.Blo\
    ck070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437 v29117/EN.Certificate.ReplayGluing\
    Rows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove452 v29249/EN.Certificate.Repl\
    ayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468;v05458/EN.Certific\
    ate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v06318/EN.C\
    ertificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v07\
    586/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e171 v07773/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove182;v16341/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove209 v16566/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove241 v18240/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0002.maskMove260 v18661/EN.Certificate.ReplayGluingRows.Block070.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove274 v17120/EN.Certificate.ReplayGluingRows.Block070.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v17332/EN.Certificate.ReplayGluingRows.Bl\
    ock070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove302 v20150/EN.Certificate.ReplayGluin\
    gRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove317 v20425/EN.Certificate.Rep\
    layGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v24546/EN.Certifi\
    cate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove354 v25160/EN\
    .Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v\
    27529/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskM\
    ove395 v28334/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    03.maskMove407 v24891/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove420 v25368/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove437 v29096/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0003.maskMove452 v29228/EN.Certificate.ReplayGluingRows.Block070.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0003.maskMove468;v05465/EN.Certificate.ReplayGluingRows.Block070\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v06325/EN.Certificate.ReplayGluingRows.B\
    lock070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v07615/EN.Certificate.ReplayGlui\
    ngRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170 v07813/EN.Certificate.Re\
    playGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181;v16342/EN.Certif\
    icate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211 v16567/E\
    N.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 \
    v18241/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move260 v18662/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove274 v17122/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove288 v17334/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove302 v20152/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove317 v20431/EN.Certificate.ReplayGluingRows.Block070.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v24547/EN.Certificate.ReplayGluingRows.Block07\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove356 v25161/EN.Certificate.ReplayGluingRows\
    .Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v27530/EN.Certificate.ReplayGl\
    uingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v28335/EN.Certificate.\
    ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v24892/EN.Cert\
    ificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v25369\
    /EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove43\
    7 v29104/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove452 v29236/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove468"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  Row014From000WitnessesChunk0 ++ Row014From000WitnessesChunk1

/-- The block column at an offset from column 000 in row 014. -/
noncomputable def Row014From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 014 from column 000. -/
abbrev Row014From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 14) (Row014From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row014From000Witnesses[j.val]?.getD []) (Row014From000[j.val]?.getD ([], [])).1 = true

theorem Row014From000Slice0Cell0 : Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template34
      (Row014From000Witnesses[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell1 : Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template35
      (Row014From000Witnesses[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell2 : Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template34
      (Row014From000Witnesses[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell3 : Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template36
      (Row014From000Witnesses[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell4 : Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template37
      (Row014From000Witnesses[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell5 : Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template36
      (Row014From000Witnesses[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell6 : Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template37
      (Row014From000Witnesses[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell7 : Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template36
      (Row014From000Witnesses[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell8 : Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template37
      (Row014From000Witnesses[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell9 : Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template37
      (Row014From000Witnesses[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell10 : Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template38
      (Row014From000Witnesses[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell11 : Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template38
      (Row014From000Witnesses[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell12 : Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template38
      (Row014From000Witnesses[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell13 : Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template39
      (Row014From000Witnesses[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell14 : Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template40
      (Row014From000Witnesses[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell15 : Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice
    (0 : Fin ((20 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template40
      (Row014From000Witnesses[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0 : ∀ j : Fin (indexSliceWidth 20 (0 : Fin ((20 + 15) / 16))),
    Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice (0 : Fin ((20 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row014From000Slice0Cell0
  · exact Row014From000Slice0Cell1
  · exact Row014From000Slice0Cell2
  · exact Row014From000Slice0Cell3
  · exact Row014From000Slice0Cell4
  · exact Row014From000Slice0Cell5
  · exact Row014From000Slice0Cell6
  · exact Row014From000Slice0Cell7
  · exact Row014From000Slice0Cell8
  · exact Row014From000Slice0Cell9
  · exact Row014From000Slice0Cell10
  · exact Row014From000Slice0Cell11
  · exact Row014From000Slice0Cell12
  · exact Row014From000Slice0Cell13
  · exact Row014From000Slice0Cell14
  · exact Row014From000Slice0Cell15

theorem Row014From000Slice1Cell0 : Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice
    (1 : Fin ((20 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 34) 14 (indexFromSlice (1 : Fin ((20 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template39
      (Row014From000Witnesses[(indexAfter (n := 34) 14 (indexFromSlice (1 : Fin ((20 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 34) 14 (indexFromSlice (1 : Fin ((20 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice1Cell1 : Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice
    (1 : Fin ((20 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 34) 14 (indexFromSlice (1 : Fin ((20 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template40
      (Row014From000Witnesses[(indexAfter (n := 34) 14 (indexFromSlice (1 : Fin ((20 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 34) 14 (indexFromSlice (1 : Fin ((20 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice1Cell2 : Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice
    (1 : Fin ((20 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 34) 14 (indexFromSlice (1 : Fin ((20 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template39
      (Row014From000Witnesses[(indexAfter (n := 34) 14 (indexFromSlice (1 : Fin ((20 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 34) 14 (indexFromSlice (1 : Fin ((20 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice1Cell3 : Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice
    (1 : Fin ((20 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 34) 14 (indexFromSlice (1 : Fin ((20 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template40
      (Row014From000Witnesses[(indexAfter (n := 34) 14 (indexFromSlice (1 : Fin ((20 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 34) 14 (indexFromSlice (1 : Fin ((20 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice1 : ∀ j : Fin (indexSliceWidth 20 (1 : Fin ((20 + 15) / 16))),
    Row014From000Claim (indexAfter (n := 34) 14 (indexFromSlice (1 : Fin ((20 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row014From000Slice1Cell0
  · exact Row014From000Slice1Cell1
  · exact Row014From000Slice1Cell2
  · exact Row014From000Slice1Cell3

theorem Row014From000Tail : ∀ j : Fin 20, Row014From000Claim (indexAfter (n := 34) 14 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row014From000Slice0
  · exact Row014From000Slice1

theorem Row014From000Check : ∀ j : Fin 34, 14 ≤ j.val + 0 → Row014From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 14) Row014From000Tail j hupper


theorem Row014From000OK (j : Fin 34) (hupper : 14 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 14).val] = some F ∧
      decodeFlag root block.flags[(Row014From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row014From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row014From000Check j hupper)



/-- The pattern keys and flag relabelings for row 015 starting at column 000. -/
noncomputable def Row015From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;v01445 v02275;v04126 v04641 v05664 v06633;v01407 v02198;v04243 v05855 v06311 v0\
    8774;v01370 v02145;v04237 v05849 v06276 v08732;v01444 v02273;v04220 v05832 v06353 v08830;v0422\
    7 v05839 v06346 v08837;v04359 v06753 v06753 v09283;v04348 v06695 v06728 v09243;v04371 v06778 v\
    06785 v09317;v02544 v02756;v05441 v06297 v09552 v09683;v05465 v06332 v09558 v09690;v02533 v027\
    43;v05477 v06381 v09572 v09704;v02541 v02684;v05489 v06395 v09565 v09697"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;v01445/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove0 v02275/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove35;v04126/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove55 v04641/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove92 v05664/EN.Certificate.ReplayGluingRows.Block070.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove113 v06633/EN.Certificate.ReplayGluingRows.Block\
    070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150;v01407/EN.Certificate.ReplayGluingRo\
    ws.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove0 v02198/EN.Certificate.ReplayGl\
    uingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v04243/EN.Certificate.R\
    eplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v05855/EN.Certif\
    icate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v06311/EN\
    .Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v\
    08774/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove151;v01370/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove1 v02145/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove36;v04237/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove63 v05849/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove97 v06276/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove117 v08732/EN.Certificate.ReplayGluingRows.Block070.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151;v01444/EN.Certificate.ReplayGluingRows.Block\
    070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove0 v02273/EN.Certificate.ReplayGluingRows\
    .Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v04220/EN.Certificate.ReplayGlu\
    ingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v05832/EN.Certificate.Re\
    playGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v06353/EN.Certifi\
    cate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v08830/EN\
    .Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151;v\
    04227/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove63 v05839/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove97 v06346/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove117 v08837/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove151;v04359/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove68 v06753/EN.Certificate.ReplayGluingRows.Block070.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove99 v06753/EN.Certificate.ReplayGluingRows.Block070.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v09283/EN.Certificate.ReplayGluingRows.Bloc\
    k070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152;v04348/EN.Certificate.ReplayGluingR\
    ows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v06695/EN.Certificate.Replay\
    GluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v06728/EN.Certificat\
    e.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v09243/EN.Ce\
    rtificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152;v043\
    71/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    68 v06778/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove99 v06785/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove121 v09317/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove152;v02544/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove19 v02756/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove42;v05441/EN.Certificate.ReplayGluingRows.Block070.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v06297/EN.Certificate.ReplayGluingRows.Block070\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v09552/EN.Certificate.ReplayGluingRows.\
    Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138 v09683/EN.Certificate.ReplayGlu\
    ingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162;v05465/EN.Certificate.R\
    eplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v06332/EN.Certif\
    icate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v09558/E\
    N.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138 \
    v09690/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move162;v02533/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove18 v02743/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove42;v05477/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove79 v06381/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove109 v09572/EN.Certificate.ReplayGluingRows.Block070.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove138 v09704/EN.Certificate.ReplayGluingRows.Block070.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162;v02541/EN.Certificate.ReplayGluingRows.Bl\
    ock070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove21 v02684/EN.Certificate.ReplayGluing\
    Rows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove41;v05489/EN.Certificate.Repla\
    yGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v06395/EN.Certificat\
    e.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v09565/EN.Ce\
    rtificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138 v096\
    97/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    162"

/-- The block column at an offset from column 000 in row 015. -/
noncomputable def Row015From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 015 from column 000. -/
abbrev Row015From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 15) (Row015From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row015From000Witnesses[j.val]?.getD []) (Row015From000[j.val]?.getD ([], [])).1 = true

theorem Row015From000Slice0Cell0 : Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0000.template27
      (Row015From000Witnesses[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell1 : Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0000.template28
      (Row015From000Witnesses[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell2 : Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0000.template29
      (Row015From000Witnesses[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell3 : Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0000.template30
      (Row015From000Witnesses[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell4 : Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0000.template29
      (Row015From000Witnesses[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell5 : Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0000.template30
      (Row015From000Witnesses[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell6 : Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0000.template29
      (Row015From000Witnesses[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell7 : Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0000.template30
      (Row015From000Witnesses[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell8 : Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0000.template30
      (Row015From000Witnesses[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell9 : Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0000.template31
      (Row015From000Witnesses[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell10 : Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0000.template31
      (Row015From000Witnesses[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell11 : Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0000.template31
      (Row015From000Witnesses[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell12 : Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template32
      (Row015From000Witnesses[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell13 : Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template33
      (Row015From000Witnesses[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell14 : Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template33
      (Row015From000Witnesses[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell15 : Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice
    (0 : Fin ((19 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template32
      (Row015From000Witnesses[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0 : ∀ j : Fin (indexSliceWidth 19 (0 : Fin ((19 + 15) / 16))),
    Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice (0 : Fin ((19 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row015From000Slice0Cell0
  · exact Row015From000Slice0Cell1
  · exact Row015From000Slice0Cell2
  · exact Row015From000Slice0Cell3
  · exact Row015From000Slice0Cell4
  · exact Row015From000Slice0Cell5
  · exact Row015From000Slice0Cell6
  · exact Row015From000Slice0Cell7
  · exact Row015From000Slice0Cell8
  · exact Row015From000Slice0Cell9
  · exact Row015From000Slice0Cell10
  · exact Row015From000Slice0Cell11
  · exact Row015From000Slice0Cell12
  · exact Row015From000Slice0Cell13
  · exact Row015From000Slice0Cell14
  · exact Row015From000Slice0Cell15

theorem Row015From000Slice1Cell0 : Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice
    (1 : Fin ((19 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 34) 15 (indexFromSlice (1 : Fin ((19 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template33
      (Row015From000Witnesses[(indexAfter (n := 34) 15 (indexFromSlice (1 : Fin ((19 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 34) 15 (indexFromSlice (1 : Fin ((19 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice1Cell1 : Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice
    (1 : Fin ((19 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 34) 15 (indexFromSlice (1 : Fin ((19 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template32
      (Row015From000Witnesses[(indexAfter (n := 34) 15 (indexFromSlice (1 : Fin ((19 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 34) 15 (indexFromSlice (1 : Fin ((19 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice1Cell2 : Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice
    (1 : Fin ((19 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 34) 15 (indexFromSlice (1 : Fin ((19 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template33
      (Row015From000Witnesses[(indexAfter (n := 34) 15 (indexFromSlice (1 : Fin ((19 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 34) 15 (indexFromSlice (1 : Fin ((19 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice1 : ∀ j : Fin (indexSliceWidth 19 (1 : Fin ((19 + 15) / 16))),
    Row015From000Claim (indexAfter (n := 34) 15 (indexFromSlice (1 : Fin ((19 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row015From000Slice1Cell0
  · exact Row015From000Slice1Cell1
  · exact Row015From000Slice1Cell2

theorem Row015From000Tail : ∀ j : Fin 19, Row015From000Claim (indexAfter (n := 34) 15 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row015From000Slice0
  · exact Row015From000Slice1

theorem Row015From000Check : ∀ j : Fin 34, 15 ≤ j.val + 0 → Row015From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 15) Row015From000Tail j hupper


theorem Row015From000OK (j : Fin 34) (hupper : 15 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 15).val] = some F ∧
      decodeFlag root block.flags[(Row015From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row015From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row015From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block070.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block070.Rows016From000

open EN.Certificate.ReplayGluingRows.Block070
    EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v16000 v16165 v16372 v16612 v16372 v16612 v18273 v18705 v16831 v21732 v18341 v\
    22324 v18341 v22324 v25723 v25955;v04114 v04616 v05641 v06581;v16040 v16475 v16565 v17803 v169\
    56 v18538 v22208 v22785 v17126 v22344 v18725 v22986 v19125 v26191 v26301 v30556;v04096 v04592 \
    v05536 v06455;v16036 v16470 v16559 v17796 v16938 v18517 v22187 v22761 v17122 v22333 v18721 v22\
    971 v19112 v26167 v26290 v30529;v04125 v04639 v05662 v06630;v16043 v16479 v16571 v17811 v1696\
    0 v18543 v22213 v22796 v17132 v22354 v18731 v23006 v19130 v26197 v26308 v30569;v16044 v16480 v\
    16570 v17812 v16964 v18548 v22221 v22805 v17129 v22348 v18728 v22997 v19134 v26202 v26305 v305\
    81;v16072 v16631 v16631 v17883 v17188 v18774 v22383 v23052 v17188 v22383 v18774 v23052 v19282 \
    v26359 v26359 v30614;v16069 v16621 v16626 v17876 v17171 v18744 v22363 v23018 v17184 v22372 v18\
    761 v23037 v19272 v26325 v26335 v30596;v16074 v16635 v16636 v17888 v17191 v18779 v22387 v2306\
    3 v17194 v22393 v18789 v23072 v19286 v26365 v26377 v30626;v05441 v06297 v07622 v07859;v16337 v\
    16562 v18227 v18646 v17123 v17335 v20153 v20432 v24552 v25176 v27539 v28345 v24915 v25389 v291\
    29 v29261;v16342 v16568 v18233 v18653 v17127 v17340 v20146 v20426 v24547 v25163 v27518 v28321 \
    v24909 v25385 v29120 v29252;v05477 v06381 v07592 v07779;v16344 v16575 v18244 v18670 v17130 v17\
    347 v20157 v20427 v24556 v25185 v27544 v28356 v24924 v25384 v29099 v29231;v05489 v06395 v0762\
    1 v07820;v16346 v16577 v18245 v18671 v17133 v17350 v20161 v20433 v24559 v25188 v27548 v28360 v\
    24927 v25388 v29107 v29239"

/-- Consecutive entries of Row016From000Witnesses, part 0. -/
noncomputable def Row016From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;v16000/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Mas\
    kMov\
    es.Part0001.maskMove186 v16165/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove219 v16372/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove249 v16612/EN.Certificate.ReplayGluingRows.Block070.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove264 v16372/EN.Certificate.ReplayGluingRows.Block07\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove279 v16612/EN.Certificate.ReplayGluingRows\
    .Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v18273/EN.Certificate.ReplayGl\
    uingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v18705/EN.Certificate.\
    ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v16831/EN.Cert\
    ificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove340 v21732\
    /EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove36\
    6 v18341/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove388 v22324/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove400 v18341/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove414 v22324/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove430 v25723/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove443 v25955/EN.Certificate.ReplayGluingRows.Block070.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove460;v04114/EN.Certificate.ReplayGluingRows.Block\
    070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v04616/EN.Certificate.ReplayGluingRow\
    s.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v05641/EN.Certificate.ReplayG\
    luingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167 v06581/EN.Certificate\
    .ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179;v16040/EN.Cer\
    tificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192 v1647\
    5/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove2\
    25 v16565/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove251 v17803/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove266 v16956/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove281 v18538/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove296 v22208/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove308 v22785/EN.Certificate.ReplayGluingRows.Block070.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v17126/EN.Certificate.ReplayGluingRows.Bloc\
    k070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v22344/EN.Certificate.ReplayGluingR\
    ows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove369 v18725/EN.Certificate.Repla\
    yGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v22986/EN.Certifica\
    te.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove401 v19125/EN.C\
    ertificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v26\
    191/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e431 v26301/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003\
    .maskMove444 v30556/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove461;v04096/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove59 v04592/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove115 v05536/EN.Certificate.ReplayGluingRows.Block070.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove167 v06455/EN.Certificate.ReplayGluingRows.Block070.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179;v16036/EN.Certificate.ReplayGluingRows.Blo\
    ck070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove193 v16470/EN.Certificate.ReplayGluing\
    Rows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v16559/EN.Certificate.Repl\
    ayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v17796/EN.Certific\
    ate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v16938/EN.\
    Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v1\
    8517/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve296 v22187/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove308 v22761/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove326 v17122/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove344 v22333/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove370 v18721/EN.Certificate.ReplayGluingRows.Block070.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v22971/EN.Certificate.ReplayGluingRows.Block070.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove401 v19112/EN.Certificate.ReplayGluingRows.B\
    lock070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v26167/EN.Certificate.ReplayGlui\
    ngRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v26290/EN.Certificate.Re\
    playGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove445 v30529/EN.Certif\
    icate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove461;v04125/E\
    N.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v\
    04639/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove114 v05662/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove167 v06630/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove179;v16043/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove192 v16479/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove225 v16571/EN.Certificate.ReplayGluingRows.Block070.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v17811/EN.Certificate.ReplayGluingRows.Block070\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v16960/EN.Certificate.ReplayGluingRows.\
    Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove281 v18543/EN.Certificate.ReplayGlu\
    ingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v22213/EN.Certificate.R\
    eplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove308 v22796/EN.Certi\
    ficate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v17132/\
    EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove34\
    3 v22354/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove369 v18731/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove389 v23006/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove401 v19130/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove415 v26197/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove431 v26308/EN.Certificate.ReplayGluingRows.Block070.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444 v30569/EN.Certificate.ReplayGluingRows.Block\
    070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove461;v16044/EN.Certificate.ReplayGluingRo\
    ws.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192 v16480/EN.Certificate.Replay\
    GluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v16570/EN.Certificat\
    e.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v17812/EN.Ce\
    rtificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove266 v169\
    64/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    281 v18548/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove296 v22221/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove308 v22805/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove326 v17129/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove343 v22348/EN.Certificate.ReplayGluingRows.Block070.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove369 v18728/EN.Certificate.ReplayGluingRows.Block070.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v22997/EN.Certificate.ReplayGluingRows.Blo\
    ck070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove401 v19134/EN.Certificate.ReplayGluing\
    Rows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v26202/EN.Certificate.Repl\
    ayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v26305/EN.Certific\
    ate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444 v30581/EN.\
    Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove461;v1\
    6072/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve196 v16631/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove229 v16631/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove253 v17883/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove268 v17188/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove282 v18774/EN.Certificate.ReplayGluingRows.Block070.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v22383/EN.Certificate.ReplayGluingRows.Block070.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v23052/EN.Certificate.ReplayGluingRows.B\
    lock070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v17188/EN.Certificate.ReplayGlui\
    ngRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v22383/EN.Certificate.Re\
    playGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v18774/EN.Certif\
    icate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v23052/E\
    N.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 \
    v19282/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move416 v26359/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove432 v26359/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove446 v30614/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove462;v16069/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove197 v16621/EN.Certificate.ReplayGluingRows.Block070.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove230 v16626/EN.Certificate.ReplayGluingRows.Block07\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v17876/EN.Certificate.ReplayGluingRows\
    .Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v17171/EN.Certificate.ReplayGl\
    uingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove282 v18744/EN.Certificate.\
    ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove297 v22363/EN.Cert\
    ificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove309 v23018\
    /EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove32\
    7 v17184/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove346 v22372/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove372 v18761/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove391 v23037/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove402 v19272/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove416 v26325/EN.Certificate.ReplayGluingRows.Block070.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v26335/EN.Certificate.ReplayGluingRows.Block\
    070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove446 v30596/EN.Certificate.ReplayGluingRo\
    ws.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove462;v16074/EN.Certificate.Replay\
    GluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v16635/EN.Certificat\
    e.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229 v16636/EN.Ce\
    rtificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v178\
    88/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    268 v17191/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove282 v18779/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove297 v22387/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove309 v23063/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove327 v17194/EN.Certificate.ReplayGluingRows.Block070.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove345 v22393/EN.Certificate.ReplayGluingRows.Block070.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove371 v18789/EN.Certificate.ReplayGluingRows.Blo\
    ck070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove391 v23072/EN.Certificate.ReplayGluing\
    Rows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove402 v19286/EN.Certificate.Repl\
    ayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove416 v26365/EN.Certific\
    ate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove432 v26377/EN.\
    Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove446 v3\
    0626/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve462;v05441/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove85 v06297/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove144 v07622/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove169 v07859/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove181;v16337/EN.Certificate.ReplayGluingRows.Block070.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove209 v16562/EN.Certificate.ReplayGluingRows.Block070.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v18227/EN.Certificate.ReplayGluingRows.Bl\
    ock070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v18646/EN.Certificate.ReplayGluin\
    gRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v17123/EN.Certificate.Rep\
    layGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v17335/EN.Certifi\
    cate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v20153/EN\
    .Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v\
    20432/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove333 v24552/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove354 v25176/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove381 v27539/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove395 v28345/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0003.maskMove407 v24915/EN.Certificate.ReplayGluingRows.Block070.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v25389/EN.Certificate.ReplayGluingRows.Block070\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437 v29129/EN.Certificate.ReplayGluingRows.\
    Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove452 v29261/EN.Certificate.ReplayGlu\
    ingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468"

/-- Consecutive entries of Row016From000Witnesses, part 1. -/
noncomputable def Row016From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v16342/EN.Certificate.R\
    eplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v16568/EN.Certi\
    ficate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove242 v18233/\
    EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove26\
    0 v18653/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove274 v17127/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove287 v17340/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove301 v20146/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove316 v20426/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove333 v24547/EN.Certificate.ReplayGluingRows.Block070.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove355 v25163/EN.Certificate.ReplayGluingRows.Block\
    070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove382 v27518/EN.Certificate.ReplayGluingRo\
    ws.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove395 v28321/EN.Certificate.Replay\
    GluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove407 v24909/EN.Certificat\
    e.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v25385/EN.Ce\
    rtificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove437 v291\
    20/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    452 v29252/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove468;v05477/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove85 v06381/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove144 v07592/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove170 v07779/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove181;v16344/EN.Certificate.ReplayGluingRows.Block070.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v16575/EN.Certificate.ReplayGluingRows.Bloc\
    k070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove241 v18244/EN.Certificate.ReplayGluingR\
    ows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove260 v18670/EN.Certificate.Repla\
    yGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v17130/EN.Certifica\
    te.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v17347/EN.C\
    ertificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v20\
    157/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e316 v20427/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove335 v24556/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove354 v25185/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0002.maskMove381 v27544/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0003.maskMove395 v28356/EN.Certificate.ReplayGluingRows.Block070.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0003.maskMove407 v24924/EN.Certificate.ReplayGluingRows.Block070.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v25384/EN.Certificate.ReplayGluingRows.Bl\
    ock070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438 v29099/EN.Certificate.ReplayGluin\
    gRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove452 v29231/EN.Certificate.Rep\
    layGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove468;v05489/EN.Certifi\
    cate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v06395/EN.\
    Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v0\
    7621/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve170 v07820/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove181;v16346/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove209 v16577/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove241 v18245/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove260 v18671/EN.Certificate.ReplayGluingRows.Block070.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove274 v17133/EN.Certificate.ReplayGluingRows.Block070.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v17350/EN.Certificate.ReplayGluingRows.B\
    lock070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v20161/EN.Certificate.ReplayGlui\
    ngRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v20433/EN.Certificate.Re\
    playGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v24559/EN.Certif\
    icate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove354 v25188/E\
    N.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 \
    v27548/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move395 v28360/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove407 v24927/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove420 v25388/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove438 v29107/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove452 v29239/EN.Certificate.ReplayGluingRows.Block070.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove468"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  Row016From000WitnessesChunk0 ++ Row016From000WitnessesChunk1

/-- The block column at an offset from column 000 in row 016. -/
noncomputable def Row016From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 016 from column 000. -/
abbrev Row016From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 16) (Row016From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row016From000Witnesses[j.val]?.getD []) (Row016From000[j.val]?.getD ([], [])).1 = true

theorem Row016From000Slice0Cell0 : Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template34
      (Row016From000Witnesses[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell1 : Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template36
      (Row016From000Witnesses[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell2 : Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template37
      (Row016From000Witnesses[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell3 : Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template36
      (Row016From000Witnesses[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell4 : Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template37
      (Row016From000Witnesses[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell5 : Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template36
      (Row016From000Witnesses[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell6 : Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template37
      (Row016From000Witnesses[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell7 : Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template37
      (Row016From000Witnesses[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell8 : Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template38
      (Row016From000Witnesses[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell9 : Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template38
      (Row016From000Witnesses[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell10 : Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template38
      (Row016From000Witnesses[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell11 : Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template39
      (Row016From000Witnesses[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell12 : Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template40
      (Row016From000Witnesses[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell13 : Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template40
      (Row016From000Witnesses[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell14 : Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template39
      (Row016From000Witnesses[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell15 : Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice
    (0 : Fin ((18 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template40
      (Row016From000Witnesses[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0 : ∀ j : Fin (indexSliceWidth 18 (0 : Fin ((18 + 15) / 16))),
    Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice (0 : Fin ((18 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row016From000Slice0Cell0
  · exact Row016From000Slice0Cell1
  · exact Row016From000Slice0Cell2
  · exact Row016From000Slice0Cell3
  · exact Row016From000Slice0Cell4
  · exact Row016From000Slice0Cell5
  · exact Row016From000Slice0Cell6
  · exact Row016From000Slice0Cell7
  · exact Row016From000Slice0Cell8
  · exact Row016From000Slice0Cell9
  · exact Row016From000Slice0Cell10
  · exact Row016From000Slice0Cell11
  · exact Row016From000Slice0Cell12
  · exact Row016From000Slice0Cell13
  · exact Row016From000Slice0Cell14
  · exact Row016From000Slice0Cell15

theorem Row016From000Slice1Cell0 : Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice
    (1 : Fin ((18 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 34) 16 (indexFromSlice (1 : Fin ((18 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template39
      (Row016From000Witnesses[(indexAfter (n := 34) 16 (indexFromSlice (1 : Fin ((18 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 34) 16 (indexFromSlice (1 : Fin ((18 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice1Cell1 : Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice
    (1 : Fin ((18 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 34) 16 (indexFromSlice (1 : Fin ((18 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template40
      (Row016From000Witnesses[(indexAfter (n := 34) 16 (indexFromSlice (1 : Fin ((18 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 34) 16 (indexFromSlice (1 : Fin ((18 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice1 : ∀ j : Fin (indexSliceWidth 18 (1 : Fin ((18 + 15) / 16))),
    Row016From000Claim (indexAfter (n := 34) 16 (indexFromSlice (1 : Fin ((18 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row016From000Slice1Cell0
  · exact Row016From000Slice1Cell1

theorem Row016From000Tail : ∀ j : Fin 18, Row016From000Claim (indexAfter (n := 34) 16 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row016From000Slice0
  · exact Row016From000Slice1

theorem Row016From000Check : ∀ j : Fin 34, 16 ≤ j.val + 0 → Row016From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 16) Row016From000Tail j hupper


theorem Row016From000OK (j : Fin 34) (hupper : 16 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 16).val] = some F ∧
      decodeFlag root block.flags[(Row016From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row016From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row016From000Check j hupper)



/-- The pattern keys and flag relabelings for row 017 starting at column 000. -/
noncomputable def Row017From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;v01382 v02154;v04249 v05868 v06303 v08765;v01323 v02070;v04227 v05839 v06268 \
    v08723;v01402 v02186;v04244 v05856 v06324 v08793;v04254 v05873 v06317 v08800;v04352 v06745 v06\
    745 v09275;v04334 v06680 v06720 v09234;v04358 v06752 v06758 v09295;v02523 v02776;v05414 v0625\
    9 v09537 v09708;v05426 v06266 v09544 v09715;v02551 v02758;v05433 v06280 v09563 v09727;v02531 v\
    02703;v05447 v06287 v09570 v09721"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;v01382/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.M\
      askMoves.Part0000.maskMove0 v02154/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0000.maskMove35;v04249/EN.Certificate.ReplayGluingRows.Block070\
      .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v05868/EN.Certificate.ReplayGluing\
      Rows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v06303/EN.Certificate\
      .ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v08765/\
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
      ove151;v01323/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.\
      Part0000.maskMove1 v02070/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0000.maskMove36;v04227/EN.Certificate.ReplayGluingRows.Block070.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v05839/EN.Certificate.ReplayGluingRows.Bloc\
      k070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v06268/EN.Certificate.ReplayGl\
      uingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v08723/EN.Certif\
      icate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151;v0\
      1402/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
      maskMove1 v02186/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0000.maskMove36;v04244/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa\
      4c1b7.MaskMoves.Part0000.maskMove64 v05856/EN.Certificate.ReplayGluingRows.Block070.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v06324/EN.Certificate.ReplayGluingRows.\
      Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v08793/EN.Certificate.Rep\
      layGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151;v04254/EN.C\
      ertificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove6\
      1 v05873/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove95 v06317/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Ma\
      skMoves.Part0000.maskMove117 v08800/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb\
      657caa4c1b7.MaskMoves.Part0001.maskMove151;v04352/EN.Certificate.ReplayGluingRows.Block0\
      70.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v06745/EN.Certificate.ReplayGlui\
      ngRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v06745/EN.Certifica\
      te.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v0927\
      5/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mas\
      kMove152;v04334/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0000.maskMove69 v06680/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0000.maskMove100 v06720/EN.Certificate.ReplayGluingRows.Block070.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v09234/EN.Certificate.ReplayGluingRows\
      .Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152;v04358/EN.Certificate.Re\
      playGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v06752/EN.C\
      ertificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1\
      00 v06758/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part\
      0000.maskMove121 v09295/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0001.maskMove152;v02523/EN.Certificate.ReplayGluingRows.Block070.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0000.maskMove19 v02776/EN.Certificate.ReplayGluingRows.Block\
      070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove42;v05414/EN.Certificate.ReplayGlu\
      ingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v06259/EN.Certific\
      ate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v095\
      37/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
      skMove137 v09708/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0001.maskMove162;v05426/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0000.maskMove79 v06266/EN.Certificate.ReplayGluingRows.Block070.Sha\
      redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v09544/EN.Certificate.ReplayGluingRow\
      s.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v09715/EN.Certificate.R\
      eplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162;v02551/EN\
      .Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
      e16 v02758/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Par\
      t0000.maskMove41;v05433/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0000.maskMove79 v06280/EN.Certificate.ReplayGluingRows.Block070.SharedRows\
      b657caa4c1b7.MaskMoves.Part0000.maskMove109 v09563/EN.Certificate.ReplayGluingRows.Block\
      070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v09727/EN.Certificate.ReplayGl\
      uingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162;v02531/EN.Certif\
      icate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove21 v02\
      703/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
      askMove41;v05447/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMov\
      es.Part0000.maskMove79 v06287/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa\
      4c1b7.MaskMoves.Part0000.maskMove109 v09570/EN.Certificate.ReplayGluingRows.Block070.Sha\
      redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v09721/EN.Certificate.ReplayGluingRow\
      s.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove163"

/-- The block column at an offset from column 000 in row 017. -/
noncomputable def Row017From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 017 from column 000. -/
abbrev Row017From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 17) (Row017From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row017From000Witnesses[j.val]?.getD []) (Row017From000[j.val]?.getD ([], [])).1 = true

theorem Row017From000Slice0Cell0 : Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template41
      (Row017From000Witnesses[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell1 : Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template42
      (Row017From000Witnesses[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell2 : Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template41
      (Row017From000Witnesses[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell3 : Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template42
      (Row017From000Witnesses[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell4 : Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template41
      (Row017From000Witnesses[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell5 : Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template42
      (Row017From000Witnesses[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell6 : Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template42
      (Row017From000Witnesses[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell7 : Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template43
      (Row017From000Witnesses[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell8 : Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template43
      (Row017From000Witnesses[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell9 : Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template43
      (Row017From000Witnesses[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell10 : Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template44
      (Row017From000Witnesses[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell11 : Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template45
      (Row017From000Witnesses[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell12 : Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template45
      (Row017From000Witnesses[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell13 : Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template44
      (Row017From000Witnesses[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell14 : Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template45
      (Row017From000Witnesses[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell15 : Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice
    (0 : Fin ((17 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template44
      (Row017From000Witnesses[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0 : ∀ j : Fin (indexSliceWidth 17 (0 : Fin ((17 + 15) / 16))),
    Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice (0 : Fin ((17 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row017From000Slice0Cell0
  · exact Row017From000Slice0Cell1
  · exact Row017From000Slice0Cell2
  · exact Row017From000Slice0Cell3
  · exact Row017From000Slice0Cell4
  · exact Row017From000Slice0Cell5
  · exact Row017From000Slice0Cell6
  · exact Row017From000Slice0Cell7
  · exact Row017From000Slice0Cell8
  · exact Row017From000Slice0Cell9
  · exact Row017From000Slice0Cell10
  · exact Row017From000Slice0Cell11
  · exact Row017From000Slice0Cell12
  · exact Row017From000Slice0Cell13
  · exact Row017From000Slice0Cell14
  · exact Row017From000Slice0Cell15

theorem Row017From000Slice1Cell0 : Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice
    (1 : Fin ((17 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 34) 17 (indexFromSlice (1 : Fin ((17 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template45
      (Row017From000Witnesses[(indexAfter (n := 34) 17 (indexFromSlice (1 : Fin ((17 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 34) 17 (indexFromSlice (1 : Fin ((17 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice1 : ∀ j : Fin (indexSliceWidth 17 (1 : Fin ((17 + 15) / 16))),
    Row017From000Claim (indexAfter (n := 34) 17 (indexFromSlice (1 : Fin ((17 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row017From000Slice1Cell0

theorem Row017From000Tail : ∀ j : Fin 17, Row017From000Claim (indexAfter (n := 34) 17 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row017From000Slice0
  · exact Row017From000Slice1

theorem Row017From000Check : ∀ j : Fin 34, 17 ≤ j.val + 0 → Row017From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 17) Row017From000Tail j hupper


theorem Row017From000OK (j : Fin 34) (hupper : 17 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 17).val] = some F ∧
      decodeFlag root block.flags[(Row017From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row017From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row017From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block070.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block070.Rows016From000

open EN.Certificate.ReplayGluingRows.Block070
    EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 018 starting at column 000. -/
noncomputable def Row018From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;v16045 v16482 v16966 v18551 v16966 v18551 v24221 v26438 v17284 v24276 v1952\
    2 v26737 v19522 v26737 v26993 v36790;v04227 v05839 v06226 v08674;v16044 v16480 v16964 v18548 v\
    16961 v18544 v24214 v26430 v17279 v24270 v19515 v26729 v19507 v26720 v26985 v36781;v04244 v058\
    56 v06310 v08772;v16037 v16471 v16952 v18526 v16939 v18518 v24222 v26439 v17286 v24278 v19526 \
    v26740 v19524 v26739 v26995 v36791;v16041 v16476 v16946 v18533 v16957 v18539 v24223 v26440 v17\
    285 v24277 v19523 v26738 v19525 v26741 v26994 v36792;v16095 v17250 v17250 v19350 v17336 v1963\
    2 v24342 v26869 v17336 v24342 v19632 v26869 v19742 v27082 v27082 v36882;v16091 v17239 v17246 v\
    19344 v17323 v19608 v24327 v26842 v17330 v24335 v19625 v26861 v19729 v27055 v27065 v36866;v160\
    94 v17243 v17248 v19347 v17337 v19633 v24343 v26870 v17339 v24344 v19636 v26872 v19744 v27083 \
    v27085 v36883;v05469 v08334 v09604 v10048;v16896 v18439 v22166 v25768 v18612 v19514 v28272 v28\
    357 v24856 v28450 v28472 v37051 v27290 v29101 v37215 v37301;v16898 v18440 v22169 v25769 v1861\
    4 v19515 v28266 v28353 v24857 v28443 v28460 v37039 v27291 v29093 v37207 v37296;v05433 v08271 v\
    09531 v09852;v16899 v18441 v22155 v25750 v18615 v19516 v28261 v28318 v24860 v28451 v28447 v370\
    42 v27293 v29103 v37210 v37275;v05475 v08329 v09571 v09943;v16902 v18445 v22167 v25772 v18619 \
    v19519 v28273 v28342 v24863 v28453 v28473 v37052 v27295 v29105 v37216 v37283"

/-- Consecutive entries of Row018From000Witnesses, part 0. -/
noncomputable def Row018From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;;;;;;;;v16045/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.M\
    askM\
    oves.Part0001.maskMove199 v16482/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove232 v16966/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove255 v18551/EN.Certificate.ReplayGluingRows.Block070.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v16966/EN.Certificate.ReplayGluingRows.Block\
    070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v18551/EN.Certificate.ReplayGluingRo\
    ws.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v24221/EN.Certificate.Replay\
    GluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v26438/EN.Certificat\
    e.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v17284/EN.Ce\
    rtificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v242\
    76/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    373 v19522/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove392 v26737/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove403 v19522/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove417 v26737/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove433 v26993/EN.Certificate.ReplayGluingRows.Block070.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove447 v36790/EN.Certificate.ReplayGluingRows.Block070.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove464;v04227/EN.Certificate.ReplayGluingRows.Blo\
    ck070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v05839/EN.Certificate.ReplayGluingR\
    ows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v06226/EN.Certificate.Repla\
    yGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove168 v08674/EN.Certifica\
    te.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove180;v16044/EN.C\
    ertificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v16\
    480/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e234 v16964/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove255 v18548/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove270 v16961/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0002.maskMove283 v18544/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0002.maskMove298 v24214/EN.Certificate.ReplayGluingRows.Block070.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove311 v26430/EN.Certificate.ReplayGluingRows.Block070.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v17279/EN.Certificate.ReplayGluingRows.Bl\
    ock070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove349 v24270/EN.Certificate.ReplayGluin\
    gRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove375 v19515/EN.Certificate.Rep\
    layGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v26729/EN.Certifi\
    cate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v19507/EN\
    .Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v\
    26720/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskM\
    ove433 v26985/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    03.maskMove448 v36781/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove464;v04244/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove67 v05856/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove120 v06310/EN.Certificate.ReplayGluingRows.Block070.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove168 v08772/EN.Certificate.ReplayGluingRows.Block070.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove180;v16037/EN.Certificate.ReplayGluingRows.B\
    lock070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v16471/EN.Certificate.ReplayGlui\
    ngRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v16952/EN.Certificate.Re\
    playGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v18526/EN.Certif\
    icate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v16939/E\
    N.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 \
    v18518/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move298 v24222/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove311 v26439/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove329 v17286/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove349 v24278/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove375 v19526/EN.Certificate.ReplayGluingRows.Block070.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v26740/EN.Certificate.ReplayGluingRows.Block07\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v19524/EN.Certificate.ReplayGluingRows\
    .Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v26739/EN.Certificate.ReplayGl\
    uingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v26995/EN.Certificate.\
    ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v36791/EN.Cert\
    ificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove464;v16041\
    /EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove20\
    0 v16476/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove233 v16946/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove255 v18533/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove270 v16957/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove283 v18539/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove298 v24223/EN.Certificate.ReplayGluingRows.Block070.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v26440/EN.Certificate.ReplayGluingRows.Block\
    070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v17285/EN.Certificate.ReplayGluingRo\
    ws.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove348 v24277/EN.Certificate.Replay\
    GluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove374 v19523/EN.Certificat\
    e.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v26738/EN.Ce\
    rtificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v195\
    25/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    417 v26741/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove433 v26994/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove448 v36792/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove464;v16095/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove202 v17250/EN.Certificate.ReplayGluingRows.Block070.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove235 v17250/EN.Certificate.ReplayGluingRows.Block070.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v19350/EN.Certificate.ReplayGluingRows.Blo\
    ck070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v17336/EN.Certificate.ReplayGluing\
    Rows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v19632/EN.Certificate.Repl\
    ayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v24342/EN.Certific\
    ate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v26869/EN.\
    Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v1\
    7336/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve350 v24342/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove376 v19632/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove393 v26869/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove404 v19742/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove418 v27082/EN.Certificate.ReplayGluingRows.Block070.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v27082/EN.Certificate.ReplayGluingRows.Block070.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove449 v36882/EN.Certificate.ReplayGluingRows.B\
    lock070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove465;v16091/EN.Certificate.ReplayGlui\
    ngRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v17239/EN.Certificate.Re\
    playGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v17246/EN.Certif\
    icate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v19344/E\
    N.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 \
    v17323/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move284 v19608/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove299 v24327/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove312 v26842/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove330 v17330/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove351 v24335/EN.Certificate.ReplayGluingRows.Block070.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v19625/EN.Certificate.ReplayGluingRows.Block07\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v26861/EN.Certificate.ReplayGluingRows\
    .Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v19729/EN.Certificate.ReplayGl\
    uingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v27055/EN.Certificate.\
    ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v27065/EN.Cert\
    ificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove449 v36866\
    /EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove46\
    5;v16094/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove205 v17243/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove238 v17248/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove257 v19347/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove272 v17337/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove284 v19633/EN.Certificate.ReplayGluingRows.Block070.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v24343/EN.Certificate.ReplayGluingRows.Block\
    070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v26870/EN.Certificate.ReplayGluingRo\
    ws.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v17339/EN.Certificate.Replay\
    GluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v24344/EN.Certificat\
    e.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v19636/EN.Ce\
    rtificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v268\
    72/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    404 v19744/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove418 v27083/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove434 v27085/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove449 v36883/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove465;v05469/EN.Certificate.ReplayGluingRows.Block070.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove88 v08334/EN.Certificate.ReplayGluingRows.Block070.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146 v09604/EN.Certificate.ReplayGluingRows.Bloc\
    k070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172 v10048/EN.Certificate.ReplayGluingR\
    ows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove183;v16896/EN.Certificate.Repla\
    yGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v18439/EN.Certifica\
    te.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v22166/EN.C\
    ertificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v25\
    768/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e275 v18612/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove289 v19514/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove303 v28272/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0002.maskMove318 v28357/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0002.maskMove337 v24856/EN.Certificate.ReplayGluingRows.Block070.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove358 v28450/EN.Certificate.ReplayGluingRows.Block070.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v28472/EN.Certificate.ReplayGluingRows.Bl\
    ock070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v37051/EN.Certificate.ReplayGluin\
    gRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v27290/EN.Certificate.Rep\
    layGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v29101/EN.Certifi\
    cate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v37215/EN\
    .Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454 v\
    37301/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskM\
    ove469;v16898/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove213 v18440/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove243 v22169/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove261 v25769/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove275 v18614/EN.Certificate.ReplayGluingRows.Block070.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v19515/EN.Certificate.ReplayGluingRows.Block070\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v28266/EN.Certificate.ReplayGluingRows.\
    Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v28353/EN.Certificate.ReplayGlu\
    ingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v24857/EN.Certificate.R\
    eplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v28443/EN.Certi\
    ficate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v28460/\
    EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove39\
    6 v37039/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove408 v27291/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove422 v29093/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove439 v37207/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove453 v37296/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove469;v05433/EN.Certificate.ReplayGluingRows.Block070.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v08271/EN.Certificate.ReplayGluingRows.Block0\
    70.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove145 v09531/EN.Certificate.ReplayGluingRow\
    s.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172 v09852/EN.Certificate.ReplayG\
    luingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove183"

/-- Consecutive entries of Row018From000Witnesses, part 1. -/
noncomputable def Row018From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v16899/EN.Certificate\
    .ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v18441/EN.Cer\
    tificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v2215\
    5/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove2\
    61 v25750/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
    askMove275 v18615/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove289 v19516/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove303 v28261/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove319 v28318/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove337 v24860/EN.Certificate.ReplayGluingRows.Block070.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove361 v28451/EN.Certificate.ReplayGluingRows.Bloc\
    k070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v28447/EN.Certificate.ReplayGluingR\
    ows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v37042/EN.Certificate.Repla\
    yGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove409 v27293/EN.Certifica\
    te.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v29103/EN.C\
    ertificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v37\
    210/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e455 v37275/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003\
    .maskMove469;v05475/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove88 v08329/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove145 v09571/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove173 v09943/EN.Certificate.ReplayGluingRows.Block070.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove183;v16902/EN.Certificate.ReplayGluingRows.Block070.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v18445/EN.Certificate.ReplayGluingRows.Blo\
    ck070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v22167/EN.Certificate.ReplayGluing\
    Rows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v25772/EN.Certificate.Repl\
    ayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v18619/EN.Certific\
    ate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v19519/EN.\
    Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v2\
    8273/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve319 v28342/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove337 v24863/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove358 v28453/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove383 v28473/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove396 v37052/EN.Certificate.ReplayGluingRows.Block070.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v27295/EN.Certificate.ReplayGluingRows.Block070.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v29105/EN.Certificate.ReplayGluingRows.B\
    lock070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v37216/EN.Certificate.ReplayGlui\
    ngRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v37283/EN.Certificate.Re\
    playGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469"

/-- The serialization and relabeling witnesses for row 018 from column 000. -/
noncomputable def Row018From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  Row018From000WitnessesChunk0 ++ Row018From000WitnessesChunk1

/-- The block column at an offset from column 000 in row 018. -/
noncomputable def Row018From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 018 from column 000. -/
abbrev Row018From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 18) (Row018From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row018From000Witnesses[j.val]?.getD []) (Row018From000[j.val]?.getD ([], [])).1 = true

theorem Row018From000Slice0Cell0 : Row018From000Claim (indexAfter (n := 34) 18 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template46
      (Row018From000Witnesses[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell1 : Row018From000Claim (indexAfter (n := 34) 18 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template47
      (Row018From000Witnesses[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell2 : Row018From000Claim (indexAfter (n := 34) 18 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template46
      (Row018From000Witnesses[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell3 : Row018From000Claim (indexAfter (n := 34) 18 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template47
      (Row018From000Witnesses[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell4 : Row018From000Claim (indexAfter (n := 34) 18 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template46
      (Row018From000Witnesses[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell5 : Row018From000Claim (indexAfter (n := 34) 18 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template46
      (Row018From000Witnesses[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell6 : Row018From000Claim (indexAfter (n := 34) 18 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template48
      (Row018From000Witnesses[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell7 : Row018From000Claim (indexAfter (n := 34) 18 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template48
      (Row018From000Witnesses[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell8 : Row018From000Claim (indexAfter (n := 34) 18 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template48
      (Row018From000Witnesses[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell9 : Row018From000Claim (indexAfter (n := 34) 18 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template49
      (Row018From000Witnesses[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell10 : Row018From000Claim (indexAfter (n := 34) 18 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template50
      (Row018From000Witnesses[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell11 : Row018From000Claim (indexAfter (n := 34) 18 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template50
      (Row018From000Witnesses[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell12 : Row018From000Claim (indexAfter (n := 34) 18 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template49
      (Row018From000Witnesses[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell13 : Row018From000Claim (indexAfter (n := 34) 18 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template50
      (Row018From000Witnesses[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell14 : Row018From000Claim (indexAfter (n := 34) 18 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template49
      (Row018From000Witnesses[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0Cell15 : Row018From000Claim (indexAfter (n := 34) 18 (indexFromSlice
    (0 : Fin ((16 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 18) (Row018From000Column (indexAfter
    (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template50
      (Row018From000Witnesses[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row018From000[(indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row018From000Slice0 : ∀ j : Fin (indexSliceWidth 16 (0 : Fin ((16 + 15) / 16))),
    Row018From000Claim (indexAfter (n := 34) 18 (indexFromSlice (0 : Fin ((16 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row018From000Slice0Cell0
  · exact Row018From000Slice0Cell1
  · exact Row018From000Slice0Cell2
  · exact Row018From000Slice0Cell3
  · exact Row018From000Slice0Cell4
  · exact Row018From000Slice0Cell5
  · exact Row018From000Slice0Cell6
  · exact Row018From000Slice0Cell7
  · exact Row018From000Slice0Cell8
  · exact Row018From000Slice0Cell9
  · exact Row018From000Slice0Cell10
  · exact Row018From000Slice0Cell11
  · exact Row018From000Slice0Cell12
  · exact Row018From000Slice0Cell13
  · exact Row018From000Slice0Cell14
  · exact Row018From000Slice0Cell15

theorem Row018From000Tail : ∀ j : Fin 16, Row018From000Claim (indexAfter (n := 34) 18 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row018From000Slice0

theorem Row018From000Check : ∀ j : Fin 34, 18 ≤ j.val + 0 → Row018From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 18) Row018From000Tail j hupper


theorem Row018From000OK (j : Fin 34) (hupper : 18 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 18).val] = some F ∧
      decodeFlag root block.flags[(Row018From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row018From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row018From000Check j hupper)



/-- The pattern keys and flag relabelings for row 019 starting at column 000. -/
noncomputable def Row019From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;v01303 v02054;v04220 v05832 v06219 v08667;v01365 v02133;v04237 v05849 v0624\
    7 v08702;v04243 v05855 v06240 v08709;v04334 v06680 v06680 v09194;v04328 v06666 v06673 v09188;v\
    04347 v06694 v06701 v09214;v02537 v02700;v05419 v06217 v09516 v09640;v05425 v06224 v09523 v096\
    47;v02548 v02679;v05432 v06238 v09530 v09661;v02543 v02666;v05439 v06245 v09529 v09654"

/-- The serialization and relabeling witnesses for row 019 from column 000. -/
noncomputable def Row019From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;v01303/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove0 v02054/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove35;v04220/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove61 v05832/EN.Certificate.ReplayGluingRows.Block070.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v06219/EN.Certificate.ReplayGluingRows.Block070.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v08667/EN.Certificate.ReplayGluingRows.B\
    lock070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151;v01365/EN.Certificate.ReplayGlui\
    ngRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove0 v02133/EN.Certificate.Repl\
    ayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v04237/EN.Certifica\
    te.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v05849/EN.Ce\
    rtificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v0624\
    7/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1\
    17 v08702/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove151;v04243/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove61 v05855/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove95 v06240/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove117 v08709/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove151;v04334/EN.Certificate.ReplayGluingRows.Block070.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v06680/EN.Certificate.ReplayGluingRows.Block07\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v06680/EN.Certificate.ReplayGluingRows.\
    Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v09194/EN.Certificate.ReplayGlu\
    ingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152;v04328/EN.Certificate.R\
    eplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v06666/EN.Certif\
    icate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v06673/EN\
    .Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v\
    09188/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove152;v04347/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove68 v06694/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove99 v06701/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove121 v09214/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove152;v02537/EN.Certificate.ReplayGluingRows.Block070.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove15 v02700/EN.Certificate.ReplayGluingRows.Block070.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove42;v05419/EN.Certificate.ReplayGluingRows.Bloc\
    k070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v06217/EN.Certificate.ReplayGluingRo\
    ws.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v09516/EN.Certificate.Replay\
    GluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v09640/EN.Certificat\
    e.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162;v05425/EN.Ce\
    rtificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v0622\
    4/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1\
    09 v09523/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove137 v09647/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove162;v02548/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove17 v02679/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove42;v05432/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove80 v06238/EN.Certificate.ReplayGluingRows.Block070.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v09530/EN.Certificate.ReplayGluingRows.Block07\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v09661/EN.Certificate.ReplayGluingRows\
    .Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162;v02543/EN.Certificate.ReplayGl\
    uingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove20 v02666/EN.Certificate.R\
    eplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove42;v05439/EN.Certif\
    icate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v06245/EN\
    .Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v\
    09529/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove138 v09654/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove162"

/-- The block column at an offset from column 000 in row 019. -/
noncomputable def Row019From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 019 from column 000. -/
abbrev Row019From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 19) (Row019From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row019From000Witnesses[j.val]?.getD []) (Row019From000[j.val]?.getD ([], [])).1 = true

theorem Row019From000Slice0Cell0 : Row019From000Claim (indexAfter (n := 34) 19 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template41
      (Row019From000Witnesses[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell1 : Row019From000Claim (indexAfter (n := 34) 19 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template42
      (Row019From000Witnesses[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell2 : Row019From000Claim (indexAfter (n := 34) 19 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template41
      (Row019From000Witnesses[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell3 : Row019From000Claim (indexAfter (n := 34) 19 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template42
      (Row019From000Witnesses[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell4 : Row019From000Claim (indexAfter (n := 34) 19 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template42
      (Row019From000Witnesses[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell5 : Row019From000Claim (indexAfter (n := 34) 19 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template43
      (Row019From000Witnesses[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell6 : Row019From000Claim (indexAfter (n := 34) 19 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template43
      (Row019From000Witnesses[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell7 : Row019From000Claim (indexAfter (n := 34) 19 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template43
      (Row019From000Witnesses[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell8 : Row019From000Claim (indexAfter (n := 34) 19 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template44
      (Row019From000Witnesses[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell9 : Row019From000Claim (indexAfter (n := 34) 19 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template45
      (Row019From000Witnesses[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell10 : Row019From000Claim (indexAfter (n := 34) 19 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template45
      (Row019From000Witnesses[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell11 : Row019From000Claim (indexAfter (n := 34) 19 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template44
      (Row019From000Witnesses[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell12 : Row019From000Claim (indexAfter (n := 34) 19 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template45
      (Row019From000Witnesses[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell13 : Row019From000Claim (indexAfter (n := 34) 19 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template44
      (Row019From000Witnesses[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0Cell14 : Row019From000Claim (indexAfter (n := 34) 19 (indexFromSlice
    (0 : Fin ((15 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 19) (Row019From000Column (indexAfter
    (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template45
      (Row019From000Witnesses[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row019From000[(indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row019From000Slice0 : ∀ j : Fin (indexSliceWidth 15 (0 : Fin ((15 + 15) / 16))),
    Row019From000Claim (indexAfter (n := 34) 19 (indexFromSlice (0 : Fin ((15 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row019From000Slice0Cell0
  · exact Row019From000Slice0Cell1
  · exact Row019From000Slice0Cell2
  · exact Row019From000Slice0Cell3
  · exact Row019From000Slice0Cell4
  · exact Row019From000Slice0Cell5
  · exact Row019From000Slice0Cell6
  · exact Row019From000Slice0Cell7
  · exact Row019From000Slice0Cell8
  · exact Row019From000Slice0Cell9
  · exact Row019From000Slice0Cell10
  · exact Row019From000Slice0Cell11
  · exact Row019From000Slice0Cell12
  · exact Row019From000Slice0Cell13
  · exact Row019From000Slice0Cell14

theorem Row019From000Tail : ∀ j : Fin 15, Row019From000Claim (indexAfter (n := 34) 19 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row019From000Slice0

theorem Row019From000Check : ∀ j : Fin 34, 19 ≤ j.val + 0 → Row019From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 19) Row019From000Tail j hupper


theorem Row019From000OK (j : Fin 34) (hupper : 19 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 19).val] = some F ∧
      decodeFlag root block.flags[(Row019From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row019From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row019From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block070.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block070.Rows016From000

open EN.Certificate.ReplayGluingRows.Block070
    EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 020 starting at column 000. -/
noncomputable def Row020From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;v16043 v16479 v16960 v18543 v16960 v18543 v24213 v26429 v17278 v24269 v195\
    06 v26719 v19506 v26719 v26984 v36780;v04237 v05849 v06275 v08730;v16036 v16470 v16950 v18524 \
    v16938 v18517 v24216 v26432 v17282 v24273 v19511 v26723 v19517 v26731 v26989 v36784;v16040 v16\
    475 v16944 v18531 v16956 v18538 v24218 v26434 v17280 v24271 v19508 v26721 v19518 v26733 v2698\
    7 v36785;v16091 v17239 v17239 v19337 v17330 v19617 v24335 v26852 v17330 v24335 v19617 v26852 v\
    19737 v27074 v27074 v36876;v16090 v17237 v17238 v19336 v17322 v19606 v24326 v26840 v17329 v243\
    34 v19616 v26851 v19728 v27054 v27064 v36865;v16093 v17241 v17242 v19339 v17331 v19618 v24336 \
    v26853 v17334 v24338 v19621 v26855 v19739 v27075 v27077 v36877;v05476 v08327 v09610 v10041;v16\
    897 v18432 v22168 v25763 v18613 v19506 v28258 v28348 v24858 v28435 v28474 v37044 v27291 v2908\
    4 v37207 v37290;v16904 v18433 v22176 v25764 v18614 v19507 v28257 v28347 v24858 v28434 v28462 v\
    37038 v27291 v29083 v37206 v37289;v05440 v08264 v09531 v09845;v16900 v18434 v22157 v25749 v186\
    15 v19508 v28259 v28316 v24861 v28436 v28449 v37041 v27293 v29086 v37209 v37273;v05488 v08322 \
    v09564 v09936;v16907 v18438 v22172 v25767 v18617 v19511 v28261 v28340 v24866 v28438 v28476 v37\
    046 v27294 v29088 v37210 v37281"

/-- The serialization and relabeling witnesses for row 020 from column 000. -/
noncomputable def Row020From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;v16043/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove199 v16479/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove232 v16960/EN.Certificate.ReplayGluingRows.Block070.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove255 v18543/EN.Certificate.ReplayGluingRows.Block070.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v16960/EN.Certificate.ReplayGluingRows.Blo\
    ck070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v18543/EN.Certificate.ReplayGluing\
    Rows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v24213/EN.Certificate.Repl\
    ayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v26429/EN.Certific\
    ate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v17278/EN.\
    Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v2\
    4269/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve373 v19506/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove392 v26719/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove403 v19506/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove417 v26719/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove433 v26984/EN.Certificate.ReplayGluingRows.Block070.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove447 v36780/EN.Certificate.ReplayGluingRows.Block070.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove464;v04237/EN.Certificate.ReplayGluingRows.B\
    lock070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v05849/EN.Certificate.ReplayGluin\
    gRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove118 v06275/EN.Certificate.Rep\
    layGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove168 v08730/EN.Certifi\
    cate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove180;v16036/EN\
    .Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v\
    16470/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove234 v16950/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove255 v18524/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove270 v16938/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove283 v18517/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove298 v24216/EN.Certificate.ReplayGluingRows.Block070.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v26432/EN.Certificate.ReplayGluingRows.Block070\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove328 v17282/EN.Certificate.ReplayGluingRows.\
    Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v24273/EN.Certificate.ReplayGlu\
    ingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove373 v19511/EN.Certificate.R\
    eplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v26723/EN.Certi\
    ficate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v19517/\
    EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove41\
    7 v26731/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove433 v26989/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove447 v36784/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove463;v16040/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove200 v16475/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove233 v16944/EN.Certificate.ReplayGluingRows.Block070.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v18531/EN.Certificate.ReplayGluingRows.Block\
    070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v16956/EN.Certificate.ReplayGluingRo\
    ws.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v18538/EN.Certificate.Replay\
    GluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v24218/EN.Certificat\
    e.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v26434/EN.Ce\
    rtificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove328 v172\
    80/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    348 v24271/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove374 v19508/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove392 v26721/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove403 v19518/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove417 v26733/EN.Certificate.ReplayGluingRows.Block070.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove433 v26987/EN.Certificate.ReplayGluingRows.Block070.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447 v36785/EN.Certificate.ReplayGluingRows.Blo\
    ck070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove463;v16091/EN.Certificate.ReplayGluing\
    Rows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v17239/EN.Certificate.Repl\
    ayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v17239/EN.Certific\
    ate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v19337/EN.\
    Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v1\
    7330/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve284 v19617/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove299 v24335/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove312 v26852/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove330 v17330/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove350 v24335/EN.Certificate.ReplayGluingRows.Block070.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v19617/EN.Certificate.ReplayGluingRows.Block070.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v26852/EN.Certificate.ReplayGluingRows.B\
    lock070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v19737/EN.Certificate.ReplayGlui\
    ngRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v27074/EN.Certificate.Re\
    playGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v27074/EN.Certif\
    icate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove449 v36876/E\
    N.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove465;\
    v16090/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move202 v17237/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove235 v17238/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove256 v19336/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove271 v17322/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove284 v19606/EN.Certificate.ReplayGluingRows.Block070.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v24326/EN.Certificate.ReplayGluingRows.Block07\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v26840/EN.Certificate.ReplayGluingRows\
    .Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v17329/EN.Certificate.ReplayGl\
    uingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove350 v24334/EN.Certificate.\
    ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v19616/EN.Cert\
    ificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v26851\
    /EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove40\
    4 v19728/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove418 v27054/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove434 v27064/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove449 v36865/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove465;v16093/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove202 v17241/EN.Certificate.ReplayGluingRows.Block070.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v17242/EN.Certificate.ReplayGluingRows.Block\
    070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v19339/EN.Certificate.ReplayGluingRo\
    ws.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v17331/EN.Certificate.Replay\
    GluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v19618/EN.Certificat\
    e.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v24336/EN.Ce\
    rtificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v268\
    53/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    330 v17334/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove350 v24338/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove376 v19621/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove393 v26855/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove404 v19739/EN.Certificate.ReplayGluingRows.Block070.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove418 v27075/EN.Certificate.ReplayGluingRows.Block070.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v27077/EN.Certificate.ReplayGluingRows.Blo\
    ck070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove449 v36877/EN.Certificate.ReplayGluing\
    Rows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove465;v05476/EN.Certificate.Repl\
    ayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v08327/EN.Certifica\
    te.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146 v09610/EN.C\
    ertificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172 v10\
    041/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e183;v16897/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove213 v18432/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove243 v22168/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0002.maskMove261 v25763/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0002.maskMove275 v18613/EN.Certificate.ReplayGluingRows.Block070.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0002.maskMove289 v19506/EN.Certificate.ReplayGluingRows.Block070.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v28258/EN.Certificate.ReplayGluingRows.Bl\
    ock070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v28348/EN.Certificate.ReplayGluin\
    gRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v24858/EN.Certificate.Rep\
    layGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v28435/EN.Certifi\
    cate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v28474/EN\
    .Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v\
    37044/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskM\
    ove408 v27291/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    03.maskMove423 v29084/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0003.maskMove439 v37207/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove454 v37290/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0003.maskMove469;v16904/EN.Certificate.ReplayGluingRows.Block070.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v18433/EN.Certificate.ReplayGluingRows.Block070\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v22176/EN.Certificate.ReplayGluingRows.\
    Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v25764/EN.Certificate.ReplayGlu\
    ingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v18614/EN.Certificate.R\
    eplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v19507/EN.Certi\
    ficate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v28257/\
    EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove31\
    8 v28347/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove337 v24858/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove359 v28434/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove383 v28462/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove396 v37038/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove408 v27291/EN.Certificate.ReplayGluingRows.Block070.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v29083/EN.Certificate.ReplayGluingRows.Block\
    070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v37206/EN.Certificate.ReplayGluingRo\
    ws.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454 v37289/EN.Certificate.Replay\
    GluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469;v05440/EN.Certificat\
    e.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v08264/EN.Cer\
    tificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove145 v0953\
    1/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    73 v09845/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove183;v16900/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove214 v18434/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove243 v22157/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove261 v25749/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove275 v18615/EN.Certificate.ReplayGluingRows.Block070.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove290 v19508/EN.Certificate.ReplayGluingRows.Bloc\
    k070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v28259/EN.Certificate.ReplayGluingR\
    ows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v28316/EN.Certificate.Repla\
    yGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v24861/EN.Certifica\
    te.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove361 v28436/EN.C\
    ertificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v28\
    449/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e396 v37041/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003\
    .maskMove409 v27293/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove425 v29086/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove439 v37209/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0003.maskMove455 v37273/EN.Certificate.ReplayGluingRows.Block070.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0003.maskMove469;v05488/EN.Certificate.ReplayGluingRows.Block070.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove88 v08322/EN.Certificate.ReplayGluingRows.Blo\
    ck070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146 v09564/EN.Certificate.ReplayGluing\
    Rows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove173 v09936/EN.Certificate.Repl\
    ayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove183;v16907/EN.Certific\
    ate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v18438/EN.\
    Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v2\
    2172/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve261 v25767/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove275 v18617/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove290 v19511/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove303 v28261/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove318 v28340/EN.Certificate.ReplayGluingRows.Block070.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v24866/EN.Certificate.ReplayGluingRows.Block070.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v28438/EN.Certificate.ReplayGluingRows.B\
    lock070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v28476/EN.Certificate.ReplayGlui\
    ngRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v37046/EN.Certificate.Re\
    playGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove408 v27294/EN.Certif\
    icate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v29088/E\
    N.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 \
    v37210/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move454 v37281/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove469"

/-- The block column at an offset from column 000 in row 020. -/
noncomputable def Row020From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 020 from column 000. -/
abbrev Row020From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 20) (Row020From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row020From000Witnesses[j.val]?.getD []) (Row020From000[j.val]?.getD ([], [])).1 = true

theorem Row020From000Slice0Cell0 : Row020From000Claim (indexAfter (n := 34) 20 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template46
      (Row020From000Witnesses[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell1 : Row020From000Claim (indexAfter (n := 34) 20 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template47
      (Row020From000Witnesses[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell2 : Row020From000Claim (indexAfter (n := 34) 20 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template46
      (Row020From000Witnesses[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell3 : Row020From000Claim (indexAfter (n := 34) 20 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template46
      (Row020From000Witnesses[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell4 : Row020From000Claim (indexAfter (n := 34) 20 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template48
      (Row020From000Witnesses[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell5 : Row020From000Claim (indexAfter (n := 34) 20 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template48
      (Row020From000Witnesses[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell6 : Row020From000Claim (indexAfter (n := 34) 20 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template48
      (Row020From000Witnesses[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell7 : Row020From000Claim (indexAfter (n := 34) 20 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template49
      (Row020From000Witnesses[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell8 : Row020From000Claim (indexAfter (n := 34) 20 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template50
      (Row020From000Witnesses[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell9 : Row020From000Claim (indexAfter (n := 34) 20 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template50
      (Row020From000Witnesses[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell10 : Row020From000Claim (indexAfter (n := 34) 20 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template49
      (Row020From000Witnesses[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell11 : Row020From000Claim (indexAfter (n := 34) 20 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template50
      (Row020From000Witnesses[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell12 : Row020From000Claim (indexAfter (n := 34) 20 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template49
      (Row020From000Witnesses[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0Cell13 : Row020From000Claim (indexAfter (n := 34) 20 (indexFromSlice
    (0 : Fin ((14 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 20) (Row020From000Column (indexAfter
    (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template50
      (Row020From000Witnesses[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row020From000[(indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row020From000Slice0 : ∀ j : Fin (indexSliceWidth 14 (0 : Fin ((14 + 15) / 16))),
    Row020From000Claim (indexAfter (n := 34) 20 (indexFromSlice (0 : Fin ((14 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row020From000Slice0Cell0
  · exact Row020From000Slice0Cell1
  · exact Row020From000Slice0Cell2
  · exact Row020From000Slice0Cell3
  · exact Row020From000Slice0Cell4
  · exact Row020From000Slice0Cell5
  · exact Row020From000Slice0Cell6
  · exact Row020From000Slice0Cell7
  · exact Row020From000Slice0Cell8
  · exact Row020From000Slice0Cell9
  · exact Row020From000Slice0Cell10
  · exact Row020From000Slice0Cell11
  · exact Row020From000Slice0Cell12
  · exact Row020From000Slice0Cell13

theorem Row020From000Tail : ∀ j : Fin 14, Row020From000Claim (indexAfter (n := 34) 20 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row020From000Slice0

theorem Row020From000Check : ∀ j : Fin 34, 20 ≤ j.val + 0 → Row020From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 20) Row020From000Tail j hupper


theorem Row020From000OK (j : Fin 34) (hupper : 20 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 20).val] = some F ∧
      decodeFlag root block.flags[(Row020From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row020From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row020From000Check j hupper)



/-- The pattern keys and flag relabelings for row 021 starting at column 000. -/
noncomputable def Row021From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;v01440 v02265;v04221 v05833 v06352 v08828;v04228 v05840 v06345 v0883\
      5;v04358 v06752 v06752 v09281;v04347 v06694 v06727 v09241;v04370 v06777 v06784 v09315;v0\
      2548 v02755;v05440 v06294 v09550 v09680;v05464 v06329 v09555 v09687;v02537 v02742;v0547\
      6 v06378 v09569 v09701;v02543 v02682;v05488 v06392 v09562 v09694"

/-- The serialization and relabeling witnesses for row 021 from column 000. -/
noncomputable def Row021From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;v01440/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove0 v02265/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove35;v04221/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove63 v05833/EN.Certificate.ReplayGluingRows.Block070.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v06352/EN.Certificate.ReplayGluingRows.Block07\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v08828/EN.Certificate.ReplayGluingRows\
    .Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151;v04228/EN.Certificate.ReplayGl\
    uingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v05840/EN.Certificate.R\
    eplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v06345/EN.Certif\
    icate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v08835/E\
    N.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151;\
    v04358/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move68 v06752/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove99 v06752/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove121 v09281/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove152;v04347/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove69 v06694/EN.Certificate.ReplayGluingRows.Block070.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove100 v06727/EN.Certificate.ReplayGluingRows.Block070.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v09241/EN.Certificate.ReplayGluingRows.Bl\
    ock070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152;v04370/EN.Certificate.ReplayGluin\
    gRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v06777/EN.Certificate.Repl\
    ayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v06784/EN.Certifica\
    te.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v09315/EN.C\
    ertificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152;v02\
    548/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e19 v02755/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove42;v05440/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove79 v06294/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove109 v09550/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove138 v09680/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove162;v05464/EN.Certificate.ReplayGluingRows.Block070.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v06329/EN.Certificate.ReplayGluingRows.Block0\
    70.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v09555/EN.Certificate.ReplayGluingRow\
    s.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138 v09687/EN.Certificate.ReplayG\
    luingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162;v02537/EN.Certificate\
    .ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v02742/EN.Cert\
    ificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove42;v05476/\
    EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 \
    v06378/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move109 v09569/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove138 v09701/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove162;v02543/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove22 v02682/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove41;v05488/EN.Certificate.ReplayGluingRows.Block070.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v06392/EN.Certificate.ReplayGluingRows.Block070.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v09562/EN.Certificate.ReplayGluingRows.Bl\
    ock070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138 v09694/EN.Certificate.ReplayGluin\
    gRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162"

/-- The block column at an offset from column 000 in row 021. -/
noncomputable def Row021From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 021 from column 000. -/
abbrev Row021From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 21) (Row021From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row021From000Witnesses[j.val]?.getD []) (Row021From000[j.val]?.getD ([], [])).1 = true

theorem Row021From000Slice0Cell0 : Row021From000Claim (indexAfter (n := 34) 21 (indexFromSlice
    (0 : Fin ((13 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template41
      (Row021From000Witnesses[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0Cell1 : Row021From000Claim (indexAfter (n := 34) 21 (indexFromSlice
    (0 : Fin ((13 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template42
      (Row021From000Witnesses[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0Cell2 : Row021From000Claim (indexAfter (n := 34) 21 (indexFromSlice
    (0 : Fin ((13 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template42
      (Row021From000Witnesses[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0Cell3 : Row021From000Claim (indexAfter (n := 34) 21 (indexFromSlice
    (0 : Fin ((13 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template43
      (Row021From000Witnesses[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0Cell4 : Row021From000Claim (indexAfter (n := 34) 21 (indexFromSlice
    (0 : Fin ((13 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template43
      (Row021From000Witnesses[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0Cell5 : Row021From000Claim (indexAfter (n := 34) 21 (indexFromSlice
    (0 : Fin ((13 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template43
      (Row021From000Witnesses[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0Cell6 : Row021From000Claim (indexAfter (n := 34) 21 (indexFromSlice
    (0 : Fin ((13 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template44
      (Row021From000Witnesses[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0Cell7 : Row021From000Claim (indexAfter (n := 34) 21 (indexFromSlice
    (0 : Fin ((13 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template45
      (Row021From000Witnesses[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0Cell8 : Row021From000Claim (indexAfter (n := 34) 21 (indexFromSlice
    (0 : Fin ((13 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template45
      (Row021From000Witnesses[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0Cell9 : Row021From000Claim (indexAfter (n := 34) 21 (indexFromSlice
    (0 : Fin ((13 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template44
      (Row021From000Witnesses[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0Cell10 : Row021From000Claim (indexAfter (n := 34) 21 (indexFromSlice
    (0 : Fin ((13 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template45
      (Row021From000Witnesses[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0Cell11 : Row021From000Claim (indexAfter (n := 34) 21 (indexFromSlice
    (0 : Fin ((13 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template44
      (Row021From000Witnesses[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0Cell12 : Row021From000Claim (indexAfter (n := 34) 21 (indexFromSlice
    (0 : Fin ((13 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 21) (Row021From000Column (indexAfter
    (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template45
      (Row021From000Witnesses[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row021From000[(indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row021From000Slice0 : ∀ j : Fin (indexSliceWidth 13 (0 : Fin ((13 + 15) / 16))),
    Row021From000Claim (indexAfter (n := 34) 21 (indexFromSlice (0 : Fin ((13 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row021From000Slice0Cell0
  · exact Row021From000Slice0Cell1
  · exact Row021From000Slice0Cell2
  · exact Row021From000Slice0Cell3
  · exact Row021From000Slice0Cell4
  · exact Row021From000Slice0Cell5
  · exact Row021From000Slice0Cell6
  · exact Row021From000Slice0Cell7
  · exact Row021From000Slice0Cell8
  · exact Row021From000Slice0Cell9
  · exact Row021From000Slice0Cell10
  · exact Row021From000Slice0Cell11
  · exact Row021From000Slice0Cell12

theorem Row021From000Tail : ∀ j : Fin 13, Row021From000Claim (indexAfter (n := 34) 21 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row021From000Slice0

theorem Row021From000Check : ∀ j : Fin 34, 21 ≤ j.val + 0 → Row021From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 21) Row021From000Tail j hupper


theorem Row021From000OK (j : Fin 34) (hupper : 21 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 21).val] = some F ∧
      decodeFlag root block.flags[(Row021From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row021From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row021From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block070.Rows016From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block070.Rows016From000

open EN.Certificate.ReplayGluingRows.Block070
    EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 022 starting at column 000. -/
noncomputable def Row022From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;v16033 v16467 v16935 v18513 v16935 v18513 v24226 v26444 v17293 v24287 v1\
    9537 v26753 v19537 v26753 v27006 v36798;v16034 v16468 v16934 v18514 v16949 v18523 v24228 v2644\
    6 v17290 v24282 v19530 v26746 v19541 v26759 v27001 v36799;v16094 v17243 v17243 v19340 v17339 v\
    19634 v24344 v26871 v17339 v24344 v19634 v26871 v19745 v27086 v27086 v36884;v16093 v17241 v172\
    42 v19339 v17326 v19610 v24329 v26844 v17334 v24338 v19627 v26863 v19733 v27059 v27069 v36869;\
    v16090 v17237 v17238 v19336 v17343 v19640 v24349 v26878 v17349 v24354 v19647 v26885 v19753 v27\
    093 v27104 v36890;v05432 v08269 v09564 v10006;v16900 v18442 v22148 v25742 v18617 v19520 v2827\
    4 v28358 v24861 v28456 v28439 v37048 v27294 v29108 v37218 v37303;v16906 v18448 v22151 v25743 v\
    18623 v19527 v28269 v28354 v24861 v28449 v28436 v37041 v27294 v29100 v37212 v37298;v05419 v082\
    36 v09517 v09831;v16897 v18453 v22146 v25739 v18626 v19533 v28262 v28319 v24858 v28462 v28434 \
    v37038 v27298 v29121 v37213 v37277;v05439 v08262 v09551 v09922;v16907 v18460 v22149 v25746 v18\
    632 v19545 v28274 v28343 v24866 v28471 v28440 v37050 v27301 v29130 v37218 v37285"

/-- The serialization and relabeling witnesses for row 022 from column 000. -/
noncomputable def Row022From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;v16033/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove199 v16467/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove232 v16935/EN.Certificate.ReplayGluingRows.Block070.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v18513/EN.Certificate.ReplayGluingRows.Block070.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v16935/EN.Certificate.ReplayGluingRows.B\
    lock070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v18513/EN.Certificate.ReplayGlui\
    ngRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v24226/EN.Certificate.Re\
    playGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v26444/EN.Certif\
    icate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v17293/E\
    N.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 \
    v24287/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move373 v19537/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove392 v26753/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove403 v19537/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove417 v26753/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove433 v27006/EN.Certificate.ReplayGluingRows.Block070.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove447 v36798/EN.Certificate.ReplayGluingRows.Block07\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove464;v16034/EN.Certificate.ReplayGluingRows\
    .Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v16468/EN.Certificate.ReplayGl\
    uingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v16934/EN.Certificate.\
    ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v18514/EN.Cert\
    ificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v16949\
    /EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove28\
    3 v18523/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove298 v24228/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove310 v26446/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove328 v17290/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove348 v24282/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove374 v19530/EN.Certificate.ReplayGluingRows.Block070.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v26746/EN.Certificate.ReplayGluingRows.Block\
    070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove403 v19541/EN.Certificate.ReplayGluingRo\
    ws.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v26759/EN.Certificate.Replay\
    GluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove433 v27001/EN.Certificat\
    e.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove448 v36799/EN.Ce\
    rtificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove463;v160\
    94/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    204 v17243/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove237 v17243/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove257 v19340/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove272 v17339/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove284 v19634/EN.Certificate.ReplayGluingRows.Block070.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove299 v24344/EN.Certificate.ReplayGluingRows.Block070.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v26871/EN.Certificate.ReplayGluingRows.Blo\
    ck070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v17339/EN.Certificate.ReplayGluing\
    Rows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove350 v24344/EN.Certificate.Repl\
    ayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v19634/EN.Certific\
    ate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v26871/EN.\
    Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v1\
    9745/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve418 v27086/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove434 v27086/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove449 v36884/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove465;v16093/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove203 v17241/EN.Certificate.ReplayGluingRows.Block070.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove236 v17242/EN.Certificate.ReplayGluingRows.Block070.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v19339/EN.Certificate.ReplayGluingRows.B\
    lock070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v17326/EN.Certificate.ReplayGlui\
    ngRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v19610/EN.Certificate.Re\
    playGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v24329/EN.Certif\
    icate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v26844/E\
    N.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 \
    v17334/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move351 v24338/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove377 v19627/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove393 v26863/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove404 v19733/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove418 v27059/EN.Certificate.ReplayGluingRows.Block070.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v27069/EN.Certificate.ReplayGluingRows.Block07\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove449 v36869/EN.Certificate.ReplayGluingRows\
    .Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove465;v16090/EN.Certificate.ReplayGl\
    uingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 v17237/EN.Certificate.\
    ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove237 v17238/EN.Cert\
    ificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v19336\
    /EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove27\
    2 v17343/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove284 v19640/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove299 v24349/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove312 v26878/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove330 v17349/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove350 v24354/EN.Certificate.ReplayGluingRows.Block070.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove376 v19647/EN.Certificate.ReplayGluingRows.Block\
    070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v26885/EN.Certificate.ReplayGluingRo\
    ws.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v19753/EN.Certificate.Replay\
    GluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v27093/EN.Certificat\
    e.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v27104/EN.Ce\
    rtificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove449 v368\
    90/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    465;v05432/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove88 v08269/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove146 v09564/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove172 v10006/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove183;v16900/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove213 v18442/EN.Certificate.ReplayGluingRows.Block070.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v22148/EN.Certificate.ReplayGluingRows.Bloc\
    k070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v25742/EN.Certificate.ReplayGluingR\
    ows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v18617/EN.Certificate.Repla\
    yGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v19520/EN.Certifica\
    te.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v28274/EN.C\
    ertificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v28\
    358/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e337 v24861/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove358 v28456/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove383 v28439/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove396 v37048/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0003.maskMove410 v27294/EN.Certificate.ReplayGluingRows.Block070.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0003.maskMove421 v29108/EN.Certificate.ReplayGluingRows.Block070.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v37218/EN.Certificate.ReplayGluingRows.Bl\
    ock070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v37303/EN.Certificate.ReplayGluin\
    gRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469;v16906/EN.Certificate.Rep\
    layGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v18448/EN.Certifi\
    cate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v22151/EN\
    .Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v\
    25743/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove275 v18623/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove289 v19527/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove303 v28269/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove318 v28354/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove337 v24861/EN.Certificate.ReplayGluingRows.Block070.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove359 v28449/EN.Certificate.ReplayGluingRows.Block070\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v28436/EN.Certificate.ReplayGluingRows.\
    Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v37041/EN.Certificate.ReplayGlu\
    ingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove411 v27294/EN.Certificate.R\
    eplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v29100/EN.Certi\
    ficate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v37212/\
    EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove45\
    3 v37298/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove469;v05419/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove88 v08236/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove146 v09517/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove172 v09831/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove183;v16897/EN.Certificate.ReplayGluingRows.Block070.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v18453/EN.Certificate.ReplayGluingRows.Block0\
    70.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v22146/EN.Certificate.ReplayGluingRow\
    s.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v25739/EN.Certificate.ReplayG\
    luingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v18626/EN.Certificate\
    .ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v19533/EN.Cer\
    tificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v2826\
    2/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove3\
    19 v28319/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
    askMove337 v24858/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove361 v28462/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove383 v28434/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0003.maskMove396 v37038/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0003.maskMove410 v27298/EN.Certificate.ReplayGluingRows.Block070.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v29121/EN.Certificate.ReplayGluingRows.Bloc\
    k070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v37213/EN.Certificate.ReplayGluingR\
    ows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455 v37277/EN.Certificate.Repla\
    yGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469;v05439/EN.Certifica\
    te.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove88 v08262/EN.Ce\
    rtificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146 v095\
    51/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    172 v09922/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove183;v16907/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove214 v18460/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove243 v22149/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove261 v25746/EN.Certificate.ReplayGluingRows.Block070.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove275 v18632/EN.Certificate.ReplayGluingRows.Block070.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v19545/EN.Certificate.ReplayGluingRows.Blo\
    ck070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v28274/EN.Certificate.ReplayGluing\
    Rows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v28343/EN.Certificate.Repl\
    ayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v24866/EN.Certific\
    ate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove360 v28471/EN.\
    Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v2\
    8440/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve396 v37050/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove410 v27301/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove422 v29130/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove439 v37218/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove456 v37285/EN.Certificate.ReplayGluingRows.Block070.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove469"

/-- The block column at an offset from column 000 in row 022. -/
noncomputable def Row022From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 022 from column 000. -/
abbrev Row022From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 22) (Row022From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row022From000Witnesses[j.val]?.getD []) (Row022From000[j.val]?.getD ([], [])).1 = true

theorem Row022From000Slice0Cell0 : Row022From000Claim (indexAfter (n := 34) 22 (indexFromSlice
    (0 : Fin ((12 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template46
      (Row022From000Witnesses[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice0Cell1 : Row022From000Claim (indexAfter (n := 34) 22 (indexFromSlice
    (0 : Fin ((12 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template46
      (Row022From000Witnesses[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice0Cell2 : Row022From000Claim (indexAfter (n := 34) 22 (indexFromSlice
    (0 : Fin ((12 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template48
      (Row022From000Witnesses[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice0Cell3 : Row022From000Claim (indexAfter (n := 34) 22 (indexFromSlice
    (0 : Fin ((12 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template48
      (Row022From000Witnesses[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice0Cell4 : Row022From000Claim (indexAfter (n := 34) 22 (indexFromSlice
    (0 : Fin ((12 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template48
      (Row022From000Witnesses[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice0Cell5 : Row022From000Claim (indexAfter (n := 34) 22 (indexFromSlice
    (0 : Fin ((12 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template49
      (Row022From000Witnesses[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice0Cell6 : Row022From000Claim (indexAfter (n := 34) 22 (indexFromSlice
    (0 : Fin ((12 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template50
      (Row022From000Witnesses[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice0Cell7 : Row022From000Claim (indexAfter (n := 34) 22 (indexFromSlice
    (0 : Fin ((12 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template50
      (Row022From000Witnesses[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice0Cell8 : Row022From000Claim (indexAfter (n := 34) 22 (indexFromSlice
    (0 : Fin ((12 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template49
      (Row022From000Witnesses[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice0Cell9 : Row022From000Claim (indexAfter (n := 34) 22 (indexFromSlice
    (0 : Fin ((12 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template50
      (Row022From000Witnesses[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice0Cell10 : Row022From000Claim (indexAfter (n := 34) 22 (indexFromSlice
    (0 : Fin ((12 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template49
      (Row022From000Witnesses[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice0Cell11 : Row022From000Claim (indexAfter (n := 34) 22 (indexFromSlice
    (0 : Fin ((12 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 22) (Row022From000Column (indexAfter
    (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template50
      (Row022From000Witnesses[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row022From000[(indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row022From000Slice0 : ∀ j : Fin (indexSliceWidth 12 (0 : Fin ((12 + 15) / 16))),
    Row022From000Claim (indexAfter (n := 34) 22 (indexFromSlice (0 : Fin ((12 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row022From000Slice0Cell0
  · exact Row022From000Slice0Cell1
  · exact Row022From000Slice0Cell2
  · exact Row022From000Slice0Cell3
  · exact Row022From000Slice0Cell4
  · exact Row022From000Slice0Cell5
  · exact Row022From000Slice0Cell6
  · exact Row022From000Slice0Cell7
  · exact Row022From000Slice0Cell8
  · exact Row022From000Slice0Cell9
  · exact Row022From000Slice0Cell10
  · exact Row022From000Slice0Cell11

theorem Row022From000Tail : ∀ j : Fin 12, Row022From000Claim (indexAfter (n := 34) 22 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row022From000Slice0

theorem Row022From000Check : ∀ j : Fin 34, 22 ≤ j.val + 0 → Row022From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 22) Row022From000Tail j hupper


theorem Row022From000OK (j : Fin 34) (hupper : 22 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 22).val] = some F ∧
      decodeFlag root block.flags[(Row022From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row022From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row022From000Check j hupper)



/-- The pattern keys and flag relabelings for row 023 starting at column 000. -/
noncomputable def Row023From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;v16039 v16474 v16943 v18530 v16943 v18530 v24232 v26451 v17289 v24\
      283 v19531 v26748 v19531 v26748 v26999 v36805;v16096 v17251 v17251 v19351 v17338 v19635 \
      v24345 v26873 v17338 v24345 v19635 v26873 v19743 v27084 v27084 v36885;v16094 v17243 v172\
      48 v19347 v17325 v19611 v24330 v26846 v17332 v24339 v19628 v26865 v19730 v27057 v27067 v\
      36870;v16091 v17239 v17246 v19344 v17342 v19641 v24350 v26880 v17346 v24355 v19651 v2689\
      1 v19748 v27091 v27098 v36891;v05457 v08293 v09590 v10027;v16901 v18443 v22161 v25757 v1\
      8616 v19521 v28276 v28359 v24859 v28454 v28454 v37053 v27292 v29106 v37217 v37305;v1690\
      9 v18449 v22164 v25758 v18622 v19528 v28271 v28355 v24860 v28447 v28451 v37042 v27293 v2\
      9098 v37211 v37300;v05426 v08243 v09524 v09838;v16898 v18454 v22154 v25748 v18625 v1953\
      4 v28263 v28320 v24857 v28460 v28443 v37039 v27297 v29119 v37214 v37279;v05463 v08288 v0\
      9557 v09929;v16910 v18463 v22162 v25761 v18630 v19546 v28275 v28344 v24862 v28469 v2845\
      5 v37054 v27299 v29128 v37219 v37287"

/-- The serialization and relabeling witnesses for row 023 from column 000. -/
noncomputable def Row023From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;v16039/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove199 v16474/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove232 v16943/EN.Certificate.ReplayGluingRows.Block070.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove255 v18530/EN.Certificate.ReplayGluingRows.Block070\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v16943/EN.Certificate.ReplayGluingRows.\
    Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v18530/EN.Certificate.ReplayGlu\
    ingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove298 v24232/EN.Certificate.R\
    eplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v26451/EN.Certi\
    ficate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove329 v17289/\
    EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove34\
    7 v24283/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove373 v19531/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove392 v26748/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove403 v19531/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove417 v26748/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove433 v26999/EN.Certificate.ReplayGluingRows.Block070.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove447 v36805/EN.Certificate.ReplayGluingRows.Block\
    070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove464;v16096/EN.Certificate.ReplayGluingRo\
    ws.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v17251/EN.Certificate.Replay\
    GluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v17251/EN.Certificat\
    e.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v19351/EN.Ce\
    rtificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v173\
    38/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    284 v19635/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove299 v24345/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove312 v26873/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove330 v17338/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove350 v24345/EN.Certificate.ReplayGluingRows.Block070.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove376 v19635/EN.Certificate.ReplayGluingRows.Block070.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v26873/EN.Certificate.ReplayGluingRows.Blo\
    ck070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 v19743/EN.Certificate.ReplayGluing\
    Rows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v27084/EN.Certificate.Repl\
    ayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v27084/EN.Certific\
    ate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove449 v36885/EN.\
    Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove465;v1\
    6094/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve203 v17243/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove236 v17248/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove256 v19347/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove271 v17325/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove284 v19611/EN.Certificate.ReplayGluingRows.Block070.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v24330/EN.Certificate.ReplayGluingRows.Block070.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v26846/EN.Certificate.ReplayGluingRows.B\
    lock070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove330 v17332/EN.Certificate.ReplayGlui\
    ngRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v24339/EN.Certificate.Re\
    playGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v19628/EN.Certif\
    icate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v26865/E\
    N.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove404 \
    v19730/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move418 v27057/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove434 v27067/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove449 v36870/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove465;v16091/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove205 v17239/EN.Certificate.ReplayGluingRows.Block070.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove238 v17246/EN.Certificate.ReplayGluingRows.Block07\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove257 v19344/EN.Certificate.ReplayGluingRows\
    .Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v17342/EN.Certificate.ReplayGl\
    uingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v19641/EN.Certificate.\
    ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove299 v24350/EN.Cert\
    ificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v26880\
    /EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove33\
    0 v17346/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove351 v24355/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove377 v19651/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove393 v26891/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove404 v19748/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove418 v27091/EN.Certificate.ReplayGluingRows.Block070.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove434 v27098/EN.Certificate.ReplayGluingRows.Block\
    070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove449 v36891/EN.Certificate.ReplayGluingRo\
    ws.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove465;v05457/EN.Certificate.Replay\
    GluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove88 v08293/EN.Certificate\
    .ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146 v09590/EN.Cer\
    tificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172 v1002\
    7/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    83;v16901/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove213 v18443/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove243 v22161/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove261 v25757/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove275 v18616/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove289 v19521/EN.Certificate.ReplayGluingRows.Block070.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v28276/EN.Certificate.ReplayGluingRows.Bloc\
    k070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v28359/EN.Certificate.ReplayGluingR\
    ows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v24859/EN.Certificate.Repla\
    yGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove360 v28454/EN.Certifica\
    te.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v28454/EN.C\
    ertificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v37\
    053/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e408 v27292/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003\
    .maskMove421 v29106/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0003.maskMove439 v37217/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove454 v37305/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0003.maskMove469;v16909/EN.Certificate.ReplayGluingRows.Block070.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove214 v18449/EN.Certificate.ReplayGluingRows.Block070.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v22164/EN.Certificate.ReplayGluingRows.Bl\
    ock070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove261 v25758/EN.Certificate.ReplayGluin\
    gRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove275 v18622/EN.Certificate.Rep\
    layGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v19528/EN.Certifi\
    cate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v28271/EN\
    .Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove318 v\
    28355/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskM\
    ove337 v24860/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    02.maskMove360 v28447/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove383 v28451/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0003.maskMove396 v37042/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0003.maskMove411 v27293/EN.Certificate.ReplayGluingRows.Block070.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0003.maskMove422 v29098/EN.Certificate.ReplayGluingRows.Block070\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v37211/EN.Certificate.ReplayGluingRows.\
    Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v37300/EN.Certificate.ReplayGlu\
    ingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469;v05426/EN.Certificate.R\
    eplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v08243/EN.Certif\
    icate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove145 v09524/E\
    N.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172 \
    v09838/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move183;v16898/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove214 v18454/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove243 v22154/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove261 v25748/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove275 v18625/EN.Certificate.ReplayGluingRows.Block070.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove289 v19534/EN.Certificate.ReplayGluingRows.Block07\
    0.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v28263/EN.Certificate.ReplayGluingRows\
    .Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove319 v28320/EN.Certificate.ReplayGl\
    uingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove337 v24857/EN.Certificate.\
    ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove360 v28460/EN.Cert\
    ificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v28443\
    /EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove39\
    6 v37039/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove410 v27297/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove422 v29119/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove439 v37214/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove455 v37279/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove469;v05463/EN.Certificate.ReplayGluingRows.Block070.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove88 v08288/EN.Certificate.ReplayGluingRows.Block0\
    70.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove145 v09557/EN.Certificate.ReplayGluingRow\
    s.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove173 v09929/EN.Certificate.ReplayG\
    luingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove183;v16910/EN.Certificate\
    .ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v18463/EN.Cer\
    tificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove243 v2216\
    2/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove2\
    61 v25761/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.m\
    askMove275 v18630/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove289 v19546/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove303 v28275/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove319 v28344/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove337 v24862/EN.Certificate.ReplayGluingRows.Block070.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove360 v28469/EN.Certificate.ReplayGluingRows.Bloc\
    k070.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove383 v28455/EN.Certificate.ReplayGluingR\
    ows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove396 v37054/EN.Certificate.Repla\
    yGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove409 v27299/EN.Certifica\
    te.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove421 v29128/EN.C\
    ertificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v37\
    219/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e456 v37287/EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.MaskMoves.Part0003\
    .maskMove469"

/-- The block column at an offset from column 000 in row 023. -/
noncomputable def Row023From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 023 from column 000. -/
abbrev Row023From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 23) (Row023From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row023From000Witnesses[j.val]?.getD []) (Row023From000[j.val]?.getD ([], [])).1 = true

theorem Row023From000Slice0Cell0 : Row023From000Claim (indexAfter (n := 34) 23 (indexFromSlice
    (0 : Fin ((11 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template46
      (Row023From000Witnesses[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice0Cell1 : Row023From000Claim (indexAfter (n := 34) 23 (indexFromSlice
    (0 : Fin ((11 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template48
      (Row023From000Witnesses[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice0Cell2 : Row023From000Claim (indexAfter (n := 34) 23 (indexFromSlice
    (0 : Fin ((11 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template48
      (Row023From000Witnesses[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice0Cell3 : Row023From000Claim (indexAfter (n := 34) 23 (indexFromSlice
    (0 : Fin ((11 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template48
      (Row023From000Witnesses[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice0Cell4 : Row023From000Claim (indexAfter (n := 34) 23 (indexFromSlice
    (0 : Fin ((11 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template49
      (Row023From000Witnesses[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice0Cell5 : Row023From000Claim (indexAfter (n := 34) 23 (indexFromSlice
    (0 : Fin ((11 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template50
      (Row023From000Witnesses[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice0Cell6 : Row023From000Claim (indexAfter (n := 34) 23 (indexFromSlice
    (0 : Fin ((11 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template50
      (Row023From000Witnesses[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice0Cell7 : Row023From000Claim (indexAfter (n := 34) 23 (indexFromSlice
    (0 : Fin ((11 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template49
      (Row023From000Witnesses[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice0Cell8 : Row023From000Claim (indexAfter (n := 34) 23 (indexFromSlice
    (0 : Fin ((11 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template50
      (Row023From000Witnesses[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice0Cell9 : Row023From000Claim (indexAfter (n := 34) 23 (indexFromSlice
    (0 : Fin ((11 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template49
      (Row023From000Witnesses[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice0Cell10 : Row023From000Claim (indexAfter (n := 34) 23 (indexFromSlice
    (0 : Fin ((11 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 23) (Row023From000Column (indexAfter
    (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block070.SharedRowsb657caa4c1b7.Templates.Part0001.template50
      (Row023From000Witnesses[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row023From000[(indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row023From000Slice0 : ∀ j : Fin (indexSliceWidth 11 (0 : Fin ((11 + 15) / 16))),
    Row023From000Claim (indexAfter (n := 34) 23 (indexFromSlice (0 : Fin ((11 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row023From000Slice0Cell0
  · exact Row023From000Slice0Cell1
  · exact Row023From000Slice0Cell2
  · exact Row023From000Slice0Cell3
  · exact Row023From000Slice0Cell4
  · exact Row023From000Slice0Cell5
  · exact Row023From000Slice0Cell6
  · exact Row023From000Slice0Cell7
  · exact Row023From000Slice0Cell8
  · exact Row023From000Slice0Cell9
  · exact Row023From000Slice0Cell10

theorem Row023From000Tail : ∀ j : Fin 11, Row023From000Claim (indexAfter (n := 34) 23 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row023From000Slice0

theorem Row023From000Check : ∀ j : Fin 34, 23 ≤ j.val + 0 → Row023From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 23) Row023From000Tail j hupper


theorem Row023From000OK (j : Fin 34) (hupper : 23 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 23).val] = some F ∧
      decodeFlag root block.flags[(Row023From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row023From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row023From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block070.Rows016From000
end
