/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block309.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000



public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000



public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0000


public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplateBridge
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows008From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 012 starting at column 000. -/
noncomputable def Row012From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;v00174;v00762;v00212;v00783;v00783;v01349;v01370;v01291;v01328;v01307;v00207;\
      v00777;v00178;v00757;v00208;v00794;v00776;v01882;v01898;v01845;v01861;v01881;v01152;v011\
      15;v01158;v01137;v01131;v02124;v02145;v02045;v02082;v02062;v02103;v00194;v01025;v00171;v\
      01004;v00204;v01044;v01059;v02529;v02548;v02517;v02537;v02543;v01856;v01840;v01875;v0187\
      5;v01893;v02714;v02671;v02638;v02659;v02583;v02693;v01316;v01279;v01337;v01297;v01358;v0\
      2645;v02679;v02624;v02700;v02569;v02666;v02076;v02039;v02118;v02097;v02056;v02139;v03041\
      \x3bv02970;v03026;v03046;v02873;v02868;v02965;v00191;v00168;v00203"

/-- The serialization and relabeling witnesses for row 012 from column 000. -/
noncomputable def Row012From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;v00174/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMo\
      ves.Part0000.maskMove1;v00762/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe08\
      06c6e.MaskMoves.Part0000.maskMove4;v00212/EN.Certificate.ReplayGluingRows.Block324.Share\
      dRowsc2abe0806c6e.MaskMoves.Part0000.maskMove0;v00783/EN.Certificate.ReplayGluingRows.Bl\
      ock324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove4;v00783/EN.Certificate.ReplayG\
      luingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove5;v01349/EN.Certifi\
      cate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove6;v0137\
      0/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.mas\
      kMove6;v01291/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.\
      Part0000.maskMove6;v01328/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6\
      e.MaskMoves.Part0000.maskMove6;v01307/EN.Certificate.ReplayGluingRows.Block324.SharedRow\
      sc2abe0806c6e.MaskMoves.Part0000.maskMove6;v00207/EN.Certificate.ReplayGluingRows.Block3\
      24.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove1;v00777/EN.Certificate.ReplayGluin\
      gRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove8;v00178/EN.Certificate\
      .ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove1;v00757/EN\
      .Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMov\
      e9;v00208/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part\
      0000.maskMove0;v00794/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Ma\
      skMoves.Part0000.maskMove9;v00776/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2a\
      be0806c6e.MaskMoves.Part0000.maskMove9;v01882/EN.Certificate.ReplayGluingRows.Block324.S\
      haredRowsc2abe0806c6e.MaskMoves.Part0000.maskMove10;v01898/EN.Certificate.ReplayGluingRo\
      ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove11;v01845/EN.Certificate.R\
      eplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove11;v01861/EN.\
      Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove\
      11;v01881/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part\
      0000.maskMove11;v01152/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
      askMoves.Part0000.maskMove13;v01115/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc\
      2abe0806c6e.MaskMoves.Part0000.maskMove13;v01158/EN.Certificate.ReplayGluingRows.Block32\
      4.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove12;v01137/EN.Certificate.ReplayGluin\
      gRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove12;v01131/EN.Certificat\
      e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove13;v02124/\
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskM\
      ove14;v02145/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
      art0000.maskMove14;v02045/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6\
      e.MaskMoves.Part0000.maskMove14;v02082/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
      wsc2abe0806c6e.MaskMoves.Part0000.maskMove14;v02062/EN.Certificate.ReplayGluingRows.Bloc\
      k324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove14;v02103/EN.Certificate.ReplayGl\
      uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove14;v00194/EN.Certifi\
      cate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove1;v0102\
      5/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.mas\
      kMove17;v00171/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
      .Part0000.maskMove1;v01004/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
      6e.MaskMoves.Part0000.maskMove17;v00204/EN.Certificate.ReplayGluingRows.Block324.SharedR\
      owsc2abe0806c6e.MaskMoves.Part0000.maskMove0;v01044/EN.Certificate.ReplayGluingRows.Bloc\
      k324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove17;v01059/EN.Certificate.ReplayGl\
      uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove17;v02529/EN.Certifi\
      cate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove25;v025\
      48/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.ma\
      skMove24;v02517/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMove\
      s.Part0000.maskMove27;v02537/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
      6c6e.MaskMoves.Part0000.maskMove22;v02543/EN.Certificate.ReplayGluingRows.Block324.Share\
      dRowsc2abe0806c6e.MaskMoves.Part0000.maskMove27;v01856/EN.Certificate.ReplayGluingRows.B\
      lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove28;v01840/EN.Certificate.Repla\
      yGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove28;v01875/EN.Cert\
      ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove28;v\
      01875/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000\
      .maskMove29;v01893/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
      oves.Part0000.maskMove28;v02714/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe\
      0806c6e.MaskMoves.Part0000.maskMove30;v02671/EN.Certificate.ReplayGluingRows.Block324.Sh\
      aredRowsc2abe0806c6e.MaskMoves.Part0000.maskMove31;v02638/EN.Certificate.ReplayGluingRow\
      s.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove30;v02659/EN.Certificate.Re\
      playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove30;v02583/EN.C\
      ertificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove3\
      0;v02693/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
      000.maskMove30;v01316/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Ma\
      skMoves.Part0000.maskMove32;v01279/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
      abe0806c6e.MaskMoves.Part0000.maskMove32;v01337/EN.Certificate.ReplayGluingRows.Block324\
      .SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove32;v01297/EN.Certificate.ReplayGluing\
      Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove33;v01358/EN.Certificate\
      .ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove32;v02645/E\
      N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMo\
      ve35;v02679/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Pa\
      rt0000.maskMove35;v02624/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
      .MaskMoves.Part0000.maskMove35;v02700/EN.Certificate.ReplayGluingRows.Block324.SharedRow\
      sc2abe0806c6e.MaskMoves.Part0000.maskMove35;v02569/EN.Certificate.ReplayGluingRows.Block\
      324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove35;v02666/EN.Certificate.ReplayGlu\
      ingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove35;v02076/EN.Certific\
      ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove36;v0203\
      9/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.mas\
      kMove36;v02118/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
      .Part0000.maskMove36;v02097/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806\
      c6e.MaskMoves.Part0000.maskMove36;v02056/EN.Certificate.ReplayGluingRows.Block324.Shared\
      Rowsc2abe0806c6e.MaskMoves.Part0000.maskMove37;v02139/EN.Certificate.ReplayGluingRows.Bl\
      ock324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove36;v03041/EN.Certificate.Replay\
      GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove39;v02970/EN.Certi\
      ficate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove38;v0\
      3026/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.\
      maskMove39;v03046/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMo\
      ves.Part0000.maskMove38;v02873/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
      806c6e.MaskMoves.Part0000.maskMove38;v02868/EN.Certificate.ReplayGluingRows.Block324.Sha\
      redRowsc2abe0806c6e.MaskMoves.Part0000.maskMove39;v02965/EN.Certificate.ReplayGluingRows\
      .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove39;v00191/EN.Certificate.Rep\
      layGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove1;v00168/EN.Cer\
      tificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove1;v\
      00203/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000\
      .maskMove0"

/-- The block column at an offset from column 000 in row 012. -/
noncomputable def Row012From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 012 from column 000. -/
abbrev Row012From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 12) (Row012From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row012From000Witnesses[j.val]?.getD []) (Row012From000[j.val]?.getD ([], [])).1 = true

theorem Row012From000Slice0Cell0 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (0 : Fin ((83 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0001.template61
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell1 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (0 : Fin ((83 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0001.template62
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell2 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (0 : Fin ((83 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0001.template61
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell3 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (0 : Fin ((83 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0001.template62
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell4 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (0 : Fin ((83 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0001.template62
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell5 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (0 : Fin ((83 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0001.template63
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell6 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (0 : Fin ((83 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0001.template63
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell7 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (0 : Fin ((83 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0001.template63
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell8 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (0 : Fin ((83 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0001.template63
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell9 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (0 : Fin ((83 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0001.template63
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell10 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (0 : Fin ((83 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template64
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell11 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (0 : Fin ((83 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template65
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell12 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (0 : Fin ((83 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template64
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell13 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (0 : Fin ((83 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template65
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell14 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (0 : Fin ((83 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template64
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0Cell15 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (0 : Fin ((83 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template65
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice0 : ∀ j : Fin (indexSliceWidth 83 (0 : Fin ((83 + 15) / 16))),
    Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice (0 : Fin ((83 + 15) / 16)) j)) := by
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

theorem Row012From000Slice1Cell0 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (1 : Fin ((83 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template65
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice1Cell1 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (1 : Fin ((83 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template66
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice1Cell2 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (1 : Fin ((83 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template66
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice1Cell3 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (1 : Fin ((83 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template66
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice1Cell4 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (1 : Fin ((83 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template66
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice1Cell5 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (1 : Fin ((83 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template66
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice1Cell6 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (1 : Fin ((83 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template67
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice1Cell7 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (1 : Fin ((83 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template67
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice1Cell8 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (1 : Fin ((83 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template67
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice1Cell9 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (1 : Fin ((83 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template67
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice1Cell10 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (1 : Fin ((83 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template67
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice1Cell11 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (1 : Fin ((83 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template68
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice1Cell12 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (1 : Fin ((83 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template68
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice1Cell13 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (1 : Fin ((83 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template68
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice1Cell14 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (1 : Fin ((83 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template68
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice1Cell15 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (1 : Fin ((83 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template68
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice1 : ∀ j : Fin (indexSliceWidth 83 (1 : Fin ((83 + 15) / 16))),
    Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice (1 : Fin ((83 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row012From000Slice1Cell0
  · exact Row012From000Slice1Cell1
  · exact Row012From000Slice1Cell2
  · exact Row012From000Slice1Cell3
  · exact Row012From000Slice1Cell4
  · exact Row012From000Slice1Cell5
  · exact Row012From000Slice1Cell6
  · exact Row012From000Slice1Cell7
  · exact Row012From000Slice1Cell8
  · exact Row012From000Slice1Cell9
  · exact Row012From000Slice1Cell10
  · exact Row012From000Slice1Cell11
  · exact Row012From000Slice1Cell12
  · exact Row012From000Slice1Cell13
  · exact Row012From000Slice1Cell14
  · exact Row012From000Slice1Cell15

theorem Row012From000Slice2Cell0 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (2 : Fin ((83 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template68
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice2Cell1 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (2 : Fin ((83 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template69
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice2Cell2 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (2 : Fin ((83 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template70
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice2Cell3 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (2 : Fin ((83 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template69
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice2Cell4 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (2 : Fin ((83 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template70
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice2Cell5 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (2 : Fin ((83 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template69
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice2Cell6 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (2 : Fin ((83 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template70
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice2Cell7 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (2 : Fin ((83 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template70
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice2Cell8 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (2 : Fin ((83 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template71
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice2Cell9 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (2 : Fin ((83 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template71
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice2Cell10 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (2 : Fin ((83 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template71
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice2Cell11 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (2 : Fin ((83 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template71
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice2Cell12 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (2 : Fin ((83 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template71
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice2Cell13 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (2 : Fin ((83 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template72
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice2Cell14 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (2 : Fin ((83 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template72
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice2Cell15 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (2 : Fin ((83 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template72
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice2 : ∀ j : Fin (indexSliceWidth 83 (2 : Fin ((83 + 15) / 16))),
    Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice (2 : Fin ((83 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row012From000Slice2Cell0
  · exact Row012From000Slice2Cell1
  · exact Row012From000Slice2Cell2
  · exact Row012From000Slice2Cell3
  · exact Row012From000Slice2Cell4
  · exact Row012From000Slice2Cell5
  · exact Row012From000Slice2Cell6
  · exact Row012From000Slice2Cell7
  · exact Row012From000Slice2Cell8
  · exact Row012From000Slice2Cell9
  · exact Row012From000Slice2Cell10
  · exact Row012From000Slice2Cell11
  · exact Row012From000Slice2Cell12
  · exact Row012From000Slice2Cell13
  · exact Row012From000Slice2Cell14
  · exact Row012From000Slice2Cell15

theorem Row012From000Slice3Cell0 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (3 : Fin ((83 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template72
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice3Cell1 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (3 : Fin ((83 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template72
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice3Cell2 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (3 : Fin ((83 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template73
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice3Cell3 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (3 : Fin ((83 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template73
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice3Cell4 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (3 : Fin ((83 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template73
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice3Cell5 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (3 : Fin ((83 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template73
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice3Cell6 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (3 : Fin ((83 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template73
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice3Cell7 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (3 : Fin ((83 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template73
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice3Cell8 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (3 : Fin ((83 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template74
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice3Cell9 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (3 : Fin ((83 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template74
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice3Cell10 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (3 : Fin ((83 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template74
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice3Cell11 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (3 : Fin ((83 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template74
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice3Cell12 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (3 : Fin ((83 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template74
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice3Cell13 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (3 : Fin ((83 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template75
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice3Cell14 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (3 : Fin ((83 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template75
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice3Cell15 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (3 : Fin ((83 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template75
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice3 : ∀ j : Fin (indexSliceWidth 83 (3 : Fin ((83 + 15) / 16))),
    Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice (3 : Fin ((83 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row012From000Slice3Cell0
  · exact Row012From000Slice3Cell1
  · exact Row012From000Slice3Cell2
  · exact Row012From000Slice3Cell3
  · exact Row012From000Slice3Cell4
  · exact Row012From000Slice3Cell5
  · exact Row012From000Slice3Cell6
  · exact Row012From000Slice3Cell7
  · exact Row012From000Slice3Cell8
  · exact Row012From000Slice3Cell9
  · exact Row012From000Slice3Cell10
  · exact Row012From000Slice3Cell11
  · exact Row012From000Slice3Cell12
  · exact Row012From000Slice3Cell13
  · exact Row012From000Slice3Cell14
  · exact Row012From000Slice3Cell15

theorem Row012From000Slice4Cell0 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (4 : Fin ((83 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template75
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice4Cell1 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (4 : Fin ((83 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template75
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice4Cell2 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (4 : Fin ((83 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template75
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice4Cell3 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (4 : Fin ((83 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template76
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice4Cell4 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (4 : Fin ((83 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template76
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice4Cell5 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (4 : Fin ((83 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template76
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice4Cell6 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (4 : Fin ((83 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template76
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice4Cell7 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (4 : Fin ((83 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template76
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice4Cell8 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (4 : Fin ((83 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template76
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice4Cell9 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (4 : Fin ((83 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template77
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice4Cell10 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (4 : Fin ((83 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template77
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice4Cell11 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (4 : Fin ((83 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template77
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice4Cell12 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (4 : Fin ((83 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template77
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice4Cell13 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (4 : Fin ((83 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template77
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice4Cell14 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (4 : Fin ((83 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template77
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice4Cell15 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (4 : Fin ((83 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template77
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice4 : ∀ j : Fin (indexSliceWidth 83 (4 : Fin ((83 + 15) / 16))),
    Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice (4 : Fin ((83 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row012From000Slice4Cell0
  · exact Row012From000Slice4Cell1
  · exact Row012From000Slice4Cell2
  · exact Row012From000Slice4Cell3
  · exact Row012From000Slice4Cell4
  · exact Row012From000Slice4Cell5
  · exact Row012From000Slice4Cell6
  · exact Row012From000Slice4Cell7
  · exact Row012From000Slice4Cell8
  · exact Row012From000Slice4Cell9
  · exact Row012From000Slice4Cell10
  · exact Row012From000Slice4Cell11
  · exact Row012From000Slice4Cell12
  · exact Row012From000Slice4Cell13
  · exact Row012From000Slice4Cell14
  · exact Row012From000Slice4Cell15

theorem Row012From000Slice5Cell0 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (5 : Fin ((83 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (5 : Fin ((83 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template78
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (5 : Fin ((83 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (5 : Fin ((83 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice5Cell1 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (5 : Fin ((83 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (5 : Fin ((83 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template78
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (5 : Fin ((83 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (5 : Fin ((83 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice5Cell2 : Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice
    (5 : Fin ((83 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 12) (Row012From000Column (indexAfter
    (n := 95) 12 (indexFromSlice (5 : Fin ((83 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template78
      (Row012From000Witnesses[(indexAfter (n := 95) 12 (indexFromSlice (5 : Fin ((83 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row012From000[(indexAfter (n := 95) 12 (indexFromSlice (5 : Fin ((83 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row012From000Slice5 : ∀ j : Fin (indexSliceWidth 83 (5 : Fin ((83 + 15) / 16))),
    Row012From000Claim (indexAfter (n := 95) 12 (indexFromSlice (5 : Fin ((83 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row012From000Slice5Cell0
  · exact Row012From000Slice5Cell1
  · exact Row012From000Slice5Cell2

theorem Row012From000Tail : ∀ j : Fin 83, Row012From000Claim (indexAfter (n := 95) 12 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row012From000Slice0
  · exact Row012From000Slice1
  · exact Row012From000Slice2
  · exact Row012From000Slice3
  · exact Row012From000Slice4
  · exact Row012From000Slice5

theorem Row012From000Check : ∀ j : Fin 95, 12 ≤ j.val + 0 → Row012From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 12) Row012From000Tail j hupper


theorem Row012From000OK (j : Fin 95) (hupper : 12 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 12).val] = some F ∧
      decodeFlag root block.flags[(Row012From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row012From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row012From000Check j hupper)



/-- The pattern keys and flag relabelings for row 013 starting at column 000. -/
noncomputable def Row013From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;v03797 v04753;v00783;v03803 v04766;v03803 v04759;v04090 v05578;v04096 v05564\
      \x3bv04072 v05543;v04084 v05557;v04077 v05501;v00795;v03878 v05002;v00758;v03874 v04991;\
      v00778;v03879 v05003;v03877 v04995;v04506 v06252;v04511 v06238;v04494 v06210;v04500 v062\
      24;v04505 v06231;v03994 v05250;v03969 v05215;v03982 v05236;v03975 v05222;v03988 v05243;v\
      04586 v06504;v04592 v06490;v04562 v06462;v04574 v06476;v04568 v06413;v04580 v06483;v0079\
      1;v04715 v07033;v00754;v04696 v07013;v00773;v04703 v07020;v04722 v07027;v05446 v07591;v0\
      5432 v07579;v05413 v07567;v05419 v07574;v05439 v07585;v04772 v07151;v04753 v07131;v0475\
      9 v07138;v04759 v07105;v04778 v07145;v05578 v07675;v05564 v07663;v05543 v07651;v05550 v0\
      7658;v05501 v07634;v05571 v07669;v05002 v07434;v04991 v07409;v04996 v07416;v04995 v07422\
      \x3bv05009 v07428;v06252 v07837;v06238 v07764;v06210 v07824;v06217 v07831;v06231 v07732;\
      v06245 v07797;v05250 v07524;v05215 v07499;v05229 v07506;v05222 v07481;v05243 v07512;v052\
      57 v07518;v06504 v08037;v06490 v07964;v06462 v08024;v06469 v08031;v06413 v07894;v06483 v\
      07932;v06497 v07997;v00790;v00753;v00771"

/-- The serialization and relabeling witnesses for row 013 from column 000. -/
noncomputable def Row013From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;v03797/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.\
    Part0000.maskMove48 v04753/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0002.maskMove334;v00783/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0000.maskMove4;v03803/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0000.maskMove48 v04766/EN.Certificate.ReplayGluingRows.Block324.Share\
    dRowsc2abe0806c6e.MaskMoves.Part0002.maskMove334;v03803/EN.Certificate.ReplayGluingRows.Block3\
    24.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove50 v04759/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove335;v04090/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove52 v05578/EN.Certificate.R\
    eplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove336;v04096/EN.Certi\
    ficate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove52 v05564/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove336;\
    v04072/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.mask\
    Move52 v05543/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part00\
    02.maskMove336;v04084/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMove\
    s.Part0000.maskMove52 v05557/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0002.maskMove336;v04077/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0000.maskMove52 v05501/EN.Certificate.ReplayGluingRows.Block324.SharedRow\
    sc2abe0806c6e.MaskMoves.Part0002.maskMove336;v00795/EN.Certificate.ReplayGluingRows.Block324.S\
    haredRowsc2abe0806c6e.MaskMoves.Part0000.maskMove4;v03878/EN.Certificate.ReplayGluingRows.Bloc\
    k324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove66 v05002/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove344;v00758/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove4;v03874/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove69 v04991/EN.Certi\
    ficate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove344;v00778/\
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove4;v\
    03879/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskM\
    ove64 v05003/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    2.maskMove343;v03877/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0000.maskMove69 v04995/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Ma\
    skMoves.Part0002.maskMove344;v04506/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe08\
    06c6e.MaskMoves.Part0000.maskMove72 v06252/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0002.maskMove349;v04511/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0000.maskMove74 v06238/EN.Certificate.ReplayGluingRows.Bloc\
    k324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove349;v04494/EN.Certificate.ReplayGluingR\
    ows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove74 v06210/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove349;v04500/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove74 v06224/EN.Cer\
    tificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove349;v0450\
    5/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove7\
    4 v06231/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.ma\
    skMove349;v03994/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0000.maskMove82 v05250/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMo\
    ves.Part0002.maskMove357;v03969/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6\
    e.MaskMoves.Part0000.maskMove82 v05215/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0002.maskMove357;v03982/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0000.maskMove82 v05236/EN.Certificate.ReplayGluingRows.Block324\
    .SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove357;v03975/EN.Certificate.ReplayGluingRows.\
    Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove82 v05222/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove357;v03988/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove82 v05243/EN.Certifi\
    cate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove357;v04586/EN\
    .Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove85 v0\
    6504/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMo\
    ve360;v04592/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    0.maskMove85 v06490/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.\
    Part0002.maskMove360;v04562/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Ma\
    skMoves.Part0000.maskMove85 v06462/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0002.maskMove360;v04574/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0000.maskMove85 v06476/EN.Certificate.ReplayGluingRows.Block324.Sha\
    redRowsc2abe0806c6e.MaskMoves.Part0002.maskMove360;v04568/EN.Certificate.ReplayGluingRows.Bloc\
    k324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove85 v06413/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove360;v04580/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove85 v06483/EN.Certificate\
    .ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove360;v00791/EN.Cer\
    tificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove5;v04715/\
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove11\
    6 v07033/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.ma\
    skMove402;v00754/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0000.maskMove5;v04696/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0000.maskMove116 v07013/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0003.maskMove402;v00773/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0000.maskMove4;v04703/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0000.maskMove116 v07020/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove402;v04722/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove116 v07027/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove402;v05446/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove120 v07591/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove408;v05432/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove120 \
    v07579/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.mask\
    Move410;v05413/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    000.maskMove120 v07567/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0003.maskMove408;v05419/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0000.maskMove120 v07574/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0003.maskMove408;v05439/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0000.maskMove120 v07585/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove408;v04772/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove128 v07151/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove418;v04753/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove128 v07131/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove418;v04759\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove12\
    8 v07138/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.ma\
    skMove418;v04759/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0001.maskMove129 v07105/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0003.maskMove418;v04778/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0001.maskMove128 v07145/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0003.maskMove418;v05578/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0001.maskMove134 v07675/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove421;v05564/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove134 v07663/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove423;v05543/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove134 v07651/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove421;v055\
    50/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove\
    134 v07658/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.\
    maskMove421;v05501/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0001.maskMove134 v07634/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0003.maskMove421;v05571/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0001.maskMove134 v07669/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0003.maskMove421;v05002/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0001.maskMove185 v07434/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove464;v04991/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove185 v07409/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove464;v04996/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove184 v07416/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove464;v0\
    4995/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMo\
    ve185 v07422/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    3.maskMove464;v05009/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0001.maskMove185 v07428/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0003.maskMove464;v06252/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0001.maskMove190 v07837/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0003.maskMove475;v06238/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove190 v07764/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove475;v06210/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove190 v07824/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove475;v06217/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove190 v07831/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove475;\
    v06231/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.mask\
    Move190 v07732/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    003.maskMove475;v06245/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0001.maskMove190 v07797/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0003.maskMove475;v05250/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0001.maskMove196 v07524/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0003.maskMove482;v05215/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove196 v07499/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove482;v05229/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove196 v07506/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove482;v05222/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove196 v07481\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove48\
    2;v05243/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.ma\
    skMove196 v07512/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0003.maskMove482;v05257/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0001.maskMove196 v07518/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0003.maskMove482;v06504/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0001.maskMove198 v08037/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0003.maskMove490;v06490/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove198 v07964/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove490;v06462/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove198 v08024/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove490;v06469/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove198 v080\
    31/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove\
    490;v06413/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.\
    maskMove198 v07894/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0003.maskMove490;v06483/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0001.maskMove198 v07932/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0003.maskMove490;v06497/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0001.maskMove198 v07997/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0003.maskMove490;v00790/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove4;v00753/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove4;v00771/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove4"

/-- The block column at an offset from column 000 in row 013. -/
noncomputable def Row013From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 013 from column 000. -/
abbrev Row013From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 13) (Row013From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row013From000Witnesses[j.val]?.getD []) (Row013From000[j.val]?.getD ([], [])).1 = true

theorem Row013From000Slice0Cell0 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (0 : Fin ((82 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template79
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell1 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (0 : Fin ((82 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template80
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell2 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (0 : Fin ((82 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template79
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell3 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (0 : Fin ((82 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template79
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell4 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (0 : Fin ((82 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template81
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell5 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (0 : Fin ((82 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template81
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell6 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (0 : Fin ((82 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template81
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell7 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (0 : Fin ((82 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template81
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell8 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (0 : Fin ((82 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template81
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell9 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (0 : Fin ((82 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template82
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell10 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (0 : Fin ((82 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template83
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell11 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (0 : Fin ((82 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template82
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell12 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (0 : Fin ((82 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template83
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell13 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (0 : Fin ((82 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template82
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell14 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (0 : Fin ((82 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template83
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0Cell15 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (0 : Fin ((82 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template83
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice0 : ∀ j : Fin (indexSliceWidth 82 (0 : Fin ((82 + 15) / 16))),
    Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice (0 : Fin ((82 + 15) / 16)) j)) := by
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

theorem Row013From000Slice1Cell0 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (1 : Fin ((82 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template84
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice1Cell1 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (1 : Fin ((82 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template84
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice1Cell2 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (1 : Fin ((82 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template84
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice1Cell3 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (1 : Fin ((82 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template84
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice1Cell4 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (1 : Fin ((82 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template84
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice1Cell5 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (1 : Fin ((82 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template85
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice1Cell6 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (1 : Fin ((82 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template85
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice1Cell7 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (1 : Fin ((82 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template85
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice1Cell8 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (1 : Fin ((82 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template85
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice1Cell9 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (1 : Fin ((82 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template85
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice1Cell10 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (1 : Fin ((82 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template86
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice1Cell11 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (1 : Fin ((82 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template86
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice1Cell12 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (1 : Fin ((82 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template86
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice1Cell13 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (1 : Fin ((82 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template86
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice1Cell14 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (1 : Fin ((82 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template86
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice1Cell15 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (1 : Fin ((82 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template86
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice1 : ∀ j : Fin (indexSliceWidth 82 (1 : Fin ((82 + 15) / 16))),
    Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice (1 : Fin ((82 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row013From000Slice1Cell0
  · exact Row013From000Slice1Cell1
  · exact Row013From000Slice1Cell2
  · exact Row013From000Slice1Cell3
  · exact Row013From000Slice1Cell4
  · exact Row013From000Slice1Cell5
  · exact Row013From000Slice1Cell6
  · exact Row013From000Slice1Cell7
  · exact Row013From000Slice1Cell8
  · exact Row013From000Slice1Cell9
  · exact Row013From000Slice1Cell10
  · exact Row013From000Slice1Cell11
  · exact Row013From000Slice1Cell12
  · exact Row013From000Slice1Cell13
  · exact Row013From000Slice1Cell14
  · exact Row013From000Slice1Cell15

theorem Row013From000Slice2Cell0 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (2 : Fin ((82 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template87
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice2Cell1 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (2 : Fin ((82 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template88
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice2Cell2 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (2 : Fin ((82 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template87
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice2Cell3 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (2 : Fin ((82 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template88
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice2Cell4 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (2 : Fin ((82 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template87
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice2Cell5 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (2 : Fin ((82 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template88
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice2Cell6 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (2 : Fin ((82 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template88
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice2Cell7 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (2 : Fin ((82 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template89
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice2Cell8 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (2 : Fin ((82 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template89
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice2Cell9 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (2 : Fin ((82 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template89
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice2Cell10 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (2 : Fin ((82 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template89
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice2Cell11 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (2 : Fin ((82 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template89
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice2Cell12 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (2 : Fin ((82 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template90
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice2Cell13 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (2 : Fin ((82 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template90
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice2Cell14 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (2 : Fin ((82 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template90
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice2Cell15 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (2 : Fin ((82 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template90
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice2 : ∀ j : Fin (indexSliceWidth 82 (2 : Fin ((82 + 15) / 16))),
    Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice (2 : Fin ((82 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row013From000Slice2Cell0
  · exact Row013From000Slice2Cell1
  · exact Row013From000Slice2Cell2
  · exact Row013From000Slice2Cell3
  · exact Row013From000Slice2Cell4
  · exact Row013From000Slice2Cell5
  · exact Row013From000Slice2Cell6
  · exact Row013From000Slice2Cell7
  · exact Row013From000Slice2Cell8
  · exact Row013From000Slice2Cell9
  · exact Row013From000Slice2Cell10
  · exact Row013From000Slice2Cell11
  · exact Row013From000Slice2Cell12
  · exact Row013From000Slice2Cell13
  · exact Row013From000Slice2Cell14
  · exact Row013From000Slice2Cell15

theorem Row013From000Slice3Cell0 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (3 : Fin ((82 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template90
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice3Cell1 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (3 : Fin ((82 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template91
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice3Cell2 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (3 : Fin ((82 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template91
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice3Cell3 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (3 : Fin ((82 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template91
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice3Cell4 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (3 : Fin ((82 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template91
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice3Cell5 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (3 : Fin ((82 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template91
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice3Cell6 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (3 : Fin ((82 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template91
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice3Cell7 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (3 : Fin ((82 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template92
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice3Cell8 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (3 : Fin ((82 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template92
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice3Cell9 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (3 : Fin ((82 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template92
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice3Cell10 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (3 : Fin ((82 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template92
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice3Cell11 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (3 : Fin ((82 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template92
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice3Cell12 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (3 : Fin ((82 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template93
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice3Cell13 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (3 : Fin ((82 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template93
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice3Cell14 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (3 : Fin ((82 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template93
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice3Cell15 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (3 : Fin ((82 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template93
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice3 : ∀ j : Fin (indexSliceWidth 82 (3 : Fin ((82 + 15) / 16))),
    Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice (3 : Fin ((82 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row013From000Slice3Cell0
  · exact Row013From000Slice3Cell1
  · exact Row013From000Slice3Cell2
  · exact Row013From000Slice3Cell3
  · exact Row013From000Slice3Cell4
  · exact Row013From000Slice3Cell5
  · exact Row013From000Slice3Cell6
  · exact Row013From000Slice3Cell7
  · exact Row013From000Slice3Cell8
  · exact Row013From000Slice3Cell9
  · exact Row013From000Slice3Cell10
  · exact Row013From000Slice3Cell11
  · exact Row013From000Slice3Cell12
  · exact Row013From000Slice3Cell13
  · exact Row013From000Slice3Cell14
  · exact Row013From000Slice3Cell15

theorem Row013From000Slice4Cell0 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (4 : Fin ((82 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template93
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice4Cell1 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (4 : Fin ((82 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template93
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice4Cell2 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (4 : Fin ((82 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template94
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice4Cell3 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (4 : Fin ((82 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template94
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice4Cell4 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (4 : Fin ((82 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template94
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice4Cell5 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (4 : Fin ((82 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template94
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice4Cell6 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (4 : Fin ((82 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template94
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice4Cell7 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (4 : Fin ((82 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template94
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice4Cell8 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (4 : Fin ((82 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template95
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice4Cell9 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (4 : Fin ((82 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template95
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice4Cell10 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (4 : Fin ((82 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template95
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice4Cell11 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (4 : Fin ((82 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template95
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice4Cell12 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (4 : Fin ((82 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template95
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice4Cell13 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (4 : Fin ((82 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template95
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice4Cell14 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (4 : Fin ((82 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template95
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice4Cell15 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (4 : Fin ((82 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template96
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice4 : ∀ j : Fin (indexSliceWidth 82 (4 : Fin ((82 + 15) / 16))),
    Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice (4 : Fin ((82 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row013From000Slice4Cell0
  · exact Row013From000Slice4Cell1
  · exact Row013From000Slice4Cell2
  · exact Row013From000Slice4Cell3
  · exact Row013From000Slice4Cell4
  · exact Row013From000Slice4Cell5
  · exact Row013From000Slice4Cell6
  · exact Row013From000Slice4Cell7
  · exact Row013From000Slice4Cell8
  · exact Row013From000Slice4Cell9
  · exact Row013From000Slice4Cell10
  · exact Row013From000Slice4Cell11
  · exact Row013From000Slice4Cell12
  · exact Row013From000Slice4Cell13
  · exact Row013From000Slice4Cell14
  · exact Row013From000Slice4Cell15

theorem Row013From000Slice5Cell0 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (5 : Fin ((82 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (5 : Fin ((82 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template96
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (5 : Fin ((82 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (5 : Fin ((82 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice5Cell1 : Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice
    (5 : Fin ((82 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 13) (Row013From000Column (indexAfter
    (n := 95) 13 (indexFromSlice (5 : Fin ((82 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template96
      (Row013From000Witnesses[(indexAfter (n := 95) 13 (indexFromSlice (5 : Fin ((82 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row013From000[(indexAfter (n := 95) 13 (indexFromSlice (5 : Fin ((82 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row013From000Slice5 : ∀ j : Fin (indexSliceWidth 82 (5 : Fin ((82 + 15) / 16))),
    Row013From000Claim (indexAfter (n := 95) 13 (indexFromSlice (5 : Fin ((82 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row013From000Slice5Cell0
  · exact Row013From000Slice5Cell1

theorem Row013From000Tail : ∀ j : Fin 82, Row013From000Claim (indexAfter (n := 95) 13 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row013From000Slice0
  · exact Row013From000Slice1
  · exact Row013From000Slice2
  · exact Row013From000Slice3
  · exact Row013From000Slice4
  · exact Row013From000Slice5

theorem Row013From000Check : ∀ j : Fin 95, 13 ≤ j.val + 0 → Row013From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 13) Row013From000Tail j hupper


theorem Row013From000OK (j : Fin 95) (hupper : 13 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 13).val] = some F ∧
      decodeFlag root block.flags[(Row013From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row013From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row013From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows008From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 014 starting at column 000. -/
noncomputable def Row014From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;v00247;v00820;v00836;v01407;v01407;v01328;v01386;v01328;v00267;v00851;v0020\
      8;v00794;v00243;v00868;v00850;v01935;v01951;v01861;v01914;v01934;v01267;v01158;v01255;v0\
      1200;v01228;v02198;v02198;v02082;v02162;v02082;v02178;v00260;v01060;v00204;v01044;v00239\
      \x3bv01005;v01026;v02548;v02551;v02537;v02523;v02531;v01928;v01875;v01965;v01983;v02002;\
      v02769;v02687;v02659;v02735;v02604;v02747;v01395;v01337;v01416;v01355;v01434;v02755;v027\
      58;v02700;v02776;v02611;v02703;v02192;v02118;v02250;v02229;v02135;v02267;v03081;v02991;v\
      03046;v03067;v02894;v02910;v03007;v00257;v00203;v00238"

/-- The serialization and relabeling witnesses for row 014 from column 000. -/
noncomputable def Row014From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;v00247/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mask\
      Moves.Part0000.maskMove0;v00820/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe\
      0806c6e.MaskMoves.Part0000.maskMove4;v00836/EN.Certificate.ReplayGluingRows.Block324.Sha\
      redRowsc2abe0806c6e.MaskMoves.Part0000.maskMove4;v01407/EN.Certificate.ReplayGluingRows.\
      Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove6;v01407/EN.Certificate.Repla\
      yGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove7;v01328/EN.Certi\
      ficate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove6;v01\
      386/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.m\
      askMove6;v01328/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMove\
      s.Part0000.maskMove7;v00267/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806\
      c6e.MaskMoves.Part0000.maskMove1;v00851/EN.Certificate.ReplayGluingRows.Block324.SharedR\
      owsc2abe0806c6e.MaskMoves.Part0000.maskMove8;v00208/EN.Certificate.ReplayGluingRows.Bloc\
      k324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove0;v00794/EN.Certificate.ReplayGlu\
      ingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove9;v00243/EN.Certifica\
      te.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove0;v00868/\
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskM\
      ove9;v00850/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Pa\
      rt0000.maskMove9;v01935/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.\
      MaskMoves.Part0000.maskMove10;v01951/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
      c2abe0806c6e.MaskMoves.Part0000.maskMove11;v01861/EN.Certificate.ReplayGluingRows.Block3\
      24.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove11;v01914/EN.Certificate.ReplayGlui\
      ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove11;v01934/EN.Certifica\
      te.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove11;v01267\
      /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.mask\
      Move13;v01158/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.\
      Part0000.maskMove12;v01255/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
      6e.MaskMoves.Part0000.maskMove12;v01200/EN.Certificate.ReplayGluingRows.Block324.SharedR\
      owsc2abe0806c6e.MaskMoves.Part0000.maskMove12;v01228/EN.Certificate.ReplayGluingRows.Blo\
      ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove13;v02198/EN.Certificate.ReplayG\
      luingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove14;v02198/EN.Certif\
      icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove15;v02\
      082/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.m\
      askMove14;v02162/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
      es.Part0000.maskMove14;v02082/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe08\
      06c6e.MaskMoves.Part0000.maskMove15;v02178/EN.Certificate.ReplayGluingRows.Block324.Shar\
      edRowsc2abe0806c6e.MaskMoves.Part0000.maskMove14;v00260/EN.Certificate.ReplayGluingRows.\
      Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove1;v01060/EN.Certificate.Repla\
      yGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove16;v00204/EN.Cert\
      ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove0;v0\
      1044/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.\
      maskMove17;v00239/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMo\
      ves.Part0000.maskMove0;v01005/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe08\
      06c6e.MaskMoves.Part0000.maskMove16;v01026/EN.Certificate.ReplayGluingRows.Block324.Shar\
      edRowsc2abe0806c6e.MaskMoves.Part0000.maskMove16;v02548/EN.Certificate.ReplayGluingRows.\
      Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove21;v02551/EN.Certificate.Repl\
      ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove18;v02537/EN.Cer\
      tificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove22;\
      v02523/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
      0.maskMove21;v02531/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mask\
      Moves.Part0000.maskMove23;v01928/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
      e0806c6e.MaskMoves.Part0000.maskMove28;v01875/EN.Certificate.ReplayGluingRows.Block324.S\
      haredRowsc2abe0806c6e.MaskMoves.Part0000.maskMove28;v01965/EN.Certificate.ReplayGluingRo\
      ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove28;v01983/EN.Certificate.R\
      eplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove28;v02002/EN.\
      Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove\
      28;v02769/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part\
      0000.maskMove30;v02687/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
      askMoves.Part0000.maskMove31;v02659/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc\
      2abe0806c6e.MaskMoves.Part0000.maskMove30;v02735/EN.Certificate.ReplayGluingRows.Block32\
      4.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove30;v02604/EN.Certificate.ReplayGluin\
      gRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove30;v02747/EN.Certificat\
      e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove31;v01395/\
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskM\
      ove32;v01337/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
      art0000.maskMove32;v01416/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6\
      e.MaskMoves.Part0000.maskMove32;v01355/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
      wsc2abe0806c6e.MaskMoves.Part0000.maskMove33;v01434/EN.Certificate.ReplayGluingRows.Bloc\
      k324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove33;v02755/EN.Certificate.ReplayGl\
      uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove35;v02758/EN.Certifi\
      cate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove34;v027\
      00/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.ma\
      skMove35;v02776/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMove\
      s.Part0000.maskMove35;v02611/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
      6c6e.MaskMoves.Part0000.maskMove35;v02703/EN.Certificate.ReplayGluingRows.Block324.Share\
      dRowsc2abe0806c6e.MaskMoves.Part0000.maskMove34;v02192/EN.Certificate.ReplayGluingRows.B\
      lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove36;v02118/EN.Certificate.Repla\
      yGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove36;v02250/EN.Cert\
      ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove36;v\
      02229/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000\
      .maskMove36;v02135/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
      oves.Part0000.maskMove37;v02267/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe\
      0806c6e.MaskMoves.Part0000.maskMove37;v03081/EN.Certificate.ReplayGluingRows.Block324.Sh\
      aredRowsc2abe0806c6e.MaskMoves.Part0000.maskMove39;v02991/EN.Certificate.ReplayGluingRow\
      s.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove38;v03046/EN.Certificate.Re\
      playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove38;v03067/EN.C\
      ertificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove3\
      8;v02894/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
      000.maskMove38;v02910/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Ma\
      skMoves.Part0000.maskMove39;v03007/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
      abe0806c6e.MaskMoves.Part0000.maskMove39;v00257/EN.Certificate.ReplayGluingRows.Block324\
      .SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove1;v00203/EN.Certificate.ReplayGluingR\
      ows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove0;v00238/EN.Certificate.R\
      eplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove0"

/-- The block column at an offset from column 000 in row 014. -/
noncomputable def Row014From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 014 from column 000. -/
abbrev Row014From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 14) (Row014From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row014From000Witnesses[j.val]?.getD []) (Row014From000[j.val]?.getD ([], [])).1 = true

theorem Row014From000Slice0Cell0 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (0 : Fin ((81 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0001.template61
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell1 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (0 : Fin ((81 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0001.template62
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell2 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (0 : Fin ((81 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0001.template62
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell3 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (0 : Fin ((81 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0001.template63
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell4 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (0 : Fin ((81 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0001.template63
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell5 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (0 : Fin ((81 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0001.template63
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell6 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (0 : Fin ((81 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0001.template63
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell7 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (0 : Fin ((81 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0001.template63
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell8 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (0 : Fin ((81 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template64
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell9 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (0 : Fin ((81 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template65
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell10 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (0 : Fin ((81 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template64
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell11 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (0 : Fin ((81 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template65
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell12 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (0 : Fin ((81 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template64
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell13 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (0 : Fin ((81 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template65
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell14 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (0 : Fin ((81 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template65
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0Cell15 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (0 : Fin ((81 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template66
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice0 : ∀ j : Fin (indexSliceWidth 81 (0 : Fin ((81 + 15) / 16))),
    Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice (0 : Fin ((81 + 15) / 16)) j)) := by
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

theorem Row014From000Slice1Cell0 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (1 : Fin ((81 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template66
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice1Cell1 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (1 : Fin ((81 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template66
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice1Cell2 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (1 : Fin ((81 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template66
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice1Cell3 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (1 : Fin ((81 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template66
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice1Cell4 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (1 : Fin ((81 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template67
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice1Cell5 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (1 : Fin ((81 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template67
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice1Cell6 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (1 : Fin ((81 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template67
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice1Cell7 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (1 : Fin ((81 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template67
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice1Cell8 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (1 : Fin ((81 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template67
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice1Cell9 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (1 : Fin ((81 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template68
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice1Cell10 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (1 : Fin ((81 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template68
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice1Cell11 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (1 : Fin ((81 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template68
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice1Cell12 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (1 : Fin ((81 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template68
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice1Cell13 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (1 : Fin ((81 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template68
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice1Cell14 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (1 : Fin ((81 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template68
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice1Cell15 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (1 : Fin ((81 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template69
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice1 : ∀ j : Fin (indexSliceWidth 81 (1 : Fin ((81 + 15) / 16))),
    Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice (1 : Fin ((81 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row014From000Slice1Cell0
  · exact Row014From000Slice1Cell1
  · exact Row014From000Slice1Cell2
  · exact Row014From000Slice1Cell3
  · exact Row014From000Slice1Cell4
  · exact Row014From000Slice1Cell5
  · exact Row014From000Slice1Cell6
  · exact Row014From000Slice1Cell7
  · exact Row014From000Slice1Cell8
  · exact Row014From000Slice1Cell9
  · exact Row014From000Slice1Cell10
  · exact Row014From000Slice1Cell11
  · exact Row014From000Slice1Cell12
  · exact Row014From000Slice1Cell13
  · exact Row014From000Slice1Cell14
  · exact Row014From000Slice1Cell15

theorem Row014From000Slice2Cell0 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (2 : Fin ((81 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template70
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice2Cell1 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (2 : Fin ((81 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template69
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice2Cell2 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (2 : Fin ((81 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template70
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice2Cell3 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (2 : Fin ((81 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template69
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice2Cell4 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (2 : Fin ((81 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template70
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice2Cell5 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (2 : Fin ((81 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template70
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice2Cell6 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (2 : Fin ((81 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template71
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice2Cell7 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (2 : Fin ((81 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template71
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice2Cell8 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (2 : Fin ((81 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template71
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice2Cell9 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (2 : Fin ((81 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template71
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice2Cell10 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (2 : Fin ((81 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template71
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice2Cell11 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (2 : Fin ((81 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template72
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice2Cell12 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (2 : Fin ((81 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template72
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice2Cell13 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (2 : Fin ((81 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template72
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice2Cell14 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (2 : Fin ((81 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template72
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice2Cell15 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (2 : Fin ((81 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template72
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice2 : ∀ j : Fin (indexSliceWidth 81 (2 : Fin ((81 + 15) / 16))),
    Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice (2 : Fin ((81 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row014From000Slice2Cell0
  · exact Row014From000Slice2Cell1
  · exact Row014From000Slice2Cell2
  · exact Row014From000Slice2Cell3
  · exact Row014From000Slice2Cell4
  · exact Row014From000Slice2Cell5
  · exact Row014From000Slice2Cell6
  · exact Row014From000Slice2Cell7
  · exact Row014From000Slice2Cell8
  · exact Row014From000Slice2Cell9
  · exact Row014From000Slice2Cell10
  · exact Row014From000Slice2Cell11
  · exact Row014From000Slice2Cell12
  · exact Row014From000Slice2Cell13
  · exact Row014From000Slice2Cell14
  · exact Row014From000Slice2Cell15

theorem Row014From000Slice3Cell0 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (3 : Fin ((81 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template73
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice3Cell1 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (3 : Fin ((81 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template73
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice3Cell2 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (3 : Fin ((81 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template73
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice3Cell3 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (3 : Fin ((81 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template73
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice3Cell4 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (3 : Fin ((81 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template73
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice3Cell5 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (3 : Fin ((81 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template73
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice3Cell6 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (3 : Fin ((81 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template74
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice3Cell7 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (3 : Fin ((81 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template74
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice3Cell8 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (3 : Fin ((81 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template74
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice3Cell9 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (3 : Fin ((81 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template74
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice3Cell10 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (3 : Fin ((81 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template74
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice3Cell11 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (3 : Fin ((81 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template75
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice3Cell12 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (3 : Fin ((81 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template75
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice3Cell13 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (3 : Fin ((81 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template75
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice3Cell14 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (3 : Fin ((81 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template75
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice3Cell15 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (3 : Fin ((81 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template75
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice3 : ∀ j : Fin (indexSliceWidth 81 (3 : Fin ((81 + 15) / 16))),
    Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice (3 : Fin ((81 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row014From000Slice3Cell0
  · exact Row014From000Slice3Cell1
  · exact Row014From000Slice3Cell2
  · exact Row014From000Slice3Cell3
  · exact Row014From000Slice3Cell4
  · exact Row014From000Slice3Cell5
  · exact Row014From000Slice3Cell6
  · exact Row014From000Slice3Cell7
  · exact Row014From000Slice3Cell8
  · exact Row014From000Slice3Cell9
  · exact Row014From000Slice3Cell10
  · exact Row014From000Slice3Cell11
  · exact Row014From000Slice3Cell12
  · exact Row014From000Slice3Cell13
  · exact Row014From000Slice3Cell14
  · exact Row014From000Slice3Cell15

theorem Row014From000Slice4Cell0 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (4 : Fin ((81 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template75
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice4Cell1 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (4 : Fin ((81 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template76
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice4Cell2 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (4 : Fin ((81 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template76
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice4Cell3 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (4 : Fin ((81 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template76
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice4Cell4 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (4 : Fin ((81 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template76
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice4Cell5 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (4 : Fin ((81 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template76
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice4Cell6 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (4 : Fin ((81 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template76
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice4Cell7 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (4 : Fin ((81 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template77
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice4Cell8 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (4 : Fin ((81 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template77
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice4Cell9 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (4 : Fin ((81 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template77
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice4Cell10 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (4 : Fin ((81 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template77
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice4Cell11 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (4 : Fin ((81 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template77
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice4Cell12 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (4 : Fin ((81 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template77
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice4Cell13 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (4 : Fin ((81 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template77
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice4Cell14 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (4 : Fin ((81 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template78
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice4Cell15 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (4 : Fin ((81 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template78
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice4 : ∀ j : Fin (indexSliceWidth 81 (4 : Fin ((81 + 15) / 16))),
    Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice (4 : Fin ((81 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row014From000Slice4Cell0
  · exact Row014From000Slice4Cell1
  · exact Row014From000Slice4Cell2
  · exact Row014From000Slice4Cell3
  · exact Row014From000Slice4Cell4
  · exact Row014From000Slice4Cell5
  · exact Row014From000Slice4Cell6
  · exact Row014From000Slice4Cell7
  · exact Row014From000Slice4Cell8
  · exact Row014From000Slice4Cell9
  · exact Row014From000Slice4Cell10
  · exact Row014From000Slice4Cell11
  · exact Row014From000Slice4Cell12
  · exact Row014From000Slice4Cell13
  · exact Row014From000Slice4Cell14
  · exact Row014From000Slice4Cell15

theorem Row014From000Slice5Cell0 : Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice
    (5 : Fin ((81 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 14) (Row014From000Column (indexAfter
    (n := 95) 14 (indexFromSlice (5 : Fin ((81 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template78
      (Row014From000Witnesses[(indexAfter (n := 95) 14 (indexFromSlice (5 : Fin ((81 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row014From000[(indexAfter (n := 95) 14 (indexFromSlice (5 : Fin ((81 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row014From000Slice5 : ∀ j : Fin (indexSliceWidth 81 (5 : Fin ((81 + 15) / 16))),
    Row014From000Claim (indexAfter (n := 95) 14 (indexFromSlice (5 : Fin ((81 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row014From000Slice5Cell0

theorem Row014From000Tail : ∀ j : Fin 81, Row014From000Claim (indexAfter (n := 95) 14 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row014From000Slice0
  · exact Row014From000Slice1
  · exact Row014From000Slice2
  · exact Row014From000Slice3
  · exact Row014From000Slice4
  · exact Row014From000Slice5

theorem Row014From000Check : ∀ j : Fin 95, 14 ≤ j.val + 0 → Row014From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 14) Row014From000Tail j hupper


theorem Row014From000OK (j : Fin 95) (hupper : 14 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 14).val] = some F ∧
      decodeFlag root block.flags[(Row014From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row014From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row014From000Check j hupper)



/-- The pattern keys and flag relabelings for row 015 starting at column 000. -/
noncomputable def Row015From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;v03814 v04818;v03820 v04797;v04114 v05641;v04114 v05627;v04084 v05557;v041\
      02 v05620;v04084 v05515;v00852;v03895 v05052;v00778;v03879 v05003;v00815;v03885 v05046;v\
      03894 v05031;v04529 v06329;v04535 v06315;v04500 v06224;v04517 v06301;v04528 v06308;v0404\
      6 v05355;v03982 v05236;v04026 v05341;v04007 v05278;v04039 v05348;v04616 v06581;v04616 v0\
      6567;v04574 v06476;v04599 v06553;v04574 v06427;v04610 v06560;v00847;v04723 v07067;v00773\
      \x3bv04703 v07020;v00810;v04697 v07040;v04716 v07053;v05440 v07620;v05433 v07584;v05419 \
      v07574;v05414 v07598;v05447 v07610;v04804 v07185;v04759 v07138;v04784 v07158;v04791 v071\
      12;v04811 v07171;v05613 v07704;v05599 v07668;v05550 v07658;v05585 v07682;v05508 v07641;v\
      05606 v07694;v05032 v07465;v04996 v07416;v05014 v07441;v05027 v07428;v05039 v07454;v0629\
      4 v07857;v06280 v07771;v06217 v07831;v06259 v07844;v06273 v07739;v06287 v07804;v05327 v0\
      7555;v05229 v07506;v05306 v07531;v05271 v07488;v05320 v07518;v05334 v07544;v06546 v08057\
      \x3bv06532 v07971;v06469 v08031;v06511 v08044;v06420 v07901;v06525 v07939;v06539 v08004;\
      v00845;v00771;v00808"

/-- The serialization and relabeling witnesses for row 015 from column 000. -/
noncomputable def Row015From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;v03814/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMove\
    s.Part0000.maskMove48 v04818/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0002.maskMove334;v03820/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0000.maskMove49 v04797/EN.Certificate.ReplayGluingRows.Block324.SharedRow\
    sc2abe0806c6e.MaskMoves.Part0002.maskMove335;v04114/EN.Certificate.ReplayGluingRows.Block324.S\
    haredRowsc2abe0806c6e.MaskMoves.Part0000.maskMove52 v05641/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove336;v04114/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove54 v05627/EN.Certificate.Repla\
    yGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove336;v04084/EN.Certifica\
    te.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove52 v05557/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove336;v041\
    02/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove\
    52 v05620/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.m\
    askMove336;v04084/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Pa\
    rt0000.maskMove54 v05515/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0002.maskMove336;v00852/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0000.maskMove4;v03895/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0000.maskMove66 v05052/EN.Certificate.ReplayGluingRows.Block324.SharedR\
    owsc2abe0806c6e.MaskMoves.Part0002.maskMove344;v00778/EN.Certificate.ReplayGluingRows.Block324\
    .SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove4;v03879/EN.Certificate.ReplayGluingRows.Bl\
    ock324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove64 v05003/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove343;v00815/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove4;v03885/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove64 v05046/EN.Cer\
    tificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove343;v0389\
    4/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove6\
    8 v05031/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.ma\
    skMove344;v04529/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0000.maskMove72 v06329/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMo\
    ves.Part0002.maskMove349;v04535/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6\
    e.MaskMoves.Part0000.maskMove74 v06315/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0002.maskMove349;v04500/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0000.maskMove74 v06224/EN.Certificate.ReplayGluingRows.Block324\
    .SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove349;v04517/EN.Certificate.ReplayGluingRows.\
    Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove74 v06301/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove349;v04528/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove74 v06308/EN.Certifi\
    cate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove349;v04046/EN\
    .Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove82 v0\
    5355/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMo\
    ve357;v03982/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    0.maskMove82 v05236/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.\
    Part0002.maskMove357;v04026/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Ma\
    skMoves.Part0000.maskMove82 v05341/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0002.maskMove357;v04007/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0000.maskMove82 v05278/EN.Certificate.ReplayGluingRows.Block324.Sha\
    redRowsc2abe0806c6e.MaskMoves.Part0002.maskMove357;v04039/EN.Certificate.ReplayGluingRows.Bloc\
    k324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove82 v05348/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove357;v04616/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove85 v06581/EN.Certificate\
    .ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove360;v04616/EN.Cer\
    tificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove87 v06567\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove36\
    0;v04574/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.ma\
    skMove85 v06476/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part\
    0002.maskMove360;v04599/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMo\
    ves.Part0000.maskMove85 v06553/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0002.maskMove360;v04574/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0000.maskMove87 v06427/EN.Certificate.ReplayGluingRows.Block324.SharedR\
    owsc2abe0806c6e.MaskMoves.Part0002.maskMove360;v04610/EN.Certificate.ReplayGluingRows.Block324\
    .SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove85 v06560/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove360;v00847/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove4;v04723/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove115 v07067/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove402;v00773/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove4;v047\
    03/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove\
    116 v07020/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.\
    maskMove402;v00810/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0000.maskMove4;v04697/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0000.maskMove115 v07040/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0003.maskMove402;v04716/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0000.maskMove115 v07053/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0003.maskMove402;v05440/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove119 v07620/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove408;v05433/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove119 v07584/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove410;v05419/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove120 v075\
    74/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove\
    408;v05414/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.\
    maskMove119 v07598/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0003.maskMove408;v05447/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0000.maskMove119 v07610/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0003.maskMove410;v04804/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0001.maskMove128 v07185/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0003.maskMove418;v04759/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove128 v07138/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove418;v04784/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove128 v07158/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove418;v04791/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove128 v0\
    7112/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMo\
    ve418;v04811/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    1.maskMove128 v07171/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0003.maskMove418;v05613/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0001.maskMove134 v07704/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0003.maskMove421;v05599/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0001.maskMove134 v07668/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove423;v05550/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove134 v07658/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove421;v05585/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove134 v07682/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove421;v05508/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove134 \
    v07641/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.mask\
    Move421;v05606/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    001.maskMove134 v07694/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0003.maskMove423;v05032/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0001.maskMove184 v07465/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0003.maskMove464;v04996/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0001.maskMove184 v07416/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove464;v05014/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove184 v07441/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove464;v05027/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove185 v07428/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove466;v05039\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove18\
    4 v07454/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.ma\
    skMove464;v06294/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0001.maskMove190 v07857/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0003.maskMove475;v06280/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0001.maskMove190 v07771/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0003.maskMove475;v06217/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0001.maskMove190 v07831/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove475;v06259/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove190 v07844/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove475;v06273/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove190 v07739/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove475;v062\
    87/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove\
    190 v07804/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.\
    maskMove475;v05327/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0001.maskMove196 v07555/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0003.maskMove482;v05229/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0001.maskMove196 v07506/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0003.maskMove482;v05306/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0001.maskMove196 v07531/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove482;v05271/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove196 v07488/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove482;v05320/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove196 v07518/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove484;v0\
    5334/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMo\
    ve196 v07544/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    3.maskMove482;v06546/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0001.maskMove198 v08057/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0003.maskMove490;v06532/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0001.maskMove198 v07971/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0003.maskMove490;v06469/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove198 v08031/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove490;v06511/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove198 v08044/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove490;v06420/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove198 v07901/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove490;\
    v06525/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.mask\
    Move198 v07939/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    003.maskMove490;v06539/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0001.maskMove198 v08004/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0003.maskMove490;v00845/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0000.maskMove4;v00771/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0000.maskMove4;v00808/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0000.maskMove4"

/-- The block column at an offset from column 000 in row 015. -/
noncomputable def Row015From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 015 from column 000. -/
abbrev Row015From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 15) (Row015From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row015From000Witnesses[j.val]?.getD []) (Row015From000[j.val]?.getD ([], [])).1 = true

theorem Row015From000Slice0Cell0 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (0 : Fin ((80 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template79
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell1 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (0 : Fin ((80 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template79
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell2 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (0 : Fin ((80 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template81
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell3 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (0 : Fin ((80 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template81
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell4 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (0 : Fin ((80 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template81
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell5 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (0 : Fin ((80 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template81
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell6 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (0 : Fin ((80 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template81
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell7 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (0 : Fin ((80 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template82
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell8 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (0 : Fin ((80 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template83
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell9 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (0 : Fin ((80 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template82
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell10 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (0 : Fin ((80 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template83
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell11 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (0 : Fin ((80 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template82
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell12 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (0 : Fin ((80 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template83
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell13 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (0 : Fin ((80 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template83
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell14 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (0 : Fin ((80 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template84
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0Cell15 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (0 : Fin ((80 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template84
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice0 : ∀ j : Fin (indexSliceWidth 80 (0 : Fin ((80 + 15) / 16))),
    Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice (0 : Fin ((80 + 15) / 16)) j)) := by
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

theorem Row015From000Slice1Cell0 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (1 : Fin ((80 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template84
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice1Cell1 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (1 : Fin ((80 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template84
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice1Cell2 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (1 : Fin ((80 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template84
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice1Cell3 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (1 : Fin ((80 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template85
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice1Cell4 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (1 : Fin ((80 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template85
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice1Cell5 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (1 : Fin ((80 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template85
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice1Cell6 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (1 : Fin ((80 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template85
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice1Cell7 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (1 : Fin ((80 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template85
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice1Cell8 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (1 : Fin ((80 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template86
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice1Cell9 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (1 : Fin ((80 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template86
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice1Cell10 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (1 : Fin ((80 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template86
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice1Cell11 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (1 : Fin ((80 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template86
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice1Cell12 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (1 : Fin ((80 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template86
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice1Cell13 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (1 : Fin ((80 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template86
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice1Cell14 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (1 : Fin ((80 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template87
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice1Cell15 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (1 : Fin ((80 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template88
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice1 : ∀ j : Fin (indexSliceWidth 80 (1 : Fin ((80 + 15) / 16))),
    Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice (1 : Fin ((80 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row015From000Slice1Cell0
  · exact Row015From000Slice1Cell1
  · exact Row015From000Slice1Cell2
  · exact Row015From000Slice1Cell3
  · exact Row015From000Slice1Cell4
  · exact Row015From000Slice1Cell5
  · exact Row015From000Slice1Cell6
  · exact Row015From000Slice1Cell7
  · exact Row015From000Slice1Cell8
  · exact Row015From000Slice1Cell9
  · exact Row015From000Slice1Cell10
  · exact Row015From000Slice1Cell11
  · exact Row015From000Slice1Cell12
  · exact Row015From000Slice1Cell13
  · exact Row015From000Slice1Cell14
  · exact Row015From000Slice1Cell15

theorem Row015From000Slice2Cell0 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (2 : Fin ((80 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template87
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice2Cell1 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (2 : Fin ((80 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template88
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice2Cell2 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (2 : Fin ((80 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template87
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice2Cell3 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (2 : Fin ((80 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template88
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice2Cell4 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (2 : Fin ((80 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template88
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice2Cell5 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (2 : Fin ((80 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template89
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice2Cell6 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (2 : Fin ((80 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template89
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice2Cell7 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (2 : Fin ((80 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template89
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice2Cell8 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (2 : Fin ((80 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template89
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice2Cell9 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (2 : Fin ((80 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template89
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice2Cell10 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (2 : Fin ((80 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template90
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice2Cell11 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (2 : Fin ((80 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template90
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice2Cell12 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (2 : Fin ((80 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template90
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice2Cell13 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (2 : Fin ((80 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template90
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice2Cell14 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (2 : Fin ((80 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template90
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice2Cell15 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (2 : Fin ((80 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template91
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice2 : ∀ j : Fin (indexSliceWidth 80 (2 : Fin ((80 + 15) / 16))),
    Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice (2 : Fin ((80 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row015From000Slice2Cell0
  · exact Row015From000Slice2Cell1
  · exact Row015From000Slice2Cell2
  · exact Row015From000Slice2Cell3
  · exact Row015From000Slice2Cell4
  · exact Row015From000Slice2Cell5
  · exact Row015From000Slice2Cell6
  · exact Row015From000Slice2Cell7
  · exact Row015From000Slice2Cell8
  · exact Row015From000Slice2Cell9
  · exact Row015From000Slice2Cell10
  · exact Row015From000Slice2Cell11
  · exact Row015From000Slice2Cell12
  · exact Row015From000Slice2Cell13
  · exact Row015From000Slice2Cell14
  · exact Row015From000Slice2Cell15

theorem Row015From000Slice3Cell0 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (3 : Fin ((80 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template91
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice3Cell1 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (3 : Fin ((80 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template91
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice3Cell2 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (3 : Fin ((80 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template91
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice3Cell3 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (3 : Fin ((80 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template91
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice3Cell4 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (3 : Fin ((80 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template91
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice3Cell5 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (3 : Fin ((80 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template92
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice3Cell6 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (3 : Fin ((80 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template92
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice3Cell7 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (3 : Fin ((80 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template92
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice3Cell8 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (3 : Fin ((80 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template92
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice3Cell9 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (3 : Fin ((80 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template92
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice3Cell10 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (3 : Fin ((80 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template93
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice3Cell11 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (3 : Fin ((80 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template93
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice3Cell12 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (3 : Fin ((80 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template93
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice3Cell13 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (3 : Fin ((80 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template93
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice3Cell14 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (3 : Fin ((80 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template93
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice3Cell15 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (3 : Fin ((80 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template93
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice3 : ∀ j : Fin (indexSliceWidth 80 (3 : Fin ((80 + 15) / 16))),
    Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice (3 : Fin ((80 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row015From000Slice3Cell0
  · exact Row015From000Slice3Cell1
  · exact Row015From000Slice3Cell2
  · exact Row015From000Slice3Cell3
  · exact Row015From000Slice3Cell4
  · exact Row015From000Slice3Cell5
  · exact Row015From000Slice3Cell6
  · exact Row015From000Slice3Cell7
  · exact Row015From000Slice3Cell8
  · exact Row015From000Slice3Cell9
  · exact Row015From000Slice3Cell10
  · exact Row015From000Slice3Cell11
  · exact Row015From000Slice3Cell12
  · exact Row015From000Slice3Cell13
  · exact Row015From000Slice3Cell14
  · exact Row015From000Slice3Cell15

theorem Row015From000Slice4Cell0 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (4 : Fin ((80 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template94
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice4Cell1 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (4 : Fin ((80 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template94
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice4Cell2 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (4 : Fin ((80 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template94
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice4Cell3 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (4 : Fin ((80 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template94
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice4Cell4 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (4 : Fin ((80 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template94
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice4Cell5 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (4 : Fin ((80 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template94
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice4Cell6 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (4 : Fin ((80 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template95
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice4Cell7 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (4 : Fin ((80 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template95
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice4Cell8 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (4 : Fin ((80 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template95
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice4Cell9 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (4 : Fin ((80 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template95
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice4Cell10 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (4 : Fin ((80 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template95
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice4Cell11 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (4 : Fin ((80 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template95
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice4Cell12 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (4 : Fin ((80 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template95
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice4Cell13 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (4 : Fin ((80 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template96
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice4Cell14 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (4 : Fin ((80 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template96
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice4Cell15 : Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice
    (4 : Fin ((80 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 15) (Row015From000Column (indexAfter
    (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template96
      (Row015From000Witnesses[(indexAfter (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row015From000[(indexAfter (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row015From000Slice4 : ∀ j : Fin (indexSliceWidth 80 (4 : Fin ((80 + 15) / 16))),
    Row015From000Claim (indexAfter (n := 95) 15 (indexFromSlice (4 : Fin ((80 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row015From000Slice4Cell0
  · exact Row015From000Slice4Cell1
  · exact Row015From000Slice4Cell2
  · exact Row015From000Slice4Cell3
  · exact Row015From000Slice4Cell4
  · exact Row015From000Slice4Cell5
  · exact Row015From000Slice4Cell6
  · exact Row015From000Slice4Cell7
  · exact Row015From000Slice4Cell8
  · exact Row015From000Slice4Cell9
  · exact Row015From000Slice4Cell10
  · exact Row015From000Slice4Cell11
  · exact Row015From000Slice4Cell12
  · exact Row015From000Slice4Cell13
  · exact Row015From000Slice4Cell14
  · exact Row015From000Slice4Cell15

theorem Row015From000Tail : ∀ j : Fin 80, Row015From000Claim (indexAfter (n := 95) 15 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row015From000Slice0
  · exact Row015From000Slice1
  · exact Row015From000Slice2
  · exact Row015From000Slice3
  · exact Row015From000Slice4

theorem Row015From000Check : ∀ j : Fin 95, 15 ≤ j.val + 0 → Row015From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 15) Row015From000Tail j hupper


theorem Row015From000OK (j : Fin 95) (hupper : 15 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 15).val] = some F ∧
      decodeFlag root block.flags[(Row015From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row015From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row015From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows016From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 016 starting at column 000. -/
noncomputable def Row016From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;v03820 v04791;v04114 v05613;v04114 v05599;v04084 v05550;v04107 v05592;v04\
      084 v05508;v00852;v03895 v05032;v00778;v03879 v04996;v00832;v03890 v05021;v03894 v05027;\
      v04529 v06294;v04535 v06280;v04500 v06217;v04522 v06266;v04528 v06273;v04046 v05327;v039\
      82 v05229;v04032 v05313;v04007 v05271;v04039 v05320;v04616 v06546;v04616 v06532;v04574 v\
      06469;v04604 v06518;v04574 v06420;v04610 v06525;v00846;v04734 v07067;v00772;v04708 v0702\
      0;v00828;v04709 v07046;v04735 v07060;v05464 v07620;v05457 v07584;v05425 v07574;v05426 v0\
      7604;v05463 v07614;v04824 v07185;v04766 v07138;v04797 v07164;v04797 v07112;v04830 v07178\
      \x3bv05641 v07704;v05627 v07668;v05557 v07658;v05592 v07688;v05515 v07641;v05634 v07698;\
      v05052 v07465;v05003 v07416;v05021 v07447;v05031 v07428;v05057 v07459;v06329 v07857;v063\
      15 v07771;v06224 v07831;v06266 v07850;v06308 v07739;v06322 v07811;v05355 v07555;v05236 v\
      07506;v05313 v07537;v05278 v07488;v05348 v07518;v05362 v07549;v06581 v08057;v06567 v0797\
      1;v06476 v08031;v06518 v08050;v06427 v07901;v06560 v07939;v06574 v08011;v00845;v00771;v0\
      0827"

/-- The serialization and relabeling witnesses for row 016 from column 000. -/
noncomputable def Row016From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;v03820/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0000.maskMove51 v04791/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.\
    MaskMoves.Part0002.maskMove334;v04114/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe\
    0806c6e.MaskMoves.Part0000.maskMove53 v05613/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0002.maskMove336;v04114/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove55 v05599/EN.Certificate.ReplayGluingRows.Bl\
    ock324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove336;v04084/EN.Certificate.ReplayGluin\
    gRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove53 v05550/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove336;v04107/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove52 v05592/EN.C\
    ertificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove336;v04\
    084/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMov\
    e55 v05508/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.\
    maskMove336;v00852/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0000.maskMove5;v03895/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0000.maskMove67 v05032/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6\
    e.MaskMoves.Part0002.maskMove343;v00778/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2a\
    be0806c6e.MaskMoves.Part0000.maskMove5;v03879/EN.Certificate.ReplayGluingRows.Block324.SharedR\
    owsc2abe0806c6e.MaskMoves.Part0000.maskMove65 v04996/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove343;v00832/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove4;v03890/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove64 v05021/EN.Certificate.Repla\
    yGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove343;v03894/EN.Certifica\
    te.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove69 v05027/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove344;v045\
    29/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove\
    73 v06294/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.m\
    askMove349;v04535/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Pa\
    rt0000.maskMove75 v06280/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0002.maskMove349;v04500/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0000.maskMove75 v06217/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2a\
    be0806c6e.MaskMoves.Part0002.maskMove349;v04522/EN.Certificate.ReplayGluingRows.Block324.Share\
    dRowsc2abe0806c6e.MaskMoves.Part0000.maskMove74 v06266/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove349;v04528/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove75 v06273/EN.Certificate.ReplayGlu\
    ingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove349;v04046/EN.Certificate.R\
    eplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove83 v05327/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove357;v03982/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove83 v\
    05229/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskM\
    ove357;v04032/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part00\
    00.maskMove82 v05313/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0002.maskMove357;v04007/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0000.maskMove83 v05271/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe08\
    06c6e.MaskMoves.Part0002.maskMove357;v04039/EN.Certificate.ReplayGluingRows.Block324.SharedRow\
    sc2abe0806c6e.MaskMoves.Part0000.maskMove83 v05320/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0002.maskMove357;v04616/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove86 v06546/EN.Certificate.ReplayGluingR\
    ows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove360;v04616/EN.Certificate.Repla\
    yGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove88 v06532/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove360;v04574/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove86 v0646\
    9/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove3\
    60;v04604/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.m\
    askMove85 v06518/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0002.maskMove360;v04574/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0000.maskMove88 v06420/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6\
    e.MaskMoves.Part0002.maskMove360;v04610/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2a\
    be0806c6e.MaskMoves.Part0000.maskMove86 v06525/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0002.maskMove360;v00846/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove5;v04734/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove116 v07067/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove403;v00772/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove5;v04708/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove116 v07020/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove403;v0\
    0828/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMo\
    ve5;v04709/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.\
    maskMove115 v07046/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0003.maskMove402;v04735/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0000.maskMove115 v07060/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0003.maskMove403;v05464/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0000.maskMove119 v07620/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0003.maskMove409;v05457/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove120 v07584/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove411;v05425/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove120 v07574/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove409;v05426/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove119 v0\
    7604/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMo\
    ve408;v05463/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    0.maskMove120 v07614/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0003.maskMove410;v04824/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0001.maskMove128 v07185/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0003.maskMove419;v04766/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0001.maskMove128 v07138/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove419;v04797/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove128 v07164/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove418;v04797/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove129 v07112/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove419;v04830/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove128 \
    v07178/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.mask\
    Move419;v05641/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    001.maskMove134 v07704/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0003.maskMove422;v05627/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0001.maskMove134 v07668/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0003.maskMove424;v05557/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0001.maskMove134 v07658/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove422;v05592/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove134 v07688/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove421;v05515/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove134 v07641/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove422;v05634\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove13\
    4 v07698/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.ma\
    skMove423;v05052/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0001.maskMove185 v07465/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0003.maskMove465;v05003/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0001.maskMove184 v07416/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0003.maskMove465;v05021/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0001.maskMove184 v07447/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove464;v05031/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove185 v07428/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove467;v05057/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove184 v07459/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove465;v063\
    29/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove\
    190 v07857/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.\
    maskMove476;v06315/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0001.maskMove190 v07771/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0003.maskMove476;v06224/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0001.maskMove190 v07831/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0003.maskMove476;v06266/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0001.maskMove190 v07850/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove475;v06308/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove190 v07739/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove476;v06322/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove190 v07811/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove475;v0\
    5355/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMo\
    ve196 v07555/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    3.maskMove483;v05236/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0001.maskMove196 v07506/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0003.maskMove483;v05313/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0001.maskMove196 v07537/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0003.maskMove482;v05278/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove196 v07488/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove483;v05348/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove196 v07518/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove485;v05362/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove196 v07549/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove483;\
    v06581/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.mask\
    Move198 v08057/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    003.maskMove491;v06567/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0001.maskMove198 v07971/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0003.maskMove491;v06476/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0001.maskMove198 v08031/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0003.maskMove491;v06518/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove198 v08050/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove490;v06427/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove198 v07901/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove491;v06560/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove198 v07939\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove49\
    1;v06574/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.ma\
    skMove198 v08011/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0003.maskMove490;v00845/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0000.maskMove5;v00771/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0000.maskMove5;v00827/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0000.maskMove4"

/-- The block column at an offset from column 000 in row 016. -/
noncomputable def Row016From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 016 from column 000. -/
abbrev Row016From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 16) (Row016From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row016From000Witnesses[j.val]?.getD []) (Row016From000[j.val]?.getD ([], [])).1 = true

theorem Row016From000Slice0Cell0 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (0 : Fin ((79 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template79
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell1 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (0 : Fin ((79 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template81
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell2 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (0 : Fin ((79 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template81
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell3 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (0 : Fin ((79 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template81
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell4 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (0 : Fin ((79 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template81
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell5 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (0 : Fin ((79 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template81
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell6 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (0 : Fin ((79 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template82
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell7 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (0 : Fin ((79 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template83
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell8 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (0 : Fin ((79 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template82
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell9 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (0 : Fin ((79 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template83
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell10 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (0 : Fin ((79 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template82
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell11 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (0 : Fin ((79 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template83
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell12 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (0 : Fin ((79 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template83
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell13 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (0 : Fin ((79 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template84
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell14 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (0 : Fin ((79 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template84
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0Cell15 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (0 : Fin ((79 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template84
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice0 : ∀ j : Fin (indexSliceWidth 79 (0 : Fin ((79 + 15) / 16))),
    Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice (0 : Fin ((79 + 15) / 16)) j)) := by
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

theorem Row016From000Slice1Cell0 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (1 : Fin ((79 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template84
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice1Cell1 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (1 : Fin ((79 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template84
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice1Cell2 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (1 : Fin ((79 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template85
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice1Cell3 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (1 : Fin ((79 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template85
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice1Cell4 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (1 : Fin ((79 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template85
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice1Cell5 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (1 : Fin ((79 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template85
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice1Cell6 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (1 : Fin ((79 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template85
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice1Cell7 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (1 : Fin ((79 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template86
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice1Cell8 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (1 : Fin ((79 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template86
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice1Cell9 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (1 : Fin ((79 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template86
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice1Cell10 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (1 : Fin ((79 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template86
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice1Cell11 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (1 : Fin ((79 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template86
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice1Cell12 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (1 : Fin ((79 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template86
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice1Cell13 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (1 : Fin ((79 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template87
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice1Cell14 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (1 : Fin ((79 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template88
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice1Cell15 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (1 : Fin ((79 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template87
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice1 : ∀ j : Fin (indexSliceWidth 79 (1 : Fin ((79 + 15) / 16))),
    Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice (1 : Fin ((79 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row016From000Slice1Cell0
  · exact Row016From000Slice1Cell1
  · exact Row016From000Slice1Cell2
  · exact Row016From000Slice1Cell3
  · exact Row016From000Slice1Cell4
  · exact Row016From000Slice1Cell5
  · exact Row016From000Slice1Cell6
  · exact Row016From000Slice1Cell7
  · exact Row016From000Slice1Cell8
  · exact Row016From000Slice1Cell9
  · exact Row016From000Slice1Cell10
  · exact Row016From000Slice1Cell11
  · exact Row016From000Slice1Cell12
  · exact Row016From000Slice1Cell13
  · exact Row016From000Slice1Cell14
  · exact Row016From000Slice1Cell15

theorem Row016From000Slice2Cell0 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (2 : Fin ((79 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template88
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice2Cell1 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (2 : Fin ((79 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template87
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice2Cell2 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (2 : Fin ((79 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template88
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice2Cell3 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (2 : Fin ((79 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template88
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice2Cell4 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (2 : Fin ((79 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template89
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice2Cell5 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (2 : Fin ((79 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template89
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice2Cell6 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (2 : Fin ((79 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template89
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice2Cell7 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (2 : Fin ((79 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template89
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice2Cell8 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (2 : Fin ((79 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template89
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice2Cell9 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (2 : Fin ((79 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template90
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice2Cell10 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (2 : Fin ((79 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template90
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice2Cell11 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (2 : Fin ((79 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template90
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice2Cell12 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (2 : Fin ((79 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template90
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice2Cell13 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (2 : Fin ((79 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template90
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice2Cell14 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (2 : Fin ((79 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template91
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice2Cell15 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (2 : Fin ((79 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template91
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice2 : ∀ j : Fin (indexSliceWidth 79 (2 : Fin ((79 + 15) / 16))),
    Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice (2 : Fin ((79 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row016From000Slice2Cell0
  · exact Row016From000Slice2Cell1
  · exact Row016From000Slice2Cell2
  · exact Row016From000Slice2Cell3
  · exact Row016From000Slice2Cell4
  · exact Row016From000Slice2Cell5
  · exact Row016From000Slice2Cell6
  · exact Row016From000Slice2Cell7
  · exact Row016From000Slice2Cell8
  · exact Row016From000Slice2Cell9
  · exact Row016From000Slice2Cell10
  · exact Row016From000Slice2Cell11
  · exact Row016From000Slice2Cell12
  · exact Row016From000Slice2Cell13
  · exact Row016From000Slice2Cell14
  · exact Row016From000Slice2Cell15

theorem Row016From000Slice3Cell0 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (3 : Fin ((79 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template91
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice3Cell1 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (3 : Fin ((79 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template91
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice3Cell2 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (3 : Fin ((79 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template91
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice3Cell3 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (3 : Fin ((79 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template91
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice3Cell4 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (3 : Fin ((79 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template92
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice3Cell5 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (3 : Fin ((79 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template92
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice3Cell6 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (3 : Fin ((79 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template92
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice3Cell7 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (3 : Fin ((79 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template92
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice3Cell8 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (3 : Fin ((79 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template92
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice3Cell9 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (3 : Fin ((79 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template93
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice3Cell10 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (3 : Fin ((79 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template93
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice3Cell11 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (3 : Fin ((79 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template93
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice3Cell12 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (3 : Fin ((79 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template93
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice3Cell13 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (3 : Fin ((79 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template93
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice3Cell14 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (3 : Fin ((79 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template93
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice3Cell15 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (3 : Fin ((79 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template94
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice3 : ∀ j : Fin (indexSliceWidth 79 (3 : Fin ((79 + 15) / 16))),
    Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice (3 : Fin ((79 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row016From000Slice3Cell0
  · exact Row016From000Slice3Cell1
  · exact Row016From000Slice3Cell2
  · exact Row016From000Slice3Cell3
  · exact Row016From000Slice3Cell4
  · exact Row016From000Slice3Cell5
  · exact Row016From000Slice3Cell6
  · exact Row016From000Slice3Cell7
  · exact Row016From000Slice3Cell8
  · exact Row016From000Slice3Cell9
  · exact Row016From000Slice3Cell10
  · exact Row016From000Slice3Cell11
  · exact Row016From000Slice3Cell12
  · exact Row016From000Slice3Cell13
  · exact Row016From000Slice3Cell14
  · exact Row016From000Slice3Cell15

theorem Row016From000Slice4Cell0 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (4 : Fin ((79 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template94
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice4Cell1 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (4 : Fin ((79 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template94
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice4Cell2 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (4 : Fin ((79 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template94
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice4Cell3 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (4 : Fin ((79 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template94
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice4Cell4 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (4 : Fin ((79 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template94
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice4Cell5 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (4 : Fin ((79 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template95
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice4Cell6 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (4 : Fin ((79 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template95
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice4Cell7 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (4 : Fin ((79 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template95
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice4Cell8 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (4 : Fin ((79 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template95
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice4Cell9 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (4 : Fin ((79 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template95
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice4Cell10 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (4 : Fin ((79 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template95
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice4Cell11 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (4 : Fin ((79 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0002.template95
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice4Cell12 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (4 : Fin ((79 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template96
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice4Cell13 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (4 : Fin ((79 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template96
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice4Cell14 : Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice
    (4 : Fin ((79 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 16) (Row016From000Column (indexAfter
    (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template96
      (Row016From000Witnesses[(indexAfter (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row016From000[(indexAfter (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row016From000Slice4 : ∀ j : Fin (indexSliceWidth 79 (4 : Fin ((79 + 15) / 16))),
    Row016From000Claim (indexAfter (n := 95) 16 (indexFromSlice (4 : Fin ((79 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row016From000Slice4Cell0
  · exact Row016From000Slice4Cell1
  · exact Row016From000Slice4Cell2
  · exact Row016From000Slice4Cell3
  · exact Row016From000Slice4Cell4
  · exact Row016From000Slice4Cell5
  · exact Row016From000Slice4Cell6
  · exact Row016From000Slice4Cell7
  · exact Row016From000Slice4Cell8
  · exact Row016From000Slice4Cell9
  · exact Row016From000Slice4Cell10
  · exact Row016From000Slice4Cell11
  · exact Row016From000Slice4Cell12
  · exact Row016From000Slice4Cell13
  · exact Row016From000Slice4Cell14

theorem Row016From000Tail : ∀ j : Fin 79, Row016From000Claim (indexAfter (n := 95) 16 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row016From000Slice0
  · exact Row016From000Slice1
  · exact Row016From000Slice2
  · exact Row016From000Slice3
  · exact Row016From000Slice4

theorem Row016From000Check : ∀ j : Fin 95, 16 ≤ j.val + 0 → Row016From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 16) Row016From000Tail j hupper


theorem Row016From000OK (j : Fin 95) (hupper : 16 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 16).val] = some F ∧
      decodeFlag root block.flags[(Row016From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row016From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row016From000Check j hupper)



/-- The pattern keys and flag relabelings for row 017 starting at column 000. -/
noncomputable def Row017From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;v04364 v06797;v04370 v06784;v04340 v06733;v04358 v06758;v04347 v06701;v01422;\
    v05015 v07440;v01343;v04997 v07415;v01401;v05033 v07464;v05022 v07446;v06338 v09159;v06345 v09\
    152;v06233 v09116;v06310 v09140;v06359 v09171;v05648 v08467;v05522 v08373;v05627 v08433;v0559\
    9 v08413;v05655 v08447;v06771 v09349;v06777 v09315;v06687 v09262;v06752 v09295;v06694 v09214;v\
    06791 v09335;v01420;v07076 v09793;v01341;v07055 v09789;v01399;v07029 v09779;v07089 v09797;v076\
    00 v10404;v07576 v10371;v07611 v10351;v07586 v10338;v07622 v10409;v07279 v10048;v07261 v09943;\
    v07238 v09978;v07238 v09852;v07290 v10027;v07846 v10723;v07833 v10653;v07806 v10576;v07773 v10\
    618;v07741 v10471;v07859 v10702;v09760 v10957;v09749 v10940;v09772 v10968;v09766 v10940;v0977\
    6 v10968;v10378 v11247;v10364 v11112;v10298 v11220;v10331 v11240;v10390 v11160;v10397 v11193;v\
    10034 v11069;v09894 v11037;v09971 v11062;v09845 v10993;v09999 v11037;v10020 v11062;v10709 v114\
    72;v10646 v11337;v10520 v11445;v10611 v11465;v10464 v11298;v10674 v11385;v10695 v11418;v01419;\
    v01340;v01398"

/-- The serialization and relabeling witnesses for row 017 from column 000. -/
noncomputable def Row017From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;v04364/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMo\
    ves.Part0000.maskMove56 v06797/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0002.maskMove337;v04370/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0000.maskMove57 v06784/EN.Certificate.ReplayGluingRows.Block324.SharedR\
    owsc2abe0806c6e.MaskMoves.Part0002.maskMove338;v04340/EN.Certificate.ReplayGluingRows.Block324\
    .SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove56 v06733/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove337;v04358/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove56 v06758/EN.Certificate.Rep\
    layGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove337;v04347/EN.Certifi\
    cate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove59 v06701/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove338;v0\
    1422/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMo\
    ve6;v05015/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.\
    maskMove71 v07440/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Pa\
    rt0002.maskMove345;v01343/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mask\
    Moves.Part0000.maskMove6;v04997/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6\
    e.MaskMoves.Part0000.maskMove71 v07415/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0002.maskMove345;v01401/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0000.maskMove6;v05033/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove71 v07464/EN.Certificate.ReplayGluingRows.Bl\
    ock324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove345;v05022/EN.Certificate.ReplayGluin\
    gRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove71 v07446/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove347;v06338/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove76 v09159/EN.C\
    ertificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove350;v06\
    345/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMov\
    e76 v09152/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.\
    maskMove350;v06233/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0000.maskMove76 v09116/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mask\
    Moves.Part0002.maskMove350;v06310/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806\
    c6e.MaskMoves.Part0000.maskMove76 v09140/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0002.maskMove350;v06359/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0000.maskMove76 v09171/EN.Certificate.ReplayGluingRows.Block3\
    24.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove352;v05648/EN.Certificate.ReplayGluingRow\
    s.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove84 v08467/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove358;v05522/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove84 v08373/EN.Certi\
    ficate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove358;v05627/\
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove84 \
    v08433/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.mask\
    Move358;v05599/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    000.maskMove84 v08413/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMove\
    s.Part0002.maskMove358;v05655/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.\
    MaskMoves.Part0000.maskMove84 v08447/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0002.maskMove358;v06771/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0000.maskMove89 v09349/EN.Certificate.ReplayGluingRows.Block324.S\
    haredRowsc2abe0806c6e.MaskMoves.Part0002.maskMove361;v06777/EN.Certificate.ReplayGluingRows.Bl\
    ock324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove89 v09315/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove361;v06687/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove89 v09262/EN.Certifica\
    te.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove361;v06752/EN.C\
    ertificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove89 v092\
    95/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove\
    361;v06694/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.\
    maskMove90 v09214/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Pa\
    rt0002.maskMove361;v06791/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mask\
    Moves.Part0000.maskMove89 v09335/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0002.maskMove361;v01420/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0000.maskMove6;v07076/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0000.maskMove117 v09793/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove407;v01341/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove6;v07055/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove117 v09789/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove405;v01399/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove6;v07029/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove117 v0\
    9779/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMo\
    ve404;v07089/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    0.maskMove117 v09797/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0003.maskMove407;v07600/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0000.maskMove121 v10404/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0003.maskMove412;v07576/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0000.maskMove121 v10371/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove412;v07611/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove123 v10351/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove413;v07586/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove123 v10338/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove412;v07622/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove121 \
    v10409/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.mask\
    Move413;v07279/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    001.maskMove130 v10048/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0003.maskMove420;v07261/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0001.maskMove130 v09943/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0003.maskMove420;v07238/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0001.maskMove130 v09978/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove420;v07238/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove131 v09852/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove420;v07290/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove130 v10027/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove420;v07846\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove13\
    5 v10723/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.ma\
    skMove425;v07833/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0001.maskMove135 v10653/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0003.maskMove425;v07806/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0001.maskMove135 v10576/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0003.maskMove425;v07773/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0001.maskMove135 v10618/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove425;v07741/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove135 v10471/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove425;v07859/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove135 v10702/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove425;v097\
    60/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove\
    188 v10957/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.\
    maskMove471;v09749/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0001.maskMove188 v10940/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0003.maskMove471;v09772/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0001.maskMove188 v10968/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0003.maskMove471;v09766/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0001.maskMove189 v10940/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove473;v09776/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove188 v10968/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove473;v10378/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove191 v11247/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove477;v1\
    0364/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMo\
    ve191 v11112/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    3.maskMove477;v10298/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0001.maskMove191 v11220/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0003.maskMove477;v10331/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0001.maskMove191 v11240/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0003.maskMove477;v10390/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove192 v11160/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove477;v10397/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove191 v11193/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove477;v10034/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove197 v11069/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove486;\
    v09894/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.mask\
    Move197 v11037/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    003.maskMove486;v09971/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0001.maskMove197 v11062/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0003.maskMove486;v09845/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0001.maskMove197 v10993/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0003.maskMove486;v09999/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove197 v11037/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove488;v10020/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove197 v11062/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove488;v10709/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove199 v11472\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove49\
    2;v10646/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.ma\
    skMove199 v11337/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0003.maskMove492;v10520/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0001.maskMove199 v11445/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0003.maskMove492;v10611/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0001.maskMove199 v11465/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0003.maskMove492;v10464/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove199 v11298/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove492;v10674/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove199 v11385/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove492;v10695/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove199 v114\
    18/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove\
    492;v01419/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.\
    maskMove6;v01340/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0000.maskMove6;v01398/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0000.maskMove6"

/-- The block column at an offset from column 000 in row 017. -/
noncomputable def Row017From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 017 from column 000. -/
abbrev Row017From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 17) (Row017From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row017From000Witnesses[j.val]?.getD []) (Row017From000[j.val]?.getD ([], [])).1 = true

theorem Row017From000Slice0Cell0 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (0 : Fin ((78 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template97
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell1 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (0 : Fin ((78 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark18
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template97
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell2 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (0 : Fin ((78 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark19
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template97
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell3 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (0 : Fin ((78 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark20
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template97
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell4 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (0 : Fin ((78 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark21
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template97
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell5 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (0 : Fin ((78 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark22
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template98
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell6 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (0 : Fin ((78 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark23
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template99
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell7 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (0 : Fin ((78 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template98
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell8 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (0 : Fin ((78 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template99
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell9 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (0 : Fin ((78 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template98
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell10 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (0 : Fin ((78 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template99
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell11 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (0 : Fin ((78 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template99
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell12 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (0 : Fin ((78 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template100
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell13 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (0 : Fin ((78 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template100
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell14 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (0 : Fin ((78 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template100
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0Cell15 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (0 : Fin ((78 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template100
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice0 : ∀ j : Fin (indexSliceWidth 78 (0 : Fin ((78 + 15) / 16))),
    Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice (0 : Fin ((78 + 15) / 16)) j)) := by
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

theorem Row017From000Slice1Cell0 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (1 : Fin ((78 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template100
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice1Cell1 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (1 : Fin ((78 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template101
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice1Cell2 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (1 : Fin ((78 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template101
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice1Cell3 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (1 : Fin ((78 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template101
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice1Cell4 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (1 : Fin ((78 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template101
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice1Cell5 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (1 : Fin ((78 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template101
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice1Cell6 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (1 : Fin ((78 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template102
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice1Cell7 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (1 : Fin ((78 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template102
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice1Cell8 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (1 : Fin ((78 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template102
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice1Cell9 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (1 : Fin ((78 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template102
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice1Cell10 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (1 : Fin ((78 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template102
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice1Cell11 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (1 : Fin ((78 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template102
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice1Cell12 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (1 : Fin ((78 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template103
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice1Cell13 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (1 : Fin ((78 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template104
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice1Cell14 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (1 : Fin ((78 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template103
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice1Cell15 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (1 : Fin ((78 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template104
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice1 : ∀ j : Fin (indexSliceWidth 78 (1 : Fin ((78 + 15) / 16))),
    Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice (1 : Fin ((78 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row017From000Slice1Cell0
  · exact Row017From000Slice1Cell1
  · exact Row017From000Slice1Cell2
  · exact Row017From000Slice1Cell3
  · exact Row017From000Slice1Cell4
  · exact Row017From000Slice1Cell5
  · exact Row017From000Slice1Cell6
  · exact Row017From000Slice1Cell7
  · exact Row017From000Slice1Cell8
  · exact Row017From000Slice1Cell9
  · exact Row017From000Slice1Cell10
  · exact Row017From000Slice1Cell11
  · exact Row017From000Slice1Cell12
  · exact Row017From000Slice1Cell13
  · exact Row017From000Slice1Cell14
  · exact Row017From000Slice1Cell15

theorem Row017From000Slice2Cell0 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (2 : Fin ((78 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template103
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice2Cell1 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (2 : Fin ((78 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template104
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice2Cell2 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (2 : Fin ((78 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template104
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice2Cell3 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (2 : Fin ((78 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template105
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice2Cell4 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (2 : Fin ((78 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template105
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice2Cell5 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (2 : Fin ((78 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template105
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice2Cell6 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (2 : Fin ((78 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template105
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice2Cell7 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (2 : Fin ((78 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template105
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice2Cell8 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (2 : Fin ((78 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template106
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice2Cell9 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (2 : Fin ((78 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template106
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice2Cell10 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (2 : Fin ((78 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template106
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice2Cell11 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (2 : Fin ((78 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template106
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice2Cell12 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (2 : Fin ((78 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template106
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice2Cell13 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (2 : Fin ((78 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template107
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice2Cell14 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (2 : Fin ((78 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template107
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice2Cell15 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (2 : Fin ((78 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template107
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice2 : ∀ j : Fin (indexSliceWidth 78 (2 : Fin ((78 + 15) / 16))),
    Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice (2 : Fin ((78 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row017From000Slice2Cell0
  · exact Row017From000Slice2Cell1
  · exact Row017From000Slice2Cell2
  · exact Row017From000Slice2Cell3
  · exact Row017From000Slice2Cell4
  · exact Row017From000Slice2Cell5
  · exact Row017From000Slice2Cell6
  · exact Row017From000Slice2Cell7
  · exact Row017From000Slice2Cell8
  · exact Row017From000Slice2Cell9
  · exact Row017From000Slice2Cell10
  · exact Row017From000Slice2Cell11
  · exact Row017From000Slice2Cell12
  · exact Row017From000Slice2Cell13
  · exact Row017From000Slice2Cell14
  · exact Row017From000Slice2Cell15

theorem Row017From000Slice3Cell0 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (3 : Fin ((78 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template107
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice3Cell1 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (3 : Fin ((78 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template107
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice3Cell2 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (3 : Fin ((78 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template107
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice3Cell3 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (3 : Fin ((78 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template108
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice3Cell4 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (3 : Fin ((78 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template108
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice3Cell5 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (3 : Fin ((78 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template108
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice3Cell6 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (3 : Fin ((78 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template108
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice3Cell7 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (3 : Fin ((78 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template108
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice3Cell8 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (3 : Fin ((78 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template109
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice3Cell9 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (3 : Fin ((78 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template109
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice3Cell10 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (3 : Fin ((78 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template109
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice3Cell11 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (3 : Fin ((78 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template109
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice3Cell12 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (3 : Fin ((78 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template109
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice3Cell13 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (3 : Fin ((78 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template109
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice3Cell14 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (3 : Fin ((78 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template110
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice3Cell15 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (3 : Fin ((78 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template110
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice3 : ∀ j : Fin (indexSliceWidth 78 (3 : Fin ((78 + 15) / 16))),
    Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice (3 : Fin ((78 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row017From000Slice3Cell0
  · exact Row017From000Slice3Cell1
  · exact Row017From000Slice3Cell2
  · exact Row017From000Slice3Cell3
  · exact Row017From000Slice3Cell4
  · exact Row017From000Slice3Cell5
  · exact Row017From000Slice3Cell6
  · exact Row017From000Slice3Cell7
  · exact Row017From000Slice3Cell8
  · exact Row017From000Slice3Cell9
  · exact Row017From000Slice3Cell10
  · exact Row017From000Slice3Cell11
  · exact Row017From000Slice3Cell12
  · exact Row017From000Slice3Cell13
  · exact Row017From000Slice3Cell14
  · exact Row017From000Slice3Cell15

theorem Row017From000Slice4Cell0 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (4 : Fin ((78 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template110
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice4Cell1 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (4 : Fin ((78 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template110
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice4Cell2 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (4 : Fin ((78 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template110
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice4Cell3 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (4 : Fin ((78 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template110
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice4Cell4 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (4 : Fin ((78 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template111
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice4Cell5 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (4 : Fin ((78 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template111
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice4Cell6 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (4 : Fin ((78 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template111
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice4Cell7 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (4 : Fin ((78 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template111
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice4Cell8 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (4 : Fin ((78 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template111
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice4Cell9 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (4 : Fin ((78 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template111
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice4Cell10 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (4 : Fin ((78 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template111
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice4Cell11 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (4 : Fin ((78 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template112
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice4Cell12 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (4 : Fin ((78 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template112
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice4Cell13 : Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice
    (4 : Fin ((78 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 17) (Row017From000Column (indexAfter
    (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template112
      (Row017From000Witnesses[(indexAfter (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row017From000[(indexAfter (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row017From000Slice4 : ∀ j : Fin (indexSliceWidth 78 (4 : Fin ((78 + 15) / 16))),
    Row017From000Claim (indexAfter (n := 95) 17 (indexFromSlice (4 : Fin ((78 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row017From000Slice4Cell0
  · exact Row017From000Slice4Cell1
  · exact Row017From000Slice4Cell2
  · exact Row017From000Slice4Cell3
  · exact Row017From000Slice4Cell4
  · exact Row017From000Slice4Cell5
  · exact Row017From000Slice4Cell6
  · exact Row017From000Slice4Cell7
  · exact Row017From000Slice4Cell8
  · exact Row017From000Slice4Cell9
  · exact Row017From000Slice4Cell10
  · exact Row017From000Slice4Cell11
  · exact Row017From000Slice4Cell12
  · exact Row017From000Slice4Cell13

theorem Row017From000Tail : ∀ j : Fin 78, Row017From000Claim (indexAfter (n := 95) 17 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row017From000Slice0
  · exact Row017From000Slice1
  · exact Row017From000Slice2
  · exact Row017From000Slice3
  · exact Row017From000Slice4

theorem Row017From000Check : ∀ j : Fin 95, 17 ≤ j.val + 0 → Row017From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 17) Row017From000Tail j hupper


theorem Row017From000OK (j : Fin 95) (hupper : 17 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 17).val] = some F ∧
      decodeFlag root block.flags[(Row017From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row017From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row017From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows016From000
end
