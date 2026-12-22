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
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows024From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 024 starting at column 000. -/
noncomputable def Row024From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;v00175;v00761;v00198;v00798;v00781;v01877;v01894;v01841;v01857;v0\
      1876;v01157;v01116;v01153;v01132;v01136;v02119;v02140;v02040;v02077;v02057;v02098;v00204\
      \x3bv01034;v00171;v01013;v00194;v01048;v01068;v02536;v02545;v02520;v02532;v02547;v01860;\
      v01844;v01880;v01880;v01897;v02704;v02668;v02628;v02649;v02573;v02683;v01325;v01288;v013\
      46;v01305;v01367;v02657;v02691;v02636;v02712;v02581;v02670;v02081;v02044;v02123;v02102;v\
      02061;v02144;v03045;v02966;v03027;v03042;v02869;v02872;v02969;v00201;v00170;v00193"

/-- The serialization and relabeling witnesses for row 024 from column 000. -/
noncomputable def Row024From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;v00175/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe08\
      06c6e.MaskMoves.Part0000.maskMove0;v00761/EN.Certificate.ReplayGluingRows.Block324.Share\
      dRowsc2abe0806c6e.MaskMoves.Part0000.maskMove9;v00198/EN.Certificate.ReplayGluingRows.Bl\
      ock324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove0;v00798/EN.Certificate.ReplayG\
      luingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove9;v00781/EN.Certifi\
      cate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove9;v0187\
      7/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.mas\
      kMove10;v01894/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
      .Part0000.maskMove11;v01841/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806\
      c6e.MaskMoves.Part0000.maskMove11;v01857/EN.Certificate.ReplayGluingRows.Block324.Shared\
      Rowsc2abe0806c6e.MaskMoves.Part0000.maskMove11;v01876/EN.Certificate.ReplayGluingRows.Bl\
      ock324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove11;v01157/EN.Certificate.Replay\
      GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove13;v01116/EN.Certi\
      ficate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove12;v0\
      1153/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.\
      maskMove12;v01132/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMo\
      ves.Part0000.maskMove12;v01136/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
      806c6e.MaskMoves.Part0000.maskMove13;v02119/EN.Certificate.ReplayGluingRows.Block324.Sha\
      redRowsc2abe0806c6e.MaskMoves.Part0000.maskMove14;v02140/EN.Certificate.ReplayGluingRows\
      .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove14;v02040/EN.Certificate.Rep\
      layGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove14;v02077/EN.Ce\
      rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove14\
      \x3bv02057/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
      t0000.maskMove15;v02098/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.\
      MaskMoves.Part0000.maskMove14;v00204/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
      c2abe0806c6e.MaskMoves.Part0000.maskMove1;v01034/EN.Certificate.ReplayGluingRows.Block32\
      4.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove17;v00171/EN.Certificate.ReplayGluin\
      gRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove0;v01013/EN.Certificate\
      .ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove17;v00194/E\
      N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMo\
      ve0;v01048/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
      t0000.maskMove16;v01068/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.\
      MaskMoves.Part0000.maskMove17;v02536/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
      c2abe0806c6e.MaskMoves.Part0000.maskMove27;v02545/EN.Certificate.ReplayGluingRows.Block3\
      24.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove22;v02520/EN.Certificate.ReplayGlui\
      ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove22;v02532/EN.Certifica\
      te.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove22;v02547\
      /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.mask\
      Move26;v01860/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.\
      Part0000.maskMove28;v01844/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
      6e.MaskMoves.Part0000.maskMove28;v01880/EN.Certificate.ReplayGluingRows.Block324.SharedR\
      owsc2abe0806c6e.MaskMoves.Part0000.maskMove28;v01880/EN.Certificate.ReplayGluingRows.Blo\
      ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove29;v01897/EN.Certificate.ReplayG\
      luingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove28;v02704/EN.Certif\
      icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove30;v02\
      668/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.m\
      askMove30;v02628/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
      es.Part0000.maskMove30;v02649/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe08\
      06c6e.MaskMoves.Part0000.maskMove30;v02573/EN.Certificate.ReplayGluingRows.Block324.Shar\
      edRowsc2abe0806c6e.MaskMoves.Part0000.maskMove30;v02683/EN.Certificate.ReplayGluingRows.\
      Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove30;v01325/EN.Certificate.Repl\
      ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove32;v01288/EN.Cer\
      tificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove32;\
      v01346/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
      0.maskMove32;v01305/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mask\
      Moves.Part0000.maskMove32;v01367/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
      e0806c6e.MaskMoves.Part0000.maskMove32;v02657/EN.Certificate.ReplayGluingRows.Block324.S\
      haredRowsc2abe0806c6e.MaskMoves.Part0000.maskMove35;v02691/EN.Certificate.ReplayGluingRo\
      ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove35;v02636/EN.Certificate.R\
      eplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove35;v02712/EN.\
      Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove\
      35;v02581/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part\
      0000.maskMove35;v02670/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
      askMoves.Part0000.maskMove34;v02081/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc\
      2abe0806c6e.MaskMoves.Part0000.maskMove36;v02044/EN.Certificate.ReplayGluingRows.Block32\
      4.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove36;v02123/EN.Certificate.ReplayGluin\
      gRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove36;v02102/EN.Certificat\
      e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove36;v02061/\
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskM\
      ove36;v02144/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
      art0000.maskMove36;v03045/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6\
      e.MaskMoves.Part0000.maskMove39;v02966/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
      wsc2abe0806c6e.MaskMoves.Part0000.maskMove38;v03027/EN.Certificate.ReplayGluingRows.Bloc\
      k324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove38;v03042/EN.Certificate.ReplayGl\
      uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove38;v02869/EN.Certifi\
      cate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove38;v028\
      72/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.ma\
      skMove39;v02969/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMove\
      s.Part0000.maskMove39;v00201/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
      6c6e.MaskMoves.Part0000.maskMove1;v00170/EN.Certificate.ReplayGluingRows.Block324.Shared\
      Rowsc2abe0806c6e.MaskMoves.Part0000.maskMove0;v00193/EN.Certificate.ReplayGluingRows.Blo\
      ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove0"

/-- The block column at an offset from column 000 in row 024. -/
noncomputable def Row024From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 024 from column 000. -/
abbrev Row024From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 24) (Row024From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row024From000Witnesses[j.val]?.getD []) (Row024From000[j.val]?.getD ([], [])).1 = true

theorem Row024From000Slice0Cell0 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (0 : Fin ((71 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template113
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice0Cell1 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (0 : Fin ((71 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template114
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice0Cell2 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (0 : Fin ((71 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template113
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice0Cell3 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (0 : Fin ((71 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template114
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice0Cell4 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (0 : Fin ((71 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template114
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice0Cell5 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (0 : Fin ((71 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template115
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice0Cell6 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (0 : Fin ((71 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template115
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice0Cell7 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (0 : Fin ((71 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template115
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice0Cell8 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (0 : Fin ((71 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template115
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice0Cell9 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (0 : Fin ((71 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template115
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice0Cell10 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (0 : Fin ((71 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template116
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice0Cell11 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (0 : Fin ((71 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template116
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice0Cell12 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (0 : Fin ((71 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template116
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice0Cell13 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (0 : Fin ((71 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template116
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice0Cell14 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (0 : Fin ((71 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template116
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice0Cell15 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (0 : Fin ((71 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template117
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice0 : ∀ j : Fin (indexSliceWidth 71 (0 : Fin ((71 + 15) / 16))),
    Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice (0 : Fin ((71 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row024From000Slice0Cell0
  · exact Row024From000Slice0Cell1
  · exact Row024From000Slice0Cell2
  · exact Row024From000Slice0Cell3
  · exact Row024From000Slice0Cell4
  · exact Row024From000Slice0Cell5
  · exact Row024From000Slice0Cell6
  · exact Row024From000Slice0Cell7
  · exact Row024From000Slice0Cell8
  · exact Row024From000Slice0Cell9
  · exact Row024From000Slice0Cell10
  · exact Row024From000Slice0Cell11
  · exact Row024From000Slice0Cell12
  · exact Row024From000Slice0Cell13
  · exact Row024From000Slice0Cell14
  · exact Row024From000Slice0Cell15

theorem Row024From000Slice1Cell0 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (1 : Fin ((71 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template117
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice1Cell1 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (1 : Fin ((71 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template117
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice1Cell2 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (1 : Fin ((71 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template117
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice1Cell3 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (1 : Fin ((71 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template117
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice1Cell4 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (1 : Fin ((71 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template117
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice1Cell5 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (1 : Fin ((71 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template118
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice1Cell6 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (1 : Fin ((71 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template119
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice1Cell7 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (1 : Fin ((71 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template118
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice1Cell8 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (1 : Fin ((71 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template119
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice1Cell9 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (1 : Fin ((71 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template118
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice1Cell10 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (1 : Fin ((71 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template119
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice1Cell11 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (1 : Fin ((71 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template119
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice1Cell12 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (1 : Fin ((71 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template120
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice1Cell13 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (1 : Fin ((71 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template120
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice1Cell14 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (1 : Fin ((71 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template120
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice1Cell15 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (1 : Fin ((71 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template120
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice1 : ∀ j : Fin (indexSliceWidth 71 (1 : Fin ((71 + 15) / 16))),
    Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice (1 : Fin ((71 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row024From000Slice1Cell0
  · exact Row024From000Slice1Cell1
  · exact Row024From000Slice1Cell2
  · exact Row024From000Slice1Cell3
  · exact Row024From000Slice1Cell4
  · exact Row024From000Slice1Cell5
  · exact Row024From000Slice1Cell6
  · exact Row024From000Slice1Cell7
  · exact Row024From000Slice1Cell8
  · exact Row024From000Slice1Cell9
  · exact Row024From000Slice1Cell10
  · exact Row024From000Slice1Cell11
  · exact Row024From000Slice1Cell12
  · exact Row024From000Slice1Cell13
  · exact Row024From000Slice1Cell14
  · exact Row024From000Slice1Cell15

theorem Row024From000Slice2Cell0 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (2 : Fin ((71 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template120
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice2Cell1 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (2 : Fin ((71 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template121
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice2Cell2 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (2 : Fin ((71 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template121
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice2Cell3 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (2 : Fin ((71 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template121
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice2Cell4 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (2 : Fin ((71 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template121
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice2Cell5 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (2 : Fin ((71 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template121
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice2Cell6 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (2 : Fin ((71 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template122
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice2Cell7 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (2 : Fin ((71 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template122
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice2Cell8 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (2 : Fin ((71 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template122
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice2Cell9 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (2 : Fin ((71 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template122
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice2Cell10 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (2 : Fin ((71 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template122
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice2Cell11 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (2 : Fin ((71 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template122
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice2Cell12 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (2 : Fin ((71 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template123
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice2Cell13 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (2 : Fin ((71 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template123
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice2Cell14 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (2 : Fin ((71 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template123
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice2Cell15 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (2 : Fin ((71 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template123
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice2 : ∀ j : Fin (indexSliceWidth 71 (2 : Fin ((71 + 15) / 16))),
    Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice (2 : Fin ((71 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row024From000Slice2Cell0
  · exact Row024From000Slice2Cell1
  · exact Row024From000Slice2Cell2
  · exact Row024From000Slice2Cell3
  · exact Row024From000Slice2Cell4
  · exact Row024From000Slice2Cell5
  · exact Row024From000Slice2Cell6
  · exact Row024From000Slice2Cell7
  · exact Row024From000Slice2Cell8
  · exact Row024From000Slice2Cell9
  · exact Row024From000Slice2Cell10
  · exact Row024From000Slice2Cell11
  · exact Row024From000Slice2Cell12
  · exact Row024From000Slice2Cell13
  · exact Row024From000Slice2Cell14
  · exact Row024From000Slice2Cell15

theorem Row024From000Slice3Cell0 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (3 : Fin ((71 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template123
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice3Cell1 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (3 : Fin ((71 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template124
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice3Cell2 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (3 : Fin ((71 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template124
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice3Cell3 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (3 : Fin ((71 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template124
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice3Cell4 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (3 : Fin ((71 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template124
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice3Cell5 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (3 : Fin ((71 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template124
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice3Cell6 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (3 : Fin ((71 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template124
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice3Cell7 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (3 : Fin ((71 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template125
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice3Cell8 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (3 : Fin ((71 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template125
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice3Cell9 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (3 : Fin ((71 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template125
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice3Cell10 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (3 : Fin ((71 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template125
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice3Cell11 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (3 : Fin ((71 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template125
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice3Cell12 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (3 : Fin ((71 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template125
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice3Cell13 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (3 : Fin ((71 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template126
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice3Cell14 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (3 : Fin ((71 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template126
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice3Cell15 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (3 : Fin ((71 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template126
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice3 : ∀ j : Fin (indexSliceWidth 71 (3 : Fin ((71 + 15) / 16))),
    Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice (3 : Fin ((71 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row024From000Slice3Cell0
  · exact Row024From000Slice3Cell1
  · exact Row024From000Slice3Cell2
  · exact Row024From000Slice3Cell3
  · exact Row024From000Slice3Cell4
  · exact Row024From000Slice3Cell5
  · exact Row024From000Slice3Cell6
  · exact Row024From000Slice3Cell7
  · exact Row024From000Slice3Cell8
  · exact Row024From000Slice3Cell9
  · exact Row024From000Slice3Cell10
  · exact Row024From000Slice3Cell11
  · exact Row024From000Slice3Cell12
  · exact Row024From000Slice3Cell13
  · exact Row024From000Slice3Cell14
  · exact Row024From000Slice3Cell15

theorem Row024From000Slice4Cell0 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (4 : Fin ((71 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (4 : Fin ((71 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template126
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (4 : Fin ((71 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (4 : Fin ((71 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice4Cell1 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (4 : Fin ((71 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (4 : Fin ((71 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template126
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (4 : Fin ((71 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (4 : Fin ((71 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice4Cell2 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (4 : Fin ((71 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (4 : Fin ((71 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template126
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (4 : Fin ((71 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (4 : Fin ((71 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice4Cell3 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (4 : Fin ((71 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (4 : Fin ((71 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template126
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (4 : Fin ((71 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (4 : Fin ((71 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice4Cell4 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (4 : Fin ((71 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (4 : Fin ((71 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template127
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (4 : Fin ((71 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (4 : Fin ((71 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice4Cell5 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (4 : Fin ((71 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (4 : Fin ((71 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template127
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (4 : Fin ((71 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (4 : Fin ((71 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice4Cell6 : Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice
    (4 : Fin ((71 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 24) (Row024From000Column (indexAfter
    (n := 95) 24 (indexFromSlice (4 : Fin ((71 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template127
      (Row024From000Witnesses[(indexAfter (n := 95) 24 (indexFromSlice (4 : Fin ((71 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row024From000[(indexAfter (n := 95) 24 (indexFromSlice (4 : Fin ((71 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row024From000Slice4 : ∀ j : Fin (indexSliceWidth 71 (4 : Fin ((71 + 15) / 16))),
    Row024From000Claim (indexAfter (n := 95) 24 (indexFromSlice (4 : Fin ((71 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row024From000Slice4Cell0
  · exact Row024From000Slice4Cell1
  · exact Row024From000Slice4Cell2
  · exact Row024From000Slice4Cell3
  · exact Row024From000Slice4Cell4
  · exact Row024From000Slice4Cell5
  · exact Row024From000Slice4Cell6

theorem Row024From000Tail : ∀ j : Fin 71, Row024From000Claim (indexAfter (n := 95) 24 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row024From000Slice0
  · exact Row024From000Slice1
  · exact Row024From000Slice2
  · exact Row024From000Slice3
  · exact Row024From000Slice4

theorem Row024From000Check : ∀ j : Fin 95, 24 ≤ j.val + 0 → Row024From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 24) Row024From000Tail j hupper


theorem Row024From000OK (j : Fin 95) (hupper : 24 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 24).val] = some F ∧
      decodeFlag root block.flags[(Row024From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row024From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row024From000Check j hupper)



/-- The pattern keys and flag relabelings for row 025 starting at column 000. -/
noncomputable def Row025From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v03796 v04752;v00798;v03807 v04771;v03801 v04758;v04761 v07137;v0477\
    9 v07144;v04754 v07130;v04773 v07150;v04760 v07104;v03981 v05235;v03968 v05214;v03993 v05249;v\
    03987 v05242;v03974 v05221;v05230 v07505;v05258 v07517;v05216 v07498;v05251 v07523;v05244 v075\
    11;v05223 v07480;v00773;v03905 v05422;v00754;v03898 v05410;v00791;v03911 v05443;v03917 v05429;\
    v05418 v07572;v05437 v07583;v05411 v07565;v05444 v07589;v05430 v07578;v04499 v06222;v04493 v06\
    208;v04504 v06250;v04504 v06229;v04510 v06236;v06216 v07830;v06244 v07796;v06209 v07823;v0625\
    1 v07836;v06230 v07731;v06237 v07763;v04081 v05554;v04069 v05540;v04087 v05575;v04075 v05498;v\
    04093 v05561;v05548 v07656;v05569 v07667;v05541 v07649;v05576 v07673;v05499 v07632;v05562 v076\
    62;v04573 v06474;v04561 v06460;v04585 v06502;v04579 v06481;v04567 v06411;v04591 v06488;v06468 \
    v08030;v06496 v07996;v06461 v08023;v06503 v08036;v06482 v07931;v06412 v07893;v06489 v07963;v00\
    768;v00750;v00787"

/-- The serialization and relabeling witnesses for row 025 from column 000. -/
noncomputable def Row025From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;v03796/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6\
    e.MaskMoves.Part0000.maskMove93 v04752/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0002.maskMove363;v00798/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0000.maskMove9;v03807/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove93 v04771/EN.Certificate.ReplayGluingRows.Bl\
    ock324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove363;v03801/EN.Certificate.ReplayGluin\
    gRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove93 v04758/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove364;v04761/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove94 v07137/EN.C\
    ertificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove365;v04\
    779/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMov\
    e95 v07144/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.\
    maskMove365;v04754/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0000.maskMove95 v07130/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mask\
    Moves.Part0002.maskMove366;v04773/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806\
    c6e.MaskMoves.Part0000.maskMove95 v07150/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0002.maskMove366;v04760/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0000.maskMove95 v07104/EN.Certificate.ReplayGluingRows.Block3\
    24.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove366;v03981/EN.Certificate.ReplayGluingRow\
    s.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove98 v05235/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove372;v03968/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove99 v05214/EN.Certi\
    ficate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove372;v03993/\
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove99 \
    v05249/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.mask\
    Move372;v03987/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    000.maskMove99 v05242/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMove\
    s.Part0002.maskMove372;v03974/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.\
    MaskMoves.Part0000.maskMove99 v05221/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0002.maskMove372;v05230/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0000.maskMove102 v07505/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove374;v05258/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove102 v07517/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove374;v05216/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove102 v07498/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove376;v05251/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove102 \
    v07523/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.mask\
    Move376;v05244/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    000.maskMove102 v07511/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0002.maskMove376;v05223/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0000.maskMove102 v07480/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0002.maskMove376;v00773/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0000.maskMove8;v03905/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove137 v05422/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove426;v00754/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove9;v03898/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove138 v05410/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove426;v00791/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove9;v039\
    11/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove\
    138 v05443/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.\
    maskMove426;v03917/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0001.maskMove138 v05429/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0003.maskMove426;v05418/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0001.maskMove142 v07572/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0003.maskMove431;v05437/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0001.maskMove142 v07583/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove431;v05411/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove142 v07565/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove433;v05444/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove142 v07589/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove433;v0\
    5430/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMo\
    ve142 v07578/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    3.maskMove433;v04499/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0001.maskMove154 v06222/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0003.maskMove445;v04493/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0001.maskMove156 v06208/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0003.maskMove445;v04504/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove156 v06250/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove445;v04504/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove157 v06229/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove445;v04510/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove156 v06236/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove445;\
    v06216/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.mask\
    Move165 v07830/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    003.maskMove450;v06244/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0001.maskMove165 v07796/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0003.maskMove450;v06209/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0001.maskMove165 v07823/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0003.maskMove451;v06251/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove165 v07836/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove451;v06230/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove165 v07731/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove451;v06237/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove165 v07763\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove45\
    1;v04081/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.ma\
    skMove200 v05554/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0003.maskMove494;v04069/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0001.maskMove202 v05540/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0003.maskMove494;v04087/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0001.maskMove202 v05575/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0003.maskMove494;v04075/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove202 v05498/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove494;v04093/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove202 v05561/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove494;v05548/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove208 v076\
    56/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove\
    497;v05569/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.\
    maskMove208 v07667/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0003.maskMove497;v05541/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0001.maskMove208 v07649/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0003.maskMove499;v05576/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0001.maskMove208 v07673/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0003.maskMove499;v05499/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove208 v07632/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove499;v05562/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove208 v07662/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove499;v04573/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove216 v0\
    6474/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMo\
    ve513;v04561/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    1.maskMove218 v06460/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0004.maskMove513;v04585/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0001.maskMove218 v06502/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0004.maskMove513;v04579/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0001.maskMove218 v06481/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove513;v04567/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove218 v06411/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove513;v04591/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove218 v06488/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove513;v06468/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove224 \
    v08030/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.mask\
    Move516;v06496/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    001.maskMove224 v07996/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0004.maskMove516;v06461/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0001.maskMove224 v08023/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0004.maskMove517;v06503/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0001.maskMove224 v08036/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove517;v06482/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove224 v07931/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove517;v06412/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove224 v07893/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove517;v06489\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove22\
    4 v07963/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.ma\
    skMove517;v00768/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0000.maskMove8;v00750/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0000.maskMove9;v00787/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0000.maskMove9"

/-- The block column at an offset from column 000 in row 025. -/
noncomputable def Row025From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 025 from column 000. -/
abbrev Row025From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 25) (Row025From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row025From000Witnesses[j.val]?.getD []) (Row025From000[j.val]?.getD ([], [])).1 = true

theorem Row025From000Slice0Cell0 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (0 : Fin ((70 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template128
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice0Cell1 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (0 : Fin ((70 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template129
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice0Cell2 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (0 : Fin ((70 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template128
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice0Cell3 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (0 : Fin ((70 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template128
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice0Cell4 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (0 : Fin ((70 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template130
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice0Cell5 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (0 : Fin ((70 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template130
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice0Cell6 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (0 : Fin ((70 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template130
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice0Cell7 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (0 : Fin ((70 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template130
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice0Cell8 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (0 : Fin ((70 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template130
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice0Cell9 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (0 : Fin ((70 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template131
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice0Cell10 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (0 : Fin ((70 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template131
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice0Cell11 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (0 : Fin ((70 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template131
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice0Cell12 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (0 : Fin ((70 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template131
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice0Cell13 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (0 : Fin ((70 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template131
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice0Cell14 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (0 : Fin ((70 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template132
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice0Cell15 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (0 : Fin ((70 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template132
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice0 : ∀ j : Fin (indexSliceWidth 70 (0 : Fin ((70 + 15) / 16))),
    Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice (0 : Fin ((70 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row025From000Slice0Cell0
  · exact Row025From000Slice0Cell1
  · exact Row025From000Slice0Cell2
  · exact Row025From000Slice0Cell3
  · exact Row025From000Slice0Cell4
  · exact Row025From000Slice0Cell5
  · exact Row025From000Slice0Cell6
  · exact Row025From000Slice0Cell7
  · exact Row025From000Slice0Cell8
  · exact Row025From000Slice0Cell9
  · exact Row025From000Slice0Cell10
  · exact Row025From000Slice0Cell11
  · exact Row025From000Slice0Cell12
  · exact Row025From000Slice0Cell13
  · exact Row025From000Slice0Cell14
  · exact Row025From000Slice0Cell15

theorem Row025From000Slice1Cell0 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (1 : Fin ((70 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template132
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice1Cell1 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (1 : Fin ((70 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template132
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice1Cell2 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (1 : Fin ((70 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template132
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice1Cell3 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (1 : Fin ((70 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template132
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice1Cell4 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (1 : Fin ((70 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template133
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice1Cell5 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (1 : Fin ((70 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template134
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice1Cell6 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (1 : Fin ((70 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template133
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice1Cell7 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (1 : Fin ((70 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template134
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice1Cell8 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (1 : Fin ((70 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template133
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice1Cell9 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (1 : Fin ((70 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template134
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice1Cell10 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (1 : Fin ((70 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template134
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice1Cell11 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (1 : Fin ((70 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template135
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice1Cell12 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (1 : Fin ((70 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template135
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice1Cell13 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (1 : Fin ((70 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template135
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice1Cell14 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (1 : Fin ((70 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template135
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice1Cell15 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (1 : Fin ((70 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template135
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice1 : ∀ j : Fin (indexSliceWidth 70 (1 : Fin ((70 + 15) / 16))),
    Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice (1 : Fin ((70 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row025From000Slice1Cell0
  · exact Row025From000Slice1Cell1
  · exact Row025From000Slice1Cell2
  · exact Row025From000Slice1Cell3
  · exact Row025From000Slice1Cell4
  · exact Row025From000Slice1Cell5
  · exact Row025From000Slice1Cell6
  · exact Row025From000Slice1Cell7
  · exact Row025From000Slice1Cell8
  · exact Row025From000Slice1Cell9
  · exact Row025From000Slice1Cell10
  · exact Row025From000Slice1Cell11
  · exact Row025From000Slice1Cell12
  · exact Row025From000Slice1Cell13
  · exact Row025From000Slice1Cell14
  · exact Row025From000Slice1Cell15

theorem Row025From000Slice2Cell0 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (2 : Fin ((70 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template136
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice2Cell1 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (2 : Fin ((70 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template136
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice2Cell2 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (2 : Fin ((70 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template136
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice2Cell3 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (2 : Fin ((70 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template136
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice2Cell4 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (2 : Fin ((70 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template136
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice2Cell5 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (2 : Fin ((70 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template137
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice2Cell6 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (2 : Fin ((70 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template137
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice2Cell7 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (2 : Fin ((70 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template137
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice2Cell8 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (2 : Fin ((70 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template137
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice2Cell9 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (2 : Fin ((70 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template137
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice2Cell10 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (2 : Fin ((70 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template137
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice2Cell11 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (2 : Fin ((70 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template138
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice2Cell12 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (2 : Fin ((70 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template138
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice2Cell13 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (2 : Fin ((70 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template138
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice2Cell14 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (2 : Fin ((70 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template138
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice2Cell15 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (2 : Fin ((70 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template138
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice2 : ∀ j : Fin (indexSliceWidth 70 (2 : Fin ((70 + 15) / 16))),
    Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice (2 : Fin ((70 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row025From000Slice2Cell0
  · exact Row025From000Slice2Cell1
  · exact Row025From000Slice2Cell2
  · exact Row025From000Slice2Cell3
  · exact Row025From000Slice2Cell4
  · exact Row025From000Slice2Cell5
  · exact Row025From000Slice2Cell6
  · exact Row025From000Slice2Cell7
  · exact Row025From000Slice2Cell8
  · exact Row025From000Slice2Cell9
  · exact Row025From000Slice2Cell10
  · exact Row025From000Slice2Cell11
  · exact Row025From000Slice2Cell12
  · exact Row025From000Slice2Cell13
  · exact Row025From000Slice2Cell14
  · exact Row025From000Slice2Cell15

theorem Row025From000Slice3Cell0 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (3 : Fin ((70 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template139
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice3Cell1 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (3 : Fin ((70 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template139
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice3Cell2 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (3 : Fin ((70 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template139
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice3Cell3 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (3 : Fin ((70 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template139
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice3Cell4 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (3 : Fin ((70 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template139
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice3Cell5 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (3 : Fin ((70 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template139
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice3Cell6 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (3 : Fin ((70 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template140
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice3Cell7 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (3 : Fin ((70 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template140
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice3Cell8 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (3 : Fin ((70 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template140
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice3Cell9 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (3 : Fin ((70 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template140
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice3Cell10 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (3 : Fin ((70 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template140
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice3Cell11 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (3 : Fin ((70 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template140
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice3Cell12 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (3 : Fin ((70 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template141
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice3Cell13 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (3 : Fin ((70 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template141
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice3Cell14 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (3 : Fin ((70 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template141
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice3Cell15 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (3 : Fin ((70 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template141
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice3 : ∀ j : Fin (indexSliceWidth 70 (3 : Fin ((70 + 15) / 16))),
    Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice (3 : Fin ((70 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row025From000Slice3Cell0
  · exact Row025From000Slice3Cell1
  · exact Row025From000Slice3Cell2
  · exact Row025From000Slice3Cell3
  · exact Row025From000Slice3Cell4
  · exact Row025From000Slice3Cell5
  · exact Row025From000Slice3Cell6
  · exact Row025From000Slice3Cell7
  · exact Row025From000Slice3Cell8
  · exact Row025From000Slice3Cell9
  · exact Row025From000Slice3Cell10
  · exact Row025From000Slice3Cell11
  · exact Row025From000Slice3Cell12
  · exact Row025From000Slice3Cell13
  · exact Row025From000Slice3Cell14
  · exact Row025From000Slice3Cell15

theorem Row025From000Slice4Cell0 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (4 : Fin ((70 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (4 : Fin ((70 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template141
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (4 : Fin ((70 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (4 : Fin ((70 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice4Cell1 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (4 : Fin ((70 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (4 : Fin ((70 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template141
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (4 : Fin ((70 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (4 : Fin ((70 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice4Cell2 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (4 : Fin ((70 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (4 : Fin ((70 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template141
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (4 : Fin ((70 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (4 : Fin ((70 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice4Cell3 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (4 : Fin ((70 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (4 : Fin ((70 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template142
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (4 : Fin ((70 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (4 : Fin ((70 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice4Cell4 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (4 : Fin ((70 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (4 : Fin ((70 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template142
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (4 : Fin ((70 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (4 : Fin ((70 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice4Cell5 : Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice
    (4 : Fin ((70 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 25) (Row025From000Column (indexAfter
    (n := 95) 25 (indexFromSlice (4 : Fin ((70 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template142
      (Row025From000Witnesses[(indexAfter (n := 95) 25 (indexFromSlice (4 : Fin ((70 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row025From000[(indexAfter (n := 95) 25 (indexFromSlice (4 : Fin ((70 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row025From000Slice4 : ∀ j : Fin (indexSliceWidth 70 (4 : Fin ((70 + 15) / 16))),
    Row025From000Claim (indexAfter (n := 95) 25 (indexFromSlice (4 : Fin ((70 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row025From000Slice4Cell0
  · exact Row025From000Slice4Cell1
  · exact Row025From000Slice4Cell2
  · exact Row025From000Slice4Cell3
  · exact Row025From000Slice4Cell4
  · exact Row025From000Slice4Cell5

theorem Row025From000Tail : ∀ j : Fin 70, Row025From000Claim (indexAfter (n := 95) 25 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row025From000Slice0
  · exact Row025From000Slice1
  · exact Row025From000Slice2
  · exact Row025From000Slice3
  · exact Row025From000Slice4

theorem Row025From000Check : ∀ j : Fin 95, 25 ≤ j.val + 0 → Row025From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 25) Row025From000Tail j hupper


theorem Row025From000OK (j : Fin 95) (hupper : 25 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 25).val] = some F ∧
      decodeFlag root block.flags[(Row025From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row025From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row025From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows024From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 026 starting at column 000. -/
noncomputable def Row026From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v00233;v00872;v00855;v01930;v01947;v01857;v01910;v01929;v01268;v0115\
    3;v01250;v01195;v01233;v02193;v02189;v02077;v02157;v02073;v02173;v00260;v01064;v00194;v01048;v\
    00229;v01009;v01030;v02549;v02547;v02532;v02522;v02534;v01933;v01880;v01970;v01987;v02007;v027\
    59;v02683;v02649;v02725;v02594;v02744;v01404;v01346;v01425;v01367;v01442;v02767;v02762;v02712;\
    v02780;v02615;v02707;v02197;v02123;v02255;v02234;v02144;v02272;v03082;v02987;v03042;v03063;v02\
    890;v02914;v03011;v00259;v00193;v00228"

/-- The serialization and relabeling witnesses for row 026 from column 000. -/
noncomputable def Row026From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;v00233/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe\
      0806c6e.MaskMoves.Part0000.maskMove0;v00872/EN.Certificate.ReplayGluingRows.Block324.Sha\
      redRowsc2abe0806c6e.MaskMoves.Part0000.maskMove9;v00855/EN.Certificate.ReplayGluingRows.\
      Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove9;v01930/EN.Certificate.Repla\
      yGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove10;v01947/EN.Cert\
      ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove11;v\
      01857/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000\
      .maskMove11;v01910/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
      oves.Part0000.maskMove11;v01929/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe\
      0806c6e.MaskMoves.Part0000.maskMove11;v01268/EN.Certificate.ReplayGluingRows.Block324.Sh\
      aredRowsc2abe0806c6e.MaskMoves.Part0000.maskMove12;v01153/EN.Certificate.ReplayGluingRow\
      s.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove12;v01250/EN.Certificate.Re\
      playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove12;v01195/EN.C\
      ertificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove1\
      2;v01233/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
      000.maskMove13;v02193/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Ma\
      skMoves.Part0000.maskMove14;v02189/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
      abe0806c6e.MaskMoves.Part0000.maskMove15;v02077/EN.Certificate.ReplayGluingRows.Block324\
      .SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove14;v02157/EN.Certificate.ReplayGluing\
      Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove15;v02073/EN.Certificate\
      .ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove15;v02173/E\
      N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMo\
      ve15;v00260/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Pa\
      rt0000.maskMove0;v01064/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.\
      MaskMoves.Part0000.maskMove16;v00194/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
      c2abe0806c6e.MaskMoves.Part0000.maskMove0;v01048/EN.Certificate.ReplayGluingRows.Block32\
      4.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove16;v00229/EN.Certificate.ReplayGluin\
      gRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove0;v01009/EN.Certificate\
      .ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove16;v01030/E\
      N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMo\
      ve16;v02549/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Pa\
      rt0000.maskMove21;v02547/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
      .MaskMoves.Part0000.maskMove20;v02532/EN.Certificate.ReplayGluingRows.Block324.SharedRow\
      sc2abe0806c6e.MaskMoves.Part0000.maskMove22;v02522/EN.Certificate.ReplayGluingRows.Block\
      324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove20;v02534/EN.Certificate.ReplayGlu\
      ingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove21;v01933/EN.Certific\
      ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove28;v0188\
      0/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.mas\
      kMove28;v01970/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
      .Part0000.maskMove28;v01987/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806\
      c6e.MaskMoves.Part0000.maskMove28;v02007/EN.Certificate.ReplayGluingRows.Block324.Shared\
      Rowsc2abe0806c6e.MaskMoves.Part0000.maskMove28;v02759/EN.Certificate.ReplayGluingRows.Bl\
      ock324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove30;v02683/EN.Certificate.Replay\
      GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove31;v02649/EN.Certi\
      ficate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove30;v0\
      2725/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.\
      maskMove30;v02594/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMo\
      ves.Part0000.maskMove30;v02744/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
      806c6e.MaskMoves.Part0000.maskMove30;v01404/EN.Certificate.ReplayGluingRows.Block324.Sha\
      redRowsc2abe0806c6e.MaskMoves.Part0000.maskMove32;v01346/EN.Certificate.ReplayGluingRows\
      .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove32;v01425/EN.Certificate.Rep\
      layGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove32;v01367/EN.Ce\
      rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove33\
      \x3bv01442/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
      t0000.maskMove32;v02767/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.\
      MaskMoves.Part0000.maskMove35;v02762/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
      c2abe0806c6e.MaskMoves.Part0000.maskMove34;v02712/EN.Certificate.ReplayGluingRows.Block3\
      24.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove35;v02780/EN.Certificate.ReplayGlui\
      ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove34;v02615/EN.Certifica\
      te.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove34;v02707\
      /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.mask\
      Move34;v02197/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.\
      Part0000.maskMove36;v02123/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
      6e.MaskMoves.Part0000.maskMove36;v02255/EN.Certificate.ReplayGluingRows.Block324.SharedR\
      owsc2abe0806c6e.MaskMoves.Part0000.maskMove36;v02234/EN.Certificate.ReplayGluingRows.Blo\
      ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove36;v02144/EN.Certificate.ReplayG\
      luingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove37;v02272/EN.Certif\
      icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove36;v03\
      082/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.m\
      askMove38;v02987/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
      es.Part0000.maskMove38;v03042/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe08\
      06c6e.MaskMoves.Part0000.maskMove38;v03063/EN.Certificate.ReplayGluingRows.Block324.Shar\
      edRowsc2abe0806c6e.MaskMoves.Part0000.maskMove38;v02890/EN.Certificate.ReplayGluingRows.\
      Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove38;v02914/EN.Certificate.Repl\
      ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove39;v03011/EN.Cer\
      tificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove39;\
      v00259/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
      0.maskMove0;v00193/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
      oves.Part0000.maskMove0;v00228/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
      806c6e.MaskMoves.Part0000.maskMove0"

/-- The block column at an offset from column 000 in row 026. -/
noncomputable def Row026From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 026 from column 000. -/
abbrev Row026From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 26) (Row026From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row026From000Witnesses[j.val]?.getD []) (Row026From000[j.val]?.getD ([], [])).1 = true

theorem Row026From000Slice0Cell0 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (0 : Fin ((69 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template113
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice0Cell1 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (0 : Fin ((69 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template114
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice0Cell2 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (0 : Fin ((69 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template114
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice0Cell3 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (0 : Fin ((69 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template115
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice0Cell4 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (0 : Fin ((69 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template115
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice0Cell5 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (0 : Fin ((69 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template115
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice0Cell6 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (0 : Fin ((69 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template115
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice0Cell7 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (0 : Fin ((69 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template115
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice0Cell8 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (0 : Fin ((69 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template116
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice0Cell9 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (0 : Fin ((69 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template116
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice0Cell10 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (0 : Fin ((69 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template116
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice0Cell11 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (0 : Fin ((69 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template116
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice0Cell12 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (0 : Fin ((69 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template116
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice0Cell13 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (0 : Fin ((69 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template117
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice0Cell14 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (0 : Fin ((69 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template117
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice0Cell15 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (0 : Fin ((69 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template117
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice0 : ∀ j : Fin (indexSliceWidth 69 (0 : Fin ((69 + 15) / 16))),
    Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice (0 : Fin ((69 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row026From000Slice0Cell0
  · exact Row026From000Slice0Cell1
  · exact Row026From000Slice0Cell2
  · exact Row026From000Slice0Cell3
  · exact Row026From000Slice0Cell4
  · exact Row026From000Slice0Cell5
  · exact Row026From000Slice0Cell6
  · exact Row026From000Slice0Cell7
  · exact Row026From000Slice0Cell8
  · exact Row026From000Slice0Cell9
  · exact Row026From000Slice0Cell10
  · exact Row026From000Slice0Cell11
  · exact Row026From000Slice0Cell12
  · exact Row026From000Slice0Cell13
  · exact Row026From000Slice0Cell14
  · exact Row026From000Slice0Cell15

theorem Row026From000Slice1Cell0 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (1 : Fin ((69 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template117
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice1Cell1 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (1 : Fin ((69 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template117
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice1Cell2 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (1 : Fin ((69 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template117
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice1Cell3 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (1 : Fin ((69 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template118
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice1Cell4 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (1 : Fin ((69 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template119
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice1Cell5 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (1 : Fin ((69 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template118
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice1Cell6 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (1 : Fin ((69 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template119
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice1Cell7 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (1 : Fin ((69 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template118
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice1Cell8 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (1 : Fin ((69 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template119
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice1Cell9 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (1 : Fin ((69 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template119
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice1Cell10 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (1 : Fin ((69 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template120
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice1Cell11 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (1 : Fin ((69 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template120
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice1Cell12 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (1 : Fin ((69 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template120
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice1Cell13 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (1 : Fin ((69 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template120
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice1Cell14 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (1 : Fin ((69 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template120
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice1Cell15 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (1 : Fin ((69 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template121
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice1 : ∀ j : Fin (indexSliceWidth 69 (1 : Fin ((69 + 15) / 16))),
    Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice (1 : Fin ((69 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row026From000Slice1Cell0
  · exact Row026From000Slice1Cell1
  · exact Row026From000Slice1Cell2
  · exact Row026From000Slice1Cell3
  · exact Row026From000Slice1Cell4
  · exact Row026From000Slice1Cell5
  · exact Row026From000Slice1Cell6
  · exact Row026From000Slice1Cell7
  · exact Row026From000Slice1Cell8
  · exact Row026From000Slice1Cell9
  · exact Row026From000Slice1Cell10
  · exact Row026From000Slice1Cell11
  · exact Row026From000Slice1Cell12
  · exact Row026From000Slice1Cell13
  · exact Row026From000Slice1Cell14
  · exact Row026From000Slice1Cell15

theorem Row026From000Slice2Cell0 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (2 : Fin ((69 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template121
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice2Cell1 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (2 : Fin ((69 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template121
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice2Cell2 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (2 : Fin ((69 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template121
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice2Cell3 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (2 : Fin ((69 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template121
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice2Cell4 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (2 : Fin ((69 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template122
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice2Cell5 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (2 : Fin ((69 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template122
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice2Cell6 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (2 : Fin ((69 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template122
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice2Cell7 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (2 : Fin ((69 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template122
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice2Cell8 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (2 : Fin ((69 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template122
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice2Cell9 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (2 : Fin ((69 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template122
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice2Cell10 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (2 : Fin ((69 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template123
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice2Cell11 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (2 : Fin ((69 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template123
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice2Cell12 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (2 : Fin ((69 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template123
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice2Cell13 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (2 : Fin ((69 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template123
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice2Cell14 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (2 : Fin ((69 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template123
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice2Cell15 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (2 : Fin ((69 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template124
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice2 : ∀ j : Fin (indexSliceWidth 69 (2 : Fin ((69 + 15) / 16))),
    Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice (2 : Fin ((69 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row026From000Slice2Cell0
  · exact Row026From000Slice2Cell1
  · exact Row026From000Slice2Cell2
  · exact Row026From000Slice2Cell3
  · exact Row026From000Slice2Cell4
  · exact Row026From000Slice2Cell5
  · exact Row026From000Slice2Cell6
  · exact Row026From000Slice2Cell7
  · exact Row026From000Slice2Cell8
  · exact Row026From000Slice2Cell9
  · exact Row026From000Slice2Cell10
  · exact Row026From000Slice2Cell11
  · exact Row026From000Slice2Cell12
  · exact Row026From000Slice2Cell13
  · exact Row026From000Slice2Cell14
  · exact Row026From000Slice2Cell15

theorem Row026From000Slice3Cell0 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (3 : Fin ((69 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template124
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice3Cell1 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (3 : Fin ((69 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template124
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice3Cell2 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (3 : Fin ((69 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template124
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice3Cell3 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (3 : Fin ((69 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template124
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice3Cell4 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (3 : Fin ((69 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template124
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice3Cell5 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (3 : Fin ((69 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template125
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice3Cell6 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (3 : Fin ((69 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template125
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice3Cell7 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (3 : Fin ((69 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template125
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice3Cell8 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (3 : Fin ((69 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template125
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice3Cell9 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (3 : Fin ((69 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template125
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice3Cell10 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (3 : Fin ((69 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template125
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice3Cell11 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (3 : Fin ((69 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template126
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice3Cell12 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (3 : Fin ((69 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template126
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice3Cell13 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (3 : Fin ((69 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template126
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice3Cell14 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (3 : Fin ((69 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template126
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice3Cell15 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (3 : Fin ((69 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template126
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice3 : ∀ j : Fin (indexSliceWidth 69 (3 : Fin ((69 + 15) / 16))),
    Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice (3 : Fin ((69 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row026From000Slice3Cell0
  · exact Row026From000Slice3Cell1
  · exact Row026From000Slice3Cell2
  · exact Row026From000Slice3Cell3
  · exact Row026From000Slice3Cell4
  · exact Row026From000Slice3Cell5
  · exact Row026From000Slice3Cell6
  · exact Row026From000Slice3Cell7
  · exact Row026From000Slice3Cell8
  · exact Row026From000Slice3Cell9
  · exact Row026From000Slice3Cell10
  · exact Row026From000Slice3Cell11
  · exact Row026From000Slice3Cell12
  · exact Row026From000Slice3Cell13
  · exact Row026From000Slice3Cell14
  · exact Row026From000Slice3Cell15

theorem Row026From000Slice4Cell0 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (4 : Fin ((69 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (4 : Fin ((69 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template126
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (4 : Fin ((69 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (4 : Fin ((69 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice4Cell1 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (4 : Fin ((69 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (4 : Fin ((69 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template126
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (4 : Fin ((69 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (4 : Fin ((69 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice4Cell2 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (4 : Fin ((69 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (4 : Fin ((69 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template127
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (4 : Fin ((69 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (4 : Fin ((69 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice4Cell3 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (4 : Fin ((69 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (4 : Fin ((69 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template127
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (4 : Fin ((69 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (4 : Fin ((69 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice4Cell4 : Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice
    (4 : Fin ((69 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 26) (Row026From000Column (indexAfter
    (n := 95) 26 (indexFromSlice (4 : Fin ((69 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0003.template127
      (Row026From000Witnesses[(indexAfter (n := 95) 26 (indexFromSlice (4 : Fin ((69 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row026From000[(indexAfter (n := 95) 26 (indexFromSlice (4 : Fin ((69 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row026From000Slice4 : ∀ j : Fin (indexSliceWidth 69 (4 : Fin ((69 + 15) / 16))),
    Row026From000Claim (indexAfter (n := 95) 26 (indexFromSlice (4 : Fin ((69 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row026From000Slice4Cell0
  · exact Row026From000Slice4Cell1
  · exact Row026From000Slice4Cell2
  · exact Row026From000Slice4Cell3
  · exact Row026From000Slice4Cell4

theorem Row026From000Tail : ∀ j : Fin 69, Row026From000Claim (indexAfter (n := 95) 26 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row026From000Slice0
  · exact Row026From000Slice1
  · exact Row026From000Slice2
  · exact Row026From000Slice3
  · exact Row026From000Slice4

theorem Row026From000Check : ∀ j : Fin 95, 26 ≤ j.val + 0 → Row026From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 26) Row026From000Tail j hupper


theorem Row026From000OK (j : Fin 95) (hupper : 26 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 26).val] = some F ∧
      decodeFlag root block.flags[(Row026From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row026From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row026From000Check j hupper)



/-- The pattern keys and flag relabelings for row 027 starting at column 000. -/
noncomputable def Row027From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v03830 v04835;v03824 v04803;v04806 v07184;v04843 v07204;v0477\
      3 v07150;v04837 v07210;v04805 v07124;v04045 v05354;v03993 v05249;v04063 v05389;v04057 v0\
      5375;v04018 v05291;v05328 v07554;v05398 v07554;v05251 v07523;v05391 v07560;v05377 v07523\
      \x3bv05293 v07493;v00847;v03937 v05460;v00791;v03911 v05443;v00865;v03950 v05479;v03956 \
      v05472;v05438 v07618;v05487 v07618;v05444 v07589;v05481 v07624;v05474 v07589;v04527 v063\
      27;v04504 v06250;v04539 v06397;v04545 v06355;v04550 v06376;v06293 v07856;v06391 v07817;v\
      06251 v07836;v06398 v07862;v06356 v07744;v06377 v07776;v04111 v05638;v04087 v05575;v0411\
      7 v05680;v04093 v05533;v04123 v05659;v05611 v07702;v05674 v07702;v05576 v07673;v05681 v0\
      7708;v05534 v07645;v05660 v07673;v04615 v06579;v04585 v06502;v04632 v06649;v04626 v06607\
      \x3bv04591 v06453;v04638 v06628;v06545 v08056;v06643 v08017;v06503 v08036;v06650 v08062;\
      v06608 v07944;v06454 v07906;v06629 v07976;v00842;v00787;v00861"

/-- The serialization and relabeling witnesses for row 027 from column 000. -/
noncomputable def Row027From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;v03830/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806\
    c6e.MaskMoves.Part0000.maskMove93 v04835/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0002.maskMove363;v03824/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0000.maskMove93 v04803/EN.Certificate.ReplayGluingRows.Block3\
    24.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove364;v04806/EN.Certificate.ReplayGluingRow\
    s.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove94 v07184/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove365;v04843/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove95 v07204/EN.Certi\
    ficate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove365;v04773/\
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove95 \
    v07150/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.mask\
    Move366;v04837/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    000.maskMove95 v07210/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMove\
    s.Part0002.maskMove366;v04805/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.\
    MaskMoves.Part0000.maskMove95 v07124/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0002.maskMove366;v04045/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0000.maskMove98 v05354/EN.Certificate.ReplayGluingRows.Block324.S\
    haredRowsc2abe0806c6e.MaskMoves.Part0002.maskMove372;v03993/EN.Certificate.ReplayGluingRows.Bl\
    ock324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove99 v05249/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove372;v04063/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove99 v05389/EN.Certifica\
    te.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove372;v04057/EN.C\
    ertificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove99 v053\
    75/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove\
    372;v04018/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.\
    maskMove99 v05291/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Pa\
    rt0002.maskMove372;v05328/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mask\
    Moves.Part0000.maskMove102 v07554/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806\
    c6e.MaskMoves.Part0002.maskMove374;v05398/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc\
    2abe0806c6e.MaskMoves.Part0000.maskMove102 v07554/EN.Certificate.ReplayGluingRows.Block324.Sha\
    redRowsc2abe0806c6e.MaskMoves.Part0002.maskMove375;v05251/EN.Certificate.ReplayGluingRows.Bloc\
    k324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove102 v07523/EN.Certificate.ReplayGluingR\
    ows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove376;v05391/EN.Certificate.Repla\
    yGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove102 v07560/EN.Certifica\
    te.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove376;v05377/EN.C\
    ertificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove102 v07\
    523/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMov\
    e377;v05293/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000\
    .maskMove102 v07493/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.\
    Part0002.maskMove376;v00847/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Ma\
    skMoves.Part0000.maskMove8;v03937/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806\
    c6e.MaskMoves.Part0001.maskMove137 v05460/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc\
    2abe0806c6e.MaskMoves.Part0003.maskMove427;v00791/EN.Certificate.ReplayGluingRows.Block324.Sha\
    redRowsc2abe0806c6e.MaskMoves.Part0000.maskMove9;v03911/EN.Certificate.ReplayGluingRows.Block3\
    24.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove138 v05443/EN.Certificate.ReplayGluingRow\
    s.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove426;v00865/EN.Certificate.ReplayG\
    luingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove9;v03950/EN.Certificate.R\
    eplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove138 v05479/EN.Certi\
    ficate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove427;v03956/\
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove13\
    8 v05472/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.ma\
    skMove427;v05438/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0001.maskMove141 v07618/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0003.maskMove431;v05487/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0001.maskMove142 v07618/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0003.maskMove430;v05444/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0001.maskMove142 v07589/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove433;v05481/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove141 v07624/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove433;v05474/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove141 v07589/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove432;v045\
    27/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove\
    154 v06327/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.\
    maskMove445;v04504/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0001.maskMove156 v06250/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0003.maskMove445;v04539/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0001.maskMove156 v06397/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0003.maskMove445;v04545/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0001.maskMove156 v06355/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove445;v04550/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove156 v06376/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove445;v06293/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove165 v07856/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove450;v0\
    6391/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMo\
    ve165 v07817/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    3.maskMove450;v06251/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0001.maskMove165 v07836/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0003.maskMove451;v06398/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0001.maskMove165 v07862/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0003.maskMove451;v06356/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove165 v07744/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove451;v06377/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove165 v07776/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove451;v04111/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove200 v05638/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove494;\
    v04087/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.mask\
    Move202 v05575/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    003.maskMove494;v04117/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0001.maskMove202 v05680/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0003.maskMove494;v04093/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0001.maskMove203 v05533/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0003.maskMove494;v04123/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove202 v05659/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove494;v05611/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove208 v07702/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove497;v05674/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove208 v07702\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove49\
    6;v05576/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.ma\
    skMove208 v07673/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0003.maskMove499;v05681/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0001.maskMove208 v07708/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0003.maskMove499;v05534/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0001.maskMove208 v07645/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0003.maskMove499;v05660/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove208 v07673/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove498;v04615/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove216 v06579/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove513;v04585/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove218 v065\
    02/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove\
    513;v04632/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.\
    maskMove218 v06649/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0004.maskMove513;v04626/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0001.maskMove218 v06607/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0004.maskMove513;v04591/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0001.maskMove219 v06453/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0004.maskMove513;v04638/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove218 v06628/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove513;v06545/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove224 v08056/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove516;v06643/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove224 v0\
    8017/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMo\
    ve516;v06503/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    1.maskMove224 v08036/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0004.maskMove517;v06650/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0001.maskMove224 v08062/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0004.maskMove517;v06608/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0001.maskMove224 v07944/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove517;v06454/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove224 v07906/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove517;v06629/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove224 v07976/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove517;v00842/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove8;v0\
    0787/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMo\
    ve9;v00861/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.\
    maskMove9"

/-- The block column at an offset from column 000 in row 027. -/
noncomputable def Row027From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 027 from column 000. -/
abbrev Row027From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 27) (Row027From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row027From000Witnesses[j.val]?.getD []) (Row027From000[j.val]?.getD ([], [])).1 = true

theorem Row027From000Slice0Cell0 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (0 : Fin ((68 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template128
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice0Cell1 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (0 : Fin ((68 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template128
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice0Cell2 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (0 : Fin ((68 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template130
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice0Cell3 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (0 : Fin ((68 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template130
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice0Cell4 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (0 : Fin ((68 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template130
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice0Cell5 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (0 : Fin ((68 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template130
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice0Cell6 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (0 : Fin ((68 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template130
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice0Cell7 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (0 : Fin ((68 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template131
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice0Cell8 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (0 : Fin ((68 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template131
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice0Cell9 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (0 : Fin ((68 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template131
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice0Cell10 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (0 : Fin ((68 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template131
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice0Cell11 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (0 : Fin ((68 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template131
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice0Cell12 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (0 : Fin ((68 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template132
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice0Cell13 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (0 : Fin ((68 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template132
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice0Cell14 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (0 : Fin ((68 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template132
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice0Cell15 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (0 : Fin ((68 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template132
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice0 : ∀ j : Fin (indexSliceWidth 68 (0 : Fin ((68 + 15) / 16))),
    Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice (0 : Fin ((68 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row027From000Slice0Cell0
  · exact Row027From000Slice0Cell1
  · exact Row027From000Slice0Cell2
  · exact Row027From000Slice0Cell3
  · exact Row027From000Slice0Cell4
  · exact Row027From000Slice0Cell5
  · exact Row027From000Slice0Cell6
  · exact Row027From000Slice0Cell7
  · exact Row027From000Slice0Cell8
  · exact Row027From000Slice0Cell9
  · exact Row027From000Slice0Cell10
  · exact Row027From000Slice0Cell11
  · exact Row027From000Slice0Cell12
  · exact Row027From000Slice0Cell13
  · exact Row027From000Slice0Cell14
  · exact Row027From000Slice0Cell15

theorem Row027From000Slice1Cell0 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (1 : Fin ((68 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template132
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice1Cell1 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (1 : Fin ((68 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template132
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice1Cell2 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (1 : Fin ((68 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template133
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice1Cell3 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (1 : Fin ((68 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template134
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice1Cell4 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (1 : Fin ((68 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template133
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice1Cell5 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (1 : Fin ((68 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template134
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice1Cell6 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (1 : Fin ((68 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template133
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice1Cell7 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (1 : Fin ((68 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template134
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice1Cell8 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (1 : Fin ((68 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template134
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice1Cell9 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (1 : Fin ((68 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template135
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice1Cell10 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (1 : Fin ((68 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template135
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice1Cell11 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (1 : Fin ((68 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template135
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice1Cell12 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (1 : Fin ((68 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template135
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice1Cell13 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (1 : Fin ((68 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template135
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice1Cell14 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (1 : Fin ((68 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template136
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice1Cell15 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (1 : Fin ((68 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template136
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice1 : ∀ j : Fin (indexSliceWidth 68 (1 : Fin ((68 + 15) / 16))),
    Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice (1 : Fin ((68 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row027From000Slice1Cell0
  · exact Row027From000Slice1Cell1
  · exact Row027From000Slice1Cell2
  · exact Row027From000Slice1Cell3
  · exact Row027From000Slice1Cell4
  · exact Row027From000Slice1Cell5
  · exact Row027From000Slice1Cell6
  · exact Row027From000Slice1Cell7
  · exact Row027From000Slice1Cell8
  · exact Row027From000Slice1Cell9
  · exact Row027From000Slice1Cell10
  · exact Row027From000Slice1Cell11
  · exact Row027From000Slice1Cell12
  · exact Row027From000Slice1Cell13
  · exact Row027From000Slice1Cell14
  · exact Row027From000Slice1Cell15

theorem Row027From000Slice2Cell0 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (2 : Fin ((68 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template136
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice2Cell1 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (2 : Fin ((68 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template136
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice2Cell2 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (2 : Fin ((68 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template136
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice2Cell3 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (2 : Fin ((68 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template137
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice2Cell4 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (2 : Fin ((68 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template137
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice2Cell5 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (2 : Fin ((68 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template137
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice2Cell6 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (2 : Fin ((68 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template137
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice2Cell7 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (2 : Fin ((68 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template137
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice2Cell8 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (2 : Fin ((68 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template137
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice2Cell9 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (2 : Fin ((68 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template138
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice2Cell10 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (2 : Fin ((68 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template138
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice2Cell11 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (2 : Fin ((68 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template138
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice2Cell12 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (2 : Fin ((68 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template138
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice2Cell13 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (2 : Fin ((68 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template138
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice2Cell14 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (2 : Fin ((68 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template139
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice2Cell15 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (2 : Fin ((68 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template139
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice2 : ∀ j : Fin (indexSliceWidth 68 (2 : Fin ((68 + 15) / 16))),
    Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice (2 : Fin ((68 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row027From000Slice2Cell0
  · exact Row027From000Slice2Cell1
  · exact Row027From000Slice2Cell2
  · exact Row027From000Slice2Cell3
  · exact Row027From000Slice2Cell4
  · exact Row027From000Slice2Cell5
  · exact Row027From000Slice2Cell6
  · exact Row027From000Slice2Cell7
  · exact Row027From000Slice2Cell8
  · exact Row027From000Slice2Cell9
  · exact Row027From000Slice2Cell10
  · exact Row027From000Slice2Cell11
  · exact Row027From000Slice2Cell12
  · exact Row027From000Slice2Cell13
  · exact Row027From000Slice2Cell14
  · exact Row027From000Slice2Cell15

theorem Row027From000Slice3Cell0 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (3 : Fin ((68 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template139
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice3Cell1 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (3 : Fin ((68 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template139
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice3Cell2 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (3 : Fin ((68 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template139
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice3Cell3 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (3 : Fin ((68 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template139
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice3Cell4 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (3 : Fin ((68 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template140
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice3Cell5 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (3 : Fin ((68 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template140
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice3Cell6 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (3 : Fin ((68 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template140
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice3Cell7 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (3 : Fin ((68 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template140
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice3Cell8 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (3 : Fin ((68 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template140
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice3Cell9 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (3 : Fin ((68 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template140
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice3Cell10 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (3 : Fin ((68 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template141
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice3Cell11 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (3 : Fin ((68 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template141
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice3Cell12 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (3 : Fin ((68 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template141
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice3Cell13 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (3 : Fin ((68 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template141
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice3Cell14 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (3 : Fin ((68 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template141
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice3Cell15 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (3 : Fin ((68 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template141
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice3 : ∀ j : Fin (indexSliceWidth 68 (3 : Fin ((68 + 15) / 16))),
    Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice (3 : Fin ((68 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row027From000Slice3Cell0
  · exact Row027From000Slice3Cell1
  · exact Row027From000Slice3Cell2
  · exact Row027From000Slice3Cell3
  · exact Row027From000Slice3Cell4
  · exact Row027From000Slice3Cell5
  · exact Row027From000Slice3Cell6
  · exact Row027From000Slice3Cell7
  · exact Row027From000Slice3Cell8
  · exact Row027From000Slice3Cell9
  · exact Row027From000Slice3Cell10
  · exact Row027From000Slice3Cell11
  · exact Row027From000Slice3Cell12
  · exact Row027From000Slice3Cell13
  · exact Row027From000Slice3Cell14
  · exact Row027From000Slice3Cell15

theorem Row027From000Slice4Cell0 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (4 : Fin ((68 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (4 : Fin ((68 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template141
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (4 : Fin ((68 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (4 : Fin ((68 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice4Cell1 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (4 : Fin ((68 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (4 : Fin ((68 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template142
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (4 : Fin ((68 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (4 : Fin ((68 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice4Cell2 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (4 : Fin ((68 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (4 : Fin ((68 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template142
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (4 : Fin ((68 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (4 : Fin ((68 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice4Cell3 : Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice
    (4 : Fin ((68 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 27) (Row027From000Column (indexAfter
    (n := 95) 27 (indexFromSlice (4 : Fin ((68 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template142
      (Row027From000Witnesses[(indexAfter (n := 95) 27 (indexFromSlice (4 : Fin ((68 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row027From000[(indexAfter (n := 95) 27 (indexFromSlice (4 : Fin ((68 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row027From000Slice4 : ∀ j : Fin (indexSliceWidth 68 (4 : Fin ((68 + 15) / 16))),
    Row027From000Claim (indexAfter (n := 95) 27 (indexFromSlice (4 : Fin ((68 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row027From000Slice4Cell0
  · exact Row027From000Slice4Cell1
  · exact Row027From000Slice4Cell2
  · exact Row027From000Slice4Cell3

theorem Row027From000Tail : ∀ j : Fin 68, Row027From000Claim (indexAfter (n := 95) 27 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row027From000Slice0
  · exact Row027From000Slice1
  · exact Row027From000Slice2
  · exact Row027From000Slice3
  · exact Row027From000Slice4

theorem Row027From000Check : ∀ j : Fin 95, 27 ≤ j.val + 0 → Row027From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 27) Row027From000Tail j hupper


theorem Row027From000OK (j : Fin 95) (hupper : 27 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 27).val] = some F ∧
      decodeFlag root block.flags[(Row027From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row027From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row027From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows024From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 028 starting at column 000. -/
noncomputable def Row028From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v03818 v04790;v04799 v07163;v04831 v07176;v04767 v07136;v04825 v07\
    183;v04798 v07110;v04031 v05312;v03980 v05228;v04044 v05326;v04037 v05319;v04005 v05270;v0531\
    4 v07536;v05363 v07548;v05237 v07504;v05356 v07553;v05349 v07516;v05279 v07486;v00828;v03930 v\
    05422;v00772;v03904 v05417;v00846;v03936 v05436;v03943 v05429;v05424 v07602;v05461 v07613;v054\
    23 v07571;v05462 v07617;v05456 v07582;v04521 v06264;v04498 v06215;v04526 v06292;v04526 v06271;\
    v04533 v06278;v06265 v07849;v06321 v07810;v06223 v07829;v06328 v07855;v06307 v07737;v06314 v07\
    769;v04105 v05589;v04080 v05547;v04110 v05610;v04080 v05505;v04110 v05596;v05590 v07686;v0563\
    2 v07697;v05555 v07655;v05639 v07701;v05513 v07638;v05625 v07666;v04603 v06516;v04572 v06467;v\
    04614 v06544;v04608 v06523;v04572 v06418;v04614 v06530;v06517 v08049;v06573 v08010;v06475 v080\
    29;v06580 v08055;v06559 v07937;v06426 v07899;v06566 v07969;v00824;v00766;v00840"

/-- The serialization and relabeling witnesses for row 028 from column 000. -/
noncomputable def Row028From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;v03818/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0000.maskMove93 v04790/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc\
    2abe0806c6e.MaskMoves.Part0002.maskMove363;v04799/EN.Certificate.ReplayGluingRows.Block324.Sha\
    redRowsc2abe0806c6e.MaskMoves.Part0000.maskMove94 v07163/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove366;v04831/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove95 v07176/EN.Certificate.ReplayG\
    luingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove366;v04767/EN.Certificate\
    .ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove95 v07136/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove366;v04825\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove9\
    5 v07183/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.ma\
    skMove366;v04798/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0000.maskMove95 v07110/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMo\
    ves.Part0002.maskMove366;v04031/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6\
    e.MaskMoves.Part0000.maskMove99 v05312/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0002.maskMove372;v03980/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0000.maskMove99 v05228/EN.Certificate.ReplayGluingRows.Block324\
    .SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove372;v04044/EN.Certificate.ReplayGluingRows.\
    Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove99 v05326/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove372;v04037/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove99 v05319/EN.Certifi\
    cate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove372;v04005/EN\
    .Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove99 v0\
    5270/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMo\
    ve372;v05314/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    0.maskMove102 v07536/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0002.maskMove376;v05363/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0000.maskMove102 v07548/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0002.maskMove376;v05237/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0000.maskMove102 v07504/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove376;v05356/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove102 v07553/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove376;v05349/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove102 v07516/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove377;v05279/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove102 \
    v07486/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.mask\
    Move376;v00828/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    000.maskMove9;v03930/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0001.maskMove138 v05422/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0003.maskMove427;v00772/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0000.maskMove9;v03904/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0001.maskMove138 v05417/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0003.maskMove427;v00846/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove9;v03936/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove138 v05436/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove427;v03943/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove138 v05429/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove427;v054\
    24/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove\
    141 v07602/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.\
    maskMove433;v05461/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0001.maskMove142 v07613/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0003.maskMove433;v05423/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0001.maskMove142 v07571/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0003.maskMove433;v05462/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0001.maskMove141 v07617/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove433;v05456/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove142 v07582/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove432;v04521/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove156 v06264/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove445;v0\
    4498/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMo\
    ve156 v06215/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    3.maskMove445;v04526/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0001.maskMove156 v06292/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0003.maskMove445;v04526/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0001.maskMove157 v06271/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0003.maskMove445;v04533/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove156 v06278/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove445;v06265/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove165 v07849/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove451;v06321/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove165 v07810/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove450;\
    v06223/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.mask\
    Move165 v07829/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    003.maskMove451;v06328/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0001.maskMove165 v07855/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0003.maskMove451;v06307/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0001.maskMove165 v07737/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0003.maskMove451;v06314/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove165 v07769/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove451;v04105/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove202 v05589/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove494;v04080/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove202 v05547\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove49\
    4;v04110/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.ma\
    skMove202 v05610/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0003.maskMove494;v04080/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0001.maskMove203 v05505/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0003.maskMove494;v04110/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0001.maskMove203 v05596/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0003.maskMove494;v05590/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove208 v07686/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove499;v05632/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove208 v07697/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove499;v05555/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove208 v076\
    55/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove\
    499;v05639/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.\
    maskMove208 v07701/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0003.maskMove499;v05513/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0001.maskMove208 v07638/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0003.maskMove499;v05625/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0001.maskMove208 v07666/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0003.maskMove498;v04603/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove218 v06516/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove513;v04572/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove218 v06467/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove513;v04614/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove218 v0\
    6544/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMo\
    ve513;v04608/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    1.maskMove218 v06523/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0004.maskMove513;v04572/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0001.maskMove219 v06418/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0004.maskMove513;v04614/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0001.maskMove219 v06530/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove513;v06517/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove224 v08049/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove517;v06573/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove224 v08010/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove516;v06475/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove224 \
    v08029/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.mask\
    Move517;v06580/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    001.maskMove224 v08055/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0004.maskMove517;v06559/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0001.maskMove224 v07937/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0004.maskMove517;v06426/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0001.maskMove224 v07899/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove517;v06566/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove224 v07969/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove517;v00824/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove9;v00766/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove9;v00840/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove9"

/-- The block column at an offset from column 000 in row 028. -/
noncomputable def Row028From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 028 from column 000. -/
abbrev Row028From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 28) (Row028From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row028From000Witnesses[j.val]?.getD []) (Row028From000[j.val]?.getD ([], [])).1 = true

theorem Row028From000Slice0Cell0 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (0 : Fin ((67 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template128
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice0Cell1 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (0 : Fin ((67 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template130
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice0Cell2 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (0 : Fin ((67 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template130
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice0Cell3 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (0 : Fin ((67 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template130
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice0Cell4 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (0 : Fin ((67 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template130
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice0Cell5 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (0 : Fin ((67 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template130
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice0Cell6 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (0 : Fin ((67 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template131
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice0Cell7 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (0 : Fin ((67 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template131
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice0Cell8 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (0 : Fin ((67 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template131
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice0Cell9 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (0 : Fin ((67 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template131
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice0Cell10 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (0 : Fin ((67 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template131
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice0Cell11 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (0 : Fin ((67 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template132
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice0Cell12 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (0 : Fin ((67 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template132
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice0Cell13 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (0 : Fin ((67 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template132
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice0Cell14 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (0 : Fin ((67 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template132
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice0Cell15 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (0 : Fin ((67 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template132
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice0 : ∀ j : Fin (indexSliceWidth 67 (0 : Fin ((67 + 15) / 16))),
    Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice (0 : Fin ((67 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row028From000Slice0Cell0
  · exact Row028From000Slice0Cell1
  · exact Row028From000Slice0Cell2
  · exact Row028From000Slice0Cell3
  · exact Row028From000Slice0Cell4
  · exact Row028From000Slice0Cell5
  · exact Row028From000Slice0Cell6
  · exact Row028From000Slice0Cell7
  · exact Row028From000Slice0Cell8
  · exact Row028From000Slice0Cell9
  · exact Row028From000Slice0Cell10
  · exact Row028From000Slice0Cell11
  · exact Row028From000Slice0Cell12
  · exact Row028From000Slice0Cell13
  · exact Row028From000Slice0Cell14
  · exact Row028From000Slice0Cell15

theorem Row028From000Slice1Cell0 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (1 : Fin ((67 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template132
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice1Cell1 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (1 : Fin ((67 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template133
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice1Cell2 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (1 : Fin ((67 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template134
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice1Cell3 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (1 : Fin ((67 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template133
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice1Cell4 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (1 : Fin ((67 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template134
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice1Cell5 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (1 : Fin ((67 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template133
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice1Cell6 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (1 : Fin ((67 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template134
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice1Cell7 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (1 : Fin ((67 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template134
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice1Cell8 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (1 : Fin ((67 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template135
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice1Cell9 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (1 : Fin ((67 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template135
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice1Cell10 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (1 : Fin ((67 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template135
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice1Cell11 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (1 : Fin ((67 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template135
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice1Cell12 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (1 : Fin ((67 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template135
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice1Cell13 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (1 : Fin ((67 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template136
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice1Cell14 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (1 : Fin ((67 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template136
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice1Cell15 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (1 : Fin ((67 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template136
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice1 : ∀ j : Fin (indexSliceWidth 67 (1 : Fin ((67 + 15) / 16))),
    Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice (1 : Fin ((67 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row028From000Slice1Cell0
  · exact Row028From000Slice1Cell1
  · exact Row028From000Slice1Cell2
  · exact Row028From000Slice1Cell3
  · exact Row028From000Slice1Cell4
  · exact Row028From000Slice1Cell5
  · exact Row028From000Slice1Cell6
  · exact Row028From000Slice1Cell7
  · exact Row028From000Slice1Cell8
  · exact Row028From000Slice1Cell9
  · exact Row028From000Slice1Cell10
  · exact Row028From000Slice1Cell11
  · exact Row028From000Slice1Cell12
  · exact Row028From000Slice1Cell13
  · exact Row028From000Slice1Cell14
  · exact Row028From000Slice1Cell15

theorem Row028From000Slice2Cell0 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (2 : Fin ((67 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template136
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice2Cell1 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (2 : Fin ((67 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template136
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice2Cell2 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (2 : Fin ((67 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template137
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice2Cell3 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (2 : Fin ((67 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template137
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice2Cell4 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (2 : Fin ((67 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template137
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice2Cell5 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (2 : Fin ((67 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template137
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice2Cell6 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (2 : Fin ((67 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template137
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice2Cell7 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (2 : Fin ((67 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template137
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice2Cell8 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (2 : Fin ((67 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template138
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice2Cell9 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (2 : Fin ((67 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template138
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice2Cell10 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (2 : Fin ((67 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template138
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice2Cell11 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (2 : Fin ((67 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template138
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice2Cell12 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (2 : Fin ((67 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template138
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice2Cell13 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (2 : Fin ((67 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template139
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice2Cell14 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (2 : Fin ((67 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template139
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice2Cell15 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (2 : Fin ((67 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template139
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice2 : ∀ j : Fin (indexSliceWidth 67 (2 : Fin ((67 + 15) / 16))),
    Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice (2 : Fin ((67 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row028From000Slice2Cell0
  · exact Row028From000Slice2Cell1
  · exact Row028From000Slice2Cell2
  · exact Row028From000Slice2Cell3
  · exact Row028From000Slice2Cell4
  · exact Row028From000Slice2Cell5
  · exact Row028From000Slice2Cell6
  · exact Row028From000Slice2Cell7
  · exact Row028From000Slice2Cell8
  · exact Row028From000Slice2Cell9
  · exact Row028From000Slice2Cell10
  · exact Row028From000Slice2Cell11
  · exact Row028From000Slice2Cell12
  · exact Row028From000Slice2Cell13
  · exact Row028From000Slice2Cell14
  · exact Row028From000Slice2Cell15

theorem Row028From000Slice3Cell0 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (3 : Fin ((67 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template139
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice3Cell1 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (3 : Fin ((67 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template139
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice3Cell2 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (3 : Fin ((67 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template139
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice3Cell3 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (3 : Fin ((67 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template140
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice3Cell4 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (3 : Fin ((67 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template140
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice3Cell5 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (3 : Fin ((67 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template140
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice3Cell6 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (3 : Fin ((67 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template140
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice3Cell7 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (3 : Fin ((67 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template140
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice3Cell8 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (3 : Fin ((67 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template140
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice3Cell9 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (3 : Fin ((67 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template141
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice3Cell10 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (3 : Fin ((67 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template141
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice3Cell11 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (3 : Fin ((67 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template141
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice3Cell12 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (3 : Fin ((67 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template141
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice3Cell13 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (3 : Fin ((67 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template141
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice3Cell14 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (3 : Fin ((67 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template141
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice3Cell15 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (3 : Fin ((67 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template141
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice3 : ∀ j : Fin (indexSliceWidth 67 (3 : Fin ((67 + 15) / 16))),
    Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice (3 : Fin ((67 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row028From000Slice3Cell0
  · exact Row028From000Slice3Cell1
  · exact Row028From000Slice3Cell2
  · exact Row028From000Slice3Cell3
  · exact Row028From000Slice3Cell4
  · exact Row028From000Slice3Cell5
  · exact Row028From000Slice3Cell6
  · exact Row028From000Slice3Cell7
  · exact Row028From000Slice3Cell8
  · exact Row028From000Slice3Cell9
  · exact Row028From000Slice3Cell10
  · exact Row028From000Slice3Cell11
  · exact Row028From000Slice3Cell12
  · exact Row028From000Slice3Cell13
  · exact Row028From000Slice3Cell14
  · exact Row028From000Slice3Cell15

theorem Row028From000Slice4Cell0 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (4 : Fin ((67 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (4 : Fin ((67 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template142
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (4 : Fin ((67 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (4 : Fin ((67 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice4Cell1 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (4 : Fin ((67 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (4 : Fin ((67 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template142
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (4 : Fin ((67 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (4 : Fin ((67 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice4Cell2 : Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice
    (4 : Fin ((67 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 28) (Row028From000Column (indexAfter
    (n := 95) 28 (indexFromSlice (4 : Fin ((67 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template142
      (Row028From000Witnesses[(indexAfter (n := 95) 28 (indexFromSlice (4 : Fin ((67 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row028From000[(indexAfter (n := 95) 28 (indexFromSlice (4 : Fin ((67 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row028From000Slice4 : ∀ j : Fin (indexSliceWidth 67 (4 : Fin ((67 + 15) / 16))),
    Row028From000Claim (indexAfter (n := 95) 28 (indexFromSlice (4 : Fin ((67 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row028From000Slice4Cell0
  · exact Row028From000Slice4Cell1
  · exact Row028From000Slice4Cell2

theorem Row028From000Tail : ∀ j : Fin 67, Row028From000Claim (indexAfter (n := 95) 28 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row028From000Slice0
  · exact Row028From000Slice1
  · exact Row028From000Slice2
  · exact Row028From000Slice3
  · exact Row028From000Slice4

theorem Row028From000Check : ∀ j : Fin 95, 28 ≤ j.val + 0 → Row028From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 28) Row028From000Tail j hupper


theorem Row028From000OK (j : Fin 95) (hupper : 28 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 28).val] = some F ∧
      decodeFlag root block.flags[(Row028From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row028From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row028From000Check j hupper)



/-- The pattern keys and flag relabelings for row 029 starting at column 000. -/
noncomputable def Row029From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07101 v11985;v07121 v11998;v07107 v11956;v07127 v11973;v07114 v1\
    1991;v06166 v08868;v06091 v08693;v06147 v08784;v06122 v08742;v06179 v08847;v08807 v12104;v0882\
    8 v12117;v08681 v12045;v08772 v12075;v08730 v12052;v08814 v12092;v01961;v06028 v09575;v01871;v\
    06041 v09542;v01924;v05984 v09594;v06009 v09587;v09512 v12749;v09519 v12783;v09518 v12762;v095\
    33 v12776;v09532 v12769;v12290 v12567;v12296 v12550;v12311 v12583;v12311 v12540;v12317 v12579;\
    v12520 v13007;v12527 v12911;v12526 v12975;v12544 v12994;v12537 v12864;v12543 v12950;v07218 v09\
    947;v07230 v09912;v07237 v09975;v07230 v09870;v07237 v09968;v09804 v13058;v09832 v13092;v0981\
    8 v13071;v09853 v13085;v09811 v13037;v09846 v13078;v12339 v12711;v12346 v12679;v12370 v12729;v\
    12363 v12634;v12346 v12658;v12370 v12725;v12591 v13366;v12619 v13270;v12605 v13334;v12644 v133\
    53;v12630 v13179;v12598 v13223;v12637 v13309;v01960;v01870;v01923"

/-- The serialization and relabeling witnesses for row 029 from column 000. -/
noncomputable def Row029From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07101/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe08\
    06c6e.MaskMoves.Part0000.maskMove96 v11985/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0002.maskMove367;v07121/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0000.maskMove97 v11998/EN.Certificate.ReplayGluingRows.Bloc\
    k324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove368;v07107/EN.Certificate.ReplayGluingR\
    ows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove96 v11956/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove367;v07127/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove96 v11973/EN.Cer\
    tificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove367;v0711\
    4/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove9\
    7 v11991/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.ma\
    skMove370;v06166/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0000.maskMove100 v08868/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0002.maskMove373;v06091/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0000.maskMove100 v08693/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0002.maskMove373;v06147/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0000.maskMove100 v08784/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove373;v06122/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove100 v08742/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove373;v06179/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove100 v08847/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove373;v088\
    07/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove\
    103 v12104/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.\
    maskMove378;v08828/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0000.maskMove103 v12117/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0002.maskMove378;v08681/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0000.maskMove103 v12045/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0002.maskMove378;v08772/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0000.maskMove103 v12075/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove378;v08730/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove103 v12052/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove379;v08814/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove103 v12092/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove378;v0\
    1961/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMo\
    ve10;v06028/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001\
    .maskMove139 v09575/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.\
    Part0003.maskMove429;v01871/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Ma\
    skMoves.Part0000.maskMove10;v06041/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0001.maskMove139 v09542/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0003.maskMove429;v01924/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0000.maskMove10;v05984/EN.Certificate.ReplayGluingRows.Bloc\
    k324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove139 v09594/EN.Certificate.ReplayGluingR\
    ows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove429;v06009/EN.Certificate.Repla\
    yGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove139 v09587/EN.Certifica\
    te.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove429;v09512/EN.C\
    ertificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove144 v12\
    749/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMov\
    e435;v09519/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001\
    .maskMove143 v12783/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.\
    Part0003.maskMove434;v09518/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Ma\
    skMoves.Part0001.maskMove144 v12762/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe08\
    06c6e.MaskMoves.Part0003.maskMove435;v09533/EN.Certificate.ReplayGluingRows.Block324.SharedRow\
    sc2abe0806c6e.MaskMoves.Part0001.maskMove143 v12776/EN.Certificate.ReplayGluingRows.Block324.S\
    haredRowsc2abe0806c6e.MaskMoves.Part0003.maskMove435;v09532/EN.Certificate.ReplayGluingRows.Bl\
    ock324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove144 v12769/EN.Certificate.ReplayGluin\
    gRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove435;v12290/EN.Certificate.Rep\
    layGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove158 v12567/EN.Certifi\
    cate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove449;v12296/EN\
    .Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove158 v\
    12550/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskM\
    ove449;v12311/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part00\
    01.maskMove159 v12583/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMove\
    s.Part0003.maskMove449;v12311/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.\
    MaskMoves.Part0001.maskMove160 v12540/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe\
    0806c6e.MaskMoves.Part0003.maskMove447;v12317/EN.Certificate.ReplayGluingRows.Block324.SharedR\
    owsc2abe0806c6e.MaskMoves.Part0001.maskMove158 v12579/EN.Certificate.ReplayGluingRows.Block324\
    .SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove449;v12520/EN.Certificate.ReplayGluingRows.\
    Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove167 v13007/EN.Certificate.ReplayGlu\
    ingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove452;v12527/EN.Certificate.R\
    eplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove166 v12911/EN.Certi\
    ficate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove452;v12526/\
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove16\
    7 v12975/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.ma\
    skMove452;v12544/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0001.maskMove166 v12994/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0003.maskMove452;v12537/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0001.maskMove169 v12864/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0003.maskMove452;v12543/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0001.maskMove167 v12950/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove452;v07218/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove204 v09947/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove495;v07230/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove204 v09912/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove495;v072\
    37/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove\
    204 v09975/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.\
    maskMove495;v07230/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0001.maskMove205 v09870/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0003.maskMove495;v07237/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0001.maskMove205 v09968/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0003.maskMove495;v09804/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0001.maskMove209 v13058/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove501;v09832/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove209 v13092/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove500;v09818/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove209 v13071/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove501;v0\
    9853/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMo\
    ve209 v13085/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    3.maskMove501;v09811/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0001.maskMove209 v13037/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0003.maskMove501;v09846/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0001.maskMove209 v13078/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0003.maskMove501;v12339/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove220 v12711/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove515;v12346/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove220 v12679/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove515;v12370/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove220 v12729/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove515;\
    v12363/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.mask\
    Move220 v12634/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    004.maskMove514;v12346/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0001.maskMove221 v12658/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0004.maskMove515;v12370/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0001.maskMove221 v12725/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0004.maskMove515;v12591/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove225 v13366/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove518;v12619/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove225 v13270/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove518;v12605/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove225 v13334\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove51\
    8;v12644/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.ma\
    skMove225 v13353/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0004.maskMove518;v12630/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0001.maskMove226 v13179/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0004.maskMove518;v12598/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0001.maskMove225 v13223/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0004.maskMove518;v12637/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove225 v13309/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove518;v01960/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove10;v01870/EN.Certificate\
    .ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove10;v01923/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove10"

/-- The block column at an offset from column 000 in row 029. -/
noncomputable def Row029From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 029 from column 000. -/
abbrev Row029From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 29) (Row029From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row029From000Witnesses[j.val]?.getD []) (Row029From000[j.val]?.getD ([], [])).1 = true

theorem Row029From000Slice0Cell0 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (0 : Fin ((66 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template143
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice0Cell1 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (0 : Fin ((66 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template143
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice0Cell2 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (0 : Fin ((66 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template143
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice0Cell3 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (0 : Fin ((66 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template143
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice0Cell4 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (0 : Fin ((66 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template143
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice0Cell5 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (0 : Fin ((66 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template144
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice0Cell6 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (0 : Fin ((66 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template144
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice0Cell7 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (0 : Fin ((66 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template144
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice0Cell8 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (0 : Fin ((66 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template144
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice0Cell9 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (0 : Fin ((66 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template144
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice0Cell10 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (0 : Fin ((66 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template145
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice0Cell11 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (0 : Fin ((66 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template145
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice0Cell12 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (0 : Fin ((66 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template145
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice0Cell13 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (0 : Fin ((66 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template145
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice0Cell14 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (0 : Fin ((66 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template145
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice0Cell15 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (0 : Fin ((66 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template145
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice0 : ∀ j : Fin (indexSliceWidth 66 (0 : Fin ((66 + 15) / 16))),
    Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice (0 : Fin ((66 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row029From000Slice0Cell0
  · exact Row029From000Slice0Cell1
  · exact Row029From000Slice0Cell2
  · exact Row029From000Slice0Cell3
  · exact Row029From000Slice0Cell4
  · exact Row029From000Slice0Cell5
  · exact Row029From000Slice0Cell6
  · exact Row029From000Slice0Cell7
  · exact Row029From000Slice0Cell8
  · exact Row029From000Slice0Cell9
  · exact Row029From000Slice0Cell10
  · exact Row029From000Slice0Cell11
  · exact Row029From000Slice0Cell12
  · exact Row029From000Slice0Cell13
  · exact Row029From000Slice0Cell14
  · exact Row029From000Slice0Cell15

theorem Row029From000Slice1Cell0 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (1 : Fin ((66 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template146
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice1Cell1 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (1 : Fin ((66 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template147
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice1Cell2 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (1 : Fin ((66 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template146
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice1Cell3 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (1 : Fin ((66 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template147
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice1Cell4 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (1 : Fin ((66 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template146
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice1Cell5 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (1 : Fin ((66 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template147
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice1Cell6 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (1 : Fin ((66 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template147
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice1Cell7 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (1 : Fin ((66 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template148
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice1Cell8 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (1 : Fin ((66 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template148
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice1Cell9 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (1 : Fin ((66 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template148
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice1Cell10 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (1 : Fin ((66 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template148
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice1Cell11 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (1 : Fin ((66 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template148
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice1Cell12 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (1 : Fin ((66 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template149
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice1Cell13 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (1 : Fin ((66 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template149
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice1Cell14 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (1 : Fin ((66 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template149
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice1Cell15 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (1 : Fin ((66 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template149
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice1 : ∀ j : Fin (indexSliceWidth 66 (1 : Fin ((66 + 15) / 16))),
    Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice (1 : Fin ((66 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row029From000Slice1Cell0
  · exact Row029From000Slice1Cell1
  · exact Row029From000Slice1Cell2
  · exact Row029From000Slice1Cell3
  · exact Row029From000Slice1Cell4
  · exact Row029From000Slice1Cell5
  · exact Row029From000Slice1Cell6
  · exact Row029From000Slice1Cell7
  · exact Row029From000Slice1Cell8
  · exact Row029From000Slice1Cell9
  · exact Row029From000Slice1Cell10
  · exact Row029From000Slice1Cell11
  · exact Row029From000Slice1Cell12
  · exact Row029From000Slice1Cell13
  · exact Row029From000Slice1Cell14
  · exact Row029From000Slice1Cell15

theorem Row029From000Slice2Cell0 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (2 : Fin ((66 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template149
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice2Cell1 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (2 : Fin ((66 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template150
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice2Cell2 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (2 : Fin ((66 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template150
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice2Cell3 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (2 : Fin ((66 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template150
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice2Cell4 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (2 : Fin ((66 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template150
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice2Cell5 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (2 : Fin ((66 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template150
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice2Cell6 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (2 : Fin ((66 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template150
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice2Cell7 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (2 : Fin ((66 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template151
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice2Cell8 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (2 : Fin ((66 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template151
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice2Cell9 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (2 : Fin ((66 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template151
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice2Cell10 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (2 : Fin ((66 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template151
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice2Cell11 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (2 : Fin ((66 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template151
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice2Cell12 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (2 : Fin ((66 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template152
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice2Cell13 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (2 : Fin ((66 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template152
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice2Cell14 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (2 : Fin ((66 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template152
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice2Cell15 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (2 : Fin ((66 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template152
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice2 : ∀ j : Fin (indexSliceWidth 66 (2 : Fin ((66 + 15) / 16))),
    Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice (2 : Fin ((66 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row029From000Slice2Cell0
  · exact Row029From000Slice2Cell1
  · exact Row029From000Slice2Cell2
  · exact Row029From000Slice2Cell3
  · exact Row029From000Slice2Cell4
  · exact Row029From000Slice2Cell5
  · exact Row029From000Slice2Cell6
  · exact Row029From000Slice2Cell7
  · exact Row029From000Slice2Cell8
  · exact Row029From000Slice2Cell9
  · exact Row029From000Slice2Cell10
  · exact Row029From000Slice2Cell11
  · exact Row029From000Slice2Cell12
  · exact Row029From000Slice2Cell13
  · exact Row029From000Slice2Cell14
  · exact Row029From000Slice2Cell15

theorem Row029From000Slice3Cell0 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (3 : Fin ((66 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template152
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice3Cell1 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (3 : Fin ((66 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template152
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice3Cell2 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (3 : Fin ((66 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template153
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice3Cell3 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (3 : Fin ((66 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template153
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice3Cell4 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (3 : Fin ((66 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template153
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice3Cell5 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (3 : Fin ((66 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template153
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice3Cell6 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (3 : Fin ((66 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template153
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice3Cell7 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (3 : Fin ((66 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template153
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice3Cell8 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (3 : Fin ((66 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template154
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice3Cell9 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (3 : Fin ((66 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template154
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice3Cell10 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (3 : Fin ((66 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template154
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice3Cell11 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (3 : Fin ((66 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template154
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice3Cell12 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (3 : Fin ((66 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template154
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice3Cell13 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (3 : Fin ((66 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template154
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice3Cell14 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (3 : Fin ((66 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template154
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice3Cell15 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (3 : Fin ((66 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template155
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice3 : ∀ j : Fin (indexSliceWidth 66 (3 : Fin ((66 + 15) / 16))),
    Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice (3 : Fin ((66 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row029From000Slice3Cell0
  · exact Row029From000Slice3Cell1
  · exact Row029From000Slice3Cell2
  · exact Row029From000Slice3Cell3
  · exact Row029From000Slice3Cell4
  · exact Row029From000Slice3Cell5
  · exact Row029From000Slice3Cell6
  · exact Row029From000Slice3Cell7
  · exact Row029From000Slice3Cell8
  · exact Row029From000Slice3Cell9
  · exact Row029From000Slice3Cell10
  · exact Row029From000Slice3Cell11
  · exact Row029From000Slice3Cell12
  · exact Row029From000Slice3Cell13
  · exact Row029From000Slice3Cell14
  · exact Row029From000Slice3Cell15

theorem Row029From000Slice4Cell0 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (4 : Fin ((66 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (4 : Fin ((66 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template155
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (4 : Fin ((66 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (4 : Fin ((66 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice4Cell1 : Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice
    (4 : Fin ((66 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 29) (Row029From000Column (indexAfter
    (n := 95) 29 (indexFromSlice (4 : Fin ((66 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template155
      (Row029From000Witnesses[(indexAfter (n := 95) 29 (indexFromSlice (4 : Fin ((66 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row029From000[(indexAfter (n := 95) 29 (indexFromSlice (4 : Fin ((66 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row029From000Slice4 : ∀ j : Fin (indexSliceWidth 66 (4 : Fin ((66 + 15) / 16))),
    Row029From000Claim (indexAfter (n := 95) 29 (indexFromSlice (4 : Fin ((66 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row029From000Slice4Cell0
  · exact Row029From000Slice4Cell1

theorem Row029From000Tail : ∀ j : Fin 66, Row029From000Claim (indexAfter (n := 95) 29 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row029From000Slice0
  · exact Row029From000Slice1
  · exact Row029From000Slice2
  · exact Row029From000Slice3
  · exact Row029From000Slice4

theorem Row029From000Check : ∀ j : Fin 95, 29 ≤ j.val + 0 → Row029From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 29) Row029From000Tail j hupper


theorem Row029From000OK (j : Fin 95) (hupper : 29 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 29).val] = some F ∧
      decodeFlag root block.flags[(Row029From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row029From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row029From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows024From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows024From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 030 starting at column 000. -/
noncomputable def Row030From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07200 v12016;v07147 v11962;v07207 v11979;v07180 v12003;v06\
      186 v08882;v06103 v08707;v06159 v08798;v06134 v08756;v06198 v08861;v08835 v12128;v08898 \
      v12128;v08709 v12058;v08800 v12081;v08758 v12058;v08863 v12098;v01998;v06048 v09582;v018\
      89;v06060 v09554;v01942;v05996 v09587;v06021 v09594;v09526 v12792;v09547 v12792;v09558 v\
      12814;v09592 v12824;v09599 v12814;v12307 v12574;v12323 v12560;v12315 v12579;v12315 v1254\
      0;v12333 v12583;v12534 v13020;v12555 v12925;v12564 v12981;v12581 v13000;v12542 v12870;v1\
      2584 v12956;v07243 v09961;v07272 v09926;v07289 v10024;v07272 v09884;v07289 v10017;v0983\
      9 v13101;v09993 v13101;v09930 v13123;v10028 v13133;v09888 v13053;v10021 v13123;v12357 v1\
      2718;v12384 v12690;v12418 v12743;v12413 v12641;v12384 v12665;v12418 v12730;v12626 v13379\
      \x3bv12706 v13284;v12694 v13340;v12744 v13359;v12642 v13185;v12669 v13229;v12731 v13315;\
      v01997;v01888;v01941"

/-- The serialization and relabeling witnesses for row 030 from column 000. -/
noncomputable def Row030From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07200/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0000.maskMove96 v12016/EN.Certificate.ReplayGluingRows.Block324.SharedRow\
    sc2abe0806c6e.MaskMoves.Part0002.maskMove367;v07147/EN.Certificate.ReplayGluingRows.Block324.S\
    haredRowsc2abe0806c6e.MaskMoves.Part0000.maskMove96 v11962/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove369;v07207/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove96 v11979/EN.Certificate.Repla\
    yGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove369;v07180/EN.Certifica\
    te.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove97 v12003/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove371;v061\
    86/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove\
    100 v08882/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.\
    maskMove373;v06103/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0000.maskMove101 v08707/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0002.maskMove373;v06159/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0000.maskMove101 v08798/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0002.maskMove373;v06134/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0000.maskMove101 v08756/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove373;v06198/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove101 v08861/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove373;v08835/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove103 v12128/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove378;v0\
    8898/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMo\
    ve103 v12128/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    2.maskMove379;v08709/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0000.maskMove103 v12058/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0002.maskMove380;v08800/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0000.maskMove103 v12081/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0002.maskMove380;v08758/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove103 v12058/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove381;v08863/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove103 v12098/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove380;v01998/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove10;v06048/EN\
    .Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove139 v\
    09582/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskM\
    ove429;v01889/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part00\
    00.maskMove11;v06060/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0001.maskMove140 v09554/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0003.maskMove429;v01942/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0000.maskMove11;v05996/EN.Certificate.ReplayGluingRows.Block324.SharedRow\
    sc2abe0806c6e.MaskMoves.Part0001.maskMove140 v09587/EN.Certificate.ReplayGluingRows.Block324.S\
    haredRowsc2abe0806c6e.MaskMoves.Part0003.maskMove428;v06021/EN.Certificate.ReplayGluingRows.Bl\
    ock324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove140 v09594/EN.Certificate.ReplayGluin\
    gRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove428;v09526/EN.Certificate.Rep\
    layGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove143 v12792/EN.Certifi\
    cate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove435;v09547/EN\
    .Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove143 v\
    12792/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskM\
    ove434;v09558/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part00\
    01.maskMove144 v12814/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMove\
    s.Part0003.maskMove437;v09592/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.\
    MaskMoves.Part0001.maskMove143 v12824/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe\
    0806c6e.MaskMoves.Part0003.maskMove436;v09599/EN.Certificate.ReplayGluingRows.Block324.SharedR\
    owsc2abe0806c6e.MaskMoves.Part0001.maskMove143 v12814/EN.Certificate.ReplayGluingRows.Block324\
    .SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove436;v12307/EN.Certificate.ReplayGluingRows.\
    Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove158 v12574/EN.Certificate.ReplayGlu\
    ingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove448;v12323/EN.Certificate.R\
    eplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove163 v12560/EN.Certi\
    ficate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove449;v12315/\
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove16\
    1 v12579/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.ma\
    skMove448;v12315/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0001.maskMove162 v12540/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0003.maskMove446;v12333/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0001.maskMove163 v12583/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0003.maskMove448;v12534/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0001.maskMove166 v13020/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove452;v12555/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove166 v12925/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove452;v12564/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove167 v12981/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove453;v125\
    81/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove\
    168 v13000/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.\
    maskMove453;v12542/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0001.maskMove168 v12870/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0003.maskMove453;v12584/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0001.maskMove169 v12956/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0003.maskMove453;v07243/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0001.maskMove204 v09961/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove495;v07272/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove206 v09926/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove495;v07289/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove206 v10024/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove495;v0\
    7272/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMo\
    ve207 v09884/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    3.maskMove495;v07289/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0001.maskMove207 v10017/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0003.maskMove495;v09839/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0001.maskMove209 v13101/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0003.maskMove501;v09993/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove209 v13101/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove500;v09930/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove209 v13123/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove503;v10028/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove209 v13133/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove502;\
    v09888/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.mask\
    Move209 v13053/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    003.maskMove502;v10021/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0001.maskMove209 v13123/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0003.maskMove502;v12357/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0001.maskMove220 v12718/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0004.maskMove515;v12384/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove222 v12690/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove515;v12418/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove222 v12743/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove515;v12413/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove222 v12641\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove51\
    4;v12384/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.ma\
    skMove223 v12665/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0004.maskMove515;v12418/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0001.maskMove223 v12730/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0004.maskMove514;v12626/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0001.maskMove225 v13379/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0004.maskMove518;v12706/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove226 v13284/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove518;v12694/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove225 v13340/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove519;v12744/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove226 v133\
    59/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove\
    519;v12642/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.\
    maskMove226 v13185/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0004.maskMove519;v12669/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0001.maskMove225 v13229/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0004.maskMove519;v12731/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0001.maskMove226 v13315/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0004.maskMove519;v01997/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove10;v01888/EN.Certificate.ReplayGluingR\
    ows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove11;v01941/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove11"

/-- The block column at an offset from column 000 in row 030. -/
noncomputable def Row030From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 030 from column 000. -/
abbrev Row030From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 30) (Row030From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row030From000Witnesses[j.val]?.getD []) (Row030From000[j.val]?.getD ([], [])).1 = true

theorem Row030From000Slice0Cell0 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (0 : Fin ((65 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template143
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice0Cell1 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (0 : Fin ((65 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template143
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice0Cell2 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (0 : Fin ((65 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template143
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice0Cell3 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (0 : Fin ((65 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template143
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice0Cell4 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (0 : Fin ((65 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template144
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice0Cell5 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (0 : Fin ((65 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template144
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice0Cell6 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (0 : Fin ((65 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template144
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice0Cell7 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (0 : Fin ((65 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template144
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice0Cell8 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (0 : Fin ((65 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template144
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice0Cell9 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (0 : Fin ((65 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template145
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice0Cell10 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (0 : Fin ((65 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template145
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice0Cell11 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (0 : Fin ((65 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template145
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice0Cell12 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (0 : Fin ((65 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template145
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice0Cell13 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (0 : Fin ((65 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template145
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice0Cell14 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (0 : Fin ((65 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template145
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice0Cell15 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (0 : Fin ((65 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template146
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice0 : ∀ j : Fin (indexSliceWidth 65 (0 : Fin ((65 + 15) / 16))),
    Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice (0 : Fin ((65 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row030From000Slice0Cell0
  · exact Row030From000Slice0Cell1
  · exact Row030From000Slice0Cell2
  · exact Row030From000Slice0Cell3
  · exact Row030From000Slice0Cell4
  · exact Row030From000Slice0Cell5
  · exact Row030From000Slice0Cell6
  · exact Row030From000Slice0Cell7
  · exact Row030From000Slice0Cell8
  · exact Row030From000Slice0Cell9
  · exact Row030From000Slice0Cell10
  · exact Row030From000Slice0Cell11
  · exact Row030From000Slice0Cell12
  · exact Row030From000Slice0Cell13
  · exact Row030From000Slice0Cell14
  · exact Row030From000Slice0Cell15

theorem Row030From000Slice1Cell0 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (1 : Fin ((65 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template147
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice1Cell1 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (1 : Fin ((65 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template146
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice1Cell2 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (1 : Fin ((65 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template147
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice1Cell3 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (1 : Fin ((65 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template146
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice1Cell4 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (1 : Fin ((65 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template147
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice1Cell5 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (1 : Fin ((65 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template147
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice1Cell6 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (1 : Fin ((65 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template148
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice1Cell7 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (1 : Fin ((65 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template148
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice1Cell8 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (1 : Fin ((65 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template148
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice1Cell9 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (1 : Fin ((65 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template148
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice1Cell10 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (1 : Fin ((65 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template148
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice1Cell11 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (1 : Fin ((65 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template149
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice1Cell12 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (1 : Fin ((65 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template149
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice1Cell13 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (1 : Fin ((65 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template149
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice1Cell14 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (1 : Fin ((65 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template149
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice1Cell15 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (1 : Fin ((65 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template149
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice1 : ∀ j : Fin (indexSliceWidth 65 (1 : Fin ((65 + 15) / 16))),
    Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice (1 : Fin ((65 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row030From000Slice1Cell0
  · exact Row030From000Slice1Cell1
  · exact Row030From000Slice1Cell2
  · exact Row030From000Slice1Cell3
  · exact Row030From000Slice1Cell4
  · exact Row030From000Slice1Cell5
  · exact Row030From000Slice1Cell6
  · exact Row030From000Slice1Cell7
  · exact Row030From000Slice1Cell8
  · exact Row030From000Slice1Cell9
  · exact Row030From000Slice1Cell10
  · exact Row030From000Slice1Cell11
  · exact Row030From000Slice1Cell12
  · exact Row030From000Slice1Cell13
  · exact Row030From000Slice1Cell14
  · exact Row030From000Slice1Cell15

theorem Row030From000Slice2Cell0 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (2 : Fin ((65 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template150
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice2Cell1 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (2 : Fin ((65 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template150
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice2Cell2 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (2 : Fin ((65 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template150
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice2Cell3 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (2 : Fin ((65 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template150
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice2Cell4 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (2 : Fin ((65 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template150
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice2Cell5 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (2 : Fin ((65 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template150
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice2Cell6 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (2 : Fin ((65 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template151
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice2Cell7 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (2 : Fin ((65 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template151
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice2Cell8 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (2 : Fin ((65 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template151
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice2Cell9 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (2 : Fin ((65 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template151
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice2Cell10 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (2 : Fin ((65 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template151
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice2Cell11 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (2 : Fin ((65 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template152
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice2Cell12 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (2 : Fin ((65 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template152
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice2Cell13 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (2 : Fin ((65 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template152
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice2Cell14 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (2 : Fin ((65 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template152
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice2Cell15 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (2 : Fin ((65 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template152
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice2 : ∀ j : Fin (indexSliceWidth 65 (2 : Fin ((65 + 15) / 16))),
    Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice (2 : Fin ((65 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row030From000Slice2Cell0
  · exact Row030From000Slice2Cell1
  · exact Row030From000Slice2Cell2
  · exact Row030From000Slice2Cell3
  · exact Row030From000Slice2Cell4
  · exact Row030From000Slice2Cell5
  · exact Row030From000Slice2Cell6
  · exact Row030From000Slice2Cell7
  · exact Row030From000Slice2Cell8
  · exact Row030From000Slice2Cell9
  · exact Row030From000Slice2Cell10
  · exact Row030From000Slice2Cell11
  · exact Row030From000Slice2Cell12
  · exact Row030From000Slice2Cell13
  · exact Row030From000Slice2Cell14
  · exact Row030From000Slice2Cell15

theorem Row030From000Slice3Cell0 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (3 : Fin ((65 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template152
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice3Cell1 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (3 : Fin ((65 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template153
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice3Cell2 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (3 : Fin ((65 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template153
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice3Cell3 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (3 : Fin ((65 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template153
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice3Cell4 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (3 : Fin ((65 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template153
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice3Cell5 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (3 : Fin ((65 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template153
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice3Cell6 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (3 : Fin ((65 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template153
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice3Cell7 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (3 : Fin ((65 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template154
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice3Cell8 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (3 : Fin ((65 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template154
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice3Cell9 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (3 : Fin ((65 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template154
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice3Cell10 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (3 : Fin ((65 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template154
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice3Cell11 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (3 : Fin ((65 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template154
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice3Cell12 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (3 : Fin ((65 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template154
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice3Cell13 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (3 : Fin ((65 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template154
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice3Cell14 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (3 : Fin ((65 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template155
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice3Cell15 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (3 : Fin ((65 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template155
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice3 : ∀ j : Fin (indexSliceWidth 65 (3 : Fin ((65 + 15) / 16))),
    Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice (3 : Fin ((65 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row030From000Slice3Cell0
  · exact Row030From000Slice3Cell1
  · exact Row030From000Slice3Cell2
  · exact Row030From000Slice3Cell3
  · exact Row030From000Slice3Cell4
  · exact Row030From000Slice3Cell5
  · exact Row030From000Slice3Cell6
  · exact Row030From000Slice3Cell7
  · exact Row030From000Slice3Cell8
  · exact Row030From000Slice3Cell9
  · exact Row030From000Slice3Cell10
  · exact Row030From000Slice3Cell11
  · exact Row030From000Slice3Cell12
  · exact Row030From000Slice3Cell13
  · exact Row030From000Slice3Cell14
  · exact Row030From000Slice3Cell15

theorem Row030From000Slice4Cell0 : Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice
    (4 : Fin ((65 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 30) (Row030From000Column (indexAfter
    (n := 95) 30 (indexFromSlice (4 : Fin ((65 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template155
      (Row030From000Witnesses[(indexAfter (n := 95) 30 (indexFromSlice (4 : Fin ((65 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row030From000[(indexAfter (n := 95) 30 (indexFromSlice (4 : Fin ((65 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row030From000Slice4 : ∀ j : Fin (indexSliceWidth 65 (4 : Fin ((65 + 15) / 16))),
    Row030From000Claim (indexAfter (n := 95) 30 (indexFromSlice (4 : Fin ((65 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row030From000Slice4Cell0

theorem Row030From000Tail : ∀ j : Fin 65, Row030From000Claim (indexAfter (n := 95) 30 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row030From000Slice0
  · exact Row030From000Slice1
  · exact Row030From000Slice2
  · exact Row030From000Slice3
  · exact Row030From000Slice4

theorem Row030From000Check : ∀ j : Fin 95, 30 ≤ j.val + 0 → Row030From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 30) Row030From000Tail j hupper


theorem Row030From000OK (j : Fin 95) (hupper : 30 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 30).val] = some F ∧
      decodeFlag root block.flags[(Row030From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row030From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row030From000Check j hupper)



/-- The pattern keys and flag relabelings for row 031 starting at column 000. -/
noncomputable def Row031From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07133 v11945;v07153 v11950;v07140 v11955;v06091 v08693;v0\
      6072 v08658;v06084 v08672;v06078 v08665;v06097 v08686;v08681 v12045;v08702 v12052;v0866\
      0 v12021;v08674 v12032;v08667 v12027;v08688 v12038;v01871;v06041 v09542;v01836;v06054 v0\
      9535;v01852;v05990 v09568;v06015 v09561;v09518 v12762;v09552 v12769;v09539 v12798;v0957\
      2 v12808;v09565 v12804;v12296 v12550;v12320 v12546;v12294 v12551;v12294 v12523;v12324 v1\
      2561;v12526 v12975;v12558 v12897;v12548 v12962;v12553 v12968;v12525 v12851;v12563 v12937\
      \x3bv07230 v09912;v07249 v09905;v07260 v09940;v07254 v09863;v07266 v09933;v09818 v13071;\
      v09923 v13078;v09909 v13107;v09944 v13117;v09867 v13043;v09937 v13113;v12346 v12679;v123\
      73 v12672;v12396 v12704;v12390 v12616;v12379 v12651;v12402 v12697;v12605 v13334;v12687 v\
      13256;v12676 v13321;v12708 v13327;v12617 v13166;v12655 v13210;v12701 v13296;v01870;v0183\
      5;v01851"

/-- The serialization and relabeling witnesses for row 031 from column 000. -/
noncomputable def Row031From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07133/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe\
    0806c6e.MaskMoves.Part0000.maskMove96 v11945/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0002.maskMove371;v07153/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove96 v11950/EN.Certificate.ReplayGluingRows.Bl\
    ock324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove371;v07140/EN.Certificate.ReplayGluin\
    gRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove97 v11955/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove371;v06091/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove100 v08693/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove373;v0\
    6072/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMo\
    ve101 v08658/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    2.maskMove373;v06084/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0000.maskMove101 v08672/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0002.maskMove373;v06078/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0000.maskMove101 v08665/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0002.maskMove373;v06097/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove101 v08686/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove373;v08681/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove103 v12045/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove378;v08702/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove103 v12052/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove378;\
    v08660/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.mask\
    Move103 v12021/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    002.maskMove380;v08674/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0000.maskMove103 v12032/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0002.maskMove380;v08667/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0000.maskMove103 v12027/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0002.maskMove380;v08688/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove103 v12038/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove380;v01871/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove10;v06041/EN.Certificate.R\
    eplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove139 v09542/EN.Certi\
    ficate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove429;v01836/\
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove11;\
    v06054/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.mask\
    Move140 v09535/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    003.maskMove429;v01852/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0000.maskMove11;v05990/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.\
    MaskMoves.Part0001.maskMove140 v09568/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe\
    0806c6e.MaskMoves.Part0003.maskMove429;v06015/EN.Certificate.ReplayGluingRows.Block324.SharedR\
    owsc2abe0806c6e.MaskMoves.Part0001.maskMove140 v09561/EN.Certificate.ReplayGluingRows.Block324\
    .SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove429;v09518/EN.Certificate.ReplayGluingRows.\
    Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove144 v12762/EN.Certificate.ReplayGlu\
    ingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove435;v09552/EN.Certificate.R\
    eplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove144 v12769/EN.Certi\
    ficate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove434;v09539/\
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove14\
    4 v12798/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.ma\
    skMove437;v09572/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0001.maskMove144 v12808/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0003.maskMove437;v09565/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0001.maskMove144 v12804/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0003.maskMove436;v12296/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0001.maskMove158 v12550/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove449;v12320/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove163 v12546/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove449;v12294/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove161 v12551/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove446;v122\
    94/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove\
    162 v12523/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.\
    maskMove446;v12324/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0001.maskMove161 v12561/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0003.maskMove446;v12526/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0001.maskMove167 v12975/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0003.maskMove452;v12558/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0001.maskMove169 v12897/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove452;v12548/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove168 v12962/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove453;v12553/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove168 v12968/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove453;v1\
    2525/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMo\
    ve168 v12851/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    3.maskMove453;v12563/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0001.maskMove168 v12937/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0003.maskMove453;v07230/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0001.maskMove204 v09912/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0003.maskMove495;v07249/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove206 v09905/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove495;v07260/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove206 v09940/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove495;v07254/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove206 v09863/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove495;\
    v07266/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.mask\
    Move206 v09933/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    003.maskMove495;v09818/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0001.maskMove209 v13071/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0003.maskMove501;v09923/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0001.maskMove209 v13078/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0003.maskMove500;v09909/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove209 v13107/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove503;v09944/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove209 v13117/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove503;v09867/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove209 v13043\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove50\
    3;v09937/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.ma\
    skMove209 v13113/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0003.maskMove502;v12346/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0001.maskMove220 v12679/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0004.maskMove515;v12373/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0001.maskMove222 v12672/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0004.maskMove515;v12396/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove222 v12704/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove515;v12390/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove222 v12616/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove514;v12379/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove222 v126\
    51/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove\
    515;v12402/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.\
    maskMove222 v12697/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0004.maskMove515;v12605/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0001.maskMove225 v13334/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0004.maskMove518;v12687/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0001.maskMove226 v13256/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0004.maskMove518;v12676/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove225 v13321/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove519;v12708/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove225 v13327/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove519;v12617/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove226 v1\
    3166/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMo\
    ve519;v12655/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    1.maskMove225 v13210/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0004.maskMove519;v12701/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0001.maskMove225 v13296/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0004.maskMove519;v01870/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0000.maskMove10;v01835/EN.Certificate.ReplayGluingRows.Block324.S\
    haredRowsc2abe0806c6e.MaskMoves.Part0000.maskMove11;v01851/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove11"

/-- The block column at an offset from column 000 in row 031. -/
noncomputable def Row031From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 031 from column 000. -/
abbrev Row031From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 31) (Row031From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row031From000Witnesses[j.val]?.getD []) (Row031From000[j.val]?.getD ([], [])).1 = true

theorem Row031From000Slice0Cell0 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (0 : Fin ((64 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template143
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice0Cell1 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (0 : Fin ((64 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template143
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice0Cell2 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (0 : Fin ((64 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template143
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice0Cell3 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (0 : Fin ((64 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template144
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice0Cell4 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (0 : Fin ((64 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template144
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice0Cell5 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (0 : Fin ((64 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template144
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice0Cell6 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (0 : Fin ((64 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template144
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice0Cell7 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (0 : Fin ((64 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template144
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice0Cell8 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (0 : Fin ((64 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template145
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice0Cell9 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (0 : Fin ((64 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template145
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice0Cell10 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (0 : Fin ((64 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template145
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice0Cell11 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (0 : Fin ((64 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template145
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice0Cell12 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (0 : Fin ((64 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template145
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice0Cell13 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (0 : Fin ((64 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template145
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice0Cell14 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (0 : Fin ((64 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template146
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice0Cell15 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (0 : Fin ((64 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template147
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice0 : ∀ j : Fin (indexSliceWidth 64 (0 : Fin ((64 + 15) / 16))),
    Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice (0 : Fin ((64 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row031From000Slice0Cell0
  · exact Row031From000Slice0Cell1
  · exact Row031From000Slice0Cell2
  · exact Row031From000Slice0Cell3
  · exact Row031From000Slice0Cell4
  · exact Row031From000Slice0Cell5
  · exact Row031From000Slice0Cell6
  · exact Row031From000Slice0Cell7
  · exact Row031From000Slice0Cell8
  · exact Row031From000Slice0Cell9
  · exact Row031From000Slice0Cell10
  · exact Row031From000Slice0Cell11
  · exact Row031From000Slice0Cell12
  · exact Row031From000Slice0Cell13
  · exact Row031From000Slice0Cell14
  · exact Row031From000Slice0Cell15

theorem Row031From000Slice1Cell0 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (1 : Fin ((64 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template146
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice1Cell1 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (1 : Fin ((64 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template147
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice1Cell2 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (1 : Fin ((64 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template146
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice1Cell3 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (1 : Fin ((64 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template147
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice1Cell4 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (1 : Fin ((64 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template147
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice1Cell5 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (1 : Fin ((64 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template148
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice1Cell6 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (1 : Fin ((64 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template148
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice1Cell7 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (1 : Fin ((64 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template148
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice1Cell8 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (1 : Fin ((64 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template148
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice1Cell9 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (1 : Fin ((64 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template148
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice1Cell10 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (1 : Fin ((64 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template149
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice1Cell11 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (1 : Fin ((64 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template149
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice1Cell12 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (1 : Fin ((64 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template149
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice1Cell13 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (1 : Fin ((64 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template149
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice1Cell14 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (1 : Fin ((64 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template149
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice1Cell15 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (1 : Fin ((64 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template150
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice1 : ∀ j : Fin (indexSliceWidth 64 (1 : Fin ((64 + 15) / 16))),
    Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice (1 : Fin ((64 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row031From000Slice1Cell0
  · exact Row031From000Slice1Cell1
  · exact Row031From000Slice1Cell2
  · exact Row031From000Slice1Cell3
  · exact Row031From000Slice1Cell4
  · exact Row031From000Slice1Cell5
  · exact Row031From000Slice1Cell6
  · exact Row031From000Slice1Cell7
  · exact Row031From000Slice1Cell8
  · exact Row031From000Slice1Cell9
  · exact Row031From000Slice1Cell10
  · exact Row031From000Slice1Cell11
  · exact Row031From000Slice1Cell12
  · exact Row031From000Slice1Cell13
  · exact Row031From000Slice1Cell14
  · exact Row031From000Slice1Cell15

theorem Row031From000Slice2Cell0 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (2 : Fin ((64 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template150
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice2Cell1 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (2 : Fin ((64 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template150
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice2Cell2 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (2 : Fin ((64 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template150
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice2Cell3 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (2 : Fin ((64 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template150
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice2Cell4 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (2 : Fin ((64 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template150
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice2Cell5 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (2 : Fin ((64 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template151
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice2Cell6 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (2 : Fin ((64 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template151
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice2Cell7 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (2 : Fin ((64 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template151
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice2Cell8 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (2 : Fin ((64 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template151
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice2Cell9 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (2 : Fin ((64 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template151
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice2Cell10 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (2 : Fin ((64 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template152
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice2Cell11 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (2 : Fin ((64 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template152
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice2Cell12 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (2 : Fin ((64 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template152
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice2Cell13 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (2 : Fin ((64 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template152
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice2Cell14 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (2 : Fin ((64 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template152
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice2Cell15 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (2 : Fin ((64 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template152
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice2 : ∀ j : Fin (indexSliceWidth 64 (2 : Fin ((64 + 15) / 16))),
    Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice (2 : Fin ((64 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row031From000Slice2Cell0
  · exact Row031From000Slice2Cell1
  · exact Row031From000Slice2Cell2
  · exact Row031From000Slice2Cell3
  · exact Row031From000Slice2Cell4
  · exact Row031From000Slice2Cell5
  · exact Row031From000Slice2Cell6
  · exact Row031From000Slice2Cell7
  · exact Row031From000Slice2Cell8
  · exact Row031From000Slice2Cell9
  · exact Row031From000Slice2Cell10
  · exact Row031From000Slice2Cell11
  · exact Row031From000Slice2Cell12
  · exact Row031From000Slice2Cell13
  · exact Row031From000Slice2Cell14
  · exact Row031From000Slice2Cell15

theorem Row031From000Slice3Cell0 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (3 : Fin ((64 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template153
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice3Cell1 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (3 : Fin ((64 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template153
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice3Cell2 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (3 : Fin ((64 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template153
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice3Cell3 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (3 : Fin ((64 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template153
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice3Cell4 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (3 : Fin ((64 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template153
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice3Cell5 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (3 : Fin ((64 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template153
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice3Cell6 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (3 : Fin ((64 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template154
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice3Cell7 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (3 : Fin ((64 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template154
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice3Cell8 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (3 : Fin ((64 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template154
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice3Cell9 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (3 : Fin ((64 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template154
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice3Cell10 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (3 : Fin ((64 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template154
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice3Cell11 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (3 : Fin ((64 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template154
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice3Cell12 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (3 : Fin ((64 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template154
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice3Cell13 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (3 : Fin ((64 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template155
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice3Cell14 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (3 : Fin ((64 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template155
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice3Cell15 : Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice
    (3 : Fin ((64 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 31) (Row031From000Column (indexAfter
    (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template155
      (Row031From000Witnesses[(indexAfter (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row031From000[(indexAfter (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row031From000Slice3 : ∀ j : Fin (indexSliceWidth 64 (3 : Fin ((64 + 15) / 16))),
    Row031From000Claim (indexAfter (n := 95) 31 (indexFromSlice (3 : Fin ((64 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row031From000Slice3Cell0
  · exact Row031From000Slice3Cell1
  · exact Row031From000Slice3Cell2
  · exact Row031From000Slice3Cell3
  · exact Row031From000Slice3Cell4
  · exact Row031From000Slice3Cell5
  · exact Row031From000Slice3Cell6
  · exact Row031From000Slice3Cell7
  · exact Row031From000Slice3Cell8
  · exact Row031From000Slice3Cell9
  · exact Row031From000Slice3Cell10
  · exact Row031From000Slice3Cell11
  · exact Row031From000Slice3Cell12
  · exact Row031From000Slice3Cell13
  · exact Row031From000Slice3Cell14
  · exact Row031From000Slice3Cell15

theorem Row031From000Tail : ∀ j : Fin 64, Row031From000Claim (indexAfter (n := 95) 31 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row031From000Slice0
  · exact Row031From000Slice1
  · exact Row031From000Slice2
  · exact Row031From000Slice3

theorem Row031From000Check : ∀ j : Fin 95, 31 ≤ j.val + 0 → Row031From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 31) Row031From000Tail j hupper


theorem Row031From000OK (j : Fin 95) (hupper : 31 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 31).val] = some F ∧
      decodeFlag root block.flags[(Row031From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row031From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row031From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows024From000
end
