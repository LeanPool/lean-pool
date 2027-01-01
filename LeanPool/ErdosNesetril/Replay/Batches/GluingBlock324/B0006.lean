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



public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplateBridge
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P002
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P006


public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P017

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows040From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 040 starting at column 000. -/
noncomputable def Row040From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09355 v12231;v09214 v12176;v09295 v12194;v09269 \
      v12176;v09342 v12219;v02264;v08652 v09961;v02132;v08638 v09954;v02185;v08565 v09968;v085\
      91 v09975;v12758 v13614;v12765 v13554;v12788 v13548;v12772 v13581;v12779 v13587;v12442 v\
      12718;v12403 v12698;v12367 v12725;v12367 v12634;v12419 v12729;v13014 v13817;v12976 v1375\
      7;v12919 v13751;v12951 v13784;v12865 v13652;v12995 v13790;v09961 v11054;v09884 v11027;v1\
      0017 v11059;v09926 v11027;v10024 v11059;v13614 v14047;v13561 v13928;v13515 v14001;v1359\
      5 v14020;v13514 v13890;v13594 v13960;v12718 v13450;v12665 v13437;v12730 v13455;v12641 v1\
      3412;v12690 v13437;v12743 v13455;v13817 v14323;v13764 v14204;v13718 v14277;v13798 v14296\
      \x3bv13658 v14097;v13717 v14166;v13797 v14236;v02263;v02131;v02184"

/-- The serialization and relabeling witnesses for row 040 from column 000. -/
noncomputable def Row040From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09355/EN.Certificate.ReplayGluingRows.Block324.S\
      haredRowsc2abe0806c6e.MaskMoves.Part0000.maskMove109 v12231/EN.Certificate.ReplayGluingR\
      ows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove392;v09214/EN.Certificate\
      .ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove109 v12176/\
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskM\
      ove388;v09295/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.\
      Part0000.maskMove109 v12194/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806\
      c6e.MaskMoves.Part0003.maskMove390;v09269/EN.Certificate.ReplayGluingRows.Block324.Share\
      dRowsc2abe0806c6e.MaskMoves.Part0000.maskMove110 v12176/EN.Certificate.ReplayGluingRows.\
      Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove392;v09342/EN.Certificate.Rep\
      layGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove110 v12219/EN.C\
      ertificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove3\
      89;v02264/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part\
      0000.maskMove14;v08652/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
      askMoves.Part0001.maskMove146 v09961/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
      c2abe0806c6e.MaskMoves.Part0003.maskMove440;v02132/EN.Certificate.ReplayGluingRows.Block\
      324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove14;v08638/EN.Certificate.ReplayGlu\
      ingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove146 v09954/EN.Certifi\
      cate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove440;v02\
      185/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.m\
      askMove15;v08565/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
      es.Part0001.maskMove147 v09968/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
      806c6e.MaskMoves.Part0003.maskMove440;v08591/EN.Certificate.ReplayGluingRows.Block324.Sh\
      aredRowsc2abe0806c6e.MaskMoves.Part0001.maskMove147 v09975/EN.Certificate.ReplayGluingRo\
      ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove440;v12758/EN.Certificate.\
      ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove150 v13614/E\
      N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMo\
      ve443;v12765/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
      art0001.maskMove151 v13554/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
      6e.MaskMoves.Part0003.maskMove444;v12788/EN.Certificate.ReplayGluingRows.Block324.Shared\
      Rowsc2abe0806c6e.MaskMoves.Part0001.maskMove152 v13548/EN.Certificate.ReplayGluingRows.B\
      lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove443;v12772/EN.Certificate.Repl\
      ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove151 v13581/EN.Ce\
      rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove44\
      3;v12779/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
      001.maskMove151 v13587/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
      askMoves.Part0003.maskMove444;v12442/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
      c2abe0806c6e.MaskMoves.Part0001.maskMove172 v12718/EN.Certificate.ReplayGluingRows.Block\
      324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove456;v12403/EN.Certificate.ReplayGl\
      uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove172 v12698/EN.Certif\
      icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove455;v1\
      2367/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.\
      maskMove174 v12725/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
      oves.Part0003.maskMove456;v12367/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
      e0806c6e.MaskMoves.Part0001.maskMove175 v12634/EN.Certificate.ReplayGluingRows.Block324.\
      SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove455;v12419/EN.Certificate.ReplayGluing\
      Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove174 v12729/EN.Certificat\
      e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove456;v13014\
      /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.mask\
      Move178 v13817/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
      .Part0003.maskMove458;v12976/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
      6c6e.MaskMoves.Part0001.maskMove179 v13757/EN.Certificate.ReplayGluingRows.Block324.Shar\
      edRowsc2abe0806c6e.MaskMoves.Part0003.maskMove459;v12919/EN.Certificate.ReplayGluingRows\
      .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove178 v13751/EN.Certificate.Re\
      playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove458;v12951/EN.\
      Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove\
      179 v13784/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
      t0003.maskMove458;v12865/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
      .MaskMoves.Part0001.maskMove179 v13652/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
      wsc2abe0806c6e.MaskMoves.Part0003.maskMove458;v12995/EN.Certificate.ReplayGluingRows.Blo\
      ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove179 v13790/EN.Certificate.Replay\
      GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove459;v09961/EN.Cert\
      ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove211 \
      v11054/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
      3.maskMove506;v09884/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
      kMoves.Part0001.maskMove211 v11027/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
      abe0806c6e.MaskMoves.Part0003.maskMove506;v10017/EN.Certificate.ReplayGluingRows.Block32\
      4.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove211 v11059/EN.Certificate.ReplayGlui\
      ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove507;v09926/EN.Certific\
      ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove211 v110\
      27/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.ma\
      skMove508;v10024/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
      es.Part0001.maskMove211 v11059/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
      806c6e.MaskMoves.Part0003.maskMove509;v13614/EN.Certificate.ReplayGluingRows.Block324.Sh\
      aredRowsc2abe0806c6e.MaskMoves.Part0001.maskMove214 v14047/EN.Certificate.ReplayGluingRo\
      ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove511;v13561/EN.Certificate.\
      ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove215 v13928/E\
      N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMo\
      ve512;v13515/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
      art0001.maskMove214 v14001/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
      6e.MaskMoves.Part0003.maskMove511;v13595/EN.Certificate.ReplayGluingRows.Block324.Shared\
      Rowsc2abe0806c6e.MaskMoves.Part0001.maskMove214 v14020/EN.Certificate.ReplayGluingRows.B\
      lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove512;v13514/EN.Certificate.Repl\
      ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove215 v13890/EN.Ce\
      rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove51\
      1;v13594/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
      001.maskMove215 v13960/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
      askMoves.Part0004.maskMove512;v12718/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
      c2abe0806c6e.MaskMoves.Part0001.maskMove229 v13450/EN.Certificate.ReplayGluingRows.Block\
      324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove526;v12665/EN.Certificate.ReplayGl\
      uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove229 v13437/EN.Certif\
      icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove526;v1\
      2730/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.\
      maskMove228 v13455/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
      oves.Part0004.maskMove527;v12641/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
      e0806c6e.MaskMoves.Part0001.maskMove228 v13412/EN.Certificate.ReplayGluingRows.Block324.\
      SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove525;v12690/EN.Certificate.ReplayGluing\
      Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove229 v13437/EN.Certificat\
      e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove528;v12743\
      /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.mask\
      Move229 v13455/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
      .Part0004.maskMove529;v13817/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
      6c6e.MaskMoves.Part0001.maskMove236 v14323/EN.Certificate.ReplayGluingRows.Block324.Shar\
      edRowsc2abe0806c6e.MaskMoves.Part0004.maskMove532;v13764/EN.Certificate.ReplayGluingRows\
      .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove237 v14204/EN.Certificate.Re\
      playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove533;v13718/EN.\
      Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove\
      236 v14277/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
      t0004.maskMove532;v13798/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
      .MaskMoves.Part0001.maskMove236 v14296/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
      wsc2abe0806c6e.MaskMoves.Part0004.maskMove533;v13658/EN.Certificate.ReplayGluingRows.Blo\
      ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove237 v14097/EN.Certificate.Replay\
      GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove533;v13717/EN.Cert\
      ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove237 \
      v14166/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
      4.maskMove532;v13797/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
      kMoves.Part0001.maskMove237 v14236/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
      abe0806c6e.MaskMoves.Part0004.maskMove533;v02263/EN.Certificate.ReplayGluingRows.Block32\
      4.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove14;v02131/EN.Certificate.ReplayGluin\
      gRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove14;v02184/EN.Certificat\
      e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove15"

/-- The block column at an offset from column 000 in row 040. -/
noncomputable def Row040From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 040 from column 000. -/
abbrev Row040From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 40) (Row040From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row040From000Witnesses[j.val]?.getD []) (Row040From000[j.val]?.getD ([], [])).1 = true

theorem Row040From000Slice0Cell0 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (0 : Fin ((55 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template168
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice0Cell1 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (0 : Fin ((55 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template168
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice0Cell2 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (0 : Fin ((55 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template168
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice0Cell3 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (0 : Fin ((55 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template168
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice0Cell4 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (0 : Fin ((55 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template168
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice0Cell5 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (0 : Fin ((55 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template169
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice0Cell6 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (0 : Fin ((55 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template170
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice0Cell7 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (0 : Fin ((55 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template169
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice0Cell8 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (0 : Fin ((55 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template170
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice0Cell9 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (0 : Fin ((55 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template169
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice0Cell10 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (0 : Fin ((55 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template170
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice0Cell11 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (0 : Fin ((55 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template170
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice0Cell12 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (0 : Fin ((55 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template171
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice0Cell13 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (0 : Fin ((55 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template171
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice0Cell14 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (0 : Fin ((55 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template171
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice0Cell15 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (0 : Fin ((55 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template171
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice0 : ∀ j : Fin (indexSliceWidth 55 (0 : Fin ((55 + 15) / 16))),
    Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice (0 : Fin ((55 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row040From000Slice0Cell0
  · exact Row040From000Slice0Cell1
  · exact Row040From000Slice0Cell2
  · exact Row040From000Slice0Cell3
  · exact Row040From000Slice0Cell4
  · exact Row040From000Slice0Cell5
  · exact Row040From000Slice0Cell6
  · exact Row040From000Slice0Cell7
  · exact Row040From000Slice0Cell8
  · exact Row040From000Slice0Cell9
  · exact Row040From000Slice0Cell10
  · exact Row040From000Slice0Cell11
  · exact Row040From000Slice0Cell12
  · exact Row040From000Slice0Cell13
  · exact Row040From000Slice0Cell14
  · exact Row040From000Slice0Cell15

theorem Row040From000Slice1Cell0 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (1 : Fin ((55 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template171
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice1Cell1 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (1 : Fin ((55 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template172
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice1Cell2 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (1 : Fin ((55 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template172
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice1Cell3 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (1 : Fin ((55 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template172
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice1Cell4 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (1 : Fin ((55 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template172
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice1Cell5 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (1 : Fin ((55 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template172
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice1Cell6 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (1 : Fin ((55 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template173
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice1Cell7 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (1 : Fin ((55 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template173
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice1Cell8 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (1 : Fin ((55 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template173
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice1Cell9 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (1 : Fin ((55 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template173
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice1Cell10 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (1 : Fin ((55 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template173
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice1Cell11 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (1 : Fin ((55 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template173
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice1Cell12 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (1 : Fin ((55 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template174
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice1Cell13 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (1 : Fin ((55 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template174
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice1Cell14 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (1 : Fin ((55 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template174
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice1Cell15 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (1 : Fin ((55 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template174
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice1 : ∀ j : Fin (indexSliceWidth 55 (1 : Fin ((55 + 15) / 16))),
    Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice (1 : Fin ((55 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row040From000Slice1Cell0
  · exact Row040From000Slice1Cell1
  · exact Row040From000Slice1Cell2
  · exact Row040From000Slice1Cell3
  · exact Row040From000Slice1Cell4
  · exact Row040From000Slice1Cell5
  · exact Row040From000Slice1Cell6
  · exact Row040From000Slice1Cell7
  · exact Row040From000Slice1Cell8
  · exact Row040From000Slice1Cell9
  · exact Row040From000Slice1Cell10
  · exact Row040From000Slice1Cell11
  · exact Row040From000Slice1Cell12
  · exact Row040From000Slice1Cell13
  · exact Row040From000Slice1Cell14
  · exact Row040From000Slice1Cell15

theorem Row040From000Slice2Cell0 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (2 : Fin ((55 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template174
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice2Cell1 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (2 : Fin ((55 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template175
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice2Cell2 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (2 : Fin ((55 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template175
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice2Cell3 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (2 : Fin ((55 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template175
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice2Cell4 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (2 : Fin ((55 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template175
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice2Cell5 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (2 : Fin ((55 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template175
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice2Cell6 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (2 : Fin ((55 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template175
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice2Cell7 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (2 : Fin ((55 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template176
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice2Cell8 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (2 : Fin ((55 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template176
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice2Cell9 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (2 : Fin ((55 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template176
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice2Cell10 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (2 : Fin ((55 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template176
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice2Cell11 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (2 : Fin ((55 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template176
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice2Cell12 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (2 : Fin ((55 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template176
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice2Cell13 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (2 : Fin ((55 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice2Cell14 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (2 : Fin ((55 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice2Cell15 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (2 : Fin ((55 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice2 : ∀ j : Fin (indexSliceWidth 55 (2 : Fin ((55 + 15) / 16))),
    Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice (2 : Fin ((55 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row040From000Slice2Cell0
  · exact Row040From000Slice2Cell1
  · exact Row040From000Slice2Cell2
  · exact Row040From000Slice2Cell3
  · exact Row040From000Slice2Cell4
  · exact Row040From000Slice2Cell5
  · exact Row040From000Slice2Cell6
  · exact Row040From000Slice2Cell7
  · exact Row040From000Slice2Cell8
  · exact Row040From000Slice2Cell9
  · exact Row040From000Slice2Cell10
  · exact Row040From000Slice2Cell11
  · exact Row040From000Slice2Cell12
  · exact Row040From000Slice2Cell13
  · exact Row040From000Slice2Cell14
  · exact Row040From000Slice2Cell15

theorem Row040From000Slice3Cell0 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (3 : Fin ((55 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (3 : Fin ((55 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (3 : Fin ((55 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (3 : Fin ((55 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice3Cell1 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (3 : Fin ((55 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (3 : Fin ((55 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (3 : Fin ((55 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (3 : Fin ((55 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice3Cell2 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (3 : Fin ((55 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (3 : Fin ((55 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (3 : Fin ((55 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (3 : Fin ((55 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice3Cell3 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (3 : Fin ((55 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (3 : Fin ((55 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (3 : Fin ((55 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (3 : Fin ((55 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice3Cell4 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (3 : Fin ((55 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (3 : Fin ((55 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template178
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (3 : Fin ((55 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (3 : Fin ((55 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice3Cell5 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (3 : Fin ((55 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (3 : Fin ((55 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template178
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (3 : Fin ((55 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (3 : Fin ((55 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice3Cell6 : Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice
    (3 : Fin ((55 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 40) (Row040From000Column (indexAfter
    (n := 95) 40 (indexFromSlice (3 : Fin ((55 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template178
      (Row040From000Witnesses[(indexAfter (n := 95) 40 (indexFromSlice (3 : Fin ((55 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row040From000[(indexAfter (n := 95) 40 (indexFromSlice (3 : Fin ((55 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row040From000Slice3 : ∀ j : Fin (indexSliceWidth 55 (3 : Fin ((55 + 15) / 16))),
    Row040From000Claim (indexAfter (n := 95) 40 (indexFromSlice (3 : Fin ((55 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row040From000Slice3Cell0
  · exact Row040From000Slice3Cell1
  · exact Row040From000Slice3Cell2
  · exact Row040From000Slice3Cell3
  · exact Row040From000Slice3Cell4
  · exact Row040From000Slice3Cell5
  · exact Row040From000Slice3Cell6

theorem Row040From000Tail : ∀ j : Fin 55, Row040From000Claim (indexAfter (n := 95) 40 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row040From000Slice0
  · exact Row040From000Slice1
  · exact Row040From000Slice2
  · exact Row040From000Slice3

theorem Row040From000Check : ∀ j : Fin 95, 40 ≤ j.val + 0 → Row040From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 40) Row040From000Tail j hupper


theorem Row040From000OK (j : Fin 95) (hupper : 40 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 40).val] = some F ∧
      decodeFlag root block.flags[(Row040From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row040From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row040From000Check j hupper)



/-- The pattern keys and flag relabelings for row 041 starting at column 000. -/
noncomputable def Row041From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09181 v12139;v09194 v12151;v09188 v12145;v09207 v121\
    57;v02111;v08625 v09989;v02032;v08618 v09982;v02069;v08558 v09996;v08584 v10003;v12784 v13562;\
    v12770 v13535;v12750 v13522;v12763 v13529;v12777 v13541;v12397 v12705;v12374 v12673;v12343 v12\
    680;v12343 v12602;v12385 v12691;v12912 v13765;v12898 v13738;v12878 v13725;v12891 v13732;v1284\
    0 v13638;v12905 v13744;v09870 v11009;v09856 v10996;v09891 v11034;v09863 v11003;v09898 v11041;v\
    13501 v13994;v13487 v13909;v13461 v13967;v13475 v13980;v13481 v13855;v13494 v13941;v12658 v134\
    27;v12647 v13417;v12659 v13428;v12595 v13396;v12651 v13421;v12666 v13438;v13704 v14270;v13690 \
    v14185;v13664 v14243;v13678 v14256;v13631 v14078;v13684 v14131;v13697 v14217;v02110;v02031;v02\
    068"

/-- The serialization and relabeling witnesses for row 041 from column 000. -/
noncomputable def Row041From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09181/EN.Certificate.ReplayGluingRows.Block324.Share\
    dRowsc2abe0806c6e.MaskMoves.Part0000.maskMove109 v12139/EN.Certificate.ReplayGluingRows.Block3\
    24.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove388;v09194/EN.Certificate.ReplayGluingRow\
    s.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove109 v12151/EN.Certificate.ReplayG\
    luingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove388;v09188/EN.Certificate\
    .ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove110 v12145/EN.Cer\
    tificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove389;v0920\
    7/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove1\
    10 v12157/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.m\
    askMove389;v02111/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Pa\
    rt0000.maskMove14;v08625/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0001.maskMove146 v09989/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0003.maskMove440;v02032/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0000.maskMove14;v08618/EN.Certificate.ReplayGluingRows.Block324.Share\
    dRowsc2abe0806c6e.MaskMoves.Part0001.maskMove146 v09982/EN.Certificate.ReplayGluingRows.Block3\
    24.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove440;v02069/EN.Certificate.ReplayGluingRow\
    s.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove14;v08558/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove146 v09996/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove440;v08584/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove146 v10003\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove44\
    0;v12784/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.ma\
    skMove152 v13562/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0003.maskMove443;v12770/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0001.maskMove152 v13535/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0003.maskMove444;v12750/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0001.maskMove152 v13522/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0003.maskMove443;v12763/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove152 v13529/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove443;v12777/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove152 v13541/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove443;v12397/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove172 v127\
    05/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove\
    455;v12374/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.\
    maskMove172 v12673/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0003.maskMove455;v12343/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0001.maskMove172 v12680/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0003.maskMove455;v12343/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0001.maskMove173 v12602/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0003.maskMove455;v12385/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove172 v12691/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove455;v12912/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove178 v13765/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove458;v12898/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove178 v1\
    3738/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMo\
    ve459;v12878/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    1.maskMove178 v13725/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0003.maskMove458;v12891/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0001.maskMove178 v13732/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0003.maskMove458;v12840/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0001.maskMove178 v13638/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove458;v12905/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove178 v13744/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove458;v09870/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove211 v11009/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove506;v09856/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove211 \
    v10996/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.mask\
    Move506;v09891/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    001.maskMove211 v11034/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0003.maskMove506;v09863/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0001.maskMove211 v11003/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0003.maskMove506;v09898/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0001.maskMove211 v11041/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove506;v13501/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove214 v13994/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove511;v13487/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove214 v13909/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove511;v13461\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove21\
    4 v13967/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.ma\
    skMove511;v13475/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0001.maskMove214 v13980/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0003.maskMove511;v13481/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0001.maskMove215 v13855/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0003.maskMove511;v13494/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0001.maskMove214 v13941/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove511;v12658/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove229 v13427/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove526;v12647/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove229 v13417/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove526;v126\
    59/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove\
    228 v13428/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.\
    maskMove522;v12595/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0001.maskMove228 v13396/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0004.maskMove522;v12651/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0001.maskMove229 v13421/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0004.maskMove526;v12666/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0001.maskMove228 v13438/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove522;v13704/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove236 v14270/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove532;v13690/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove236 v14185/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove532;v1\
    3664/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMo\
    ve236 v14243/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    4.maskMove532;v13678/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0001.maskMove236 v14256/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0004.maskMove532;v13631/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0001.maskMove236 v14078/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0004.maskMove532;v13684/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove237 v14131/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove532;v13697/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove236 v14217/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove532;v02110/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove14;v02031/EN\
    .Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove14;v0\
    2068/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMo\
    ve14"

/-- The block column at an offset from column 000 in row 041. -/
noncomputable def Row041From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 041 from column 000. -/
abbrev Row041From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 41) (Row041From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row041From000Witnesses[j.val]?.getD []) (Row041From000[j.val]?.getD ([], [])).1 = true

theorem Row041From000Slice0Cell0 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (0 : Fin ((54 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template168
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice0Cell1 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (0 : Fin ((54 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template168
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice0Cell2 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (0 : Fin ((54 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template168
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice0Cell3 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (0 : Fin ((54 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template168
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice0Cell4 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (0 : Fin ((54 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template169
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice0Cell5 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (0 : Fin ((54 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template170
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice0Cell6 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (0 : Fin ((54 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template169
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice0Cell7 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (0 : Fin ((54 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template170
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice0Cell8 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (0 : Fin ((54 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template169
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice0Cell9 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (0 : Fin ((54 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template170
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice0Cell10 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (0 : Fin ((54 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template170
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice0Cell11 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (0 : Fin ((54 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template171
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice0Cell12 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (0 : Fin ((54 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template171
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice0Cell13 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (0 : Fin ((54 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template171
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice0Cell14 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (0 : Fin ((54 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template171
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice0Cell15 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (0 : Fin ((54 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template171
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice0 : ∀ j : Fin (indexSliceWidth 54 (0 : Fin ((54 + 15) / 16))),
    Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice (0 : Fin ((54 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row041From000Slice0Cell0
  · exact Row041From000Slice0Cell1
  · exact Row041From000Slice0Cell2
  · exact Row041From000Slice0Cell3
  · exact Row041From000Slice0Cell4
  · exact Row041From000Slice0Cell5
  · exact Row041From000Slice0Cell6
  · exact Row041From000Slice0Cell7
  · exact Row041From000Slice0Cell8
  · exact Row041From000Slice0Cell9
  · exact Row041From000Slice0Cell10
  · exact Row041From000Slice0Cell11
  · exact Row041From000Slice0Cell12
  · exact Row041From000Slice0Cell13
  · exact Row041From000Slice0Cell14
  · exact Row041From000Slice0Cell15

theorem Row041From000Slice1Cell0 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (1 : Fin ((54 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template172
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice1Cell1 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (1 : Fin ((54 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template172
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice1Cell2 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (1 : Fin ((54 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template172
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice1Cell3 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (1 : Fin ((54 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template172
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice1Cell4 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (1 : Fin ((54 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template172
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice1Cell5 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (1 : Fin ((54 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template173
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice1Cell6 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (1 : Fin ((54 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template173
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice1Cell7 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (1 : Fin ((54 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template173
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice1Cell8 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (1 : Fin ((54 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template173
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice1Cell9 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (1 : Fin ((54 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template173
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice1Cell10 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (1 : Fin ((54 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template173
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice1Cell11 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (1 : Fin ((54 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template174
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice1Cell12 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (1 : Fin ((54 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template174
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice1Cell13 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (1 : Fin ((54 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template174
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice1Cell14 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (1 : Fin ((54 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template174
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice1Cell15 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (1 : Fin ((54 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template174
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice1 : ∀ j : Fin (indexSliceWidth 54 (1 : Fin ((54 + 15) / 16))),
    Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice (1 : Fin ((54 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row041From000Slice1Cell0
  · exact Row041From000Slice1Cell1
  · exact Row041From000Slice1Cell2
  · exact Row041From000Slice1Cell3
  · exact Row041From000Slice1Cell4
  · exact Row041From000Slice1Cell5
  · exact Row041From000Slice1Cell6
  · exact Row041From000Slice1Cell7
  · exact Row041From000Slice1Cell8
  · exact Row041From000Slice1Cell9
  · exact Row041From000Slice1Cell10
  · exact Row041From000Slice1Cell11
  · exact Row041From000Slice1Cell12
  · exact Row041From000Slice1Cell13
  · exact Row041From000Slice1Cell14
  · exact Row041From000Slice1Cell15

theorem Row041From000Slice2Cell0 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (2 : Fin ((54 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template175
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice2Cell1 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (2 : Fin ((54 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template175
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice2Cell2 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (2 : Fin ((54 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template175
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice2Cell3 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (2 : Fin ((54 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template175
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice2Cell4 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (2 : Fin ((54 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template175
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice2Cell5 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (2 : Fin ((54 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template175
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice2Cell6 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (2 : Fin ((54 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template176
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice2Cell7 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (2 : Fin ((54 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template176
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice2Cell8 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (2 : Fin ((54 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template176
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice2Cell9 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (2 : Fin ((54 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template176
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice2Cell10 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (2 : Fin ((54 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template176
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice2Cell11 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (2 : Fin ((54 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template176
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice2Cell12 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (2 : Fin ((54 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice2Cell13 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (2 : Fin ((54 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice2Cell14 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (2 : Fin ((54 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice2Cell15 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (2 : Fin ((54 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice2 : ∀ j : Fin (indexSliceWidth 54 (2 : Fin ((54 + 15) / 16))),
    Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice (2 : Fin ((54 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row041From000Slice2Cell0
  · exact Row041From000Slice2Cell1
  · exact Row041From000Slice2Cell2
  · exact Row041From000Slice2Cell3
  · exact Row041From000Slice2Cell4
  · exact Row041From000Slice2Cell5
  · exact Row041From000Slice2Cell6
  · exact Row041From000Slice2Cell7
  · exact Row041From000Slice2Cell8
  · exact Row041From000Slice2Cell9
  · exact Row041From000Slice2Cell10
  · exact Row041From000Slice2Cell11
  · exact Row041From000Slice2Cell12
  · exact Row041From000Slice2Cell13
  · exact Row041From000Slice2Cell14
  · exact Row041From000Slice2Cell15

theorem Row041From000Slice3Cell0 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (3 : Fin ((54 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (3 : Fin ((54 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (3 : Fin ((54 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (3 : Fin ((54 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice3Cell1 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (3 : Fin ((54 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (3 : Fin ((54 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (3 : Fin ((54 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (3 : Fin ((54 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice3Cell2 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (3 : Fin ((54 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (3 : Fin ((54 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (3 : Fin ((54 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (3 : Fin ((54 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice3Cell3 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (3 : Fin ((54 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (3 : Fin ((54 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template178
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (3 : Fin ((54 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (3 : Fin ((54 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice3Cell4 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (3 : Fin ((54 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (3 : Fin ((54 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template178
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (3 : Fin ((54 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (3 : Fin ((54 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice3Cell5 : Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice
    (3 : Fin ((54 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 41) (Row041From000Column (indexAfter
    (n := 95) 41 (indexFromSlice (3 : Fin ((54 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template178
      (Row041From000Witnesses[(indexAfter (n := 95) 41 (indexFromSlice (3 : Fin ((54 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row041From000[(indexAfter (n := 95) 41 (indexFromSlice (3 : Fin ((54 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row041From000Slice3 : ∀ j : Fin (indexSliceWidth 54 (3 : Fin ((54 + 15) / 16))),
    Row041From000Claim (indexAfter (n := 95) 41 (indexFromSlice (3 : Fin ((54 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row041From000Slice3Cell0
  · exact Row041From000Slice3Cell1
  · exact Row041From000Slice3Cell2
  · exact Row041From000Slice3Cell3
  · exact Row041From000Slice3Cell4
  · exact Row041From000Slice3Cell5

theorem Row041From000Tail : ∀ j : Fin 54, Row041From000Claim (indexAfter (n := 95) 41 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row041From000Slice0
  · exact Row041From000Slice1
  · exact Row041From000Slice2
  · exact Row041From000Slice3

theorem Row041From000Check : ∀ j : Fin 95, 41 ≤ j.val + 0 → Row041From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 41) Row041From000Tail j hupper


theorem Row041From000OK (j : Fin 95) (hupper : 41 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 41).val] = some F ∧
      decodeFlag root block.flags[(Row041From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row041From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row041From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows040From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 042 starting at column 000. -/
noncomputable def Row042From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09275 v12183;v09234 v12151;v09288 v12188;v0218\
      5;v08565 v10017;v02069;v08558 v09996;v02153;v08540 v10031;v08546 v10038;v12772 v13595;v1\
      2805 v13540;v12763 v13529;v12799 v13569;v12809 v13575;v12367 v12730;v12343 v12680;v1233\
      7 v12712;v12350 v12609;v12355 v12719;v12951 v13798;v12938 v13743;v12891 v13732;v12932 v1\
      3772;v12846 v13645;v12944 v13778;v09968 v11059;v09891 v11034;v10031 v11066;v09933 v11041\
      \x3bv10038 v11072;v13581 v14020;v13540 v13916;v13475 v13980;v13569 v14008;v13493 v13869;\
      v13575 v13948;v12725 v13455;v12659 v13428;v12712 v13445;v12609 v13403;v12697 v13438;v127\
      19 v13451;v13784 v14296;v13743 v14192;v13678 v14256;v13772 v14284;v13645 v14085;v13696 v\
      14145;v13778 v14224;v02184;v02068;v02152"

/-- The serialization and relabeling witnesses for row 042 from column 000. -/
noncomputable def Row042From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09275/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0000.maskMove109 v12183/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove388;v09234/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove110 v12151/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove391;v09288/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove110 v12188/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove389;v021\
    85/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove\
    14;v08565/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.m\
    askMove146 v10017/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Pa\
    rt0003.maskMove440;v02069/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mask\
    Moves.Part0000.maskMove14;v08558/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0001.maskMove146 v09996/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0003.maskMove440;v02153/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0000.maskMove14;v08540/EN.Certificate.ReplayGluingRows.Block3\
    24.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove146 v10031/EN.Certificate.ReplayGluingRow\
    s.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove440;v08546/EN.Certificate.ReplayG\
    luingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove146 v10038/EN.Certificate\
    .ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove440;v12772/EN.Cer\
    tificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove150 v1359\
    5/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove4\
    43;v12805/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.m\
    askMove152 v13540/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Pa\
    rt0003.maskMove444;v12763/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mask\
    Moves.Part0001.maskMove152 v13529/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806\
    c6e.MaskMoves.Part0003.maskMove443;v12799/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc\
    2abe0806c6e.MaskMoves.Part0001.maskMove152 v13569/EN.Certificate.ReplayGluingRows.Block324.Sha\
    redRowsc2abe0806c6e.MaskMoves.Part0003.maskMove443;v12809/EN.Certificate.ReplayGluingRows.Bloc\
    k324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove152 v13575/EN.Certificate.ReplayGluingR\
    ows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove444;v12367/EN.Certificate.Repla\
    yGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove172 v12730/EN.Certifica\
    te.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove455;v12343/EN.C\
    ertificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove172 v12\
    680/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMov\
    e455;v12337/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001\
    .maskMove172 v12712/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.\
    Part0003.maskMove455;v12350/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Ma\
    skMoves.Part0001.maskMove172 v12609/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe08\
    06c6e.MaskMoves.Part0003.maskMove455;v12355/EN.Certificate.ReplayGluingRows.Block324.SharedRow\
    sc2abe0806c6e.MaskMoves.Part0001.maskMove172 v12719/EN.Certificate.ReplayGluingRows.Block324.S\
    haredRowsc2abe0806c6e.MaskMoves.Part0003.maskMove455;v12951/EN.Certificate.ReplayGluingRows.Bl\
    ock324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove178 v13798/EN.Certificate.ReplayGluin\
    gRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove458;v12938/EN.Certificate.Rep\
    layGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove178 v13743/EN.Certifi\
    cate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove459;v12891/EN\
    .Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove178 v\
    13732/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskM\
    ove458;v12932/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part00\
    01.maskMove178 v13772/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMove\
    s.Part0003.maskMove458;v12846/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.\
    MaskMoves.Part0001.maskMove178 v13645/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe\
    0806c6e.MaskMoves.Part0003.maskMove458;v12944/EN.Certificate.ReplayGluingRows.Block324.SharedR\
    owsc2abe0806c6e.MaskMoves.Part0001.maskMove178 v13778/EN.Certificate.ReplayGluingRows.Block324\
    .SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove459;v09968/EN.Certificate.ReplayGluingRows.\
    Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove211 v11059/EN.Certificate.ReplayGlu\
    ingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove506;v09891/EN.Certificate.R\
    eplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove211 v11034/EN.Certi\
    ficate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove506;v10031/\
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove21\
    1 v11066/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.ma\
    skMove506;v09933/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0001.maskMove211 v11041/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0003.maskMove508;v10038/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0001.maskMove211 v11072/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0003.maskMove506;v13581/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0001.maskMove214 v14020/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove511;v13540/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove215 v13916/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove511;v13475/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove214 v13980/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove511;v135\
    69/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove\
    214 v14008/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.\
    maskMove511;v13493/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0001.maskMove215 v13869/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0003.maskMove511;v13575/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0001.maskMove215 v13948/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0003.maskMove511;v12725/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0001.maskMove229 v13455/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove526;v12659/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove228 v13428/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove522;v12712/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove228 v13445/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove522;v1\
    2609/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMo\
    ve228 v13403/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    4.maskMove522;v12697/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0001.maskMove229 v13438/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0004.maskMove524;v12719/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0001.maskMove228 v13451/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0004.maskMove522;v13784/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove236 v14296/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove532;v13743/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove237 v14192/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove532;v13678/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove236 v14256/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove532;\
    v13772/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.mask\
    Move236 v14284/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    004.maskMove532;v13645/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0001.maskMove236 v14085/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0004.maskMove532;v13696/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0001.maskMove237 v14145/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0004.maskMove532;v13778/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove237 v14224/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove532;v02184/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove14;v02068/EN.Certificate.R\
    eplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove14;v02152/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove14"

/-- The block column at an offset from column 000 in row 042. -/
noncomputable def Row042From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 042 from column 000. -/
abbrev Row042From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 42) (Row042From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row042From000Witnesses[j.val]?.getD []) (Row042From000[j.val]?.getD ([], [])).1 = true

theorem Row042From000Slice0Cell0 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (0 : Fin ((53 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template168
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice0Cell1 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (0 : Fin ((53 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template168
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice0Cell2 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (0 : Fin ((53 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template168
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice0Cell3 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (0 : Fin ((53 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template169
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice0Cell4 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (0 : Fin ((53 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template170
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice0Cell5 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (0 : Fin ((53 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template169
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice0Cell6 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (0 : Fin ((53 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template170
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice0Cell7 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (0 : Fin ((53 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template169
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice0Cell8 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (0 : Fin ((53 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template170
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice0Cell9 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (0 : Fin ((53 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template170
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice0Cell10 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (0 : Fin ((53 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template171
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice0Cell11 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (0 : Fin ((53 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template171
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice0Cell12 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (0 : Fin ((53 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template171
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice0Cell13 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (0 : Fin ((53 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template171
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice0Cell14 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (0 : Fin ((53 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template171
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice0Cell15 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (0 : Fin ((53 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template172
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice0 : ∀ j : Fin (indexSliceWidth 53 (0 : Fin ((53 + 15) / 16))),
    Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice (0 : Fin ((53 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row042From000Slice0Cell0
  · exact Row042From000Slice0Cell1
  · exact Row042From000Slice0Cell2
  · exact Row042From000Slice0Cell3
  · exact Row042From000Slice0Cell4
  · exact Row042From000Slice0Cell5
  · exact Row042From000Slice0Cell6
  · exact Row042From000Slice0Cell7
  · exact Row042From000Slice0Cell8
  · exact Row042From000Slice0Cell9
  · exact Row042From000Slice0Cell10
  · exact Row042From000Slice0Cell11
  · exact Row042From000Slice0Cell12
  · exact Row042From000Slice0Cell13
  · exact Row042From000Slice0Cell14
  · exact Row042From000Slice0Cell15

theorem Row042From000Slice1Cell0 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (1 : Fin ((53 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template172
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice1Cell1 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (1 : Fin ((53 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template172
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice1Cell2 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (1 : Fin ((53 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template172
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice1Cell3 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (1 : Fin ((53 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template172
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice1Cell4 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (1 : Fin ((53 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template173
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice1Cell5 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (1 : Fin ((53 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template173
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice1Cell6 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (1 : Fin ((53 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template173
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice1Cell7 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (1 : Fin ((53 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template173
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice1Cell8 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (1 : Fin ((53 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template173
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice1Cell9 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (1 : Fin ((53 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template173
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice1Cell10 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (1 : Fin ((53 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template174
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice1Cell11 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (1 : Fin ((53 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template174
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice1Cell12 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (1 : Fin ((53 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template174
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice1Cell13 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (1 : Fin ((53 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template174
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice1Cell14 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (1 : Fin ((53 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template174
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice1Cell15 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (1 : Fin ((53 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template175
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice1 : ∀ j : Fin (indexSliceWidth 53 (1 : Fin ((53 + 15) / 16))),
    Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice (1 : Fin ((53 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row042From000Slice1Cell0
  · exact Row042From000Slice1Cell1
  · exact Row042From000Slice1Cell2
  · exact Row042From000Slice1Cell3
  · exact Row042From000Slice1Cell4
  · exact Row042From000Slice1Cell5
  · exact Row042From000Slice1Cell6
  · exact Row042From000Slice1Cell7
  · exact Row042From000Slice1Cell8
  · exact Row042From000Slice1Cell9
  · exact Row042From000Slice1Cell10
  · exact Row042From000Slice1Cell11
  · exact Row042From000Slice1Cell12
  · exact Row042From000Slice1Cell13
  · exact Row042From000Slice1Cell14
  · exact Row042From000Slice1Cell15

theorem Row042From000Slice2Cell0 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (2 : Fin ((53 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template175
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice2Cell1 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (2 : Fin ((53 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template175
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice2Cell2 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (2 : Fin ((53 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template175
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice2Cell3 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (2 : Fin ((53 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template175
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice2Cell4 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (2 : Fin ((53 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template175
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice2Cell5 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (2 : Fin ((53 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template176
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice2Cell6 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (2 : Fin ((53 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template176
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice2Cell7 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (2 : Fin ((53 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template176
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice2Cell8 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (2 : Fin ((53 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template176
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice2Cell9 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (2 : Fin ((53 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template176
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice2Cell10 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (2 : Fin ((53 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template176
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice2Cell11 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (2 : Fin ((53 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice2Cell12 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (2 : Fin ((53 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice2Cell13 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (2 : Fin ((53 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice2Cell14 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (2 : Fin ((53 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice2Cell15 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (2 : Fin ((53 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice2 : ∀ j : Fin (indexSliceWidth 53 (2 : Fin ((53 + 15) / 16))),
    Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice (2 : Fin ((53 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row042From000Slice2Cell0
  · exact Row042From000Slice2Cell1
  · exact Row042From000Slice2Cell2
  · exact Row042From000Slice2Cell3
  · exact Row042From000Slice2Cell4
  · exact Row042From000Slice2Cell5
  · exact Row042From000Slice2Cell6
  · exact Row042From000Slice2Cell7
  · exact Row042From000Slice2Cell8
  · exact Row042From000Slice2Cell9
  · exact Row042From000Slice2Cell10
  · exact Row042From000Slice2Cell11
  · exact Row042From000Slice2Cell12
  · exact Row042From000Slice2Cell13
  · exact Row042From000Slice2Cell14
  · exact Row042From000Slice2Cell15

theorem Row042From000Slice3Cell0 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (3 : Fin ((53 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (3 : Fin ((53 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (3 : Fin ((53 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (3 : Fin ((53 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice3Cell1 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (3 : Fin ((53 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (3 : Fin ((53 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (3 : Fin ((53 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (3 : Fin ((53 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice3Cell2 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (3 : Fin ((53 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (3 : Fin ((53 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template178
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (3 : Fin ((53 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (3 : Fin ((53 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice3Cell3 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (3 : Fin ((53 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (3 : Fin ((53 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template178
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (3 : Fin ((53 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (3 : Fin ((53 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice3Cell4 : Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice
    (3 : Fin ((53 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 42) (Row042From000Column (indexAfter
    (n := 95) 42 (indexFromSlice (3 : Fin ((53 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template178
      (Row042From000Witnesses[(indexAfter (n := 95) 42 (indexFromSlice (3 : Fin ((53 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row042From000[(indexAfter (n := 95) 42 (indexFromSlice (3 : Fin ((53 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row042From000Slice3 : ∀ j : Fin (indexSliceWidth 53 (3 : Fin ((53 + 15) / 16))),
    Row042From000Claim (indexAfter (n := 95) 42 (indexFromSlice (3 : Fin ((53 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row042From000Slice3Cell0
  · exact Row042From000Slice3Cell1
  · exact Row042From000Slice3Cell2
  · exact Row042From000Slice3Cell3
  · exact Row042From000Slice3Cell4

theorem Row042From000Tail : ∀ j : Fin 53, Row042From000Claim (indexAfter (n := 95) 42 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row042From000Slice0
  · exact Row042From000Slice1
  · exact Row042From000Slice2
  · exact Row042From000Slice3

theorem Row042From000Check : ∀ j : Fin 95, 42 ≤ j.val + 0 → Row042From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 42) Row042From000Tail j hupper


theorem Row042From000OK (j : Fin 95) (hupper : 42 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 42).val] = some F ∧
      decodeFlag root block.flags[(Row042From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row042From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row042From000Check j hupper)



/-- The pattern keys and flag relabelings for row 043 starting at column 000. -/
noncomputable def Row043From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09227 v12145;v09255 v12170;v02132;v08638 v09884;v0\
    2053;v08632 v09877;v02069;v08558 v09891;v08584 v09898;v12788 v13515;v12770 v13487;v12756 v1346\
    8;v12763 v13475;v12777 v13494;v12403 v12665;v12380 v12652;v12343 v12659;v12343 v12595;v12385 v\
    12666;v12919 v13718;v12898 v13690;v12884 v13671;v12891 v13678;v12840 v13631;v12905 v13697;v099\
    54 v11027;v09877 v11016;v09996 v11034;v09919 v11022;v10003 v11041;v13548 v14001;v13535 v13909;\
    v13468 v13974;v13529 v13980;v13486 v13862;v13541 v13941;v12698 v13437;v12652 v13422;v12680 v13\
    428;v12602 v13396;v12686 v13434;v12691 v13438;v13751 v14277;v13738 v14185;v13671 v14250;v1373\
    2 v14256;v13638 v14078;v13689 v14138;v13744 v14217;v02131;v02052;v02068"

/-- The serialization and relabeling witnesses for row 043 from column 000. -/
noncomputable def Row043From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09227/EN.Certificate.ReplayGluingRows.Block324.Sha\
    redRowsc2abe0806c6e.MaskMoves.Part0000.maskMove109 v12145/EN.Certificate.ReplayGluingRows.Bloc\
    k324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove392;v09255/EN.Certificate.ReplayGluingR\
    ows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove109 v12170/EN.Certificate.Repla\
    yGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove390;v02132/EN.Certifica\
    te.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove15;v08638/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove147 v098\
    84/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove\
    440;v02053/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.\
    maskMove14;v08632/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Pa\
    rt0001.maskMove146 v09877/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mask\
    Moves.Part0003.maskMove440;v02069/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806\
    c6e.MaskMoves.Part0000.maskMove15;v08558/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0001.maskMove147 v09891/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0003.maskMove440;v08584/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove147 v09898/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove440;v12788/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove153 v13515/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove443;v12770/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove153 v134\
    87/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove\
    443;v12756/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.\
    maskMove152 v13468/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0003.maskMove443;v12763/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0001.maskMove153 v13475/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0003.maskMove443;v12777/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0001.maskMove153 v13494/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0003.maskMove443;v12403/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove174 v12665/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove456;v12380/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove172 v12652/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove455;v12343/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove174 v1\
    2659/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMo\
    ve455;v12343/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    1.maskMove175 v12595/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0003.maskMove455;v12385/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0001.maskMove174 v12666/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0003.maskMove455;v12919/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0001.maskMove179 v13718/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove458;v12898/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove179 v13690/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove458;v12884/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove178 v13671/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove458;v12891/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove179 \
    v13678/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.mask\
    Move458;v12840/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    001.maskMove179 v13631/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0003.maskMove458;v12905/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0001.maskMove179 v13697/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0003.maskMove458;v09954/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0001.maskMove211 v11027/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove507;v09877/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove211 v11016/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove506;v09996/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove211 v11034/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove507;v09919\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove21\
    1 v11022/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.ma\
    skMove508;v10003/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0001.maskMove211 v11041/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0003.maskMove507;v13548/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0001.maskMove214 v14001/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0004.maskMove512;v13535/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0001.maskMove215 v13909/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove512;v13468/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove214 v13974/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove511;v13529/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove214 v13980/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove512;v134\
    86/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove\
    215 v13862/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.\
    maskMove511;v13541/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0001.maskMove214 v13941/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0004.maskMove512;v12698/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0001.maskMove228 v13437/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0004.maskMove527;v12652/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0001.maskMove228 v13422/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove522;v12680/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove228 v13428/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove523;v12602/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove228 v13396/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove523;v1\
    2686/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMo\
    ve229 v13434/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    4.maskMove528;v12691/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0001.maskMove228 v13438/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0004.maskMove523;v13751/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0001.maskMove236 v14277/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0004.maskMove533;v13738/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove237 v14185/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove533;v13671/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove236 v14250/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove532;v13732/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove236 v14256/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove533;\
    v13638/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.mask\
    Move236 v14078/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    004.maskMove533;v13689/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0001.maskMove237 v14138/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0004.maskMove532;v13744/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0001.maskMove236 v14217/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0004.maskMove533;v02131/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove15;v02052/EN.Certificate.ReplayGluingRows.\
    Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove14;v02068/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove15"

/-- The block column at an offset from column 000 in row 043. -/
noncomputable def Row043From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 043 from column 000. -/
abbrev Row043From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 43) (Row043From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row043From000Witnesses[j.val]?.getD []) (Row043From000[j.val]?.getD ([], [])).1 = true

theorem Row043From000Slice0Cell0 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (0 : Fin ((52 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template168
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice0Cell1 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (0 : Fin ((52 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template168
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice0Cell2 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (0 : Fin ((52 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template169
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice0Cell3 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (0 : Fin ((52 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template170
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice0Cell4 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (0 : Fin ((52 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template169
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice0Cell5 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (0 : Fin ((52 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template170
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice0Cell6 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (0 : Fin ((52 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template169
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice0Cell7 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (0 : Fin ((52 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template170
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice0Cell8 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (0 : Fin ((52 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template170
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice0Cell9 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (0 : Fin ((52 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template171
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice0Cell10 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (0 : Fin ((52 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template171
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice0Cell11 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (0 : Fin ((52 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template171
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice0Cell12 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (0 : Fin ((52 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template171
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice0Cell13 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (0 : Fin ((52 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template171
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice0Cell14 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (0 : Fin ((52 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template172
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice0Cell15 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (0 : Fin ((52 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template172
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice0 : ∀ j : Fin (indexSliceWidth 52 (0 : Fin ((52 + 15) / 16))),
    Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice (0 : Fin ((52 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row043From000Slice0Cell0
  · exact Row043From000Slice0Cell1
  · exact Row043From000Slice0Cell2
  · exact Row043From000Slice0Cell3
  · exact Row043From000Slice0Cell4
  · exact Row043From000Slice0Cell5
  · exact Row043From000Slice0Cell6
  · exact Row043From000Slice0Cell7
  · exact Row043From000Slice0Cell8
  · exact Row043From000Slice0Cell9
  · exact Row043From000Slice0Cell10
  · exact Row043From000Slice0Cell11
  · exact Row043From000Slice0Cell12
  · exact Row043From000Slice0Cell13
  · exact Row043From000Slice0Cell14
  · exact Row043From000Slice0Cell15

theorem Row043From000Slice1Cell0 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (1 : Fin ((52 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template172
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice1Cell1 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (1 : Fin ((52 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template172
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice1Cell2 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (1 : Fin ((52 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template172
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice1Cell3 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (1 : Fin ((52 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template173
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice1Cell4 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (1 : Fin ((52 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template173
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice1Cell5 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (1 : Fin ((52 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template173
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice1Cell6 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (1 : Fin ((52 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template173
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice1Cell7 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (1 : Fin ((52 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template173
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice1Cell8 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (1 : Fin ((52 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template173
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice1Cell9 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (1 : Fin ((52 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template174
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice1Cell10 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (1 : Fin ((52 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template174
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice1Cell11 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (1 : Fin ((52 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template174
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice1Cell12 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (1 : Fin ((52 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template174
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice1Cell13 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (1 : Fin ((52 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template174
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice1Cell14 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (1 : Fin ((52 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template175
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice1Cell15 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (1 : Fin ((52 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template175
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice1 : ∀ j : Fin (indexSliceWidth 52 (1 : Fin ((52 + 15) / 16))),
    Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice (1 : Fin ((52 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row043From000Slice1Cell0
  · exact Row043From000Slice1Cell1
  · exact Row043From000Slice1Cell2
  · exact Row043From000Slice1Cell3
  · exact Row043From000Slice1Cell4
  · exact Row043From000Slice1Cell5
  · exact Row043From000Slice1Cell6
  · exact Row043From000Slice1Cell7
  · exact Row043From000Slice1Cell8
  · exact Row043From000Slice1Cell9
  · exact Row043From000Slice1Cell10
  · exact Row043From000Slice1Cell11
  · exact Row043From000Slice1Cell12
  · exact Row043From000Slice1Cell13
  · exact Row043From000Slice1Cell14
  · exact Row043From000Slice1Cell15

theorem Row043From000Slice2Cell0 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (2 : Fin ((52 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template175
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice2Cell1 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (2 : Fin ((52 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template175
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice2Cell2 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (2 : Fin ((52 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template175
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice2Cell3 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (2 : Fin ((52 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template175
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice2Cell4 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (2 : Fin ((52 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template176
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice2Cell5 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (2 : Fin ((52 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template176
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice2Cell6 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (2 : Fin ((52 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template176
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice2Cell7 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (2 : Fin ((52 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template176
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice2Cell8 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (2 : Fin ((52 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template176
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice2Cell9 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (2 : Fin ((52 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template176
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice2Cell10 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (2 : Fin ((52 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice2Cell11 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (2 : Fin ((52 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice2Cell12 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (2 : Fin ((52 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice2Cell13 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (2 : Fin ((52 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice2Cell14 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (2 : Fin ((52 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice2Cell15 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (2 : Fin ((52 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice2 : ∀ j : Fin (indexSliceWidth 52 (2 : Fin ((52 + 15) / 16))),
    Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice (2 : Fin ((52 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row043From000Slice2Cell0
  · exact Row043From000Slice2Cell1
  · exact Row043From000Slice2Cell2
  · exact Row043From000Slice2Cell3
  · exact Row043From000Slice2Cell4
  · exact Row043From000Slice2Cell5
  · exact Row043From000Slice2Cell6
  · exact Row043From000Slice2Cell7
  · exact Row043From000Slice2Cell8
  · exact Row043From000Slice2Cell9
  · exact Row043From000Slice2Cell10
  · exact Row043From000Slice2Cell11
  · exact Row043From000Slice2Cell12
  · exact Row043From000Slice2Cell13
  · exact Row043From000Slice2Cell14
  · exact Row043From000Slice2Cell15

theorem Row043From000Slice3Cell0 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (3 : Fin ((52 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (3 : Fin ((52 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (3 : Fin ((52 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (3 : Fin ((52 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice3Cell1 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (3 : Fin ((52 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (3 : Fin ((52 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template178
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (3 : Fin ((52 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (3 : Fin ((52 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice3Cell2 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (3 : Fin ((52 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (3 : Fin ((52 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template178
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (3 : Fin ((52 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (3 : Fin ((52 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice3Cell3 : Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice
    (3 : Fin ((52 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 43) (Row043From000Column (indexAfter
    (n := 95) 43 (indexFromSlice (3 : Fin ((52 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template178
      (Row043From000Witnesses[(indexAfter (n := 95) 43 (indexFromSlice (3 : Fin ((52 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row043From000[(indexAfter (n := 95) 43 (indexFromSlice (3 : Fin ((52 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row043From000Slice3 : ∀ j : Fin (indexSliceWidth 52 (3 : Fin ((52 + 15) / 16))),
    Row043From000Claim (indexAfter (n := 95) 43 (indexFromSlice (3 : Fin ((52 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row043From000Slice3Cell0
  · exact Row043From000Slice3Cell1
  · exact Row043From000Slice3Cell2
  · exact Row043From000Slice3Cell3

theorem Row043From000Tail : ∀ j : Fin 52, Row043From000Claim (indexAfter (n := 95) 43 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row043From000Slice0
  · exact Row043From000Slice1
  · exact Row043From000Slice2
  · exact Row043From000Slice3

theorem Row043From000Check : ∀ j : Fin 95, 43 ≤ j.val + 0 → Row043From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 43) Row043From000Tail j hupper


theorem Row043From000OK (j : Fin 95) (hupper : 43 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 43).val] = some F ∧
      decodeFlag root block.flags[(Row043From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row043From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row043From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows040From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 044 starting at column 000. -/
noncomputable def Row044From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09328 v12206;v02222;v08611 v09835;v02090;v08\
      604 v09828;v02169;v08552 v09842;v08578 v09849;v12795 v13613;v12817 v13547;v12793 v13555;\
      v12815 v13588;v12825 v13580;v12430 v12622;v12391 v12615;v12361 v12633;v12361 v12629;v124\
      14 v12640;v13021 v13816;v12982 v13750;v12926 v13758;v12957 v13791;v12871 v13651;v13001 v\
      13783;v09821 v10984;v09807 v10977;v09842 v10990;v09814 v10977;v09849 v10990;v13608 v1403\
      3;v13547 v13922;v13508 v13987;v13588 v14014;v13500 v13876;v13580 v13954;v12608 v13402;v1\
      2594 v13395;v12633 v13411;v12629 v13408;v12601 v13395;v12640 v13411;v13811 v14309;v1375\
      0 v14198;v13711 v14263;v13791 v14290;v13651 v14091;v13703 v14152;v13783 v14230;v02221;v0\
      2089;v02168"

/-- The serialization and relabeling witnesses for row 044 from column 000. -/
noncomputable def Row044From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09328/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0000.maskMove109 v12206/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove388;v02222/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove14;v08611/EN.Certificate.Repla\
    yGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove146 v09835/EN.Certifica\
    te.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove440;v02090/EN.C\
    ertificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove14;v086\
    04/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove\
    146 v09828/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.\
    maskMove440;v02169/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0000.maskMove14;v08552/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mask\
    Moves.Part0001.maskMove146 v09842/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806\
    c6e.MaskMoves.Part0003.maskMove440;v08578/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc\
    2abe0806c6e.MaskMoves.Part0001.maskMove146 v09849/EN.Certificate.ReplayGluingRows.Block324.Sha\
    redRowsc2abe0806c6e.MaskMoves.Part0003.maskMove440;v12795/EN.Certificate.ReplayGluingRows.Bloc\
    k324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove150 v13613/EN.Certificate.ReplayGluingR\
    ows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove444;v12817/EN.Certificate.Repla\
    yGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove150 v13547/EN.Certifica\
    te.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove444;v12793/EN.C\
    ertificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove152 v13\
    555/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMov\
    e443;v12815/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001\
    .maskMove152 v13588/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.\
    Part0003.maskMove443;v12825/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Ma\
    skMoves.Part0001.maskMove152 v13580/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe08\
    06c6e.MaskMoves.Part0003.maskMove444;v12430/EN.Certificate.ReplayGluingRows.Block324.SharedRow\
    sc2abe0806c6e.MaskMoves.Part0001.maskMove172 v12622/EN.Certificate.ReplayGluingRows.Block324.S\
    haredRowsc2abe0806c6e.MaskMoves.Part0003.maskMove456;v12391/EN.Certificate.ReplayGluingRows.Bl\
    ock324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove172 v12615/EN.Certificate.ReplayGluin\
    gRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove456;v12361/EN.Certificate.Rep\
    layGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove172 v12633/EN.Certifi\
    cate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove456;v12361/EN\
    .Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove173 v\
    12629/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskM\
    ove456;v12414/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part00\
    01.maskMove172 v12640/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMove\
    s.Part0003.maskMove456;v13021/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.\
    MaskMoves.Part0001.maskMove178 v13816/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe\
    0806c6e.MaskMoves.Part0003.maskMove459;v12982/EN.Certificate.ReplayGluingRows.Block324.SharedR\
    owsc2abe0806c6e.MaskMoves.Part0001.maskMove178 v13750/EN.Certificate.ReplayGluingRows.Block324\
    .SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove459;v12926/EN.Certificate.ReplayGluingRows.\
    Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove178 v13758/EN.Certificate.ReplayGlu\
    ingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove458;v12957/EN.Certificate.R\
    eplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove178 v13791/EN.Certi\
    ficate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove458;v12871/\
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove17\
    8 v13651/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.ma\
    skMove459;v13001/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0001.maskMove178 v13783/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0003.maskMove459;v09821/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0001.maskMove211 v10984/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0003.maskMove506;v09807/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0001.maskMove211 v10977/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove506;v09842/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove211 v10990/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove506;v09814/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove211 v10977/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove508;v098\
    49/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove\
    211 v10990/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.\
    maskMove508;v13608/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0001.maskMove215 v14033/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0003.maskMove511;v13547/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0001.maskMove215 v13922/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0003.maskMove511;v13508/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0001.maskMove214 v13987/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove511;v13588/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove214 v14014/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove511;v13500/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove215 v13876/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove511;v1\
    3580/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMo\
    ve215 v13954/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    3.maskMove511;v12608/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0001.maskMove229 v13402/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0004.maskMove526;v12594/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0001.maskMove229 v13395/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0004.maskMove526;v12633/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove229 v13411/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove526;v12629/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove229 v13408/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove526;v12601/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove229 v13395/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove528;\
    v12640/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.mask\
    Move229 v13411/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    004.maskMove528;v13811/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0001.maskMove237 v14309/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0004.maskMove532;v13750/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0001.maskMove237 v14198/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0004.maskMove532;v13711/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove236 v14263/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove532;v13791/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove236 v14290/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove532;v13651/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove237 v14091\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove53\
    2;v13703/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.ma\
    skMove237 v14152/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0004.maskMove532;v13783/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0001.maskMove237 v14230/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0004.maskMove532;v02221/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0000.maskMove14;v02089/EN.Certificate.ReplayGluingRows.Block324.Share\
    dRowsc2abe0806c6e.MaskMoves.Part0000.maskMove14;v02168/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove14"

/-- The block column at an offset from column 000 in row 044. -/
noncomputable def Row044From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 044 from column 000. -/
abbrev Row044From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 44) (Row044From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row044From000Witnesses[j.val]?.getD []) (Row044From000[j.val]?.getD ([], [])).1 = true

theorem Row044From000Slice0Cell0 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (0 : Fin ((51 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template168
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice0Cell1 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (0 : Fin ((51 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template169
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice0Cell2 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (0 : Fin ((51 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template170
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice0Cell3 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (0 : Fin ((51 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template169
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice0Cell4 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (0 : Fin ((51 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template170
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice0Cell5 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (0 : Fin ((51 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template169
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice0Cell6 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (0 : Fin ((51 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template170
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice0Cell7 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (0 : Fin ((51 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template170
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice0Cell8 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (0 : Fin ((51 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template171
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice0Cell9 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (0 : Fin ((51 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template171
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice0Cell10 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (0 : Fin ((51 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template171
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice0Cell11 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (0 : Fin ((51 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template171
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice0Cell12 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (0 : Fin ((51 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template171
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice0Cell13 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (0 : Fin ((51 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template172
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice0Cell14 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (0 : Fin ((51 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template172
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice0Cell15 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (0 : Fin ((51 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template172
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice0 : ∀ j : Fin (indexSliceWidth 51 (0 : Fin ((51 + 15) / 16))),
    Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice (0 : Fin ((51 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row044From000Slice0Cell0
  · exact Row044From000Slice0Cell1
  · exact Row044From000Slice0Cell2
  · exact Row044From000Slice0Cell3
  · exact Row044From000Slice0Cell4
  · exact Row044From000Slice0Cell5
  · exact Row044From000Slice0Cell6
  · exact Row044From000Slice0Cell7
  · exact Row044From000Slice0Cell8
  · exact Row044From000Slice0Cell9
  · exact Row044From000Slice0Cell10
  · exact Row044From000Slice0Cell11
  · exact Row044From000Slice0Cell12
  · exact Row044From000Slice0Cell13
  · exact Row044From000Slice0Cell14
  · exact Row044From000Slice0Cell15

theorem Row044From000Slice1Cell0 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (1 : Fin ((51 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template172
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice1Cell1 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (1 : Fin ((51 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template172
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice1Cell2 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (1 : Fin ((51 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template173
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice1Cell3 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (1 : Fin ((51 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template173
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice1Cell4 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (1 : Fin ((51 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template173
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice1Cell5 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (1 : Fin ((51 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template173
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice1Cell6 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (1 : Fin ((51 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template173
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice1Cell7 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (1 : Fin ((51 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template173
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice1Cell8 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (1 : Fin ((51 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template174
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice1Cell9 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (1 : Fin ((51 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template174
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice1Cell10 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (1 : Fin ((51 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template174
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice1Cell11 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (1 : Fin ((51 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template174
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice1Cell12 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (1 : Fin ((51 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template174
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice1Cell13 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (1 : Fin ((51 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template175
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice1Cell14 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (1 : Fin ((51 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template175
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice1Cell15 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (1 : Fin ((51 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template175
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice1 : ∀ j : Fin (indexSliceWidth 51 (1 : Fin ((51 + 15) / 16))),
    Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice (1 : Fin ((51 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row044From000Slice1Cell0
  · exact Row044From000Slice1Cell1
  · exact Row044From000Slice1Cell2
  · exact Row044From000Slice1Cell3
  · exact Row044From000Slice1Cell4
  · exact Row044From000Slice1Cell5
  · exact Row044From000Slice1Cell6
  · exact Row044From000Slice1Cell7
  · exact Row044From000Slice1Cell8
  · exact Row044From000Slice1Cell9
  · exact Row044From000Slice1Cell10
  · exact Row044From000Slice1Cell11
  · exact Row044From000Slice1Cell12
  · exact Row044From000Slice1Cell13
  · exact Row044From000Slice1Cell14
  · exact Row044From000Slice1Cell15

theorem Row044From000Slice2Cell0 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (2 : Fin ((51 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template175
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice2Cell1 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (2 : Fin ((51 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template175
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice2Cell2 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (2 : Fin ((51 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template175
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice2Cell3 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (2 : Fin ((51 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template176
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice2Cell4 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (2 : Fin ((51 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template176
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice2Cell5 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (2 : Fin ((51 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template176
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice2Cell6 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (2 : Fin ((51 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template176
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice2Cell7 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (2 : Fin ((51 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template176
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice2Cell8 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (2 : Fin ((51 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template176
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice2Cell9 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (2 : Fin ((51 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice2Cell10 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (2 : Fin ((51 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice2Cell11 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (2 : Fin ((51 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice2Cell12 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (2 : Fin ((51 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice2Cell13 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (2 : Fin ((51 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice2Cell14 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (2 : Fin ((51 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice2Cell15 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (2 : Fin ((51 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice2 : ∀ j : Fin (indexSliceWidth 51 (2 : Fin ((51 + 15) / 16))),
    Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice (2 : Fin ((51 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row044From000Slice2Cell0
  · exact Row044From000Slice2Cell1
  · exact Row044From000Slice2Cell2
  · exact Row044From000Slice2Cell3
  · exact Row044From000Slice2Cell4
  · exact Row044From000Slice2Cell5
  · exact Row044From000Slice2Cell6
  · exact Row044From000Slice2Cell7
  · exact Row044From000Slice2Cell8
  · exact Row044From000Slice2Cell9
  · exact Row044From000Slice2Cell10
  · exact Row044From000Slice2Cell11
  · exact Row044From000Slice2Cell12
  · exact Row044From000Slice2Cell13
  · exact Row044From000Slice2Cell14
  · exact Row044From000Slice2Cell15

theorem Row044From000Slice3Cell0 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (3 : Fin ((51 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (3 : Fin ((51 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template178
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (3 : Fin ((51 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (3 : Fin ((51 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice3Cell1 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (3 : Fin ((51 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (3 : Fin ((51 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template178
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (3 : Fin ((51 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (3 : Fin ((51 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice3Cell2 : Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice
    (3 : Fin ((51 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 44) (Row044From000Column (indexAfter
    (n := 95) 44 (indexFromSlice (3 : Fin ((51 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template178
      (Row044From000Witnesses[(indexAfter (n := 95) 44 (indexFromSlice (3 : Fin ((51 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row044From000[(indexAfter (n := 95) 44 (indexFromSlice (3 : Fin ((51 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row044From000Slice3 : ∀ j : Fin (indexSliceWidth 51 (3 : Fin ((51 + 15) / 16))),
    Row044From000Claim (indexAfter (n := 95) 44 (indexFromSlice (3 : Fin ((51 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row044From000Slice3Cell0
  · exact Row044From000Slice3Cell1
  · exact Row044From000Slice3Cell2

theorem Row044From000Tail : ∀ j : Fin 51, Row044From000Claim (indexAfter (n := 95) 44 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row044From000Slice0
  · exact Row044From000Slice1
  · exact Row044From000Slice2
  · exact Row044From000Slice3

theorem Row044From000Check : ∀ j : Fin 95, 44 ≤ j.val + 0 → Row044From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 44) Row044From000Tail j hupper


theorem Row044From000OK (j : Fin 95) (hupper : 44 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 44).val] = some F ∧
      decodeFlag root block.flags[(Row044From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row044From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row044From000Check j hupper)



/-- The pattern keys and flag relabelings for row 045 starting at column 000. -/
noncomputable def Row045From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00223;v01084;v00188;v01029;v00255;v01069;v0\
      1102;v02523;v02537;v02531;v02551;v02548;v01905;v01852;v01924;v01921;v01942;v02776;v02700\
      \x3bv02703;v02758;v02611;v02755;v01380;v01320;v01399;v01320;v01399;v02724;v02742;v02648;\
      v02758;v02593;v02679;v02153;v02069;v02185;v02169;v02069;v02185;v03059;v03004;v03038;v030\
      79;v02907;v02886;v02983;v00220;v00185;v00254"

/-- The serialization and relabeling witnesses for row 045 from column 000. -/
noncomputable def Row045From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00223/EN.Certificate.ReplayGluingRows.Block\
      324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove1;v01084/EN.Certificate.ReplayGlui\
      ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove17;v00188/EN.Certifica\
      te.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove1;v01029/\
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskM\
      ove17;v00255/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
      art0000.maskMove0;v01069/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
      .MaskMoves.Part0000.maskMove16;v01102/EN.Certificate.ReplayGluingRows.Block324.SharedRow\
      sc2abe0806c6e.MaskMoves.Part0000.maskMove17;v02523/EN.Certificate.ReplayGluingRows.Block\
      324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove25;v02537/EN.Certificate.ReplayGlu\
      ingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove18;v02531/EN.Certific\
      ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove27;v0255\
      1/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.mas\
      kMove21;v02548/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
      .Part0000.maskMove25;v01905/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806\
      c6e.MaskMoves.Part0000.maskMove29;v01852/EN.Certificate.ReplayGluingRows.Block324.Shared\
      Rowsc2abe0806c6e.MaskMoves.Part0000.maskMove29;v01924/EN.Certificate.ReplayGluingRows.Bl\
      ock324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove28;v01921/EN.Certificate.Replay\
      GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove29;v01942/EN.Certi\
      ficate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove29;v0\
      2776/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.\
      maskMove31;v02700/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMo\
      ves.Part0000.maskMove31;v02703/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
      806c6e.MaskMoves.Part0000.maskMove30;v02758/EN.Certificate.ReplayGluingRows.Block324.Sha\
      redRowsc2abe0806c6e.MaskMoves.Part0000.maskMove30;v02611/EN.Certificate.ReplayGluingRows\
      .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove31;v02755/EN.Certificate.Rep\
      layGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove31;v01380/EN.Ce\
      rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove32\
      \x3bv01320/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
      t0000.maskMove32;v01399/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.\
      MaskMoves.Part0000.maskMove32;v01320/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
      c2abe0806c6e.MaskMoves.Part0000.maskMove33;v01399/EN.Certificate.ReplayGluingRows.Block3\
      24.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove33;v02724/EN.Certificate.ReplayGlui\
      ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove35;v02742/EN.Certifica\
      te.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove34;v02648\
      /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.mask\
      Move35;v02758/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.\
      Part0000.maskMove35;v02593/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
      6e.MaskMoves.Part0000.maskMove35;v02679/EN.Certificate.ReplayGluingRows.Block324.SharedR\
      owsc2abe0806c6e.MaskMoves.Part0000.maskMove34;v02153/EN.Certificate.ReplayGluingRows.Blo\
      ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove36;v02069/EN.Certificate.ReplayG\
      luingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove36;v02185/EN.Certif\
      icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove36;v02\
      169/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.m\
      askMove36;v02069/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
      es.Part0000.maskMove37;v02185/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe08\
      06c6e.MaskMoves.Part0000.maskMove37;v03059/EN.Certificate.ReplayGluingRows.Block324.Shar\
      edRowsc2abe0806c6e.MaskMoves.Part0000.maskMove39;v03004/EN.Certificate.ReplayGluingRows.\
      Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove38;v03038/EN.Certificate.Repl\
      ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove39;v03079/EN.Cer\
      tificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove39;\
      v02907/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
      0.maskMove38;v02886/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mask\
      Moves.Part0000.maskMove39;v02983/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
      e0806c6e.MaskMoves.Part0000.maskMove39;v00220/EN.Certificate.ReplayGluingRows.Block324.S\
      haredRowsc2abe0806c6e.MaskMoves.Part0000.maskMove1;v00185/EN.Certificate.ReplayGluingRow\
      s.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove1;v00254/EN.Certificate.Rep\
      layGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove1"

/-- The block column at an offset from column 000 in row 045. -/
noncomputable def Row045From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 045 from column 000. -/
abbrev Row045From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 45) (Row045From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row045From000Witnesses[j.val]?.getD []) (Row045From000[j.val]?.getD ([], [])).1 = true

theorem Row045From000Slice0Cell0 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (0 : Fin ((50 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template179
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice0Cell1 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (0 : Fin ((50 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template180
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice0Cell2 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (0 : Fin ((50 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template179
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice0Cell3 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (0 : Fin ((50 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template180
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice0Cell4 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (0 : Fin ((50 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template179
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice0Cell5 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (0 : Fin ((50 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template180
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice0Cell6 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (0 : Fin ((50 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template180
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice0Cell7 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (0 : Fin ((50 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template181
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice0Cell8 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (0 : Fin ((50 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template181
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice0Cell9 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (0 : Fin ((50 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template181
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice0Cell10 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (0 : Fin ((50 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template181
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice0Cell11 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (0 : Fin ((50 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template181
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice0Cell12 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (0 : Fin ((50 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template182
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice0Cell13 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (0 : Fin ((50 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template182
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice0Cell14 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (0 : Fin ((50 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template182
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice0Cell15 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (0 : Fin ((50 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template182
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice0 : ∀ j : Fin (indexSliceWidth 50 (0 : Fin ((50 + 15) / 16))),
    Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice (0 : Fin ((50 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row045From000Slice0Cell0
  · exact Row045From000Slice0Cell1
  · exact Row045From000Slice0Cell2
  · exact Row045From000Slice0Cell3
  · exact Row045From000Slice0Cell4
  · exact Row045From000Slice0Cell5
  · exact Row045From000Slice0Cell6
  · exact Row045From000Slice0Cell7
  · exact Row045From000Slice0Cell8
  · exact Row045From000Slice0Cell9
  · exact Row045From000Slice0Cell10
  · exact Row045From000Slice0Cell11
  · exact Row045From000Slice0Cell12
  · exact Row045From000Slice0Cell13
  · exact Row045From000Slice0Cell14
  · exact Row045From000Slice0Cell15

theorem Row045From000Slice1Cell0 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (1 : Fin ((50 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template182
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice1Cell1 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (1 : Fin ((50 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template183
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice1Cell2 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (1 : Fin ((50 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template183
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice1Cell3 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (1 : Fin ((50 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template183
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice1Cell4 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (1 : Fin ((50 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template183
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice1Cell5 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (1 : Fin ((50 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template183
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice1Cell6 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (1 : Fin ((50 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template183
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice1Cell7 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (1 : Fin ((50 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template184
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice1Cell8 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (1 : Fin ((50 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template184
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice1Cell9 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (1 : Fin ((50 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template184
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice1Cell10 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (1 : Fin ((50 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template184
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice1Cell11 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (1 : Fin ((50 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template184
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice1Cell12 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (1 : Fin ((50 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template185
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice1Cell13 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (1 : Fin ((50 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template185
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice1Cell14 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (1 : Fin ((50 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template185
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice1Cell15 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (1 : Fin ((50 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template185
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice1 : ∀ j : Fin (indexSliceWidth 50 (1 : Fin ((50 + 15) / 16))),
    Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice (1 : Fin ((50 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row045From000Slice1Cell0
  · exact Row045From000Slice1Cell1
  · exact Row045From000Slice1Cell2
  · exact Row045From000Slice1Cell3
  · exact Row045From000Slice1Cell4
  · exact Row045From000Slice1Cell5
  · exact Row045From000Slice1Cell6
  · exact Row045From000Slice1Cell7
  · exact Row045From000Slice1Cell8
  · exact Row045From000Slice1Cell9
  · exact Row045From000Slice1Cell10
  · exact Row045From000Slice1Cell11
  · exact Row045From000Slice1Cell12
  · exact Row045From000Slice1Cell13
  · exact Row045From000Slice1Cell14
  · exact Row045From000Slice1Cell15

theorem Row045From000Slice2Cell0 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (2 : Fin ((50 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template185
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice2Cell1 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (2 : Fin ((50 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template185
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice2Cell2 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (2 : Fin ((50 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template186
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice2Cell3 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (2 : Fin ((50 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template186
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice2Cell4 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (2 : Fin ((50 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template186
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice2Cell5 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (2 : Fin ((50 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template186
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice2Cell6 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (2 : Fin ((50 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template186
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice2Cell7 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (2 : Fin ((50 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template186
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice2Cell8 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (2 : Fin ((50 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template187
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice2Cell9 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (2 : Fin ((50 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template187
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice2Cell10 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (2 : Fin ((50 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template187
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice2Cell11 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (2 : Fin ((50 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template187
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice2Cell12 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (2 : Fin ((50 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template187
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice2Cell13 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (2 : Fin ((50 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template187
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice2Cell14 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (2 : Fin ((50 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template187
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice2Cell15 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (2 : Fin ((50 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template188
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice2 : ∀ j : Fin (indexSliceWidth 50 (2 : Fin ((50 + 15) / 16))),
    Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice (2 : Fin ((50 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row045From000Slice2Cell0
  · exact Row045From000Slice2Cell1
  · exact Row045From000Slice2Cell2
  · exact Row045From000Slice2Cell3
  · exact Row045From000Slice2Cell4
  · exact Row045From000Slice2Cell5
  · exact Row045From000Slice2Cell6
  · exact Row045From000Slice2Cell7
  · exact Row045From000Slice2Cell8
  · exact Row045From000Slice2Cell9
  · exact Row045From000Slice2Cell10
  · exact Row045From000Slice2Cell11
  · exact Row045From000Slice2Cell12
  · exact Row045From000Slice2Cell13
  · exact Row045From000Slice2Cell14
  · exact Row045From000Slice2Cell15

theorem Row045From000Slice3Cell0 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (3 : Fin ((50 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (3 : Fin ((50 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template188
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (3 : Fin ((50 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (3 : Fin ((50 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice3Cell1 : Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice
    (3 : Fin ((50 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 45) (Row045From000Column (indexAfter
    (n := 95) 45 (indexFromSlice (3 : Fin ((50 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template188
      (Row045From000Witnesses[(indexAfter (n := 95) 45 (indexFromSlice (3 : Fin ((50 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row045From000[(indexAfter (n := 95) 45 (indexFromSlice (3 : Fin ((50 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row045From000Slice3 : ∀ j : Fin (indexSliceWidth 50 (3 : Fin ((50 + 15) / 16))),
    Row045From000Claim (indexAfter (n := 95) 45 (indexFromSlice (3 : Fin ((50 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row045From000Slice3Cell0
  · exact Row045From000Slice3Cell1

theorem Row045From000Tail : ∀ j : Fin 50, Row045From000Claim (indexAfter (n := 95) 45 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row045From000Slice0
  · exact Row045From000Slice1
  · exact Row045From000Slice2
  · exact Row045From000Slice3

theorem Row045From000Check : ∀ j : Fin 95, 45 ≤ j.val + 0 → Row045From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 45) Row045From000Tail j hupper


theorem Row045From000OK (j : Fin 95) (hupper : 45 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 45).val] = some F ∧
      decodeFlag root block.flags[(Row045From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row045From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row045From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows040From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 046 starting at column 000. -/
noncomputable def Row046From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03963 v06000;v01029;v03957 v05975;v01069;v\
      03918 v06013;v03945 v06006;v05469 v09603;v05476 v09569;v05475 v09609;v05433 v09563;v0543\
      2 v09530;v05194 v08571;v05180 v08545;v05096 v08583;v05201 v08583;v05131 v08577;v08334 v1\
      0046;v08327 v09941;v08329 v10039;v08271 v10004;v08310 v09899;v08269 v09850;v04246 v06299\
      \x3bv04223 v06264;v04240 v06320;v04223 v06222;v04240 v06306;v06364 v09733;v06378 v09701;\
      v06371 v09714;v06280 v09727;v06343 v09646;v06238 v09661;v05865 v08762;v05835 v08720;v058\
      52 v08790;v05875 v08776;v05835 v08671;v05852 v08769;v08903 v10205;v08882 v10173;v08896 v\
      10186;v08756 v10199;v08861 v10132;v08833 v10092;v08707 v10107;v01074;v01019;v01055"

/-- The serialization and relabeling witnesses for row 046 from column 000. -/
noncomputable def Row046From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03963/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove238 v06000/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove534;v01029/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove17;v03957/EN.Certificate.Rep\
    layGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove238 v05975/EN.Certifi\
    cate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove534;v01069/EN\
    .Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove16;v0\
    3918/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMo\
    ve238 v06013/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    4.maskMove534;v03945/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0001.maskMove239 v06006/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0004.maskMove535;v05469/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0001.maskMove241 v09603/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0004.maskMove536;v05476/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove240 v09569/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove537;v05475/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove241 v09609/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove537;v05433/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove240 v09563/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove536;\
    v05432/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.mask\
    Move241 v09530/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    004.maskMove536;v05194/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0001.maskMove246 v08571/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0004.maskMove542;v05180/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0001.maskMove246 v08545/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0004.maskMove542;v05096/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove246 v08583/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove542;v05201/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove246 v08583/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove543;v05131/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove246 v08577\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove54\
    2;v08334/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.ma\
    skMove250 v10046/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0004.maskMove547;v08327/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0001.maskMove250 v09941/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0004.maskMove547;v08329/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0001.maskMove249 v10039/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0004.maskMove547;v08271/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove249 v10004/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove547;v08310/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove250 v09899/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove547;v08269/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove250 v098\
    50/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove\
    547;v04246/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.\
    maskMove260 v06299/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0004.maskMove560;v04223/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0002.maskMove260 v06264/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0004.maskMove560;v04240/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0002.maskMove258 v06320/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0004.maskMove560;v04223/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove261 v06222/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove560;v04240/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove259 v06306/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove560;v06364/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove266 v0\
    9733/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMo\
    ve564;v06378/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    2.maskMove266 v09701/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0004.maskMove563;v06371/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0002.maskMove266 v09714/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0004.maskMove564;v06280/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0002.maskMove266 v09727/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove563;v06343/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove266 v09646/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove564;v06238/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove266 v09661/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove563;v05865/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove289 \
    v08762/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.mask\
    Move577;v05835/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    002.maskMove289 v08720/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0004.maskMove577;v05852/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0002.maskMove287 v08790/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0004.maskMove577;v05875/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0002.maskMove289 v08776/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove577;v05835/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove290 v08671/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove577;v05852/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove288 v08769/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove577;v08903\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove29\
    5 v10205/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.ma\
    skMove581;v08882/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0002.maskMove295 v10173/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0004.maskMove580;v08896/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0002.maskMove295 v10186/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0004.maskMove581;v08756/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0002.maskMove295 v10199/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove580;v08861/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove295 v10132/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove581;v08833/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove295 v10092/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove581;v087\
    07/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove\
    295 v10107/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.\
    maskMove580;v01074/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0000.maskMove17;v01019/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mask\
    Moves.Part0000.maskMove17;v01055/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0000.maskMove16"

/-- The block column at an offset from column 000 in row 046. -/
noncomputable def Row046From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 046 from column 000. -/
abbrev Row046From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 46) (Row046From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row046From000Witnesses[j.val]?.getD []) (Row046From000[j.val]?.getD ([], [])).1 = true

theorem Row046From000Slice0Cell0 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (0 : Fin ((49 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template189
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice0Cell1 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (0 : Fin ((49 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template190
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice0Cell2 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (0 : Fin ((49 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template189
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice0Cell3 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (0 : Fin ((49 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template190
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice0Cell4 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (0 : Fin ((49 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template189
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice0Cell5 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (0 : Fin ((49 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template189
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice0Cell6 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (0 : Fin ((49 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template191
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice0Cell7 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (0 : Fin ((49 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template191
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice0Cell8 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (0 : Fin ((49 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template191
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice0Cell9 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (0 : Fin ((49 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template191
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice0Cell10 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (0 : Fin ((49 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template191
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice0Cell11 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (0 : Fin ((49 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template192
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice0Cell12 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (0 : Fin ((49 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template192
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice0Cell13 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (0 : Fin ((49 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template192
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice0Cell14 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (0 : Fin ((49 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template192
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice0Cell15 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (0 : Fin ((49 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template192
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice0 : ∀ j : Fin (indexSliceWidth 49 (0 : Fin ((49 + 15) / 16))),
    Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice (0 : Fin ((49 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row046From000Slice0Cell0
  · exact Row046From000Slice0Cell1
  · exact Row046From000Slice0Cell2
  · exact Row046From000Slice0Cell3
  · exact Row046From000Slice0Cell4
  · exact Row046From000Slice0Cell5
  · exact Row046From000Slice0Cell6
  · exact Row046From000Slice0Cell7
  · exact Row046From000Slice0Cell8
  · exact Row046From000Slice0Cell9
  · exact Row046From000Slice0Cell10
  · exact Row046From000Slice0Cell11
  · exact Row046From000Slice0Cell12
  · exact Row046From000Slice0Cell13
  · exact Row046From000Slice0Cell14
  · exact Row046From000Slice0Cell15

theorem Row046From000Slice1Cell0 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (1 : Fin ((49 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template193
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice1Cell1 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (1 : Fin ((49 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template193
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice1Cell2 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (1 : Fin ((49 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template193
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice1Cell3 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (1 : Fin ((49 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template193
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice1Cell4 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (1 : Fin ((49 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template193
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice1Cell5 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (1 : Fin ((49 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template193
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice1Cell6 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (1 : Fin ((49 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template194
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice1Cell7 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (1 : Fin ((49 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template194
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice1Cell8 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (1 : Fin ((49 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template194
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice1Cell9 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (1 : Fin ((49 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template194
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice1Cell10 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (1 : Fin ((49 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template194
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice1Cell11 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (1 : Fin ((49 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template195
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice1Cell12 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (1 : Fin ((49 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template195
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice1Cell13 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (1 : Fin ((49 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template195
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice1Cell14 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (1 : Fin ((49 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template195
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice1Cell15 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (1 : Fin ((49 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template195
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice1 : ∀ j : Fin (indexSliceWidth 49 (1 : Fin ((49 + 15) / 16))),
    Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice (1 : Fin ((49 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row046From000Slice1Cell0
  · exact Row046From000Slice1Cell1
  · exact Row046From000Slice1Cell2
  · exact Row046From000Slice1Cell3
  · exact Row046From000Slice1Cell4
  · exact Row046From000Slice1Cell5
  · exact Row046From000Slice1Cell6
  · exact Row046From000Slice1Cell7
  · exact Row046From000Slice1Cell8
  · exact Row046From000Slice1Cell9
  · exact Row046From000Slice1Cell10
  · exact Row046From000Slice1Cell11
  · exact Row046From000Slice1Cell12
  · exact Row046From000Slice1Cell13
  · exact Row046From000Slice1Cell14
  · exact Row046From000Slice1Cell15

theorem Row046From000Slice2Cell0 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (2 : Fin ((49 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template195
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice2Cell1 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (2 : Fin ((49 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template196
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice2Cell2 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (2 : Fin ((49 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template196
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice2Cell3 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (2 : Fin ((49 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template196
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice2Cell4 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (2 : Fin ((49 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template196
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice2Cell5 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (2 : Fin ((49 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template196
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice2Cell6 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (2 : Fin ((49 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template196
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice2Cell7 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (2 : Fin ((49 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template197
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice2Cell8 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (2 : Fin ((49 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template197
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice2Cell9 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (2 : Fin ((49 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template197
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice2Cell10 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (2 : Fin ((49 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template197
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice2Cell11 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (2 : Fin ((49 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template197
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice2Cell12 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (2 : Fin ((49 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template197
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice2Cell13 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (2 : Fin ((49 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template197
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice2Cell14 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (2 : Fin ((49 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template198
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice2Cell15 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (2 : Fin ((49 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template198
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice2 : ∀ j : Fin (indexSliceWidth 49 (2 : Fin ((49 + 15) / 16))),
    Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice (2 : Fin ((49 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row046From000Slice2Cell0
  · exact Row046From000Slice2Cell1
  · exact Row046From000Slice2Cell2
  · exact Row046From000Slice2Cell3
  · exact Row046From000Slice2Cell4
  · exact Row046From000Slice2Cell5
  · exact Row046From000Slice2Cell6
  · exact Row046From000Slice2Cell7
  · exact Row046From000Slice2Cell8
  · exact Row046From000Slice2Cell9
  · exact Row046From000Slice2Cell10
  · exact Row046From000Slice2Cell11
  · exact Row046From000Slice2Cell12
  · exact Row046From000Slice2Cell13
  · exact Row046From000Slice2Cell14
  · exact Row046From000Slice2Cell15

theorem Row046From000Slice3Cell0 : Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice
    (3 : Fin ((49 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 46) (Row046From000Column (indexAfter
    (n := 95) 46 (indexFromSlice (3 : Fin ((49 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template198
      (Row046From000Witnesses[(indexAfter (n := 95) 46 (indexFromSlice (3 : Fin ((49 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row046From000[(indexAfter (n := 95) 46 (indexFromSlice (3 : Fin ((49 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row046From000Slice3 : ∀ j : Fin (indexSliceWidth 49 (3 : Fin ((49 + 15) / 16))),
    Row046From000Claim (indexAfter (n := 95) 46 (indexFromSlice (3 : Fin ((49 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row046From000Slice3Cell0

theorem Row046From000Tail : ∀ j : Fin 49, Row046From000Claim (indexAfter (n := 95) 46 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row046From000Slice0
  · exact Row046From000Slice1
  · exact Row046From000Slice2
  · exact Row046From000Slice3

theorem Row046From000Check : ∀ j : Fin 95, 46 ≤ j.val + 0 → Row046From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 46) Row046From000Tail j hupper


theorem Row046From000OK (j : Fin 95) (hupper : 46 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 46).val] = some F ∧
      decodeFlag root block.flags[(Row046From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row046From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row046From000Check j hupper)



/-- The pattern keys and flag relabelings for row 047 starting at column 000. -/
noncomputable def Row047From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00166;v01008;v00186;v01047;v01063;v02531;v0254\
    3;v02519;v02531;v02543;v01852;v01836;v01871;v01868;v01889;v02703;v02666;v02627;v02648;v02572;v\
    02682;v01320;v01283;v01341;v01301;v01362;v02648;v02682;v02627;v02703;v02572;v02666;v02069;v020\
    32;v02111;v02090;v02053;v02132;v03038;v02962;v03024;v03038;v02865;v02865;v02962;v00185;v00165;\
    v00185"

/-- The serialization and relabeling witnesses for row 047 from column 000. -/
noncomputable def Row047From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00166/EN.Certificate.ReplayGluingRows.Blo\
      ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove0;v01008/EN.Certificate.ReplayGl\
      uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove17;v00186/EN.Certifi\
      cate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove0;v0104\
      7/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.mas\
      kMove17;v01063/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
      .Part0000.maskMove17;v02531/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806\
      c6e.MaskMoves.Part0000.maskMove27;v02543/EN.Certificate.ReplayGluingRows.Block324.Shared\
      Rowsc2abe0806c6e.MaskMoves.Part0000.maskMove24;v02519/EN.Certificate.ReplayGluingRows.Bl\
      ock324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove27;v02531/EN.Certificate.Replay\
      GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove22;v02543/EN.Certi\
      ficate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove26;v0\
      1852/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.\
      maskMove29;v01836/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMo\
      ves.Part0000.maskMove29;v01871/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
      806c6e.MaskMoves.Part0000.maskMove28;v01868/EN.Certificate.ReplayGluingRows.Block324.Sha\
      redRowsc2abe0806c6e.MaskMoves.Part0000.maskMove29;v01889/EN.Certificate.ReplayGluingRows\
      .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove29;v02703/EN.Certificate.Rep\
      layGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove30;v02666/EN.Ce\
      rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove31\
      \x3bv02627/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
      t0000.maskMove30;v02648/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.\
      MaskMoves.Part0000.maskMove30;v02572/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
      c2abe0806c6e.MaskMoves.Part0000.maskMove30;v02682/EN.Certificate.ReplayGluingRows.Block3\
      24.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove30;v01320/EN.Certificate.ReplayGlui\
      ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove32;v01283/EN.Certifica\
      te.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove32;v01341\
      /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.mask\
      Move32;v01301/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.\
      Part0000.maskMove32;v01362/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
      6e.MaskMoves.Part0000.maskMove32;v02648/EN.Certificate.ReplayGluingRows.Block324.SharedR\
      owsc2abe0806c6e.MaskMoves.Part0000.maskMove35;v02682/EN.Certificate.ReplayGluingRows.Blo\
      ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove35;v02627/EN.Certificate.ReplayG\
      luingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove35;v02703/EN.Certif\
      icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove35;v02\
      572/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.m\
      askMove35;v02666/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
      es.Part0000.maskMove34;v02069/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe08\
      06c6e.MaskMoves.Part0000.maskMove36;v02032/EN.Certificate.ReplayGluingRows.Block324.Shar\
      edRowsc2abe0806c6e.MaskMoves.Part0000.maskMove36;v02111/EN.Certificate.ReplayGluingRows.\
      Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove36;v02090/EN.Certificate.Repl\
      ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove36;v02053/EN.Cer\
      tificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove36;\
      v02132/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
      0.maskMove36;v03038/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mask\
      Moves.Part0000.maskMove39;v02962/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
      e0806c6e.MaskMoves.Part0000.maskMove38;v03024/EN.Certificate.ReplayGluingRows.Block324.S\
      haredRowsc2abe0806c6e.MaskMoves.Part0000.maskMove39;v03038/EN.Certificate.ReplayGluingRo\
      ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove38;v02865/EN.Certificate.R\
      eplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove38;v02865/EN.\
      Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove\
      39;v02962/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part\
      0000.maskMove39;v00185/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
      askMoves.Part0000.maskMove1;v00165/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
      abe0806c6e.MaskMoves.Part0000.maskMove1;v00185/EN.Certificate.ReplayGluingRows.Block324.\
      SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove0"

/-- The block column at an offset from column 000 in row 047. -/
noncomputable def Row047From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 047 from column 000. -/
abbrev Row047From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 47) (Row047From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row047From000Witnesses[j.val]?.getD []) (Row047From000[j.val]?.getD ([], [])).1 = true

theorem Row047From000Slice0Cell0 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (0 : Fin ((48 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template179
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice0Cell1 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (0 : Fin ((48 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template180
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice0Cell2 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (0 : Fin ((48 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template179
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice0Cell3 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (0 : Fin ((48 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template180
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice0Cell4 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (0 : Fin ((48 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template180
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice0Cell5 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (0 : Fin ((48 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template181
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice0Cell6 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (0 : Fin ((48 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template181
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice0Cell7 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (0 : Fin ((48 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template181
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice0Cell8 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (0 : Fin ((48 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template181
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice0Cell9 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (0 : Fin ((48 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template181
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice0Cell10 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (0 : Fin ((48 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template182
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice0Cell11 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (0 : Fin ((48 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template182
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice0Cell12 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (0 : Fin ((48 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template182
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice0Cell13 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (0 : Fin ((48 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template182
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice0Cell14 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (0 : Fin ((48 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template182
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice0Cell15 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (0 : Fin ((48 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template183
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice0 : ∀ j : Fin (indexSliceWidth 48 (0 : Fin ((48 + 15) / 16))),
    Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice (0 : Fin ((48 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row047From000Slice0Cell0
  · exact Row047From000Slice0Cell1
  · exact Row047From000Slice0Cell2
  · exact Row047From000Slice0Cell3
  · exact Row047From000Slice0Cell4
  · exact Row047From000Slice0Cell5
  · exact Row047From000Slice0Cell6
  · exact Row047From000Slice0Cell7
  · exact Row047From000Slice0Cell8
  · exact Row047From000Slice0Cell9
  · exact Row047From000Slice0Cell10
  · exact Row047From000Slice0Cell11
  · exact Row047From000Slice0Cell12
  · exact Row047From000Slice0Cell13
  · exact Row047From000Slice0Cell14
  · exact Row047From000Slice0Cell15

theorem Row047From000Slice1Cell0 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (1 : Fin ((48 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template183
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice1Cell1 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (1 : Fin ((48 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template183
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice1Cell2 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (1 : Fin ((48 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template183
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice1Cell3 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (1 : Fin ((48 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template183
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice1Cell4 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (1 : Fin ((48 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template183
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice1Cell5 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (1 : Fin ((48 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template184
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice1Cell6 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (1 : Fin ((48 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template184
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice1Cell7 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (1 : Fin ((48 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template184
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice1Cell8 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (1 : Fin ((48 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template184
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice1Cell9 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (1 : Fin ((48 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template184
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice1Cell10 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (1 : Fin ((48 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template185
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice1Cell11 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (1 : Fin ((48 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template185
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice1Cell12 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (1 : Fin ((48 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template185
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice1Cell13 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (1 : Fin ((48 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template185
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice1Cell14 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (1 : Fin ((48 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template185
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice1Cell15 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (1 : Fin ((48 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template185
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice1 : ∀ j : Fin (indexSliceWidth 48 (1 : Fin ((48 + 15) / 16))),
    Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice (1 : Fin ((48 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row047From000Slice1Cell0
  · exact Row047From000Slice1Cell1
  · exact Row047From000Slice1Cell2
  · exact Row047From000Slice1Cell3
  · exact Row047From000Slice1Cell4
  · exact Row047From000Slice1Cell5
  · exact Row047From000Slice1Cell6
  · exact Row047From000Slice1Cell7
  · exact Row047From000Slice1Cell8
  · exact Row047From000Slice1Cell9
  · exact Row047From000Slice1Cell10
  · exact Row047From000Slice1Cell11
  · exact Row047From000Slice1Cell12
  · exact Row047From000Slice1Cell13
  · exact Row047From000Slice1Cell14
  · exact Row047From000Slice1Cell15

theorem Row047From000Slice2Cell0 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (2 : Fin ((48 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template186
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice2Cell1 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (2 : Fin ((48 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template186
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice2Cell2 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (2 : Fin ((48 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template186
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice2Cell3 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (2 : Fin ((48 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template186
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice2Cell4 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (2 : Fin ((48 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template186
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice2Cell5 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (2 : Fin ((48 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template186
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice2Cell6 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (2 : Fin ((48 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template187
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice2Cell7 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (2 : Fin ((48 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template187
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice2Cell8 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (2 : Fin ((48 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template187
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice2Cell9 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (2 : Fin ((48 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template187
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice2Cell10 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (2 : Fin ((48 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template187
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice2Cell11 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (2 : Fin ((48 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template187
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice2Cell12 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (2 : Fin ((48 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template187
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice2Cell13 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (2 : Fin ((48 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template188
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice2Cell14 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (2 : Fin ((48 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template188
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice2Cell15 : Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice
    (2 : Fin ((48 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 47) (Row047From000Column (indexAfter
    (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template188
      (Row047From000Witnesses[(indexAfter (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row047From000[(indexAfter (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row047From000Slice2 : ∀ j : Fin (indexSliceWidth 48 (2 : Fin ((48 + 15) / 16))),
    Row047From000Claim (indexAfter (n := 95) 47 (indexFromSlice (2 : Fin ((48 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row047From000Slice2Cell0
  · exact Row047From000Slice2Cell1
  · exact Row047From000Slice2Cell2
  · exact Row047From000Slice2Cell3
  · exact Row047From000Slice2Cell4
  · exact Row047From000Slice2Cell5
  · exact Row047From000Slice2Cell6
  · exact Row047From000Slice2Cell7
  · exact Row047From000Slice2Cell8
  · exact Row047From000Slice2Cell9
  · exact Row047From000Slice2Cell10
  · exact Row047From000Slice2Cell11
  · exact Row047From000Slice2Cell12
  · exact Row047From000Slice2Cell13
  · exact Row047From000Slice2Cell14
  · exact Row047From000Slice2Cell15

theorem Row047From000Tail : ∀ j : Fin 48, Row047From000Claim (indexAfter (n := 95) 47 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row047From000Slice0
  · exact Row047From000Slice1
  · exact Row047From000Slice2

theorem Row047From000Check : ∀ j : Fin 95, 47 ≤ j.val + 0 → Row047From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 47) Row047From000Tail j hupper


theorem Row047From000OK (j : Fin 95) (hupper : 47 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 47).val] = some F ∧
      decodeFlag root block.flags[(Row047From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row047From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row047From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows040From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows048From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 048 starting at column 000. -/
noncomputable def Row048From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03951 v05969;v01047;v03912 v05988;v0393\
      8 v05981;v05475 v09609;v05488 v09562;v05482 v09602;v05447 v09570;v05439 v09529;v05180 v0\
      8545;v05173 v08539;v05089 v08557;v05187 v08557;v05124 v08551;v08329 v10039;v08322 v09934\
      \x3bv08317 v10032;v08257 v09997;v08305 v09892;v08262 v09843;v04223 v06264;v04210 v06257;\
      v04230 v06285;v04217 v06215;v04235 v06271;v06371 v09714;v06392 v09694;v06385 v09707;v062\
      87 v09721;v06350 v09639;v06245 v09654;v05835 v08720;v05822 v08713;v05842 v08748;v05858 v\
      08734;v05829 v08664;v05847 v08727;v08896 v10186;v08875 v10166;v08889 v10179;v08749 v1019\
      3;v08854 v10125;v08826 v10085;v08700 v10100;v01019;v00998;v01040"

/-- The serialization and relabeling witnesses for row 048 from column 000. -/
noncomputable def Row048From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v03951/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove238 v05969/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove534;v01047/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove17;v03912/EN.Certificate.R\
    eplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove238 v05988/EN.Certi\
    ficate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove534;v03938/\
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove23\
    9 v05981/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.ma\
    skMove535;v05475/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0001.maskMove241 v09609/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0004.maskMove537;v05488/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0001.maskMove241 v09562/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0004.maskMove537;v05482/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0001.maskMove241 v09602/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove537;v05447/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove240 v09570/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove536;v05439/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove241 v09529/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove537;v051\
    80/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove\
    246 v08545/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.\
    maskMove542;v05173/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0001.maskMove246 v08539/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0004.maskMove542;v05089/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0001.maskMove246 v08557/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0004.maskMove542;v05187/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0001.maskMove246 v08557/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove543;v05124/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove246 v08551/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove542;v08329/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove249 v10039/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove547;v0\
    8322/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMo\
    ve250 v09934/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    4.maskMove547;v08317/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0001.maskMove249 v10032/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0004.maskMove547;v08257/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0001.maskMove249 v09997/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0004.maskMove547;v08305/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove249 v09892/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove547;v08262/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove250 v09843/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove547;v04223/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove260 v06264/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove560;\
    v04210/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.mask\
    Move260 v06257/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    004.maskMove560;v04230/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0002.maskMove260 v06285/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0004.maskMove560;v04217/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0002.maskMove260 v06215/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0004.maskMove560;v04235/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove260 v06271/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove560;v06371/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove266 v09714/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove564;v06392/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove266 v09694\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove56\
    3;v06385/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.ma\
    skMove266 v09707/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0004.maskMove564;v06287/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0002.maskMove266 v09721/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0004.maskMove564;v06350/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0002.maskMove266 v09639/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0004.maskMove564;v06245/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove266 v09654/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove563;v05835/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove289 v08720/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove577;v05822/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove289 v087\
    13/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove\
    577;v05842/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.\
    maskMove289 v08748/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0004.maskMove577;v05858/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0002.maskMove289 v08734/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0004.maskMove577;v05829/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0002.maskMove289 v08664/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0004.maskMove577;v05847/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove289 v08727/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove577;v08896/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove295 v10186/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove581;v08875/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove295 v1\
    0166/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMo\
    ve580;v08889/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    2.maskMove295 v10179/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0004.maskMove581;v08749/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0002.maskMove295 v10193/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0004.maskMove581;v08854/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0002.maskMove295 v10125/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove581;v08826/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove295 v10085/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove581;v08700/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove295 v10100/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove580;v01019/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove17;v\
    00998/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskM\
    ove17;v01040/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    0.maskMove17"

/-- The block column at an offset from column 000 in row 048. -/
noncomputable def Row048From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 048 from column 000. -/
abbrev Row048From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 48) (Row048From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row048From000Witnesses[j.val]?.getD []) (Row048From000[j.val]?.getD ([], [])).1 = true

theorem Row048From000Slice0Cell0 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (0 : Fin ((47 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template189
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice0Cell1 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (0 : Fin ((47 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template190
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice0Cell2 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (0 : Fin ((47 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template189
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice0Cell3 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (0 : Fin ((47 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template189
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice0Cell4 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (0 : Fin ((47 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template191
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice0Cell5 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (0 : Fin ((47 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template191
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice0Cell6 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (0 : Fin ((47 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template191
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice0Cell7 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (0 : Fin ((47 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template191
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice0Cell8 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (0 : Fin ((47 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template191
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice0Cell9 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (0 : Fin ((47 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template192
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice0Cell10 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (0 : Fin ((47 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template192
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice0Cell11 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (0 : Fin ((47 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template192
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice0Cell12 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (0 : Fin ((47 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template192
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice0Cell13 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (0 : Fin ((47 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template192
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice0Cell14 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (0 : Fin ((47 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template193
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice0Cell15 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (0 : Fin ((47 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template193
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice0 : ∀ j : Fin (indexSliceWidth 47 (0 : Fin ((47 + 15) / 16))),
    Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice (0 : Fin ((47 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row048From000Slice0Cell0
  · exact Row048From000Slice0Cell1
  · exact Row048From000Slice0Cell2
  · exact Row048From000Slice0Cell3
  · exact Row048From000Slice0Cell4
  · exact Row048From000Slice0Cell5
  · exact Row048From000Slice0Cell6
  · exact Row048From000Slice0Cell7
  · exact Row048From000Slice0Cell8
  · exact Row048From000Slice0Cell9
  · exact Row048From000Slice0Cell10
  · exact Row048From000Slice0Cell11
  · exact Row048From000Slice0Cell12
  · exact Row048From000Slice0Cell13
  · exact Row048From000Slice0Cell14
  · exact Row048From000Slice0Cell15

theorem Row048From000Slice1Cell0 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (1 : Fin ((47 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template193
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice1Cell1 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (1 : Fin ((47 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template193
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice1Cell2 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (1 : Fin ((47 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template193
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice1Cell3 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (1 : Fin ((47 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template193
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice1Cell4 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (1 : Fin ((47 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template194
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice1Cell5 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (1 : Fin ((47 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template194
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice1Cell6 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (1 : Fin ((47 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template194
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice1Cell7 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (1 : Fin ((47 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template194
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice1Cell8 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (1 : Fin ((47 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template194
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice1Cell9 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (1 : Fin ((47 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template195
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice1Cell10 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (1 : Fin ((47 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template195
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice1Cell11 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (1 : Fin ((47 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template195
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice1Cell12 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (1 : Fin ((47 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template195
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice1Cell13 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (1 : Fin ((47 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template195
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice1Cell14 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (1 : Fin ((47 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template195
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice1Cell15 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (1 : Fin ((47 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template196
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice1 : ∀ j : Fin (indexSliceWidth 47 (1 : Fin ((47 + 15) / 16))),
    Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice (1 : Fin ((47 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row048From000Slice1Cell0
  · exact Row048From000Slice1Cell1
  · exact Row048From000Slice1Cell2
  · exact Row048From000Slice1Cell3
  · exact Row048From000Slice1Cell4
  · exact Row048From000Slice1Cell5
  · exact Row048From000Slice1Cell6
  · exact Row048From000Slice1Cell7
  · exact Row048From000Slice1Cell8
  · exact Row048From000Slice1Cell9
  · exact Row048From000Slice1Cell10
  · exact Row048From000Slice1Cell11
  · exact Row048From000Slice1Cell12
  · exact Row048From000Slice1Cell13
  · exact Row048From000Slice1Cell14
  · exact Row048From000Slice1Cell15

theorem Row048From000Slice2Cell0 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (2 : Fin ((47 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template196
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice2Cell1 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (2 : Fin ((47 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template196
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice2Cell2 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (2 : Fin ((47 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template196
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice2Cell3 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (2 : Fin ((47 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template196
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice2Cell4 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (2 : Fin ((47 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template196
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice2Cell5 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (2 : Fin ((47 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template197
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice2Cell6 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (2 : Fin ((47 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template197
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice2Cell7 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (2 : Fin ((47 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template197
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice2Cell8 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (2 : Fin ((47 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template197
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice2Cell9 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (2 : Fin ((47 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template197
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice2Cell10 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (2 : Fin ((47 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template197
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice2Cell11 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (2 : Fin ((47 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template197
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice2Cell12 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (2 : Fin ((47 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template198
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice2Cell13 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (2 : Fin ((47 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template198
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice2Cell14 : Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice
    (2 : Fin ((47 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 48) (Row048From000Column (indexAfter
    (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0006.template198
      (Row048From000Witnesses[(indexAfter (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row048From000[(indexAfter (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row048From000Slice2 : ∀ j : Fin (indexSliceWidth 47 (2 : Fin ((47 + 15) / 16))),
    Row048From000Claim (indexAfter (n := 95) 48 (indexFromSlice (2 : Fin ((47 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row048From000Slice2Cell0
  · exact Row048From000Slice2Cell1
  · exact Row048From000Slice2Cell2
  · exact Row048From000Slice2Cell3
  · exact Row048From000Slice2Cell4
  · exact Row048From000Slice2Cell5
  · exact Row048From000Slice2Cell6
  · exact Row048From000Slice2Cell7
  · exact Row048From000Slice2Cell8
  · exact Row048From000Slice2Cell9
  · exact Row048From000Slice2Cell10
  · exact Row048From000Slice2Cell11
  · exact Row048From000Slice2Cell12
  · exact Row048From000Slice2Cell13
  · exact Row048From000Slice2Cell14

theorem Row048From000Tail : ∀ j : Fin 47, Row048From000Claim (indexAfter (n := 95) 48 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row048From000Slice0
  · exact Row048From000Slice1
  · exact Row048From000Slice2

theorem Row048From000Check : ∀ j : Fin 95, 48 ≤ j.val + 0 → Row048From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 48) Row048From000Tail j hupper


theorem Row048From000OK (j : Fin 95) (hupper : 48 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 48).val] = some F ∧
      decodeFlag root block.flags[(Row048From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row048From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row048From000Check j hupper)



/-- The pattern keys and flag relabelings for row 049 starting at column 000. -/
noncomputable def Row049From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00221;v01014;v01035;v02551;v02548;v0253\
      1;v02523;v02537;v01924;v01871;v01961;v01979;v01998;v02758;v02679;v02648;v02724;v02593;v0\
      2742;v01399;v01341;v01420;v01362;v01438;v02758;v02755;v02703;v02776;v02611;v02700;v02185\
      \x3bv02111;v02243;v02222;v02132;v02264;v03079;v02983;v03038;v03059;v02886;v02907;v03004;\
      v00254;v00185;v00220"

/-- The serialization and relabeling witnesses for row 049 from column 000. -/
noncomputable def Row049From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v00221/EN.Certificate.ReplayGluingRows.Block3\
    24.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove0;v01014/EN.Certificate.ReplayGluingRows.\
    Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove16;v01035/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove16;v02551/EN.Certificate.Rep\
    layGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove21;v02548/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove20;v02531/EN.C\
    ertificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove22;v025\
    23/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove\
    20;v02537/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.m\
    askMove23;v01924/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0000.maskMove28;v01871/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMo\
    ves.Part0000.maskMove28;v01961/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0000.maskMove28;v01979/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe\
    0806c6e.MaskMoves.Part0000.maskMove29;v01998/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0000.maskMove28;v02758/EN.Certificate.ReplayGluingRows.Block324.S\
    haredRowsc2abe0806c6e.MaskMoves.Part0000.maskMove30;v02679/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove31;v02648/EN.Certificate.ReplayGluingR\
    ows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove30;v02724/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove30;v02593/EN.Certificate\
    .ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove30;v02742/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove31;v01399/\
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove32;\
    v01341/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.mask\
    Move32;v01420/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part00\
    00.maskMove32;v01362/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0000.maskMove33;v01438/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Ma\
    skMoves.Part0000.maskMove32;v02758/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0000.maskMove35;v02755/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc\
    2abe0806c6e.MaskMoves.Part0000.maskMove34;v02703/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0000.maskMove35;v02776/EN.Certificate.ReplayGluingRows.Block3\
    24.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove34;v02611/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove34;v02700/EN.Certificate.ReplayGlu\
    ingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove34;v02185/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove36;v02111/EN.Certifi\
    cate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove36;v02243/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove36;v02\
    222/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMov\
    e36;v02132/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.\
    maskMove37;v02264/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Pa\
    rt0000.maskMove36;v03079/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0000.maskMove39;v02983/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6\
    e.MaskMoves.Part0000.maskMove38;v03038/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0000.maskMove38;v03059/EN.Certificate.ReplayGluingRows.Block324.SharedR\
    owsc2abe0806c6e.MaskMoves.Part0000.maskMove38;v02886/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove38;v02907/EN.Certificate.ReplayGluingRows.Bl\
    ock324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove39;v03004/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove39;v00254/EN.Certificate.Repla\
    yGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove1;v00185/EN.Certificate\
    .ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove0;v00220/EN.Certi\
    ficate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove0"

/-- The block column at an offset from column 000 in row 049. -/
noncomputable def Row049From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 049 from column 000. -/
abbrev Row049From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 49) (Row049From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row049From000Witnesses[j.val]?.getD []) (Row049From000[j.val]?.getD ([], [])).1 = true

theorem Row049From000Slice0Cell0 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (0 : Fin ((46 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template179
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice0Cell1 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (0 : Fin ((46 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template180
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice0Cell2 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (0 : Fin ((46 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template180
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice0Cell3 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (0 : Fin ((46 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template181
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice0Cell4 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (0 : Fin ((46 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template181
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice0Cell5 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (0 : Fin ((46 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template181
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice0Cell6 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (0 : Fin ((46 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template181
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice0Cell7 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (0 : Fin ((46 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template181
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice0Cell8 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (0 : Fin ((46 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template182
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice0Cell9 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (0 : Fin ((46 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template182
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice0Cell10 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (0 : Fin ((46 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template182
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice0Cell11 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (0 : Fin ((46 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template182
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice0Cell12 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (0 : Fin ((46 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template182
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice0Cell13 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (0 : Fin ((46 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template183
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice0Cell14 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (0 : Fin ((46 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template183
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice0Cell15 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (0 : Fin ((46 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template183
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice0 : ∀ j : Fin (indexSliceWidth 46 (0 : Fin ((46 + 15) / 16))),
    Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice (0 : Fin ((46 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row049From000Slice0Cell0
  · exact Row049From000Slice0Cell1
  · exact Row049From000Slice0Cell2
  · exact Row049From000Slice0Cell3
  · exact Row049From000Slice0Cell4
  · exact Row049From000Slice0Cell5
  · exact Row049From000Slice0Cell6
  · exact Row049From000Slice0Cell7
  · exact Row049From000Slice0Cell8
  · exact Row049From000Slice0Cell9
  · exact Row049From000Slice0Cell10
  · exact Row049From000Slice0Cell11
  · exact Row049From000Slice0Cell12
  · exact Row049From000Slice0Cell13
  · exact Row049From000Slice0Cell14
  · exact Row049From000Slice0Cell15

theorem Row049From000Slice1Cell0 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (1 : Fin ((46 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template183
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice1Cell1 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (1 : Fin ((46 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template183
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice1Cell2 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (1 : Fin ((46 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template183
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice1Cell3 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (1 : Fin ((46 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template184
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice1Cell4 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (1 : Fin ((46 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template184
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice1Cell5 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (1 : Fin ((46 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template184
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice1Cell6 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (1 : Fin ((46 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template184
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice1Cell7 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (1 : Fin ((46 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template184
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice1Cell8 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (1 : Fin ((46 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template185
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice1Cell9 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (1 : Fin ((46 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template185
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice1Cell10 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (1 : Fin ((46 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template185
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice1Cell11 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (1 : Fin ((46 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template185
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice1Cell12 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (1 : Fin ((46 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template185
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice1Cell13 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (1 : Fin ((46 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template185
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice1Cell14 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (1 : Fin ((46 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template186
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice1Cell15 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (1 : Fin ((46 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template186
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice1 : ∀ j : Fin (indexSliceWidth 46 (1 : Fin ((46 + 15) / 16))),
    Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice (1 : Fin ((46 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row049From000Slice1Cell0
  · exact Row049From000Slice1Cell1
  · exact Row049From000Slice1Cell2
  · exact Row049From000Slice1Cell3
  · exact Row049From000Slice1Cell4
  · exact Row049From000Slice1Cell5
  · exact Row049From000Slice1Cell6
  · exact Row049From000Slice1Cell7
  · exact Row049From000Slice1Cell8
  · exact Row049From000Slice1Cell9
  · exact Row049From000Slice1Cell10
  · exact Row049From000Slice1Cell11
  · exact Row049From000Slice1Cell12
  · exact Row049From000Slice1Cell13
  · exact Row049From000Slice1Cell14
  · exact Row049From000Slice1Cell15

theorem Row049From000Slice2Cell0 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (2 : Fin ((46 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template186
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice2Cell1 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (2 : Fin ((46 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template186
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice2Cell2 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (2 : Fin ((46 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template186
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice2Cell3 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (2 : Fin ((46 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template186
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice2Cell4 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (2 : Fin ((46 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template187
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice2Cell5 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (2 : Fin ((46 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template187
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice2Cell6 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (2 : Fin ((46 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template187
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice2Cell7 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (2 : Fin ((46 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template187
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice2Cell8 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (2 : Fin ((46 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template187
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice2Cell9 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (2 : Fin ((46 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template187
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice2Cell10 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (2 : Fin ((46 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template187
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice2Cell11 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (2 : Fin ((46 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template188
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice2Cell12 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (2 : Fin ((46 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template188
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice2Cell13 : Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice
    (2 : Fin ((46 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 49) (Row049From000Column (indexAfter
    (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template188
      (Row049From000Witnesses[(indexAfter (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row049From000[(indexAfter (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row049From000Slice2 : ∀ j : Fin (indexSliceWidth 46 (2 : Fin ((46 + 15) / 16))),
    Row049From000Claim (indexAfter (n := 95) 49 (indexFromSlice (2 : Fin ((46 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row049From000Slice2Cell0
  · exact Row049From000Slice2Cell1
  · exact Row049From000Slice2Cell2
  · exact Row049From000Slice2Cell3
  · exact Row049From000Slice2Cell4
  · exact Row049From000Slice2Cell5
  · exact Row049From000Slice2Cell6
  · exact Row049From000Slice2Cell7
  · exact Row049From000Slice2Cell8
  · exact Row049From000Slice2Cell9
  · exact Row049From000Slice2Cell10
  · exact Row049From000Slice2Cell11
  · exact Row049From000Slice2Cell12
  · exact Row049From000Slice2Cell13

theorem Row049From000Tail : ∀ j : Fin 46, Row049From000Claim (indexAfter (n := 95) 49 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row049From000Slice0
  · exact Row049From000Slice1
  · exact Row049From000Slice2

theorem Row049From000Check : ∀ j : Fin 95, 49 ≤ j.val + 0 → Row049From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 49) Row049From000Tail j hupper


theorem Row049From000OK (j : Fin 95) (hupper : 49 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 49).val] = some F ∧
      decodeFlag root block.flags[(Row049From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row049From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row049From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows048From000
end
