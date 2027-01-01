/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block059.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplateBridge
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P007
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Replay.Keys.P073
public import LeanPool.ErdosNesetril.Replay.Keys.P074
public import LeanPool.ErdosNesetril.Replay.Keys.P075
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block073Matrix
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock074.B0001
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock074.B0002

/-! Check gluing witnesses and assemble the verified table for block 074. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock074.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block074.Rows000From000

open EN.Certificate.ReplayGluingRows.Block074
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v01372 v02149;v01309 v02065;v01388 v02181;v02513 v02772;v02539 v02751;v02526 v02696;v0271\
      7 v03055;v02586 v02882;v02675 v02979;v02738 v03000;v10354 v13519 v14649 v14869;v10359 v1\
      3552 v14654 v14819;v10288 v13484 v14670 v14851;v10319 v13538 v14666 v14876;v10359 v1346\
      5 v14654 v14773;v10366 v13526 v14659 v14862;v01375 v02155;v05044 v05388 v07469 v07559;v0\
      1315 v02075;v05001 v05248 v07432 v07522;v01394 v02191;v05030 v05325 v07462 v07552;v0505\
      1 v05353 v07462 v07552;v05449 v06298 v08274 v08761;v05421 v06263 v08239 v08719;v05454 v0\
      6312 v08291 v08796;v05459 v06319 v08284 v08789;v05616 v06550 v08418 v09002;v05511 v0642\
      4 v08357 v08928;v05588 v06515 v08398 v08976;v05623 v06564 v08431 v09021;v05630 v06571 v0\
      8424 v09014;v06298 v08761 v09125 v12062;v06221 v08670 v09099 v12030"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    "v01372/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
      .maskMove0 v02149/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0000.maskMove28;v01309/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0000.maskMove1 v02065/EN.Certificate.ReplayGluingRows.Block074.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove29;v01388/EN.Certificate.ReplayGluingRows.\
      Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1 v02181/EN.Certificate.Repla\
      yGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove29;v02513/EN.Cert\
      ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove15 v\
      02772/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
      .maskMove35;v02539/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0000.maskMove13 v02751/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657c\
      aa4c1b7.MaskMoves.Part0000.maskMove34;v02526/EN.Certificate.ReplayGluingRows.Block074.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove15 v02696/EN.Certificate.ReplayGluingRow\
      s.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove34;v02717/EN.Certificate.Re\
      playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v03055/EN.C\
      ertificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove3\
      6;v02586/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove18 v02882/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Ma\
      skMoves.Part0000.maskMove36;v02675/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0000.maskMove19 v02979/EN.Certificate.ReplayGluingRows.Block074\
      .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove36;v02738/EN.Certificate.ReplayGluing\
      Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v03000/EN.Certificate\
      .ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove37;v10354/E\
      N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
      ve48 v13519/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0000.maskMove56 v14649/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0000.maskMove66 v14869/EN.Certificate.ReplayGluingRows.Block074.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0000.maskMove74;v10359/EN.Certificate.ReplayGluingRows.Block\
      074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v13552/EN.Certificate.ReplayGlu\
      ingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v14654/EN.Certific\
      ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v1481\
      9/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mas\
      kMove73;v10288/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0000.maskMove48 v13484/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c\
      1b7.MaskMoves.Part0000.maskMove55 v14670/EN.Certificate.ReplayGluingRows.Block074.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v14851/EN.Certificate.ReplayGluingRows.Bl\
      ock074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73;v10319/EN.Certificate.Replay\
      GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v13538/EN.Certi\
      ficate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v1\
      4666/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
      maskMove64 v14876/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0000.maskMove73;v10359/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0000.maskMove49 v13465/EN.Certificate.ReplayGluingRows.Block074.Sha\
      redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v14654/EN.Certificate.ReplayGluingRows\
      .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v14773/EN.Certificate.Rep\
      layGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73;v10366/EN.Ce\
      rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove4\
      9 v13526/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove56 v14659/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Ma\
      skMoves.Part0000.maskMove66 v14862/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0000.maskMove74;v01375/EN.Certificate.ReplayGluingRows.Block074\
      .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove0 v02155/EN.Certificate.ReplayGluingR\
      ows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove28;v05044/EN.Certificate.\
      ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v05388/EN\
      .Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
      e114 v07469/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0001.maskMove137 v07559/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0001.maskMove166;v01315/EN.Certificate.ReplayGluingRows.Block074.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0000.maskMove1 v02075/EN.Certificate.ReplayGluingRows.Bloc\
      k074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove29;v05001/EN.Certificate.ReplayGl\
      uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v05248/EN.Certifi\
      cate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v07\
      432/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
      askMove138 v07522/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0001.maskMove167;v01394/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657c\
      aa4c1b7.MaskMoves.Part0000.maskMove1 v02191/EN.Certificate.ReplayGluingRows.Block074.Sha\
      redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove29;v05030/EN.Certificate.ReplayGluingRows\
      .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v05325/EN.Certificate.Rep\
      layGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v07462/EN.C\
      ertificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
      38 v07552/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part\
      0001.maskMove167;v05051/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0000.maskMove79 v05353/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
      b657caa4c1b7.MaskMoves.Part0000.maskMove114 v07462/EN.Certificate.ReplayGluingRows.Block\
      074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove140 v07552/EN.Certificate.ReplayGl\
      uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169;v05449/EN.Certif\
      icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v06\
      298/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
      askMove115 v08274/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0001.maskMove142 v08761/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657c\
      aa4c1b7.MaskMoves.Part0001.maskMove170;v05421/EN.Certificate.ReplayGluingRows.Block074.S\
      haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v06263/EN.Certificate.ReplayGluingRo\
      ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v08239/EN.Certificate.\
      ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove141 v08719/E\
      N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
      ve170;v05454/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0000.maskMove81 v06312/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0000.maskMove115 v08291/EN.Certificate.ReplayGluingRows.Block074.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0001.maskMove142 v08796/EN.Certificate.ReplayGluingRows.Bl\
      ock074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170;v05459/EN.Certificate.Repla\
      yGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v06319/EN.Cert\
      ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 \
      v08284/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      1.maskMove141 v08789/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0001.maskMove170;v05616/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0000.maskMove83 v06550/EN.Certificate.ReplayGluingRows.Block074\
      .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v08418/EN.Certificate.ReplayGluin\
      gRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove143 v09002/EN.Certifica\
      te.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove171;v0551\
      1/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mas\
      kMove83 v06424/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0000.maskMove116 v08357/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0001.maskMove144 v08928/EN.Certificate.ReplayGluingRows.Block074.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172;v05588/EN.Certificate.ReplayGluingRows\
      .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v06515/EN.Certificate.Rep\
      layGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v08398/EN.C\
      ertificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
      43 v08976/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part\
      0001.maskMove171;v05623/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0000.maskMove83 v06564/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
      b657caa4c1b7.MaskMoves.Part0000.maskMove116 v08431/EN.Certificate.ReplayGluingRows.Block\
      074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v09021/EN.Certificate.ReplayGl\
      uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172;v05630/EN.Certif\
      icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v06\
      571/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
      askMove116 v08424/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0001.maskMove144 v09014/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657c\
      aa4c1b7.MaskMoves.Part0001.maskMove172;v06298/EN.Certificate.ReplayGluingRows.Block074.S\
      haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v08761/EN.Certificate.ReplayGluingRo\
      ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v09125/EN.Certificate.\
      ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove145 v12062/E\
      N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
      ve175;v06221/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0000.maskMove84 v08670/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0000.maskMove119 v09099/EN.Certificate.ReplayGluingRows.Block074.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0001.maskMove146 v12030/EN.Certificate.ReplayGluingRows.Bl\
      ock074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove176"

/-- The block column at an offset from column 000 in row 000. -/
noncomputable def Row000From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 000 from column 000. -/
abbrev Row000From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 0) (Row000From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row000From000Witnesses[j.val]?.getD []) (Row000From000[j.val]?.getD ([], [])).1 = true

theorem Row000From000Slice0Cell0 : Row000From000Claim (indexFromSlice (0 : Fin ((34 + 15) / 16))
    ⟨0, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨0, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template0
      (Row000From000Witnesses[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨0, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨0, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice0Cell1 : Row000From000Claim (indexFromSlice (0 : Fin ((34 + 15) / 16))
    ⟨1, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨1, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template0
      (Row000From000Witnesses[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨1, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨1, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice0Cell2 : Row000From000Claim (indexFromSlice (0 : Fin ((34 + 15) / 16))
    ⟨2, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨2, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template0
      (Row000From000Witnesses[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨2, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨2, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice0Cell3 : Row000From000Claim (indexFromSlice (0 : Fin ((34 + 15) / 16))
    ⟨3, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨3, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template1
      (Row000From000Witnesses[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨3, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨3, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice0Cell4 : Row000From000Claim (indexFromSlice (0 : Fin ((34 + 15) / 16))
    ⟨4, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨4, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template1
      (Row000From000Witnesses[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨4, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨4, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice0Cell5 : Row000From000Claim (indexFromSlice (0 : Fin ((34 + 15) / 16))
    ⟨5, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨5, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template1
      (Row000From000Witnesses[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨5, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨5, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice0Cell6 : Row000From000Claim (indexFromSlice (0 : Fin ((34 + 15) / 16))
    ⟨6, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨6, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template2
      (Row000From000Witnesses[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨6, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨6, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice0Cell7 : Row000From000Claim (indexFromSlice (0 : Fin ((34 + 15) / 16))
    ⟨7, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨7, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template2
      (Row000From000Witnesses[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨7, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨7, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice0Cell8 : Row000From000Claim (indexFromSlice (0 : Fin ((34 + 15) / 16))
    ⟨8, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨8, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template2
      (Row000From000Witnesses[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨8, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨8, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice0Cell9 : Row000From000Claim (indexFromSlice (0 : Fin ((34 + 15) / 16))
    ⟨9, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨9, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template2
      (Row000From000Witnesses[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨9, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨9, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice0Cell10 : Row000From000Claim (indexFromSlice (0 : Fin ((34 + 15) /
    16)) ⟨10, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨10, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template3
      (Row000From000Witnesses[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨10, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨10, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice0Cell11 : Row000From000Claim (indexFromSlice (0 : Fin ((34 + 15) /
    16)) ⟨11, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨11, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template3
      (Row000From000Witnesses[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨11, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨11, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice0Cell12 : Row000From000Claim (indexFromSlice (0 : Fin ((34 + 15) /
    16)) ⟨12, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨12, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template3
      (Row000From000Witnesses[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨12, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨12, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice0Cell13 : Row000From000Claim (indexFromSlice (0 : Fin ((34 + 15) /
    16)) ⟨13, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨13, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template3
      (Row000From000Witnesses[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨13, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨13, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice0Cell14 : Row000From000Claim (indexFromSlice (0 : Fin ((34 + 15) /
    16)) ⟨14, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨14, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template3
      (Row000From000Witnesses[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨14, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨14, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice0Cell15 : Row000From000Claim (indexFromSlice (0 : Fin ((34 + 15) /
    16)) ⟨15, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨15, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template3
      (Row000From000Witnesses[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨15, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (0 : Fin ((34 + 15) / 16)) ⟨15, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice0 : ∀ j : Fin (indexSliceWidth 34 (0 : Fin ((34 + 15) / 16))),
    Row000From000Claim (indexFromSlice (0 : Fin ((34 + 15) / 16)) j) := by
  intro j
  fin_cases j
  · exact Row000From000Slice0Cell0
  · exact Row000From000Slice0Cell1
  · exact Row000From000Slice0Cell2
  · exact Row000From000Slice0Cell3
  · exact Row000From000Slice0Cell4
  · exact Row000From000Slice0Cell5
  · exact Row000From000Slice0Cell6
  · exact Row000From000Slice0Cell7
  · exact Row000From000Slice0Cell8
  · exact Row000From000Slice0Cell9
  · exact Row000From000Slice0Cell10
  · exact Row000From000Slice0Cell11
  · exact Row000From000Slice0Cell12
  · exact Row000From000Slice0Cell13
  · exact Row000From000Slice0Cell14
  · exact Row000From000Slice0Cell15

theorem Row000From000Slice1Cell0 : Row000From000Claim (indexFromSlice (1 : Fin ((34 + 15) / 16))
    ⟨0, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨0, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template4
      (Row000From000Witnesses[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨0, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨0, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice1Cell1 : Row000From000Claim (indexFromSlice (1 : Fin ((34 + 15) / 16))
    ⟨1, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨1, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template5
      (Row000From000Witnesses[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨1, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨1, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice1Cell2 : Row000From000Claim (indexFromSlice (1 : Fin ((34 + 15) / 16))
    ⟨2, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨2, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template4
      (Row000From000Witnesses[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨2, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨2, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice1Cell3 : Row000From000Claim (indexFromSlice (1 : Fin ((34 + 15) / 16))
    ⟨3, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨3, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template5
      (Row000From000Witnesses[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨3, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨3, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice1Cell4 : Row000From000Claim (indexFromSlice (1 : Fin ((34 + 15) / 16))
    ⟨4, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨4, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template4
      (Row000From000Witnesses[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨4, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨4, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice1Cell5 : Row000From000Claim (indexFromSlice (1 : Fin ((34 + 15) / 16))
    ⟨5, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨5, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template5
      (Row000From000Witnesses[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨5, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨5, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice1Cell6 : Row000From000Claim (indexFromSlice (1 : Fin ((34 + 15) / 16))
    ⟨6, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨6, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template5
      (Row000From000Witnesses[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨6, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨6, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice1Cell7 : Row000From000Claim (indexFromSlice (1 : Fin ((34 + 15) / 16))
    ⟨7, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨7, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template6
      (Row000From000Witnesses[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨7, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨7, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice1Cell8 : Row000From000Claim (indexFromSlice (1 : Fin ((34 + 15) / 16))
    ⟨8, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨8, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template6
      (Row000From000Witnesses[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨8, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨8, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice1Cell9 : Row000From000Claim (indexFromSlice (1 : Fin ((34 + 15) / 16))
    ⟨9, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨9, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template6
      (Row000From000Witnesses[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨9, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨9, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice1Cell10 : Row000From000Claim (indexFromSlice (1 : Fin ((34 + 15) /
    16)) ⟨10, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨10, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template6
      (Row000From000Witnesses[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨10, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨10, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice1Cell11 : Row000From000Claim (indexFromSlice (1 : Fin ((34 + 15) /
    16)) ⟨11, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨11, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template7
      (Row000From000Witnesses[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨11, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨11, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice1Cell12 : Row000From000Claim (indexFromSlice (1 : Fin ((34 + 15) /
    16)) ⟨12, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨12, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template7
      (Row000From000Witnesses[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨12, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨12, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice1Cell13 : Row000From000Claim (indexFromSlice (1 : Fin ((34 + 15) /
    16)) ⟨13, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨13, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template7
      (Row000From000Witnesses[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨13, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨13, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice1Cell14 : Row000From000Claim (indexFromSlice (1 : Fin ((34 + 15) /
    16)) ⟨14, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨14, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template7
      (Row000From000Witnesses[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨14, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨14, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice1Cell15 : Row000From000Claim (indexFromSlice (1 : Fin ((34 + 15) /
    16)) ⟨15, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨15, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template7
      (Row000From000Witnesses[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨15, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (1 : Fin ((34 + 15) / 16)) ⟨15, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice1 : ∀ j : Fin (indexSliceWidth 34 (1 : Fin ((34 + 15) / 16))),
    Row000From000Claim (indexFromSlice (1 : Fin ((34 + 15) / 16)) j) := by
  intro j
  fin_cases j
  · exact Row000From000Slice1Cell0
  · exact Row000From000Slice1Cell1
  · exact Row000From000Slice1Cell2
  · exact Row000From000Slice1Cell3
  · exact Row000From000Slice1Cell4
  · exact Row000From000Slice1Cell5
  · exact Row000From000Slice1Cell6
  · exact Row000From000Slice1Cell7
  · exact Row000From000Slice1Cell8
  · exact Row000From000Slice1Cell9
  · exact Row000From000Slice1Cell10
  · exact Row000From000Slice1Cell11
  · exact Row000From000Slice1Cell12
  · exact Row000From000Slice1Cell13
  · exact Row000From000Slice1Cell14
  · exact Row000From000Slice1Cell15

theorem Row000From000Slice2Cell0 : Row000From000Claim (indexFromSlice (2 : Fin ((34 + 15) / 16))
    ⟨0, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (2 : Fin ((34 + 15) / 16)) ⟨0, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template8
      (Row000From000Witnesses[(indexFromSlice (2 : Fin ((34 + 15) / 16)) ⟨0, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (2 : Fin ((34 + 15) / 16)) ⟨0, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice2Cell1 : Row000From000Claim (indexFromSlice (2 : Fin ((34 + 15) / 16))
    ⟨1, by decide⟩) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 0) (Row000From000Column
    (indexFromSlice (2 : Fin ((34 + 15) / 16)) ⟨1, by decide⟩))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template8
      (Row000From000Witnesses[(indexFromSlice (2 : Fin ((34 + 15) / 16)) ⟨1, by decide⟩).val
        ]?.getD [])
      (Row000From000[(indexFromSlice (2 : Fin ((34 + 15) / 16)) ⟨1, by decide⟩).val]?.getD ([],
        [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row000From000Slice2 : ∀ j : Fin (indexSliceWidth 34 (2 : Fin ((34 + 15) / 16))),
    Row000From000Claim (indexFromSlice (2 : Fin ((34 + 15) / 16)) j) := by
  intro j
  fin_cases j
  · exact Row000From000Slice2Cell0
  · exact Row000From000Slice2Cell1

theorem Row000From000Tail : ∀ j : Fin 34, Row000From000Claim j := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row000From000Slice0
  · exact Row000From000Slice1
  · exact Row000From000Slice2

theorem Row000From000Check : ∀ j : Fin 34, 0 ≤ j.val + 0 → Row000From000Claim j := by
  intro j hupper
  exact Row000From000Tail j


theorem Row000From000OK (j : Fin 34) (hupper : 0 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 0).val] = some F ∧
      decodeFlag root block.flags[(Row000From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row000From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row000From000Check j hupper)



/-- The pattern keys and flag relabelings for row 001 starting at column 000. -/
noncomputable def Row001From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";v01293 v02049;v01351 v02128;v02526 v02696;v02539 v02675;v02539 v02662;v02641 v03034;v02565 v0\
    2861;v02662 v02958;v02675 v02958;v10366 v13559 v14659 v14844;v10380 v13611 v14659 v14794;v1030\
    0 v13512 v14681 v14833;v10333 v13592 v14670 v14851;v10392 v13512 v14670 v14745;v10406 v13592 v\
    14681 v14837;v01312 v02071;v05019 v05374 v07432 v07522;v01296 v02055;v04994 v05241 v07420 v075\
    10;v01354 v02134;v05026 v05318 v07425 v07515;v05030 v05346 v07425 v07515;v05421 v06221 v08239 \
    v08670;v05416 v06214 v08234 v08663;v05428 v06235 v08267 v08705;v05435 v06242 v08260 v08698;v05\
    553 v06473 v08357 v08928;v05497 v06410 v08344 v08915;v05546 v06466 v08350 v08921;v05560 v0648\
    7 v08385 v08963;v05567 v06494 v08378 v08956;v06263 v08719 v09099 v12030;v06214 v08663 v09094 v\
    12025"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";v01293/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mas\
    kMove0 v02049/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove28;v01351/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove0 v02128/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove28;v02526/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove11 v02696/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove35;v02539/EN.Certificate.ReplayGluingRows.Block074.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove12 v02675/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v02539/EN.Certificate.ReplayGluingRows.\
    Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove16 v02662/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v02641/EN.Certificate.Rep\
    layGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v03034/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove36;v02565/EN.C\
    ertificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v028\
    61/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    36;v02662/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove18 v02958/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove36;v02675/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove18 v02958/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove37;v10366/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove48 v13559/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v14659/EN.Certificate.ReplayGluingRows.Block074.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v14844/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove74;v10380/EN.Certificate.ReplayGluingR\
    ows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v13611/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v14659/EN.Certificate\
    .ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v14794/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73;v10300/\
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 \
    v13512/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move55 v14681/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove64 v14833/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove73;v10333/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove48 v13592/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove55 v14670/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove64 v14851/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove74;v10392/EN.Certificate.ReplayGluingRows.Block0\
    74.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove49 v13512/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v14670/EN.Certificate.ReplayGlu\
    ingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v14745/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73;v10406/EN.Certifi\
    cate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v13592/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v14\
    681/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e67 v14837/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove74;v01312/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove0 v02071/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove28;v05019/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove79 v05374/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove114 v07432/EN.Certificate.ReplayGluingRows.Block074.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v07522/EN.Certificate.ReplayGluingRows.Block074\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove166;v01296/EN.Certificate.ReplayGluingRows.\
    Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove0 v02055/EN.Certificate.ReplayGluin\
    gRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove28;v04994/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v05241/EN.Certifica\
    te.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v07420/EN.C\
    ertificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v07\
    510/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e166;v01354/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove0 v02134/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove28;v05026/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove79 v05318/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove114 v07425/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove137 v07515/EN.Certificate.ReplayGluingRows.Block074.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove166;v05030/EN.Certificate.ReplayGluingRows.Block0\
    74.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v05346/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v07425/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v07515/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove168;v05421/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v06221/\
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11\
    5 v08239/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove142 v08670/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove170;v05416/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove81 v06214/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove115 v08234/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove142 v08663/EN.Certificate.ReplayGluingRows.Block074.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170;v05428/EN.Certificate.ReplayGluingRows.Block0\
    74.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v06235/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v08267/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove142 v08705/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170;v05435/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v06242/\
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11\
    5 v08260/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove142 v08698/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove170;v05553/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove83 v06473/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove116 v08357/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove143 v08928/EN.Certificate.ReplayGluingRows.Block074.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove171;v05497/EN.Certificate.ReplayGluingRows.Block0\
    74.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v06410/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v08344/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove143 v08915/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove171;v05546/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v06466/\
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11\
    6 v08350/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove143 v08921/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove171;v05560/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove83 v06487/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove116 v08385/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove143 v08963/EN.Certificate.ReplayGluingRows.Block074.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove171;v05567/EN.Certificate.ReplayGluingRows.Block0\
    74.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v06494/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v08378/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove143 v08956/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove171;v06263/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v08719/\
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11\
    9 v09099/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove145 v12030/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove175;v06214/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove84 v08663/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove119 v09094/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove145 v12025/EN.Certificate.ReplayGluingRows.Block074.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175"

/-- The block column at an offset from column 000 in row 001. -/
noncomputable def Row001From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 001 from column 000. -/
abbrev Row001From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 1) (Row001From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row001From000Witnesses[j.val]?.getD []) (Row001From000[j.val]?.getD ([], [])).1 = true

theorem Row001From000Slice0Cell0 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (0
    : Fin ((33 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template0
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice0Cell1 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (0
    : Fin ((33 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template0
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice0Cell2 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (0
    : Fin ((33 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template1
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice0Cell3 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (0
    : Fin ((33 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template1
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice0Cell4 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (0
    : Fin ((33 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template1
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice0Cell5 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (0
    : Fin ((33 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template2
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice0Cell6 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (0
    : Fin ((33 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template2
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice0Cell7 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (0
    : Fin ((33 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template2
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice0Cell8 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (0
    : Fin ((33 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template2
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16))
        ⟨8, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice0Cell9 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (0
    : Fin ((33 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template3
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16))
        ⟨9, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice0Cell10 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice
    (0 : Fin ((33 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template3
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16))
        ⟨10, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice0Cell11 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice
    (0 : Fin ((33 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template3
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16))
        ⟨11, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice0Cell12 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice
    (0 : Fin ((33 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template3
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16))
        ⟨12, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice0Cell13 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice
    (0 : Fin ((33 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template3
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16))
        ⟨13, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice0Cell14 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice
    (0 : Fin ((33 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template3
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16))
        ⟨14, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice0Cell15 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice
    (0 : Fin ((33 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template4
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16))
        ⟨15, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice0 : ∀ j : Fin (indexSliceWidth 33 (0 : Fin ((33 + 15) / 16))),
    Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (0 : Fin ((33 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row001From000Slice0Cell0
  · exact Row001From000Slice0Cell1
  · exact Row001From000Slice0Cell2
  · exact Row001From000Slice0Cell3
  · exact Row001From000Slice0Cell4
  · exact Row001From000Slice0Cell5
  · exact Row001From000Slice0Cell6
  · exact Row001From000Slice0Cell7
  · exact Row001From000Slice0Cell8
  · exact Row001From000Slice0Cell9
  · exact Row001From000Slice0Cell10
  · exact Row001From000Slice0Cell11
  · exact Row001From000Slice0Cell12
  · exact Row001From000Slice0Cell13
  · exact Row001From000Slice0Cell14
  · exact Row001From000Slice0Cell15

theorem Row001From000Slice1Cell0 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (1
    : Fin ((33 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template5
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice1Cell1 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (1
    : Fin ((33 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template4
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice1Cell2 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (1
    : Fin ((33 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template5
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice1Cell3 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (1
    : Fin ((33 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template4
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice1Cell4 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (1
    : Fin ((33 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template5
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice1Cell5 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (1
    : Fin ((33 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template5
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice1Cell6 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (1
    : Fin ((33 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template6
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice1Cell7 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (1
    : Fin ((33 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template6
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice1Cell8 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (1
    : Fin ((33 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template6
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16))
        ⟨8, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice1Cell9 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (1
    : Fin ((33 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template6
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16))
        ⟨9, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice1Cell10 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice
    (1 : Fin ((33 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template7
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16))
        ⟨10, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice1Cell11 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice
    (1 : Fin ((33 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template7
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16))
        ⟨11, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice1Cell12 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice
    (1 : Fin ((33 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template7
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16))
        ⟨12, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice1Cell13 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice
    (1 : Fin ((33 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template7
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16))
        ⟨13, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice1Cell14 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice
    (1 : Fin ((33 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template7
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16))
        ⟨14, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice1Cell15 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice
    (1 : Fin ((33 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template8
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16))
        ⟨15, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice1 : ∀ j : Fin (indexSliceWidth 33 (1 : Fin ((33 + 15) / 16))),
    Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (1 : Fin ((33 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row001From000Slice1Cell0
  · exact Row001From000Slice1Cell1
  · exact Row001From000Slice1Cell2
  · exact Row001From000Slice1Cell3
  · exact Row001From000Slice1Cell4
  · exact Row001From000Slice1Cell5
  · exact Row001From000Slice1Cell6
  · exact Row001From000Slice1Cell7
  · exact Row001From000Slice1Cell8
  · exact Row001From000Slice1Cell9
  · exact Row001From000Slice1Cell10
  · exact Row001From000Slice1Cell11
  · exact Row001From000Slice1Cell12
  · exact Row001From000Slice1Cell13
  · exact Row001From000Slice1Cell14
  · exact Row001From000Slice1Cell15

theorem Row001From000Slice2Cell0 : Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (2
    : Fin ((33 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 1) (Row001From000Column (indexAfter (n
    := 34) 1 (indexFromSlice (2 : Fin ((33 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template8
      (Row001From000Witnesses[(indexAfter (n := 34) 1 (indexFromSlice (2 : Fin ((33 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row001From000[(indexAfter (n := 34) 1 (indexFromSlice (2 : Fin ((33 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row001From000Slice2 : ∀ j : Fin (indexSliceWidth 33 (2 : Fin ((33 + 15) / 16))),
    Row001From000Claim (indexAfter (n := 34) 1 (indexFromSlice (2 : Fin ((33 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row001From000Slice2Cell0

theorem Row001From000Tail : ∀ j : Fin 33, Row001From000Claim (indexAfter (n := 34) 1 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row001From000Slice0
  · exact Row001From000Slice1
  · exact Row001From000Slice2

theorem Row001From000Check : ∀ j : Fin 34, 1 ≤ j.val + 0 → Row001From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 1) Row001From000Tail j hupper


theorem Row001From000OK (j : Fin 34) (hupper : 1 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 1).val] = some F ∧
      decodeFlag root block.flags[(Row001From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row001From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row001From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block074.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block074.Rows000From000

open EN.Certificate.ReplayGluingRows.Block074
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v01430 v02260;v02539 v02751;v02526 v02738;v02539 v02675;v02751 v03076;v02607 v02903;v02696 v\
    03000;v02751 v02979;v10319 v13533 v14666 v14812;v10340 v13545 v14675 v14801;v10281 v13465 v146\
    59 v14794;v10314 v13526 v14654 v14819;v10326 v13484 v14666 v14752;v10333 v13538 v14670 v14805;\
    v01391 v02187;v05055 v05395 v07462 v07552;v01357 v02138;v05008 v05255 v07425 v07515;v01433 v02\
    266;v05037 v05332 v07451 v07541;v05055 v05360 v07457 v07547;v05459 v06326 v08284 v08782;v0543\
    5 v06291 v08260 v08740;v05471 v06375 v08325 v08880;v05485 v06389 v08320 v08873;v05637 v06578 v\
    08431 v09021;v05532 v06452 v08385 v08963;v05609 v06543 v08411 v08995;v05658 v06627 v08472 v090\
    82;v05672 v06641 v08458 v09068;v06319 v08789 v09135 v12072;v06242 v08698 v09118 v12049"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;v01430/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove0 v02260/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove28;v02539/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove14 v02751/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove35;v02526/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove14 v02738/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove35;v02539/EN.Certificate.ReplayGluingRows.Block074.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove17 v02675/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove34;v02751/EN.Certificate.ReplayGluingRow\
    s.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v03076/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove36;v02607/EN.Certificate.R\
    eplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v02903/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove36;v02696/EN\
    .Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove19 v0\
    3000/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve36;v02751/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove19 v02979/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove37;v10319/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove49 v13533/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove55 v14666/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove66 v14812/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove74;v10340/EN.Certificate.ReplayGluingRows.Block074\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove49 v13545/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v14675/EN.Certificate.ReplayGluin\
    gRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v14801/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73;v10281/EN.Certifica\
    te.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove49 v13465/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v1465\
    9/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove6\
    5 v14794/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove74;v10314/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove48 v13526/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove55 v14654/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove65 v14819/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove74;v10326/EN.Certificate.ReplayGluingRows.Block074.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove49 v13484/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v14666/EN.Certificate.ReplayGluingRows.Bloc\
    k074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove67 v14752/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove73;v10333/EN.Certificate.ReplayG\
    luingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove49 v13538/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove55 v14670/EN.Certi\
    ficate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove65 v14805/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove74;v\
    01391/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove0 v02187/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove28;v05055/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove79 v05395/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove114 v07462/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove137 v07552/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove166;v01357/EN.Certificate.ReplayGluingRows.Block074.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1 v02138/EN.Certificate.ReplayGluingRows.Block0\
    74.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove29;v05008/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79 v05255/EN.Certificate.ReplayGlu\
    ingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v07425/EN.Certificate.R\
    eplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138 v07515/EN.Certi\
    ficate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167;v01433/\
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove0 v\
    02266/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove28;v05037/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove80 v05332/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove114 v07451/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove137 v07541/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove166;v05055/EN.Certificate.ReplayGluingRows.Block074.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove80 v05360/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v07457/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v07547/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove166;v05459/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v06326/EN.Certifica\
    te.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v08284/EN.C\
    ertificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove142 v08\
    782/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e170;v05435/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove81 v06291/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove115 v08260/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove141 v08740/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove170;v05471/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove81 v06375/EN.Certificate.ReplayGluingRows.Block074.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v08325/EN.Certificate.ReplayGluingRows.Bloc\
    k074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove142 v08880/EN.Certificate.ReplayGluingR\
    ows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170;v05485/EN.Certificate.Repla\
    yGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v06389/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove115 v08320/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove142 v088\
    73/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    170;v05637/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove83 v06578/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove116 v08431/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove143 v09021/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove171;v05532/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove83 v06452/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v08385/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v08963/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172;v05609/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v06543/EN.Certificate\
    .ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v08411/EN.Cer\
    tificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove143 v0899\
    5/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    71;v05658/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove83 v06627/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove116 v08472/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove143 v09082/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove171;v05672/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove83 v06641/EN.Certificate.ReplayGluingRows.Block074.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v08458/EN.Certificate.ReplayGluingRows.Block0\
    74.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v09068/EN.Certificate.ReplayGluingRow\
    s.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172;v06319/EN.Certificate.ReplayG\
    luingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v08789/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v09135/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove145 v12072\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove17\
    5;v06242/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove84 v08698/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove119 v09118/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove146 v12049/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove176"

/-- The block column at an offset from column 000 in row 002. -/
noncomputable def Row002From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 002 from column 000. -/
abbrev Row002From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 2) (Row002From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row002From000Witnesses[j.val]?.getD []) (Row002From000[j.val]?.getD ([], [])).1 = true

theorem Row002From000Slice0Cell0 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (0
    : Fin ((32 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template0
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice0Cell1 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (0
    : Fin ((32 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template1
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice0Cell2 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (0
    : Fin ((32 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template1
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice0Cell3 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (0
    : Fin ((32 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template1
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice0Cell4 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (0
    : Fin ((32 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template2
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice0Cell5 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (0
    : Fin ((32 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template2
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice0Cell6 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (0
    : Fin ((32 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template2
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice0Cell7 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (0
    : Fin ((32 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template2
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice0Cell8 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (0
    : Fin ((32 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template3
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16))
        ⟨8, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice0Cell9 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (0
    : Fin ((32 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template3
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16))
        ⟨9, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice0Cell10 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice
    (0 : Fin ((32 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template3
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16))
        ⟨10, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice0Cell11 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice
    (0 : Fin ((32 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template3
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16))
        ⟨11, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice0Cell12 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice
    (0 : Fin ((32 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template3
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16))
        ⟨12, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice0Cell13 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice
    (0 : Fin ((32 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template3
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16))
        ⟨13, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice0Cell14 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice
    (0 : Fin ((32 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template4
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16))
        ⟨14, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice0Cell15 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice
    (0 : Fin ((32 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template5
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16))
        ⟨15, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice0 : ∀ j : Fin (indexSliceWidth 32 (0 : Fin ((32 + 15) / 16))),
    Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (0 : Fin ((32 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row002From000Slice0Cell0
  · exact Row002From000Slice0Cell1
  · exact Row002From000Slice0Cell2
  · exact Row002From000Slice0Cell3
  · exact Row002From000Slice0Cell4
  · exact Row002From000Slice0Cell5
  · exact Row002From000Slice0Cell6
  · exact Row002From000Slice0Cell7
  · exact Row002From000Slice0Cell8
  · exact Row002From000Slice0Cell9
  · exact Row002From000Slice0Cell10
  · exact Row002From000Slice0Cell11
  · exact Row002From000Slice0Cell12
  · exact Row002From000Slice0Cell13
  · exact Row002From000Slice0Cell14
  · exact Row002From000Slice0Cell15

theorem Row002From000Slice1Cell0 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (1
    : Fin ((32 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template4
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice1Cell1 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (1
    : Fin ((32 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template5
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice1Cell2 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (1
    : Fin ((32 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template4
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice1Cell3 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (1
    : Fin ((32 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template5
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice1Cell4 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (1
    : Fin ((32 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template5
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice1Cell5 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (1
    : Fin ((32 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template6
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice1Cell6 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (1
    : Fin ((32 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template6
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice1Cell7 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (1
    : Fin ((32 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template6
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice1Cell8 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (1
    : Fin ((32 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template6
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16))
        ⟨8, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice1Cell9 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (1
    : Fin ((32 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template7
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16))
        ⟨9, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice1Cell10 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice
    (1 : Fin ((32 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template7
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16))
        ⟨10, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice1Cell11 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice
    (1 : Fin ((32 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template7
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16))
        ⟨11, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice1Cell12 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice
    (1 : Fin ((32 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template7
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16))
        ⟨12, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice1Cell13 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice
    (1 : Fin ((32 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template7
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16))
        ⟨13, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice1Cell14 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice
    (1 : Fin ((32 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template8
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16))
        ⟨14, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice1Cell15 : Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice
    (1 : Fin ((32 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 2) (Row002From000Column (indexAfter (n
    := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template8
      (Row002From000Witnesses[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16))
        ⟨15, by decide⟩)).val]?.getD [])
      (Row002From000[(indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row002From000Slice1 : ∀ j : Fin (indexSliceWidth 32 (1 : Fin ((32 + 15) / 16))),
    Row002From000Claim (indexAfter (n := 34) 2 (indexFromSlice (1 : Fin ((32 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row002From000Slice1Cell0
  · exact Row002From000Slice1Cell1
  · exact Row002From000Slice1Cell2
  · exact Row002From000Slice1Cell3
  · exact Row002From000Slice1Cell4
  · exact Row002From000Slice1Cell5
  · exact Row002From000Slice1Cell6
  · exact Row002From000Slice1Cell7
  · exact Row002From000Slice1Cell8
  · exact Row002From000Slice1Cell9
  · exact Row002From000Slice1Cell10
  · exact Row002From000Slice1Cell11
  · exact Row002From000Slice1Cell12
  · exact Row002From000Slice1Cell13
  · exact Row002From000Slice1Cell14
  · exact Row002From000Slice1Cell15

theorem Row002From000Tail : ∀ j : Fin 32, Row002From000Claim (indexAfter (n := 34) 2 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row002From000Slice0
  · exact Row002From000Slice1

theorem Row002From000Check : ∀ j : Fin 34, 2 ≤ j.val + 0 → Row002From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 2) Row002From000Tail j hupper


theorem Row002From000OK (j : Fin 34) (hupper : 2 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 2).val] = some F ∧
      decodeFlag root block.flags[(Row002From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row002From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row002From000Check j hupper)



/-- The pattern keys and flag relabelings for row 003 starting at column 000. -/
noncomputable def Row003From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;v01372 v02149;v01388 v02181;v01309 v02065;v02717 v03055;v02738 v03000;v02675 v02979;v0\
      2586 v02882;v07749 v10579 v12929 v13769;v07775 v10600 v12941 v13776;v07762 v10586 v1293\
      5 v13741;v07768 v10614 v12947 v13795;v07717 v10432 v12843 v13642;v07755 v10537 v12887 v1\
      3729;v02514 v02779;v05478 v05679 v07623 v07707;v02527 v02711;v05442 v05574 v07588 v07672\
      \x3bv02542 v02766;v05435 v05609 v07616 v07700;v05459 v05637 v07616 v07700;v09492 v09600 \
      v09792 v10044;v09496 v09607 v09785 v10037;v09501 v09586 v09796 v10023;v09504 v09560 v097\
      74 v10002;v09534 v09706 v10399 v10719;v09513 v09638 v10366 v10649;v09541 v09713 v10380 v\
      10712;v09548 v09678 v10406 v10698;v09553 v09692 v10392 v10677;v09600 v10044 v12818 v1312\
      7;v09567 v09939 v12806 v13115"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;v01372/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove20 v02149/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove38;v01388/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove21 v02181/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove39;v01309/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove21 v02065/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove39;v02717/EN.Certificate.ReplayGluingRows.Block074.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22 v03055/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove41;v02738/EN.Certificate.ReplayGluingR\
    ows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22 v03000/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove40;v02675/EN.Certificate\
    .ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23 v02979/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove41;v02586/\
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22 \
    v02882/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move41;v07749/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove50 v10579/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove57 v12929/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove68 v13769/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove75;v07775/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove50 v10600/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v12941/EN.Certificate.ReplayGluingRows.Block0\
    74.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v13776/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76;v07762/EN.Certificate.ReplayGlu\
    ingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50 v10586/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v12935/EN.Certifi\
    cate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v13741/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76;v07\
    768/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e51 v10614/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove57 v12947/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove69 v13795/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove75;v07717/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove50 v10432/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove57 v12843/EN.Certificate.ReplayGluingRows.Block074.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v13642/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove75;v07755/EN.Certificate.ReplayGluingRows.Bl\
    ock074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v10537/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v12887/EN.Certificate.Repla\
    yGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v13729/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove75;v02514/EN.Cer\
    tificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove2 v02779/\
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove30;\
    v05478/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move86 v05679/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove120 v07623/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove147 v07707/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove177;v02527/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove2 v02711/EN.Certificate.ReplayGluingRows.Block074.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove31;v05442/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v05574/EN.Certificate.ReplayGluingRows.Bloc\
    k074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove120 v07588/EN.Certificate.ReplayGluingR\
    ows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149 v07672/EN.Certificate.Repla\
    yGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179;v02542/EN.Certifica\
    te.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove5 v02766/EN.Cer\
    tificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove31;v05435\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove8\
    6 v05609/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove120 v07616/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove149 v07700/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove179;v05459/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove86 v05637/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove120 v07616/EN.Certificate.ReplayGluingRows.Block074.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove150 v07700/EN.Certificate.ReplayGluingRows.Block0\
    74.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove180;v09492/EN.Certificate.ReplayGluingRow\
    s.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove88 v09600/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v09792/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove156 v10044/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove183;v09496\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove8\
    8 v09607/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove123 v09785/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove155 v10037/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove183;v09501/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove90 v09586/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove122 v09796/EN.Certificate.ReplayGluingRows.Block074.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove156 v10023/EN.Certificate.ReplayGluingRows.Block0\
    74.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove183;v09504/EN.Certificate.ReplayGluingRow\
    s.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove88 v09560/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v09774/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove156 v10002/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove183;v09534\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9\
    8 v09706/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove126 v10399/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove158 v10719/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove186;v09513/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove98 v09638/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove126 v10366/EN.Certificate.ReplayGluingRows.Block074.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158 v10649/EN.Certificate.ReplayGluingRows.Block0\
    74.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove186;v09541/EN.Certificate.ReplayGluingRow\
    s.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v09713/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove126 v10380/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158 v10712/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove186;v09548\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9\
    8 v09678/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove126 v10406/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove158 v10698/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove186;v09553/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove98 v09692/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove127 v10392/EN.Certificate.ReplayGluingRows.Block074.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159 v10677/EN.Certificate.ReplayGluingRows.Block0\
    74.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove186;v09600/EN.Certificate.ReplayGluingRow\
    s.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove102 v10044/EN.Certificate.ReplayG\
    luingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove134 v12818/EN.Certificate\
    .ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161 v13127/EN.Cer\
    tificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189;v0956\
    7/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1\
    03 v09939/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove134 v12806/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove162 v13115/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove190"

/-- The block column at an offset from column 000 in row 003. -/
noncomputable def Row003From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 003 from column 000. -/
abbrev Row003From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 3) (Row003From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row003From000Witnesses[j.val]?.getD []) (Row003From000[j.val]?.getD ([], [])).1 = true

theorem Row003From000Slice0Cell0 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (0
    : Fin ((31 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template9
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice0Cell1 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (0
    : Fin ((31 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template9
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice0Cell2 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (0
    : Fin ((31 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template9
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice0Cell3 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (0
    : Fin ((31 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template10
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice0Cell4 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (0
    : Fin ((31 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template10
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice0Cell5 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (0
    : Fin ((31 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template10
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice0Cell6 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (0
    : Fin ((31 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template10
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice0Cell7 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (0
    : Fin ((31 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template11
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice0Cell8 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (0
    : Fin ((31 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template11
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16))
        ⟨8, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice0Cell9 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (0
    : Fin ((31 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template11
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16))
        ⟨9, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice0Cell10 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice
    (0 : Fin ((31 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template11
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16))
        ⟨10, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice0Cell11 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice
    (0 : Fin ((31 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template11
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16))
        ⟨11, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice0Cell12 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice
    (0 : Fin ((31 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template11
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16))
        ⟨12, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice0Cell13 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice
    (0 : Fin ((31 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template12
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16))
        ⟨13, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice0Cell14 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice
    (0 : Fin ((31 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template13
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16))
        ⟨14, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice0Cell15 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice
    (0 : Fin ((31 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template12
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16))
        ⟨15, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice0 : ∀ j : Fin (indexSliceWidth 31 (0 : Fin ((31 + 15) / 16))),
    Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (0 : Fin ((31 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row003From000Slice0Cell0
  · exact Row003From000Slice0Cell1
  · exact Row003From000Slice0Cell2
  · exact Row003From000Slice0Cell3
  · exact Row003From000Slice0Cell4
  · exact Row003From000Slice0Cell5
  · exact Row003From000Slice0Cell6
  · exact Row003From000Slice0Cell7
  · exact Row003From000Slice0Cell8
  · exact Row003From000Slice0Cell9
  · exact Row003From000Slice0Cell10
  · exact Row003From000Slice0Cell11
  · exact Row003From000Slice0Cell12
  · exact Row003From000Slice0Cell13
  · exact Row003From000Slice0Cell14
  · exact Row003From000Slice0Cell15

theorem Row003From000Slice1Cell0 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (1
    : Fin ((31 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template13
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice1Cell1 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (1
    : Fin ((31 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template12
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice1Cell2 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (1
    : Fin ((31 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template13
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice1Cell3 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (1
    : Fin ((31 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template13
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice1Cell4 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (1
    : Fin ((31 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template14
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice1Cell5 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (1
    : Fin ((31 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template14
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice1Cell6 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (1
    : Fin ((31 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template14
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice1Cell7 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (1
    : Fin ((31 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template14
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice1Cell8 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (1
    : Fin ((31 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template15
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16))
        ⟨8, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice1Cell9 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (1
    : Fin ((31 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template15
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16))
        ⟨9, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice1Cell10 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice
    (1 : Fin ((31 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template15
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16))
        ⟨10, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice1Cell11 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice
    (1 : Fin ((31 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template15
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16))
        ⟨11, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice1Cell12 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice
    (1 : Fin ((31 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template15
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16))
        ⟨12, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice1Cell13 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice
    (1 : Fin ((31 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template16
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16))
        ⟨13, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice1Cell14 : Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice
    (1 : Fin ((31 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 3) (Row003From000Column (indexAfter (n
    := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template16
      (Row003From000Witnesses[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16))
        ⟨14, by decide⟩)).val]?.getD [])
      (Row003From000[(indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row003From000Slice1 : ∀ j : Fin (indexSliceWidth 31 (1 : Fin ((31 + 15) / 16))),
    Row003From000Claim (indexAfter (n := 34) 3 (indexFromSlice (1 : Fin ((31 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row003From000Slice1Cell0
  · exact Row003From000Slice1Cell1
  · exact Row003From000Slice1Cell2
  · exact Row003From000Slice1Cell3
  · exact Row003From000Slice1Cell4
  · exact Row003From000Slice1Cell5
  · exact Row003From000Slice1Cell6
  · exact Row003From000Slice1Cell7
  · exact Row003From000Slice1Cell8
  · exact Row003From000Slice1Cell9
  · exact Row003From000Slice1Cell10
  · exact Row003From000Slice1Cell11
  · exact Row003From000Slice1Cell12
  · exact Row003From000Slice1Cell13
  · exact Row003From000Slice1Cell14

theorem Row003From000Tail : ∀ j : Fin 31, Row003From000Claim (indexAfter (n := 34) 3 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row003From000Slice0
  · exact Row003From000Slice1

theorem Row003From000Check : ∀ j : Fin 34, 3 ≤ j.val + 0 → Row003From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 3) Row003From000Tail j hupper


theorem Row003From000OK (j : Fin 34) (hupper : 3 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 3).val] = some F ∧
      decodeFlag root block.flags[(Row003From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row003From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row003From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block074.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block074.Rows000From000

open EN.Certificate.ReplayGluingRows.Block074
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v01430 v02260;v01351 v02128;v02751 v03076;v02751 v02979;v02696 v03000;v02607 v02903;v0776\
    8 v10607 v12947 v13781;v07854 v10691 v12991 v13788;v07828 v10642 v12972 v13755;v07848 v10712 v\
    13011 v13814;v07736 v10460 v12861 v13649;v07808 v10565 v12915 v13748;v02540 v02761;v05485 v056\
    72 v07616 v07700;v02542 v02690;v05435 v05567 v07581 v07665;v02527 v02745;v05442 v05602 v07607 \
    v07691;v05459 v05630 v07612 v07696;v09504 v09593 v09774 v09974;v09501 v09586 v09770 v09967;v09\
    496 v09581 v09785 v09960;v09504 v09553 v09781 v09953;v09560 v09725 v10333 v10614;v09527 v0965\
    9 v10319 v10586;v09586 v09739 v10326 v10607;v09567 v09699 v10347 v10600;v09593 v09685 v10340 v\
    10593;v09560 v10002 v12773 v13082;v09548 v09918 v12766 v13075"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;v01430/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove20 v02260/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove38;v01351/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove21 v02128/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove39;v02751/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove22 v03076/EN.Certificate.ReplayGluingRows.Block074.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove41;v02751/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23 v02979/EN.Certificate.ReplayGluingRows.Bl\
    ock074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove40;v02696/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23 v03000/EN.Certificate.Repla\
    yGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove41;v02607/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22 v02903/EN.Cer\
    tificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove41;v07768\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove5\
    0 v10607/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove57 v12947/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove68 v13781/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove75;v07854/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove50 v10691/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove57 v12991/EN.Certificate.ReplayGluingRows.Block074.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove68 v13788/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76;v07828/EN.Certificate.ReplayGluingRows.Bloc\
    k074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50 v10642/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v12972/EN.Certificate.ReplayG\
    luingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v13755/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76;v07848/EN.Certi\
    ficate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50 v10712/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v\
    13011/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove68 v13814/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove75;v07736/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove50 v10460/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove57 v12861/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove68 v13649/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove75;v07808/EN.Certificate.ReplayGluingRows.Block074.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v10565/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v12915/EN.Certificate.ReplayGluingRows.\
    Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v13748/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove75;v02540/EN.Certificate.Rep\
    layGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove4 v02761/EN.Certifica\
    te.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove30;v05485/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v0567\
    2/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1\
    20 v07616/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove147 v07700/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove177;v02542/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove3 v02690/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove31;v05435/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove85 v05567/EN.Certificate.ReplayGluingRows.Block074.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove120 v07581/EN.Certificate.ReplayGluingRows.Block074\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149 v07665/EN.Certificate.ReplayGluingRows.\
    Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179;v02527/EN.Certificate.ReplayGlu\
    ingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove4 v02745/EN.Certificate.Rep\
    layGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove30;v05442/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v05602/EN.C\
    ertificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove120 v07\
    607/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e147 v07691/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove177;v05459/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove85 v05630/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove120 v07612/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove147 v07696/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove177;v09504/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove91 v09593/EN.Certificate.ReplayGluingRows.Bloc\
    k074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v09774/EN.Certificate.ReplayGluingR\
    ows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove153 v09974/EN.Certificate.Repla\
    yGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove183;v09501/EN.Certifica\
    te.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove91 v09586/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v097\
    70/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    155 v09967/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove183;v09496/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove94 v09581/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove123 v09785/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove153 v09960/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove183;v09504/EN.Certificate.ReplayGluingRows.Block074.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v09553/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v09781/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove156 v09953/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove183;v09560/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v09725/EN.Cer\
    tificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove126 v1033\
    3/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    58 v10614/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove186;v09527/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove98 v09659/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove126 v10319/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove158 v10586/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove186;v09586/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v09739/EN.Certificate.ReplayGluingRows.Block0\
    74.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127 v10326/EN.Certificate.ReplayGluingRow\
    s.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158 v10607/EN.Certificate.ReplayG\
    luingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove186;v09567/EN.Certificate\
    .ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v09699/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove126 v10347\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove15\
    8 v10600/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove186;v09593/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove99 v09685/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove127 v10340/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove158 v10593/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove186;v09560/EN.Certificate.ReplayGluingRows.Block074.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove102 v10002/EN.Certificate.ReplayGluingRows.Block0\
    74.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove134 v12773/EN.Certificate.ReplayGluingRow\
    s.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161 v13082/EN.Certificate.ReplayG\
    luingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189;v09548/EN.Certificate\
    .ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove102 v09918/EN.Cer\
    tificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove134 v1276\
    6/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    61 v13075/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove189"

/-- The block column at an offset from column 000 in row 004. -/
noncomputable def Row004From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 004 from column 000. -/
abbrev Row004From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 4) (Row004From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row004From000Witnesses[j.val]?.getD []) (Row004From000[j.val]?.getD ([], [])).1 = true

theorem Row004From000Slice0Cell0 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (0
    : Fin ((30 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template9
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice0Cell1 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (0
    : Fin ((30 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template9
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice0Cell2 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (0
    : Fin ((30 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template10
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice0Cell3 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (0
    : Fin ((30 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template10
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice0Cell4 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (0
    : Fin ((30 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template10
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice0Cell5 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (0
    : Fin ((30 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template10
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice0Cell6 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (0
    : Fin ((30 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template11
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice0Cell7 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (0
    : Fin ((30 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template11
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice0Cell8 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (0
    : Fin ((30 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template11
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16))
        ⟨8, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice0Cell9 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (0
    : Fin ((30 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template11
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16))
        ⟨9, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice0Cell10 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice
    (0 : Fin ((30 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template11
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16))
        ⟨10, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice0Cell11 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice
    (0 : Fin ((30 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template11
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16))
        ⟨11, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice0Cell12 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice
    (0 : Fin ((30 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template12
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16))
        ⟨12, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice0Cell13 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice
    (0 : Fin ((30 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template13
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16))
        ⟨13, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice0Cell14 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice
    (0 : Fin ((30 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template12
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16))
        ⟨14, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice0Cell15 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice
    (0 : Fin ((30 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template13
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16))
        ⟨15, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice0 : ∀ j : Fin (indexSliceWidth 30 (0 : Fin ((30 + 15) / 16))),
    Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (0 : Fin ((30 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row004From000Slice0Cell0
  · exact Row004From000Slice0Cell1
  · exact Row004From000Slice0Cell2
  · exact Row004From000Slice0Cell3
  · exact Row004From000Slice0Cell4
  · exact Row004From000Slice0Cell5
  · exact Row004From000Slice0Cell6
  · exact Row004From000Slice0Cell7
  · exact Row004From000Slice0Cell8
  · exact Row004From000Slice0Cell9
  · exact Row004From000Slice0Cell10
  · exact Row004From000Slice0Cell11
  · exact Row004From000Slice0Cell12
  · exact Row004From000Slice0Cell13
  · exact Row004From000Slice0Cell14
  · exact Row004From000Slice0Cell15

theorem Row004From000Slice1Cell0 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (1
    : Fin ((30 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template12
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice1Cell1 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (1
    : Fin ((30 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template13
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice1Cell2 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (1
    : Fin ((30 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template13
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice1Cell3 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (1
    : Fin ((30 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template14
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice1Cell4 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (1
    : Fin ((30 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template14
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice1Cell5 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (1
    : Fin ((30 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template14
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice1Cell6 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (1
    : Fin ((30 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template14
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice1Cell7 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (1
    : Fin ((30 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template15
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice1Cell8 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (1
    : Fin ((30 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template15
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16))
        ⟨8, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice1Cell9 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (1
    : Fin ((30 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template15
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16))
        ⟨9, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice1Cell10 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice
    (1 : Fin ((30 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template15
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16))
        ⟨10, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice1Cell11 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice
    (1 : Fin ((30 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template15
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16))
        ⟨11, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice1Cell12 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice
    (1 : Fin ((30 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template16
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16))
        ⟨12, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice1Cell13 : Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice
    (1 : Fin ((30 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 4) (Row004From000Column (indexAfter (n
    := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template16
      (Row004From000Witnesses[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16))
        ⟨13, by decide⟩)).val]?.getD [])
      (Row004From000[(indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row004From000Slice1 : ∀ j : Fin (indexSliceWidth 30 (1 : Fin ((30 + 15) / 16))),
    Row004From000Claim (indexAfter (n := 34) 4 (indexFromSlice (1 : Fin ((30 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row004From000Slice1Cell0
  · exact Row004From000Slice1Cell1
  · exact Row004From000Slice1Cell2
  · exact Row004From000Slice1Cell3
  · exact Row004From000Slice1Cell4
  · exact Row004From000Slice1Cell5
  · exact Row004From000Slice1Cell6
  · exact Row004From000Slice1Cell7
  · exact Row004From000Slice1Cell8
  · exact Row004From000Slice1Cell9
  · exact Row004From000Slice1Cell10
  · exact Row004From000Slice1Cell11
  · exact Row004From000Slice1Cell12
  · exact Row004From000Slice1Cell13

theorem Row004From000Tail : ∀ j : Fin 30, Row004From000Claim (indexAfter (n := 34) 4 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row004From000Slice0
  · exact Row004From000Slice1

theorem Row004From000Check : ∀ j : Fin 34, 4 ≤ j.val + 0 → Row004From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 4) Row004From000Tail j hupper


theorem Row004From000OK (j : Fin 34) (hupper : 4 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 4).val] = some F ∧
      decodeFlag root block.flags[(Row004From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row004From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row004From000Check j hupper)



/-- The pattern keys and flag relabelings for row 005 starting at column 000. -/
noncomputable def Row005From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;v01293 v02049;v02641 v03034;v02675 v02958;v02662 v02958;v02565 v02861;v07755 v10488 \
      v12887 v13675;v07815 v10509 v12901 v13694;v07794 v10495 v12894 v13687;v07808 v10523 v129\
      15 v13715;v07723 v10418 v12836 v13628;v07788 v10481 v12881 v13668;v02530 v02706;v05471 v\
      05658 v07588 v07672;v02546 v02669;v05428 v05560 v07577 v07661;v02546 v02685;v05428 v0559\
      5 v07581 v07665;v05454 v05623 v07581 v07665;v09496 v09567 v09785 v09939;v09504 v09560 v0\
      9781 v09932;v09504 v09553 v09774 v09925;v09501 v09548 v09770 v09918;v09567 v09720 v1034\
      7 v10572;v09527 v09652 v10319 v10544;v09593 v09725 v10340 v10565;v09560 v09692 v10333 v1\
      0558;v09586 v09678 v10326 v10551;v09607 v10037 v12806 v13115;v09560 v09932 v12802 v13111"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;v01293/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove20 v02049/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove38;v02641/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove22 v03034/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove41;v02675/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove22 v02958/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove40;v02662/EN.Certificate.ReplayGluingRows.Block074\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22 v02958/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove41;v02565/EN.Certificate.ReplayGluin\
    gRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22 v02861/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove41;v07755/EN.Certifica\
    te.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50 v10488/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v1288\
    7/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove6\
    8 v13675/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove75;v07815/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove50 v10509/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove57 v12901/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove68 v13694/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove75;v07794/EN.Certificate.ReplayGluingRows.Block074.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove50 v10495/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v12894/EN.Certificate.ReplayGluingRows.Bloc\
    k074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v13687/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove75;v07808/EN.Certificate.ReplayG\
    luingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50 v10523/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v12915/EN.Certi\
    ficate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v13715/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove75;v\
    07723/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove50 v10418/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove57 v12836/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove68 v13628/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove75;v07788/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove50 v10481/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove57 v12881/EN.Certificate.ReplayGluingRows.Block074.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v13668/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove75;v02530/EN.Certificate.ReplayGluingRows.\
    Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove7 v02706/EN.Certificate.ReplayGluin\
    gRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove30;v05471/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v05658/EN.Certifica\
    te.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove120 v07588/EN.C\
    ertificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove147 v07\
    672/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e177;v02546/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove6 v02669/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove30;v05428/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove85 v05560/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove120 v07577/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove147 v07661/EN.Certificate.ReplayGluingRows.Block074.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove177;v02546/EN.Certificate.ReplayGluingRows.Block0\
    74.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove8 v02685/EN.Certificate.ReplayGluingRows.\
    Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove30;v05428/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v05595/EN.Certificate.Rep\
    layGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove120 v07581/EN.Certifi\
    cate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove147 v07665/EN\
    .Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove177;v\
    05454/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove86 v05623/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove120 v07581/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove148 v07665/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove178;v09496/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove95 v09567/EN.Certificate.ReplayGluingRows.Block074.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove123 v09785/EN.Certificate.ReplayGluingRows.Block074.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove154 v09939/EN.Certificate.ReplayGluingRows.Bl\
    ock074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove183;v09504/EN.Certificate.ReplayGluin\
    gRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove89 v09560/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v09781/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove155 v09932/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove183;v0\
    9504/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve93 v09553/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove123 v09774/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove154 v09925/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove183;v09501/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove92 v09548/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove123 v09770/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove156 v09918/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove183;v09567/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v09720/EN.Certificate.Repla\
    yGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127 v10347/EN.Certifica\
    te.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159 v10572/EN.C\
    ertificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove186;v09\
    527/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e99 v09652/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove126 v10319/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove159 v10544/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove186;v09593/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove98 v09725/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove127 v10340/EN.Certificate.ReplayGluingRows.Block074.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159 v10565/EN.Certificate.ReplayGluingRows.Bloc\
    k074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove186;v09560/EN.Certificate.ReplayGluingR\
    ows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v09692/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove126 v10333/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove159 v10558/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove186;v095\
    86/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    99 v09678/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove127 v10326/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove159 v10551/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove186;v09607/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove102 v10037/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove134 v12806/EN.Certificate.ReplayGluingRows.Block074.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161 v13115/EN.Certificate.ReplayGluingRows.Bloc\
    k074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189;v09560/EN.Certificate.ReplayGluingR\
    ows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v09932/EN.Certificate.Repla\
    yGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove134 v12802/EN.Certifica\
    te.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161 v13111/EN.C\
    ertificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189"

/-- The block column at an offset from column 000 in row 005. -/
noncomputable def Row005From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 005 from column 000. -/
abbrev Row005From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 5) (Row005From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row005From000Witnesses[j.val]?.getD []) (Row005From000[j.val]?.getD ([], [])).1 = true

theorem Row005From000Slice0Cell0 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (0
    : Fin ((29 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template9
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice0Cell1 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (0
    : Fin ((29 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template10
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice0Cell2 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (0
    : Fin ((29 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template10
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice0Cell3 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (0
    : Fin ((29 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template10
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice0Cell4 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (0
    : Fin ((29 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template10
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice0Cell5 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (0
    : Fin ((29 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template11
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice0Cell6 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (0
    : Fin ((29 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template11
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice0Cell7 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (0
    : Fin ((29 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template11
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice0Cell8 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (0
    : Fin ((29 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template11
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16))
        ⟨8, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice0Cell9 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (0
    : Fin ((29 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template11
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16))
        ⟨9, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice0Cell10 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice
    (0 : Fin ((29 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template11
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16))
        ⟨10, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice0Cell11 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice
    (0 : Fin ((29 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template12
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16))
        ⟨11, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice0Cell12 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice
    (0 : Fin ((29 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template13
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16))
        ⟨12, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice0Cell13 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice
    (0 : Fin ((29 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template12
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16))
        ⟨13, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice0Cell14 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice
    (0 : Fin ((29 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template13
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16))
        ⟨14, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice0Cell15 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice
    (0 : Fin ((29 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template12
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16))
        ⟨15, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice0 : ∀ j : Fin (indexSliceWidth 29 (0 : Fin ((29 + 15) / 16))),
    Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (0 : Fin ((29 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row005From000Slice0Cell0
  · exact Row005From000Slice0Cell1
  · exact Row005From000Slice0Cell2
  · exact Row005From000Slice0Cell3
  · exact Row005From000Slice0Cell4
  · exact Row005From000Slice0Cell5
  · exact Row005From000Slice0Cell6
  · exact Row005From000Slice0Cell7
  · exact Row005From000Slice0Cell8
  · exact Row005From000Slice0Cell9
  · exact Row005From000Slice0Cell10
  · exact Row005From000Slice0Cell11
  · exact Row005From000Slice0Cell12
  · exact Row005From000Slice0Cell13
  · exact Row005From000Slice0Cell14
  · exact Row005From000Slice0Cell15

theorem Row005From000Slice1Cell0 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (1
    : Fin ((29 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template13
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice1Cell1 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (1
    : Fin ((29 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template13
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice1Cell2 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (1
    : Fin ((29 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template14
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice1Cell3 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (1
    : Fin ((29 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template14
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice1Cell4 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (1
    : Fin ((29 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template14
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice1Cell5 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (1
    : Fin ((29 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template14
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice1Cell6 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (1
    : Fin ((29 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template15
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice1Cell7 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (1
    : Fin ((29 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template15
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice1Cell8 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (1
    : Fin ((29 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template15
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16))
        ⟨8, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice1Cell9 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (1
    : Fin ((29 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template15
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16))
        ⟨9, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice1Cell10 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice
    (1 : Fin ((29 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template15
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16))
        ⟨10, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice1Cell11 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice
    (1 : Fin ((29 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template16
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16))
        ⟨11, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice1Cell12 : Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice
    (1 : Fin ((29 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 5) (Row005From000Column (indexAfter (n
    := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template16
      (Row005From000Witnesses[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16))
        ⟨12, by decide⟩)).val]?.getD [])
      (Row005From000[(indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row005From000Slice1 : ∀ j : Fin (indexSliceWidth 29 (1 : Fin ((29 + 15) / 16))),
    Row005From000Claim (indexAfter (n := 34) 5 (indexFromSlice (1 : Fin ((29 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row005From000Slice1Cell0
  · exact Row005From000Slice1Cell1
  · exact Row005From000Slice1Cell2
  · exact Row005From000Slice1Cell3
  · exact Row005From000Slice1Cell4
  · exact Row005From000Slice1Cell5
  · exact Row005From000Slice1Cell6
  · exact Row005From000Slice1Cell7
  · exact Row005From000Slice1Cell8
  · exact Row005From000Slice1Cell9
  · exact Row005From000Slice1Cell10
  · exact Row005From000Slice1Cell11
  · exact Row005From000Slice1Cell12

theorem Row005From000Tail : ∀ j : Fin 29, Row005From000Claim (indexAfter (n := 34) 5 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row005From000Slice0
  · exact Row005From000Slice1

theorem Row005From000Check : ∀ j : Fin 34, 5 ≤ j.val + 0 → Row005From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 5) Row005From000Tail j hupper


theorem Row005From000OK (j : Fin 34) (hupper : 5 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 5).val] = some F ∧
      decodeFlag root block.flags[(Row005From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row005From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row005From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block074.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block074.Rows000From000

open EN.Certificate.ReplayGluingRows.Block074
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v03262 v03508;v03197 v03443;v03246 v03492;v03197 v03443;v11076 v13895 v14780 v15102;v111\
    08 v13926 v14819 v15109;v11095 v13907 v14805 v15088;v11102 v13914 v14812 v15114;v11082 v13839 \
    v14727 v15057;v11089 v13901 v14787 v15076;v02720 v03061;v06396 v06648 v07861 v08061;v02644 v03\
    040;v06249 v06501 v07835 v08035;v02754 v03080;v06291 v06543 v07854 v08054;v06326 v06578 v0785\
    4 v08054;v09574 v09732 v10009 v10204;v09541 v09713 v09988 v10185;v09586 v09739 v10023 v10211;v\
    09593 v09725 v10016 v10197;v09666 v10247 v10684 v10917;v09624 v10226 v10635 v10884;v09673 v102\
    54 v10663 v10898;v09678 v10259 v10698 v10924;v09685 v10264 v10691 v10910;v12566 v12735 v12985 \
    v13344;v12549 v12703 v12966 v13325"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;v03262/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove24 v03508/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove42;v03197/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove25 v03443/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove43;v03246/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove25 v03492/EN.Certificate.ReplayGluingRows.Block074.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove43;v03197/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27 v03443/EN.Certificate.ReplayGluingRows.\
    Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove45;v11076/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v13895/EN.Certificate.Rep\
    layGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v14780/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v15102/EN.C\
    ertificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77;v111\
    08/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    53 v13926/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove59 v14819/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove70 v15109/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove78;v11095/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove53 v13907/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove59 v14805/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v15088/EN.Certificate.ReplayGluingRows.Block074.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78;v11102/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v13914/EN.Certificate.ReplayGluingR\
    ows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v14812/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v15114/EN.Certificate\
    .ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77;v11082/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v13839/\
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 \
    v14727/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move70 v15057/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove77;v11089/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove52 v13901/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove58 v14787/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove70 v15076/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove77;v02720/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v03061/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v06396/EN.Certificate.ReplayGluingRows.\
    Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v06648/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v07861/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151 v08061/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181;v02644/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v0\
    3040/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve32;v06249/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove87 v06501/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove121 v07835/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove151 v08035/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove181;v02754/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove9 v03080/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v06291/EN.Certificate.ReplayGluingRows.Block0\
    74.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v06543/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v07854/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151 v08054/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181;v06326/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v06578/\
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove12\
    1 v07854/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove152 v08054/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove182;v09574/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove96 v09732/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove124 v10009/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove157 v10204/EN.Certificate.ReplayGluingRows.Block074.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184;v09541/EN.Certificate.ReplayGluingRows.Block0\
    74.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v09713/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124 v09988/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157 v10185/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184;v09586/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v09739/\
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove12\
    4 v10023/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove157 v10211/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove184;v09593/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove96 v09725/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove125 v10016/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove157 v10197/EN.Certificate.ReplayGluingRows.Block074.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove185;v09666/EN.Certificate.ReplayGluingRows.Block0\
    74.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v10247/EN.Certificate.ReplayGluingRow\
    s.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove128 v10684/EN.Certificate.ReplayG\
    luingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160 v10917/EN.Certificate\
    .ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187;v09624/EN.Cer\
    tificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v1022\
    6/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    28 v10635/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove160 v10884/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove187;v09673/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove101 v10254/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove129 v10663/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove160 v10898/EN.Certificate.ReplayGluingRows.Block074.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187;v09678/EN.Certificate.ReplayGluingRows.Bloc\
    k074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v10259/EN.Certificate.ReplayGluingR\
    ows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130 v10698/EN.Certificate.Repla\
    yGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160 v10924/EN.Certifica\
    te.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187;v09685/EN.C\
    ertificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v10\
    264/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e128 v10691/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove160 v10910/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove188;v12566/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove104 v12735/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove135 v12985/EN.Certificate.ReplayGluingRows.Block074.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove163 v13344/EN.Certificate.ReplayGluingRows.Block074.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove191;v12549/EN.Certificate.ReplayGluingRows.Bl\
    ock074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v12703/EN.Certificate.ReplayGluin\
    gRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove136 v12966/EN.Certificate.Rep\
    layGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove163 v13325/EN.Certifi\
    cate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove191"

/-- The block column at an offset from column 000 in row 006. -/
noncomputable def Row006From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 006 from column 000. -/
abbrev Row006From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 6) (Row006From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row006From000Witnesses[j.val]?.getD []) (Row006From000[j.val]?.getD ([], [])).1 = true

theorem Row006From000Slice0Cell0 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (0
    : Fin ((28 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template17
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice0Cell1 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (0
    : Fin ((28 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template17
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice0Cell2 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (0
    : Fin ((28 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template17
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice0Cell3 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (0
    : Fin ((28 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template17
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice0Cell4 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (0
    : Fin ((28 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template18
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice0Cell5 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (0
    : Fin ((28 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template18
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice0Cell6 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (0
    : Fin ((28 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template18
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice0Cell7 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (0
    : Fin ((28 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template18
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice0Cell8 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (0
    : Fin ((28 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template18
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16))
        ⟨8, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice0Cell9 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (0
    : Fin ((28 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template18
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16))
        ⟨9, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice0Cell10 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice
    (0 : Fin ((28 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template19
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16))
        ⟨10, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice0Cell11 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice
    (0 : Fin ((28 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template20
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16))
        ⟨11, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice0Cell12 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice
    (0 : Fin ((28 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template19
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16))
        ⟨12, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice0Cell13 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice
    (0 : Fin ((28 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template20
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16))
        ⟨13, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice0Cell14 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice
    (0 : Fin ((28 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template19
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16))
        ⟨14, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice0Cell15 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice
    (0 : Fin ((28 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template20
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16))
        ⟨15, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice0 : ∀ j : Fin (indexSliceWidth 28 (0 : Fin ((28 + 15) / 16))),
    Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (0 : Fin ((28 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row006From000Slice0Cell0
  · exact Row006From000Slice0Cell1
  · exact Row006From000Slice0Cell2
  · exact Row006From000Slice0Cell3
  · exact Row006From000Slice0Cell4
  · exact Row006From000Slice0Cell5
  · exact Row006From000Slice0Cell6
  · exact Row006From000Slice0Cell7
  · exact Row006From000Slice0Cell8
  · exact Row006From000Slice0Cell9
  · exact Row006From000Slice0Cell10
  · exact Row006From000Slice0Cell11
  · exact Row006From000Slice0Cell12
  · exact Row006From000Slice0Cell13
  · exact Row006From000Slice0Cell14
  · exact Row006From000Slice0Cell15

theorem Row006From000Slice1Cell0 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (1
    : Fin ((28 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template20
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice1Cell1 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (1
    : Fin ((28 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template21
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice1Cell2 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (1
    : Fin ((28 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template21
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice1Cell3 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (1
    : Fin ((28 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template21
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice1Cell4 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (1
    : Fin ((28 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template21
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice1Cell5 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (1
    : Fin ((28 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template22
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice1Cell6 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (1
    : Fin ((28 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template22
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice1Cell7 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (1
    : Fin ((28 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template22
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice1Cell8 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (1
    : Fin ((28 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template22
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16))
        ⟨8, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice1Cell9 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (1
    : Fin ((28 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template22
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16))
        ⟨9, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice1Cell10 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice
    (1 : Fin ((28 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template23
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16))
        ⟨10, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice1Cell11 : Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice
    (1 : Fin ((28 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 6) (Row006From000Column (indexAfter (n
    := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template23
      (Row006From000Witnesses[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16))
        ⟨11, by decide⟩)).val]?.getD [])
      (Row006From000[(indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row006From000Slice1 : ∀ j : Fin (indexSliceWidth 28 (1 : Fin ((28 + 15) / 16))),
    Row006From000Claim (indexAfter (n := 34) 6 (indexFromSlice (1 : Fin ((28 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row006From000Slice1Cell0
  · exact Row006From000Slice1Cell1
  · exact Row006From000Slice1Cell2
  · exact Row006From000Slice1Cell3
  · exact Row006From000Slice1Cell4
  · exact Row006From000Slice1Cell5
  · exact Row006From000Slice1Cell6
  · exact Row006From000Slice1Cell7
  · exact Row006From000Slice1Cell8
  · exact Row006From000Slice1Cell9
  · exact Row006From000Slice1Cell10
  · exact Row006From000Slice1Cell11

theorem Row006From000Tail : ∀ j : Fin 28, Row006From000Claim (indexAfter (n := 34) 6 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row006From000Slice0
  · exact Row006From000Slice1

theorem Row006From000Check : ∀ j : Fin 34, 6 ≤ j.val + 0 → Row006From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 6) Row006From000Tail j hupper


theorem Row006From000OK (j : Fin 34) (hupper : 6 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 6).val] = some F ∧
      decodeFlag root block.flags[(Row006From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row006From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row006From000Check j hupper)



/-- The pattern keys and flag relabelings for row 007 starting at column 000. -/
noncomputable def Row007From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;v03147 v03393;v03176 v03422;v03163 v03409;v11108 v13926 v14794 v15033;v11250 v1404\
      5 v14844 v15033;v11223 v13999 v14837 v15026;v11236 v14018 v14851 v15040;v11163 v13888 v1\
      4745 v15021;v11189 v13958 v14833 v15026;v02589 v02888;v06354 v06606 v07743 v07943;v0256\
      8 v02867;v06228 v06480 v07730 v07930;v02610 v02909;v06270 v06522 v07736 v07936;v06305 v0\
      6557 v07736 v07936;v09520 v09645 v09834 v10091;v09513 v09638 v09827 v10084;v09527 v0965\
      9 v09848 v10105;v09527 v09652 v09841 v10098;v09631 v10233 v10453 v10773;v09619 v10221 v1\
      0439 v10759;v09624 v10226 v10446 v10766;v09652 v10240 v10467 v10787;v09659 v10240 v1046\
      0 v10780;v12528 v12621 v12855 v13170;v12521 v12614 v12849 v13164"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;v03147/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0000.maskMove24 v03393/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0000.maskMove42;v03176/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0000.maskMove24 v03422/EN.Certificate.ReplayGluingRows.Bloc\
      k074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove42;v03163/EN.Certificate.ReplayGl\
      uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove24 v03409/EN.Certifi\
      cate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove42;v111\
      08/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
      skMove52 v13926/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0000.maskMove58 v14794/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0000.maskMove70 v15033/EN.Certificate.ReplayGluingRows.Block074.Share\
      dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77;v11250/EN.Certificate.ReplayGluingRows.B\
      lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v14045/EN.Certificate.Repla\
      yGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v14844/EN.Cert\
      ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v\
      15033/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
      .maskMove78;v11223/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0000.maskMove53 v13999/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657c\
      aa4c1b7.MaskMoves.Part0000.maskMove59 v14837/EN.Certificate.ReplayGluingRows.Block074.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v15026/EN.Certificate.ReplayGluingRow\
      s.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78;v11236/EN.Certificate.Re\
      playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v14018/EN.C\
      ertificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove5\
      8 v14851/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove71 v15040/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Ma\
      skMoves.Part0000.maskMove78;v11163/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0000.maskMove53 v13888/EN.Certificate.ReplayGluingRows.Block074\
      .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v14745/EN.Certificate.ReplayGluing\
      Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v15021/EN.Certificate\
      .ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78;v11189/E\
      N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
      ve52 v13958/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0000.maskMove58 v14833/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0000.maskMove71 v15026/EN.Certificate.ReplayGluingRows.Block074.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0000.maskMove77;v02589/EN.Certificate.ReplayGluingRows.Block\
      074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v02888/EN.Certificate.ReplayGlui\
      ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v06354/EN.Certifica\
      te.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v06606\
      /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
      Move121 v07743/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0001.maskMove151 v07943/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0001.maskMove181;v02568/EN.Certificate.ReplayGluingRows.Block074.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v02867/EN.Certificate.ReplayGluingRows.B\
      lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v06228/EN.Certificate.Repla\
      yGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v06480/EN.Cert\
      ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 \
      v07730/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      1.maskMove151 v07930/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0001.maskMove181;v02610/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0000.maskMove9 v02909/EN.Certificate.ReplayGluingRows.Block074.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v06270/EN.Certificate.ReplayGluingR\
      ows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v06522/EN.Certificate.\
      ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v07736/E\
      N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
      ve151 v07936/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0001.maskMove181;v06305/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0000.maskMove87 v06557/EN.Certificate.ReplayGluingRows.Block074.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v07736/EN.Certificate.ReplayGluingRows.Bl\
      ock074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152 v07936/EN.Certificate.Repla\
      yGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove182;v09520/EN.Cer\
      tificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 \
      v09645/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      0.maskMove124 v09834/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0001.maskMove157 v10091/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0001.maskMove184;v09513/EN.Certificate.ReplayGluingRows.Block07\
      4.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v09638/EN.Certificate.ReplayGluin\
      gRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124 v09827/EN.Certifica\
      te.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157 v1008\
      4/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mas\
      kMove184;v09527/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0000.maskMove96 v09659/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0000.maskMove124 v09848/EN.Certificate.ReplayGluingRows.Block074.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157 v10105/EN.Certificate.ReplayGluingRows\
      .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184;v09527/EN.Certificate.Re\
      playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v09652/EN.C\
      ertificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1\
      24 v09841/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part\
      0001.maskMove157 v10098/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0001.maskMove184;v09631/EN.Certificate.ReplayGluingRows.Block074.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0000.maskMove101 v10233/EN.Certificate.ReplayGluingRows.Bloc\
      k074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129 v10453/EN.Certificate.ReplayG\
      luingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160 v10773/EN.Certi\
      ficate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187;v\
      09619/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
      .maskMove101 v10221/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0001.maskMove129 v10439/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb65\
      7caa4c1b7.MaskMoves.Part0001.maskMove160 v10759/EN.Certificate.ReplayGluingRows.Block074\
      .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187;v09624/EN.Certificate.ReplayGluin\
      gRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove101 v10226/EN.Certifica\
      te.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129 v1044\
      6/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mas\
      kMove160 v10766/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0001.maskMove187;v09652/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa\
      4c1b7.MaskMoves.Part0000.maskMove101 v10240/EN.Certificate.ReplayGluingRows.Block074.Sha\
      redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129 v10467/EN.Certificate.ReplayGluingRow\
      s.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160 v10787/EN.Certificate.R\
      eplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187;v09659/EN\
      .Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
      e101 v10240/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0001.maskMove131 v10460/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0001.maskMove160 v10780/EN.Certificate.ReplayGluingRows.Block074.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0001.maskMove187;v12528/EN.Certificate.ReplayGluingRows.Bl\
      ock074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v12621/EN.Certificate.Repla\
      yGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135 v12855/EN.Cer\
      tificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove16\
      3 v13170/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      001.maskMove191;v12521/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
      askMoves.Part0000.maskMove104 v12614/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
      b657caa4c1b7.MaskMoves.Part0001.maskMove135 v12849/EN.Certificate.ReplayGluingRows.Block\
      074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove163 v13164/EN.Certificate.ReplayGl\
      uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove191"

/-- The block column at an offset from column 000 in row 007. -/
noncomputable def Row007From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 007 from column 000. -/
abbrev Row007From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 7) (Row007From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row007From000Witnesses[j.val]?.getD []) (Row007From000[j.val]?.getD ([], [])).1 = true

theorem Row007From000Slice0Cell0 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (0
    : Fin ((27 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template17
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice0Cell1 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (0
    : Fin ((27 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template17
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice0Cell2 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (0
    : Fin ((27 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template17
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice0Cell3 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (0
    : Fin ((27 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template18
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice0Cell4 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (0
    : Fin ((27 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template18
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice0Cell5 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (0
    : Fin ((27 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template18
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice0Cell6 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (0
    : Fin ((27 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template18
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice0Cell7 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (0
    : Fin ((27 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template18
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice0Cell8 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (0
    : Fin ((27 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template18
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16))
        ⟨8, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice0Cell9 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (0
    : Fin ((27 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template19
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16))
        ⟨9, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice0Cell10 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice
    (0 : Fin ((27 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template20
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16))
        ⟨10, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice0Cell11 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice
    (0 : Fin ((27 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template19
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16))
        ⟨11, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice0Cell12 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice
    (0 : Fin ((27 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template20
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16))
        ⟨12, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice0Cell13 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice
    (0 : Fin ((27 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template19
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16))
        ⟨13, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice0Cell14 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice
    (0 : Fin ((27 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template20
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16))
        ⟨14, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice0Cell15 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice
    (0 : Fin ((27 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template20
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16))
        ⟨15, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice0 : ∀ j : Fin (indexSliceWidth 27 (0 : Fin ((27 + 15) / 16))),
    Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (0 : Fin ((27 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row007From000Slice0Cell0
  · exact Row007From000Slice0Cell1
  · exact Row007From000Slice0Cell2
  · exact Row007From000Slice0Cell3
  · exact Row007From000Slice0Cell4
  · exact Row007From000Slice0Cell5
  · exact Row007From000Slice0Cell6
  · exact Row007From000Slice0Cell7
  · exact Row007From000Slice0Cell8
  · exact Row007From000Slice0Cell9
  · exact Row007From000Slice0Cell10
  · exact Row007From000Slice0Cell11
  · exact Row007From000Slice0Cell12
  · exact Row007From000Slice0Cell13
  · exact Row007From000Slice0Cell14
  · exact Row007From000Slice0Cell15

theorem Row007From000Slice1Cell0 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (1
    : Fin ((27 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template21
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice1Cell1 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (1
    : Fin ((27 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template21
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice1Cell2 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (1
    : Fin ((27 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template21
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice1Cell3 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (1
    : Fin ((27 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template21
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice1Cell4 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (1
    : Fin ((27 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template22
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice1Cell5 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (1
    : Fin ((27 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template22
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice1Cell6 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (1
    : Fin ((27 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template22
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice1Cell7 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (1
    : Fin ((27 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template22
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice1Cell8 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (1
    : Fin ((27 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template22
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16))
        ⟨8, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice1Cell9 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (1
    : Fin ((27 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template23
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16))
        ⟨9, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice1Cell10 : Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice
    (1 : Fin ((27 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 7) (Row007From000Column (indexAfter (n
    := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template23
      (Row007From000Witnesses[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16))
        ⟨10, by decide⟩)).val]?.getD [])
      (Row007From000[(indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row007From000Slice1 : ∀ j : Fin (indexSliceWidth 27 (1 : Fin ((27 + 15) / 16))),
    Row007From000Claim (indexAfter (n := 34) 7 (indexFromSlice (1 : Fin ((27 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row007From000Slice1Cell0
  · exact Row007From000Slice1Cell1
  · exact Row007From000Slice1Cell2
  · exact Row007From000Slice1Cell3
  · exact Row007From000Slice1Cell4
  · exact Row007From000Slice1Cell5
  · exact Row007From000Slice1Cell6
  · exact Row007From000Slice1Cell7
  · exact Row007From000Slice1Cell8
  · exact Row007From000Slice1Cell9
  · exact Row007From000Slice1Cell10

theorem Row007From000Tail : ∀ j : Fin 27, Row007From000Claim (indexAfter (n := 34) 7 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row007From000Slice0
  · exact Row007From000Slice1

theorem Row007From000Check : ∀ j : Fin 34, 7 ≤ j.val + 0 → Row007From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 7) Row007From000Tail j hupper


theorem Row007From000OK (j : Fin 34) (hupper : 7 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 7).val] = some F ∧
      decodeFlag root block.flags[(Row007From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row007From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row007From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block074.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block074.Rows008From000

open EN.Certificate.ReplayGluingRows.Block074
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v03234 v03480;v03176 v03422;v11095 v13907 v14752 v14988;v11223 v13999 v14766 v15002;v1\
    1203 v13972 v14759 v14995;v11209 v13978 v14773 v15009;v11142 v13860 v14741 v14974;v11176 v1393\
    9 v14745 v14981;v02681 v02985;v06389 v06641 v07815 v08015;v02665 v02964;v06242 v06494 v07794 v\
    07994;v02702 v03006;v06284 v06536 v07801 v08001;v06319 v06571 v07808 v08008;v09553 v09685 v099\
    25 v10157;v09548 v09678 v09918 v10150;v09567 v09699 v09939 v10171;v09560 v09692 v09932 v10164;\
    v09692 v10264 v10558 v10851;v09652 v10240 v10544 v10837;v09678 v10259 v10551 v10844;v09720 v10\
    271 v10572 v10865;v09725 v10264 v10565 v10858;v12559 v12689 v12901 v13260;v12556 v12685 v1289\
    4 v13253"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;v03234/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove24 v03480/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove42;v03176/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove27 v03422/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove45;v11095/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove52 v13907/EN.Certificate.ReplayGluingRows.Block074.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v14752/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v14988/EN.Certificate.ReplayGluingRow\
    s.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77;v11223/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v13999/EN.Certificate.R\
    eplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v14766/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v15002/EN\
    .Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77;v1\
    1203/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve52 v13972/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove58 v14759/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove71 v14995/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove77;v11209/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove52 v13978/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove58 v14773/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v15009/EN.Certificate.ReplayGluingRows.Block074\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77;v11142/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v13860/EN.Certificate.ReplayGluin\
    gRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v14741/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v14974/EN.Certifica\
    te.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77;v11176/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v1393\
    9/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove5\
    8 v14745/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove71 v14981/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove77;v02681/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove10 v02985/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove32;v06389/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove87 v06641/EN.Certificate.ReplayGluingRows.Block074.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove121 v07815/EN.Certificate.ReplayGluingRows.Block074.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151 v08015/EN.Certificate.ReplayGluingRows.Bl\
    ock074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181;v02665/EN.Certificate.ReplayGluin\
    gRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v02964/EN.Certificate.Repla\
    yGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v06242/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v06494/EN.Cer\
    tificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v0779\
    4/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    51 v07994/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove181;v02702/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove10 v03006/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove32;v06284/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove87 v06536/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove121 v07801/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove151 v08001/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181;v06319/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v06571/EN.Certificate.ReplayGlu\
    ingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v07808/EN.Certificate.R\
    eplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151 v08008/EN.Certi\
    ficate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181;v09553/\
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 \
    v09685/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move124 v09925/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove157 v10157/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove184;v09548/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove97 v09678/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove124 v09918/EN.Certificate.ReplayGluingRows.Block074.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove157 v10150/EN.Certificate.ReplayGluingRows.Block074\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184;v09567/EN.Certificate.ReplayGluingRows.\
    Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v09699/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124 v09939/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157 v10171/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184;v09560/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v\
    09692/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove124 v09932/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove157 v10164/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove184;v09692/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove100 v10264/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove131 v10558/EN.Certificate.ReplayGluingRows.Block074.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove160 v10851/EN.Certificate.ReplayGluingRows.Block074\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187;v09652/EN.Certificate.ReplayGluingRows.\
    Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v10240/EN.Certificate.ReplayGlu\
    ingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove128 v10544/EN.Certificate.R\
    eplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160 v10837/EN.Certi\
    ficate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187;v09678/\
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10\
    1 v10259/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove131 v10551/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove160 v10844/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove187;v09720/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove101 v10271/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove131 v10572/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160 v10865/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187;v09725/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove101 v10264/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove132 v10565/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160 v10858/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove187;v125\
    59/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    105 v12689/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove135 v12901/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove163 v13260/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove191;v12556/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove105 v12685/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove135 v12894/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove163 v13253/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove191"

/-- The block column at an offset from column 000 in row 008. -/
noncomputable def Row008From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 008 from column 000. -/
abbrev Row008From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 8) (Row008From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row008From000Witnesses[j.val]?.getD []) (Row008From000[j.val]?.getD ([], [])).1 = true

theorem Row008From000Slice0Cell0 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (0
    : Fin ((26 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template17
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice0Cell1 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (0
    : Fin ((26 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template17
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice0Cell2 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (0
    : Fin ((26 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template18
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice0Cell3 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (0
    : Fin ((26 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template18
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice0Cell4 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (0
    : Fin ((26 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template18
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice0Cell5 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (0
    : Fin ((26 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template18
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice0Cell6 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (0
    : Fin ((26 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template18
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice0Cell7 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (0
    : Fin ((26 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template18
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice0Cell8 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (0
    : Fin ((26 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template19
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16))
        ⟨8, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice0Cell9 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (0
    : Fin ((26 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template20
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16))
        ⟨9, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice0Cell10 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice
    (0 : Fin ((26 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template19
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16))
        ⟨10, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice0Cell11 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice
    (0 : Fin ((26 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template20
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16))
        ⟨11, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice0Cell12 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice
    (0 : Fin ((26 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template19
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16))
        ⟨12, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice0Cell13 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice
    (0 : Fin ((26 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template20
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16))
        ⟨13, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice0Cell14 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice
    (0 : Fin ((26 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template20
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16))
        ⟨14, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice0Cell15 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice
    (0 : Fin ((26 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template21
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16))
        ⟨15, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice0 : ∀ j : Fin (indexSliceWidth 26 (0 : Fin ((26 + 15) / 16))),
    Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (0 : Fin ((26 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row008From000Slice0Cell0
  · exact Row008From000Slice0Cell1
  · exact Row008From000Slice0Cell2
  · exact Row008From000Slice0Cell3
  · exact Row008From000Slice0Cell4
  · exact Row008From000Slice0Cell5
  · exact Row008From000Slice0Cell6
  · exact Row008From000Slice0Cell7
  · exact Row008From000Slice0Cell8
  · exact Row008From000Slice0Cell9
  · exact Row008From000Slice0Cell10
  · exact Row008From000Slice0Cell11
  · exact Row008From000Slice0Cell12
  · exact Row008From000Slice0Cell13
  · exact Row008From000Slice0Cell14
  · exact Row008From000Slice0Cell15

theorem Row008From000Slice1Cell0 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (1
    : Fin ((26 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template21
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice1Cell1 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (1
    : Fin ((26 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template21
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice1Cell2 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (1
    : Fin ((26 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template21
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice1Cell3 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (1
    : Fin ((26 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template22
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice1Cell4 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (1
    : Fin ((26 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template22
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice1Cell5 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (1
    : Fin ((26 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template22
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice1Cell6 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (1
    : Fin ((26 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template22
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice1Cell7 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (1
    : Fin ((26 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template22
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice1Cell8 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (1
    : Fin ((26 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template23
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16))
        ⟨8, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice1Cell9 : Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (1
    : Fin ((26 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 8) (Row008From000Column (indexAfter (n
    := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template23
      (Row008From000Witnesses[(indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16))
        ⟨9, by decide⟩)).val]?.getD [])
      (Row008From000[(indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row008From000Slice1 : ∀ j : Fin (indexSliceWidth 26 (1 : Fin ((26 + 15) / 16))),
    Row008From000Claim (indexAfter (n := 34) 8 (indexFromSlice (1 : Fin ((26 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row008From000Slice1Cell0
  · exact Row008From000Slice1Cell1
  · exact Row008From000Slice1Cell2
  · exact Row008From000Slice1Cell3
  · exact Row008From000Slice1Cell4
  · exact Row008From000Slice1Cell5
  · exact Row008From000Slice1Cell6
  · exact Row008From000Slice1Cell7
  · exact Row008From000Slice1Cell8
  · exact Row008From000Slice1Cell9

theorem Row008From000Tail : ∀ j : Fin 26, Row008From000Claim (indexAfter (n := 34) 8 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row008From000Slice0
  · exact Row008From000Slice1

theorem Row008From000Check : ∀ j : Fin 34, 8 ≤ j.val + 0 → Row008From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 8) Row008From000Tail j hupper


theorem Row008From000OK (j : Fin 34) (hupper : 8 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 8).val] = some F ∧
      decodeFlag root block.flags[(Row008From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row008From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row008From000Check j hupper)



/-- The pattern keys and flag relabelings for row 009 starting at column 000. -/
noncomputable def Row009From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;v03147 v03393;v11082 v13839 v14695 v14927;v11163 v13888 v14713 v14941;v11142 v13860 v\
    14709 v14934;v11149 v13867 v14713 v14948;v11122 v13833 v14688 v14913;v11128 v13846 v14702 v149\
    20;v02741 v03010;v06375 v06627 v07775 v07975;v02678 v02968;v06235 v06487 v07762 v07962;v02757 \
    v02989;v06277 v06529 v07768 v07968;v06312 v06564 v07768 v07968;v09581 v09699 v09960 v10171;v09\
    553 v09692 v09953 v10164;v09593 v09685 v09974 v10157;v09586 v09678 v09967 v10150;v09699 v1027\
    1 v10600 v10865;v09659 v10240 v10586 v10837;v09685 v10264 v10593 v10858;v09725 v10264 v10614 v\
    10851;v09739 v10259 v10607 v10844;v12573 v12717 v12941 v13300;v12559 v12696 v12935 v13294"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;v03147/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove26 v03393/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove44;v11082/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove52 v13839/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove58 v14695/EN.Certificate.ReplayGluingRows.Block074.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove70 v14927/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77;v11163/EN.Certificate.ReplayGluingRows.Bloc\
    k074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v13888/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v14713/EN.Certificate.ReplayG\
    luingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v14941/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77;v11142/EN.Certi\
    ficate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v13860/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v\
    14709/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove71 v14934/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove77;v11149/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove52 v13867/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove58 v14713/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove70 v14948/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove77;v11122/EN.Certificate.ReplayGluingRows.Block074.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v13833/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v14688/EN.Certificate.ReplayGluingRows.\
    Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v14913/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove77;v11128/EN.Certificate.Rep\
    layGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v13846/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v14702/EN.C\
    ertificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v149\
    20/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    77;v02741/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove9 v03010/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove33;v06375/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove87 v06627/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove121 v07775/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove151 v07975/EN.Certificate.ReplayGluingRows.Block074.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove181;v02678/EN.Certificate.ReplayGluingRows.Block074\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v02968/EN.Certificate.ReplayGluingRows.Bl\
    ock074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove33;v06235/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v06487/EN.Certificate.Repla\
    yGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v07762/EN.Certifica\
    te.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151 v07962/EN.C\
    ertificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove181;v02\
    757/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e10 v02989/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove33;v06277/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove87 v06529/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove121 v07768/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove151 v07968/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove181;v06312/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v06564/EN.Certificate.ReplayGluingRows.Block0\
    74.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove121 v07768/EN.Certificate.ReplayGluingRow\
    s.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove152 v07968/EN.Certificate.ReplayG\
    luingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove182;v09581/EN.Certificate\
    .ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v09699/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove125 v09960\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove15\
    7 v10171/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove185;v09553/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove96 v09692/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove125 v09953/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove157 v10164/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove185;v09593/EN.Certificate.ReplayGluingRows.Block074.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v09685/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove125 v09974/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157 v10157/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove185;v09586/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v09678/EN.Certi\
    ficate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove125 v09967/\
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove15\
    7 v10150/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove185;v09699/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove100 v10271/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove133 v10600/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove160 v10865/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove188;v09659/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v10240/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130 v10586/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160 v10837/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove188;v09685/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove101 v10264/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129 v105\
    93/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    160 v10858/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove188;v09725/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove100 v10264/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove133 v10614/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove160 v10851/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove188;v09739/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove101 v10259/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove133 v10607/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160 v10844/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove188;v12573/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove105 v12717/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove135 v1\
    2941/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve163 v13300/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove191;v12559/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove104 v12696/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove136 v12935/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove163 v13294/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove191"

/-- The block column at an offset from column 000 in row 009. -/
noncomputable def Row009From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 009 from column 000. -/
abbrev Row009From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 9) (Row009From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row009From000Witnesses[j.val]?.getD []) (Row009From000[j.val]?.getD ([], [])).1 = true

theorem Row009From000Slice0Cell0 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (0
    : Fin ((25 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template17
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice0Cell1 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (0
    : Fin ((25 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template18
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice0Cell2 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (0
    : Fin ((25 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template18
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice0Cell3 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (0
    : Fin ((25 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template18
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice0Cell4 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (0
    : Fin ((25 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template18
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice0Cell5 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (0
    : Fin ((25 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template18
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice0Cell6 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (0
    : Fin ((25 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template18
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice0Cell7 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (0
    : Fin ((25 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template19
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice0Cell8 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (0
    : Fin ((25 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template20
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16))
        ⟨8, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice0Cell9 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (0
    : Fin ((25 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template19
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16))
        ⟨9, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice0Cell10 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice
    (0 : Fin ((25 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template20
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16))
        ⟨10, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice0Cell11 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice
    (0 : Fin ((25 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template19
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16))
        ⟨11, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice0Cell12 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice
    (0 : Fin ((25 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template20
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16))
        ⟨12, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice0Cell13 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice
    (0 : Fin ((25 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template20
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16))
        ⟨13, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice0Cell14 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice
    (0 : Fin ((25 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template21
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16))
        ⟨14, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice0Cell15 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice
    (0 : Fin ((25 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template21
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16))
        ⟨15, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice0 : ∀ j : Fin (indexSliceWidth 25 (0 : Fin ((25 + 15) / 16))),
    Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (0 : Fin ((25 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row009From000Slice0Cell0
  · exact Row009From000Slice0Cell1
  · exact Row009From000Slice0Cell2
  · exact Row009From000Slice0Cell3
  · exact Row009From000Slice0Cell4
  · exact Row009From000Slice0Cell5
  · exact Row009From000Slice0Cell6
  · exact Row009From000Slice0Cell7
  · exact Row009From000Slice0Cell8
  · exact Row009From000Slice0Cell9
  · exact Row009From000Slice0Cell10
  · exact Row009From000Slice0Cell11
  · exact Row009From000Slice0Cell12
  · exact Row009From000Slice0Cell13
  · exact Row009From000Slice0Cell14
  · exact Row009From000Slice0Cell15

theorem Row009From000Slice1Cell0 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (1
    : Fin ((25 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template21
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16))
        ⟨0, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice1Cell1 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (1
    : Fin ((25 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template21
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16))
        ⟨1, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice1Cell2 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (1
    : Fin ((25 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template22
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16))
        ⟨2, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice1Cell3 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (1
    : Fin ((25 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template22
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16))
        ⟨3, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice1Cell4 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (1
    : Fin ((25 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template22
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16))
        ⟨4, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice1Cell5 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (1
    : Fin ((25 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template22
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16))
        ⟨5, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice1Cell6 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (1
    : Fin ((25 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template22
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16))
        ⟨6, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice1Cell7 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (1
    : Fin ((25 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template23
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16))
        ⟨7, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice1Cell8 : Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (1
    : Fin ((25 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 9) (Row009From000Column (indexAfter (n
    := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template23
      (Row009From000Witnesses[(indexAfter (n := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16))
        ⟨8, by decide⟩)).val]?.getD [])
      (Row009From000[(indexAfter (n := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row009From000Slice1 : ∀ j : Fin (indexSliceWidth 25 (1 : Fin ((25 + 15) / 16))),
    Row009From000Claim (indexAfter (n := 34) 9 (indexFromSlice (1 : Fin ((25 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row009From000Slice1Cell0
  · exact Row009From000Slice1Cell1
  · exact Row009From000Slice1Cell2
  · exact Row009From000Slice1Cell3
  · exact Row009From000Slice1Cell4
  · exact Row009From000Slice1Cell5
  · exact Row009From000Slice1Cell6
  · exact Row009From000Slice1Cell7
  · exact Row009From000Slice1Cell8

theorem Row009From000Tail : ∀ j : Fin 25, Row009From000Claim (indexAfter (n := 34) 9 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row009From000Slice0
  · exact Row009From000Slice1

theorem Row009From000Check : ∀ j : Fin 34, 9 ≤ j.val + 0 → Row009From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 9) Row009From000Tail j hupper


theorem Row009From000OK (j : Fin 34) (hupper : 9 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 9).val] = some F ∧
      decodeFlag root block.flags[(Row009From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row009From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row009From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block074.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block074.Rows008From000

open EN.Certificate.ReplayGluingRows.Block074
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v20690 v24026 v30079 v34220 v30079 v34220 v41368 v42001 v35498 v44986 v41650 v45506 \
    v41650 v45506 v46420 v46594;v20695 v24031 v30089 v34230 v30087 v34228 v41372 v42005 v35503 v44\
    991 v41661 v45512 v41660 v45510 v46423 v46595;v20693 v24028 v30084 v34224 v30083 v34223 v4137\
    0 v42003 v35502 v44988 v41656 v45511 v41655 v45508 v46421 v46588;v20694 v24029 v30085 v34225 v\
    30086 v34226 v41371 v42006 v35501 v44987 v41654 v45513 v41657 v45514 v46424 v46596;v20691 v240\
    18 v30080 v34209 v30068 v34197 v41357 v41979 v35500 v44978 v41652 v45473 v41651 v45460 v46398 \
    v46578;v20692 v24027 v30081 v34221 v30082 v34222 v41369 v41991 v35499 v44968 v41638 v45485 v41\
    653 v45496 v46410 v46585;v10355 v13522 v14650 v14875;v26096 v26206 v29751 v29817 v26312 v2637\
    9 v30022 v30065 v33335 v33439 v36164 v36215 v33373 v33517 v36281 v36342;v10367 v13562 v14660 v\
    14850;v26074 v26184 v29742 v29808 v26296 v26352 v30013 v30056 v33314 v33394 v36158 v36202 v333\
    52 v33472 v36275 v36329;v10321 v13535 v14668 v14818;v26066 v26176 v29737 v29803 v26288 v26344 \
    v30006 v30049 v33322 v33403 v36163 v36208 v33360 v33481 v36280 v36335;v26081 v26191 v29746 v29\
    812 v26301 v26359 v30018 v30061 v33328 v33411 v36163 v36208 v33366 v33489 v36280 v36335;v2845\
    7 v37037 v31398 v38807 v37205 v37295 v40990 v41067 v33329 v41141 v33578 v41184 v40986 v41263 v\
    41586 v41727;v28460 v37039 v31400 v38815 v37207 v37296 v40991 v41068 v33312 v41134 v33536 v411\
    65 v40981 v41262 v41583 v41726;v28444 v37040 v31385 v38809 v37208 v37274 v40988 v41058 v33325 \
    v41142 v33571 v41185 v40988 v41260 v41587 v41724;v28461 v37042 v31401 v38814 v37210 v37282 v40\
    984 v41053 v33326 v41132 v33553 v41163 v40989 v41257 v41585 v41721;v32614 v37061 v39153 v4094\
    2 v37230 v37373 v41254 v41345 v41135 v41919 v42130 v42272 v41243 v41969 v42501 v42664;v32617 v\
    37056 v39158 v40939 v37226 v37322 v41232 v41323 v41137 v41916 v42131 v42267 v41230 v41955 v424\
    96 v42654;v32618 v37063 v39156 v40943 v37232 v37374 v41255 v41346 v41136 v41920 v42096 v42269 \
    v41244 v41970 v42498 v42663;v32590 v37064 v39136 v40944 v37233 v37352 v41245 v41336 v41127 v41\
    921 v42127 v42273 v41245 v41962 v42502 v42661;v32620 v37066 v39160 v40945 v37235 v37360 v4125\
    0 v41341 v41140 v41922 v42119 v42271 v41246 v41964 v42500 v42658;v28567 v31467 v37295 v39004 v\
    33367 v33656 v41263 v41354 v40976 v45162 v42080 v45679 v45126 v45261 v45809 v45877;v28570 v314\
    55 v37299 v39009 v33350 v33614 v41218 v41309 v40977 v45149 v42082 v45672 v45121 v45216 v45798 \
    v45850"

/-- Consecutive entries of Row010From000Witnesses, part 0. -/
noncomputable def Row010From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;v20690/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Par\
    t0001.maskMove192 v24026/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove195 v30079/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove198 v34220/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove199 v30079/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v34220/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v41368/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v42001/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v35498/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v44986/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v416\
    50/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    212 v45506/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove213 v41650/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove214 v45506/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove215 v46420/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove217 v46594/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove219;v20695/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194 v24031/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v30089/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v34230/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove199 v30087/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v34228/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v4\
    1372/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve203 v42005/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove205 v35503/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove208 v44991/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove211 v41661/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove212 v45512/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v41660/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v45510/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v46423/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v46595/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221;v20693/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194 v24028/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 \
    v30084/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move198 v34224/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove199 v30083/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove200 v34223/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove201 v41370/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove203 v42003/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v35502/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v44988/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211 v41656/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove212 v45511/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v41655/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v45508\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove21\
    5 v46421/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove217 v46588/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove221;v20694/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove193 v24029/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove196 v30085/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove198 v34225/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove199 v30086/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v34226/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v41371/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v42006/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v35501/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove207 v449\
    87/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    210 v41654/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove212 v45513/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove213 v41657/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove214 v45514/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove215 v46424/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove217 v46596/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove219;v20691/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194 v24018/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v30080/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v34209/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove199 v30068/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v3\
    4197/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve201 v41357/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove203 v41979/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove205 v35500/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove208 v44978/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove211 v41652/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove212 v45473/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v41651/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v45460/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v46398/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v46578/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove219;v20692/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove193 \
    v24027/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move196 v30081/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove198 v34221/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove199 v30082/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove200 v34222/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove201 v41369/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v41991/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v35499/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove207 v44968/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v41638/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove212 v45485/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v41653\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove21\
    4 v45496/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove215 v46410/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove217 v46585/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove219;v10355/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove46 v13522/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove61 v14650/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v14875/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove165;v26096/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v26206/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v29751/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v29817/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v26312\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove30\
    0 v26379/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove325 v30022/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove343 v30065/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove378 v33335/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove412 v33439/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove438 v36164/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v36215/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove486 v33373/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove504 v33517/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v36281/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove543 v36342/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580;v103\
    67/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    46 v13562/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove61 v14660/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove106 v14850/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove165;v26074/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove224 v26184/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove244 v29742/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v29808/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v26296/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v26352/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v30013/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v30056/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v333\
    14/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    412 v33394/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove438 v36158/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove467 v36202/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove486 v33352/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove505 v33472/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove526 v36275/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove545 v36329/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580;v10321/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove47 v13535/EN.Certificate.Repla\
    yGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v14668/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove110 v14818/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove165;v260\
    66/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    224 v26176/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove244 v29737/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove267 v29803/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove283 v26288/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove300 v26344/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove325 v30006/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v30049/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 v33322/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v33403/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438 v36163/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove467 v36208/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove486 v3\
    3360/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve505 v33481/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove526 v36280/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove545 v36335/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove580;v26081/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove224 v26191/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v29746/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v29812/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v26301/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove300 v26359/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v30018/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove343 v30061/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove378 \
    v33328/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move412 v33411/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove438 v36163/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove468 v36208/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove487 v33366/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove505 v33489/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v36280/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v36335/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove581"

/-- Consecutive entries of Row010From000Witnesses, part 1. -/
noncomputable def Row010From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v28457/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v37037/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v31398/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v38807\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove28\
    5 v37205/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove302 v37295/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove326 v40990/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove344 v41067/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove379 v33329/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove413 v41141/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove442 v33578/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v41184/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove489 v40986/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove506 v41263/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove527 v41586/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove547 v417\
    27/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    582;v28460/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove225 v37039/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove245 v31400/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove268 v38815/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove285 v37207/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove302 v37296/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v40991/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove345 v41068/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v33312/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v41134/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v33536/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v4\
    1165/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve488 v40981/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove506 v41262/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove527 v41583/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove547 v41726/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove582;v28444/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v37040/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove248 v31385/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v38809/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v37208/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v37274/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v40988/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 \
    v41058/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move379 v33325/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove413 v41142/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove442 v33571/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove469 v41185/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove489 v40988/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove506 v41260/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove527 v41587/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 v41724/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove582;v28461/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v37042/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v31401\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove26\
    8 v38814/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove285 v37210/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove302 v37282/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove326 v40984/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove344 v41053/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove379 v33326/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v41132/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove442 v33553/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v41163/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove489 v40989/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove506 v41257/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove527 v415\
    85/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    548 v41721/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove582;v32614/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove226 v37061/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove249 v39153/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove270 v40942/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove286 v37230/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v37373/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v41254/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v41345/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v41135/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v41919/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove443 v4\
    2130/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve470 v42272/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove490 v41243/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove508 v41969/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove528 v42501/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove549 v42664/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove583;v32617/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v37056/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v39158/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v40939/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v37226/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v37322/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 \
    v41232/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move346 v41323/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove380 v41137/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove417 v41916/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove443 v42131/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove470 v42267/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove490 v41230/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 v41955/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove528 v42496/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove549 v42654/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove583;v32618/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v37063\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove24\
    9 v39156/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove270 v40943/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove286 v37232/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove306 v37374/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove327 v41255/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove346 v41346/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v41136/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v41920/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444 v42096/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove470 v42269/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove490 v41244/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 v419\
    70/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    528 v42498/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove549 v42663/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove583;v32590/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove226 v37064/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove250 v39136/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove270 v40944/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove287 v37233/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 v37352/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v41245/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v41336/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v41127/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v4\
    1921/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve443 v42127/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove470 v42273/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove491 v41245/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove508 v41962/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove528 v42502/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove549 v42661/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove583;v32620/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v37066/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v39160/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v40945/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v37235/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove306 \
    v37360/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move327 v41250/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove346 v41341/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0002.maskMove380 v41140/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove415 v41922/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove443 v42119/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove470 v42271/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove491 v41246/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 v41964/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove529 v42500/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v42658/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove583;v28567\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove22\
    7 v31467/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove251 v37295/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove271 v39004/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove288 v33367/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove310 v33656/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove328 v41263/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v41354/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v40976/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove420 v45162/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove450 v42080/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove473 v45679/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove492 v451\
    26/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    509 v45261/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove530 v45809/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove551 v45877/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove584"

/-- Consecutive entries of Row010From000Witnesses, part 2. -/
noncomputable def Row010From000WitnessesChunk2 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v28570/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove227 v31455/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove251 v37299/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v39009/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v33350/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v33614/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove328 v41218/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v41309/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v4\
    0977/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve419 v45149/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove449 v42082/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove472 v45672/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove492 v45121/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove512 v45216/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove530 v45798/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove552 v45850/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove584"

/-- The serialization and relabeling witnesses for row 010 from column 000. -/
noncomputable def Row010From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  Row010From000WitnessesChunk0 ++ Row010From000WitnessesChunk1 ++ Row010From000WitnessesChunk2

/-- The block column at an offset from column 000 in row 010. -/
noncomputable def Row010From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 010 from column 000. -/
abbrev Row010From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 10) (Row010From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row010From000Witnesses[j.val]?.getD []) (Row010From000[j.val]?.getD ([], [])).1 = true

theorem Row010From000Slice0Cell0 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template24
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice0Cell1 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template24
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice0Cell2 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template24
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice0Cell3 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template24
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice0Cell4 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template24
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice0Cell5 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template24
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice0Cell6 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template25
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice0Cell7 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template26
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice0Cell8 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template25
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice0Cell9 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template26
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice0Cell10 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template25
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice0Cell11 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template26
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice0Cell12 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template26
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice0Cell13 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template27
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice0Cell14 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template27
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice0Cell15 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (0 : Fin ((24 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template27
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice0 : ∀ j : Fin (indexSliceWidth 24 (0 : Fin ((24 + 15) / 16))),
    Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice (0 : Fin ((24 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row010From000Slice0Cell0
  · exact Row010From000Slice0Cell1
  · exact Row010From000Slice0Cell2
  · exact Row010From000Slice0Cell3
  · exact Row010From000Slice0Cell4
  · exact Row010From000Slice0Cell5
  · exact Row010From000Slice0Cell6
  · exact Row010From000Slice0Cell7
  · exact Row010From000Slice0Cell8
  · exact Row010From000Slice0Cell9
  · exact Row010From000Slice0Cell10
  · exact Row010From000Slice0Cell11
  · exact Row010From000Slice0Cell12
  · exact Row010From000Slice0Cell13
  · exact Row010From000Slice0Cell14
  · exact Row010From000Slice0Cell15

theorem Row010From000Slice1Cell0 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (1 : Fin ((24 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template27
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice1Cell1 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (1 : Fin ((24 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template28
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice1Cell2 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (1 : Fin ((24 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template28
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice1Cell3 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (1 : Fin ((24 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template28
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice1Cell4 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (1 : Fin ((24 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template28
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice1Cell5 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (1 : Fin ((24 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template28
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice1Cell6 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (1 : Fin ((24 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template29
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice1Cell7 : Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice
    (1 : Fin ((24 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 10) (Row010From000Column (indexAfter
    (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template29
      (Row010From000Witnesses[(indexAfter (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row010From000[(indexAfter (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row010From000Slice1 : ∀ j : Fin (indexSliceWidth 24 (1 : Fin ((24 + 15) / 16))),
    Row010From000Claim (indexAfter (n := 34) 10 (indexFromSlice (1 : Fin ((24 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row010From000Slice1Cell0
  · exact Row010From000Slice1Cell1
  · exact Row010From000Slice1Cell2
  · exact Row010From000Slice1Cell3
  · exact Row010From000Slice1Cell4
  · exact Row010From000Slice1Cell5
  · exact Row010From000Slice1Cell6
  · exact Row010From000Slice1Cell7

theorem Row010From000Tail : ∀ j : Fin 24, Row010From000Claim (indexAfter (n := 34) 10 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row010From000Slice0
  · exact Row010From000Slice1

theorem Row010From000Check : ∀ j : Fin 34, 10 ≤ j.val + 0 → Row010From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 10) Row010From000Tail j hupper


theorem Row010From000OK (j : Fin 34) (hupper : 10 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 10).val] = some F ∧
      decodeFlag root block.flags[(Row010From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row010From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row010From000Check j hupper)



/-- The pattern keys and flag relabelings for row 011 starting at column 000. -/
noncomputable def Row011From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;v20719 v24052 v30141 v34282 v30141 v34282 v41400 v42027 v35532 v45010 v41726 v4554\
    2 v41726 v45542 v46443 v46595;v20714 v24044 v30127 v34262 v30123 v34257 v41390 v42017 v35529 v\
    45003 v41711 v45541 v41706 v45529 v46431 v46590;v20717 v24048 v30132 v34268 v30138 v34275 v413\
    96 v42029 v35524 v44997 v41698 v45543 v41717 v45553 v46445 v46597;v20703 v24025 v30097 v34217 \
    v30078 v34207 v41366 v41986 v35519 v44985 v41681 v45477 v41672 v45466 v46404 v46580;v20709 v24\
    038 v30106 v34238 v30116 v34249 v41382 v41998 v35511 v44975 v41648 v45489 v41691 v45502 v4641\
    6 v46590;v10360 v13555 v14655 v14824;v26098 v26208 v29724 v29790 v26313 v26374 v30007 v30050 v\
    33332 v33436 v36147 v36188 v33370 v33514 v36259 v36308;v10381 v13613 v14660 v14799;v26076 v261\
    86 v29721 v29787 v26296 v26350 v30002 v30045 v33312 v33392 v36145 v36184 v33350 v33470 v36257 \
    v36304;v10342 v13547 v14676 v14804;v26068 v26178 v29720 v29786 v26290 v26342 v30003 v30046 v33\
    320 v33401 v36146 v36185 v33358 v33479 v36258 v36305;v26083 v26193 v29722 v29788 v26301 v2635\
    7 v30004 v30047 v33326 v33409 v36146 v36185 v33364 v33487 v36258 v36305;v28462 v37038 v31402 v\
    38813 v37206 v37289 v40960 v41013 v33332 v41139 v33580 v41179 v40978 v41242 v41557 v41661;v284\
    74 v37044 v31402 v38828 v37207 v37290 v40960 v41014 v33314 v41129 v33538 v41160 v40977 v41241 \
    v41556 v41660;v28449 v37041 v31390 v38812 v37209 v37273 v40959 v41010 v33328 v41140 v33573 v41\
    177 v40979 v41240 v41555 v41659;v28476 v37046 v31405 v38829 v37210 v37281 v40958 v41009 v3332\
    8 v41130 v33555 v41161 v40979 v41239 v41554 v41658;v32619 v37062 v39157 v40917 v37231 v37367 v\
    41194 v41285 v41138 v41917 v42098 v42233 v41237 v41967 v42466 v42586;v32634 v37057 v39180 v409\
    16 v37226 v37321 v41190 v41281 v41136 v41915 v42096 v42231 v41229 v41954 v42462 v42582;v32637 \
    v37072 v39175 v40918 v37232 v37368 v41195 v41286 v41137 v41916 v42097 v42232 v41238 v41968 v42\
    465 v42585;v32595 v37065 v39140 v40919 v37234 v37351 v41192 v41283 v41130 v41918 v42100 v4223\
    5 v41239 v41961 v42464 v42584;v32640 v37074 v39182 v40920 v37235 v37359 v41193 v41284 v41140 v\
    41918 v42099 v42234 v41240 v41961 v42463 v42583;v28572 v31469 v37297 v39007 v33370 v33658 v412\
    48 v41339 v40978 v45164 v42081 v45659 v45127 v45260 v45803 v45870;v28584 v31457 v37308 v39024 \
    v33352 v33616 v41213 v41304 v40981 v45148 v42084 v45657 v45121 v45215 v45796 v45848"

/-- Consecutive entries of Row011From000Witnesses, part 0. -/
noncomputable def Row011From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;v20719/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMove\
    s.Pa\
    rt0001.maskMove192 v24052/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove195 v30141/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove198 v34282/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove199 v30141/EN.Certificate.ReplayGluingRows.Block074.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v34282/EN.Certificate.ReplayGluingRows.Bloc\
    k074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v41400/EN.Certificate.ReplayGluingR\
    ows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v42027/EN.Certificate.Repla\
    yGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v35532/EN.Certifica\
    te.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v45010/EN.C\
    ertificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v41\
    726/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e212 v45542/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove213 v41726/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove214 v45542/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove215 v46443/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove217 v46595/EN.Certificate.ReplayGluingRows.Block074.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove223;v20714/EN.Certificate.ReplayGluingRows.Block074.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194 v24044/EN.Certificate.ReplayGluingRows.Bl\
    ock074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197 v30127/EN.Certificate.ReplayGluin\
    gRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v34262/EN.Certificate.Rep\
    layGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove199 v30123/EN.Certifi\
    cate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v34257/EN\
    .Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v\
    41390/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove203 v42017/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove205 v35529/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove208 v45003/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove211 v41711/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove212 v45541/EN.Certificate.ReplayGluingRows.Block074.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v41706/EN.Certificate.ReplayGluingRows.Block074\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v45529/EN.Certificate.ReplayGluingRows.\
    Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v46431/EN.Certificate.ReplayGlu\
    ingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v46590/EN.Certificate.R\
    eplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221;v20717/EN.Certi\
    ficate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove193 v24048/\
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove19\
    6 v30132/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove198 v34268/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove199 v30138/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove200 v34275/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove201 v41396/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove203 v42029/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 v35524/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove207 v44997/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v41698/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove212 v45543/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v41717/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v455\
    53/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    215 v46445/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove216 v46597/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove222;v20703/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove194 v24025/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove197 v30097/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove198 v34217/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove199 v30078/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 v34207/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v41366/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v41986/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v35519/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v4\
    4985/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve211 v41681/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove212 v45477/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove213 v41672/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove214 v45466/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove215 v46404/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v46580/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221;v20709/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove193 v24038/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196 v30106/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198 v34238/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove199 v30116/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove200 \
    v34249/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move201 v41382/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove203 v41998/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove205 v35511/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove207 v44975/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove210 v41648/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove212 v45489/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v41691/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v45502/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v46416/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v46590/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove219;v10360\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove4\
    6 v13555/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove61 v14655/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove107 v14824/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove164;v26098/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove224 v26208/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove244 v29724/EN.Certificate.ReplayGluingRows.Block074.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v29790/EN.Certificate.ReplayGluingRows.Block0\
    74.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v26313/EN.Certificate.ReplayGluingRow\
    s.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove301 v26374/EN.Certificate.ReplayG\
    luingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v30007/EN.Certificate\
    .ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v30050/EN.Cer\
    tificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v3333\
    2/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove4\
    11 v33436/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.m\
    askMove438 v36147/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0003.maskMove465 v36188/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0003.maskMove486 v33370/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0003.maskMove504 v33514/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0004.maskMove526 v36259/EN.Certificate.ReplayGluingRows.Block074.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0004.maskMove543 v36308/EN.Certificate.ReplayGluingRows.Bloc\
    k074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580;v10381/EN.Certificate.ReplayGluingR\
    ows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46 v13613/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v14660/EN.Certificate\
    .ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove107 v14799/EN.Cer\
    tificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164;v2607\
    6/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove2\
    24 v26186/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove244 v29721/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove267 v29787/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove283 v26296/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove301 v26350/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove325 v30002/EN.Certificate.ReplayGluingRows.Block074.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v30045/EN.Certificate.ReplayGluingRows.Bloc\
    k074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v33312/EN.Certificate.ReplayGluingR\
    ows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v33392/EN.Certificate.Repla\
    yGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438 v36145/EN.Certifica\
    te.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove465 v36184/EN.C\
    ertificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove486 v33\
    350/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMov\
    e505 v33470/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004\
    .maskMove526 v36257/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0004.maskMove543 v36304/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0004.maskMove580;v10342/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove47 v13547/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove60 v14676/EN.Certificate.ReplayGluingRows.Block074.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove107 v14804/EN.Certificate.ReplayGluingRows.Bloc\
    k074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164;v26068/EN.Certificate.ReplayGluingR\
    ows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v26178/EN.Certificate.Repla\
    yGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove244 v29720/EN.Certifica\
    te.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove267 v29786/EN.C\
    ertificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove283 v26\
    290/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e300 v26342/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove325 v30003/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove342 v30046/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0002.maskMove377 v33320/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0003.maskMove412 v33401/EN.Certificate.ReplayGluingRows.Block074.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0003.maskMove438 v36146/EN.Certificate.ReplayGluingRows.Block074.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove465 v36185/EN.Certificate.ReplayGluingRows.Bl\
    ock074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove486 v33358/EN.Certificate.ReplayGluin\
    gRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove505 v33479/EN.Certificate.Rep\
    layGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v36258/EN.Certifi\
    cate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove543 v36305/EN\
    .Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove580;v\
    26083/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove224 v26193/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove244 v29722/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove267 v29788/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove283 v26301/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove301 v26357/EN.Certificate.ReplayGluingRows.Block074.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove325 v30004/EN.Certificate.ReplayGluingRows.Block074\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove342 v30047/EN.Certificate.ReplayGluingRows.\
    Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove377 v33326/EN.Certificate.ReplayGlu\
    ingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove412 v33409/EN.Certificate.R\
    eplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove438 v36146/EN.Certi\
    ficate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove466 v36185/\
    EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove48\
    7 v33364/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove505 v33487/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove526 v36258/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove544 v36305/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove581;v28462/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove225 v37038/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v31402/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove268 v38813/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove285 v37206/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v37289/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v40960/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v410\
    13/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    379 v33332/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove413 v41139/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove439 v33580/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove469 v41179/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove488 v40978/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove506 v41242/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove527 v41557/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 v41661/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove582"

/-- Consecutive entries of Row011From000Witnesses, part 1. -/
noncomputable def Row011From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v28474/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v37044/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v31402/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v3\
    8828/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve284 v37207/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove303 v37290/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove326 v40960/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove345 v41014/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove379 v33314/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove414 v41129/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove441 v33538/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove469 v41160/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove488 v40977/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove506 v41241/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove527 v41556/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 \
    v41660/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move582;v28449/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove225 v37041/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove246 v31390/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove268 v38812/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove284 v37209/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove304 v37273/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v40959/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove344 v41010/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove379 v33328/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove413 v41140/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove439 v33573\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove46\
    9 v41177/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove488 v40979/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove506 v41240/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove527 v41555/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove548 v41659/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove582;v28476/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v37046/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove245 v31405/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove269 v38829/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove284 v37210/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove303 v37281/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove326 v409\
    58/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    344 v41009/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove379 v33328/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove414 v41130/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove442 v33555/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove469 v41161/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove489 v40979/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove507 v41239/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove527 v41554/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 v41658/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove582;v32619/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v37062/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v3\
    9157/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve270 v40917/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove286 v37231/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove307 v37367/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove327 v41194/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove346 v41285/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v41138/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove418 v41917/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444 v42098/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove471 v42233/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove490 v41237/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 v41967/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove528 \
    v42466/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move550 v42586/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove583;v32634/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove226 v37057/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove249 v39180/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove270 v40916/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v37226/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v37321/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v41190/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v41281/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v41136/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove417 v41915\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove44\
    4 v42096/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove471 v42231/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove490 v41229/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove508 v41954/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove528 v42462/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove550 v42582/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove583;v32637/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v37072/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove249 v39175/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v40918/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v37232/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v373\
    68/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    327 v41195/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove346 v41286/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove380 v41137/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove418 v41916/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove444 v42097/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove470 v42232/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove490 v41238/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 v41968/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove528 v42465/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v42585/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove583;v32595/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v3\
    7065/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve250 v39140/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove270 v40919/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove286 v37234/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove307 v37351/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove327 v41192/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v41283/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v41130/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove415 v41918/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove444 v42100/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove471 v42235/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove490 v41239/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove508 \
    v41961/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move528 v42464/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove550 v42584/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove583;v32640/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove226 v37074/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove249 v39182/EN.Certificate.ReplayGluingRows.Block074.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove270 v40920/EN.Certificate.ReplayGluingRows.Block07\
    4.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove286 v37235/EN.Certificate.ReplayGluingRows\
    .Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove307 v37359/EN.Certificate.ReplayGl\
    uingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove327 v41193/EN.Certificate.\
    ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove346 v41284/EN.Cert\
    ificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove380 v41140\
    /EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove41\
    8 v41918/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove446 v42099/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove471 v42234/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove490 v41240/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove508 v41961/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove529 v42463/EN.Certificate.ReplayGluingRows.Block074.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v42583/EN.Certificate.ReplayGluingRows.Block\
    074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove583;v28572/EN.Certificate.ReplayGluingRo\
    ws.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227 v31469/EN.Certificate.Replay\
    GluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v37297/EN.Certificat\
    e.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v39007/EN.Ce\
    rtificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove288 v333\
    70/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    310 v33658/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove328 v41248/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove347 v41339/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove381 v40978/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove419 v45164/EN.Certificate.ReplayGluingRows.Block074.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove450 v42081/EN.Certificate.ReplayGluingRows.Block074.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove472 v45659/EN.Certificate.ReplayGluingRows.Blo\
    ck074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove492 v45127/EN.Certificate.ReplayGluing\
    Rows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove510 v45260/EN.Certificate.Repl\
    ayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove530 v45803/EN.Certific\
    ate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove551 v45870/EN.\
    Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove584;v2\
    8584/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve227 v31457/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove251 v37308/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove271 v39024/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove288 v33352/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove311 v33616/EN.Certificate.ReplayGluingRows.Block074.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove328 v41213/EN.Certificate.ReplayGluingRows.Block074.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove347 v41304/EN.Certificate.ReplayGluingRows.B\
    lock074.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove381 v40981/EN.Certificate.ReplayGlui\
    ngRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove419 v45148/EN.Certificate.Re\
    playGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove449 v42084/EN.Certif\
    icate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove472 v45657/E\
    N.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove492 \
    v45121/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move513 v45215/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove530 v45796/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove552 v45848/EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove584"

/-- The serialization and relabeling witnesses for row 011 from column 000. -/
noncomputable def Row011From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  Row011From000WitnessesChunk0 ++ Row011From000WitnessesChunk1

/-- The block column at an offset from column 000 in row 011. -/
noncomputable def Row011From000Column (j : Fin 34) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 011 from column 000. -/
abbrev Row011From000Claim (j : Fin 34) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 11) (Row011From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row011From000Witnesses[j.val]?.getD []) (Row011From000[j.val]?.getD ([], [])).1 = true

theorem Row011From000Slice0Cell0 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template24
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice0Cell1 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template24
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice0Cell2 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template24
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice0Cell3 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template24
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice0Cell4 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template24
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice0Cell5 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template25
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice0Cell6 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template26
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice0Cell7 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template25
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice0Cell8 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template26
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice0Cell9 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template25
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice0Cell10 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template26
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice0Cell11 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template26
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice0Cell12 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template27
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice0Cell13 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template27
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice0Cell14 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template27
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice0Cell15 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (0 : Fin ((23 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template27
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice0 : ∀ j : Fin (indexSliceWidth 23 (0 : Fin ((23 + 15) / 16))),
    Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice (0 : Fin ((23 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row011From000Slice0Cell0
  · exact Row011From000Slice0Cell1
  · exact Row011From000Slice0Cell2
  · exact Row011From000Slice0Cell3
  · exact Row011From000Slice0Cell4
  · exact Row011From000Slice0Cell5
  · exact Row011From000Slice0Cell6
  · exact Row011From000Slice0Cell7
  · exact Row011From000Slice0Cell8
  · exact Row011From000Slice0Cell9
  · exact Row011From000Slice0Cell10
  · exact Row011From000Slice0Cell11
  · exact Row011From000Slice0Cell12
  · exact Row011From000Slice0Cell13
  · exact Row011From000Slice0Cell14
  · exact Row011From000Slice0Cell15

theorem Row011From000Slice1Cell0 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (1 : Fin ((23 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template28
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice1Cell1 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (1 : Fin ((23 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template28
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice1Cell2 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (1 : Fin ((23 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template28
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice1Cell3 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (1 : Fin ((23 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template28
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice1Cell4 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (1 : Fin ((23 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template28
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice1Cell5 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (1 : Fin ((23 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template29
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice1Cell6 : Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice
    (1 : Fin ((23 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 11) (Row011From000Column (indexAfter
    (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block074.SharedRowsb657caa4c1b7.Templates.Part0000.template29
      (Row011From000Witnesses[(indexAfter (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row011From000[(indexAfter (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row011From000Slice1 : ∀ j : Fin (indexSliceWidth 23 (1 : Fin ((23 + 15) / 16))),
    Row011From000Claim (indexAfter (n := 34) 11 (indexFromSlice (1 : Fin ((23 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row011From000Slice1Cell0
  · exact Row011From000Slice1Cell1
  · exact Row011From000Slice1Cell2
  · exact Row011From000Slice1Cell3
  · exact Row011From000Slice1Cell4
  · exact Row011From000Slice1Cell5
  · exact Row011From000Slice1Cell6

theorem Row011From000Tail : ∀ j : Fin 23, Row011From000Claim (indexAfter (n := 34) 11 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row011From000Slice0
  · exact Row011From000Slice1

theorem Row011From000Check : ∀ j : Fin 34, 11 ≤ j.val + 0 → Row011From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 11) Row011From000Tail j hupper


theorem Row011From000OK (j : Fin 34) (hupper : 11 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 11).val] = some F ∧
      decodeFlag root block.flags[(Row011From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row011From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row011From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block074.Rows008From000
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block074 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block074



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block074.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block074.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block074.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block074.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block074.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block074.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block074.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block074.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block074.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block074.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block074.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block074.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block074.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block074.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block074.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block074.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block074.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block074.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block074.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block074.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block074.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block074.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block074.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block074.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block074.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block074.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block074.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block074.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block074.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block074.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block074.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block074.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block074.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block074.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block074.Rows032From000.Row032From000,
  EN.Certificate.ReplayGluingRows.Block074.Rows032From000.Row033From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block074.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block074.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block074.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block074.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block074.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block074.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block074.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block074.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block074.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block074.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block074.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block074.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block074.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block074.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block074.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block074.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block074.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block074.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block074.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block074.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block074.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block074.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block074.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block074.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block074.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block074.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block074.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block074.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block074.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block074.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block074.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block074.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block074.Rows032From000.Row032From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block074.Rows032From000.Row033From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block074.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block074.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block074.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block074.matrixQ (reflectUpperKeys keys)
    start count h

theorem termSlice_full : termSlice 0 block.flags.size (by omega) = terms :=
  replayBlockTermsSlice_full _ _

theorem termSlice_append (start count rest : ℕ) (h : start + (count + rest) ≤ block.flags.size) :
    termSlice start (count + rest) h =
      termSlice start count (by omega) ++ termSlice (start + count) rest (by omega) :=
  replayBlockTermsSlice_append _ _ _ _ _ h

theorem terms_nonneg {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate (replayTermsTable terms) (fun K => tK K H w D) := by
  rw [terms, evaluate_replayBlockTerms]
  exact table_nonneg H w D hD hmax hw


end EN.Certificate.ReplayVerifiedBlock.Block074
end
end
