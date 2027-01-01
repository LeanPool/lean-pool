/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.RowLiteral
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block089.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000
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
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block091Matrix
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock092.B0001
public import LeanPool.ErdosNesetril.Replay.Batches.GluingBlock092.B0002

/-! Check gluing witnesses and assemble the verified table for block 092. -/

@[expose] public section

/- ENReplay.Batches.GluingBlock092.B0000 -/
section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block092.Rows000From000

open EN.Certificate.ReplayGluingRows.Block092
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
noncomputable def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    "v01430 v02260;v01388 v02181;v01351 v02128;v02526 v02738;v02539 v02751;v02539 v02675;v0269\
      6 v03000;v02751 v03076;v02607 v02903;v02751 v02979;v10281 v13465 v14659 v14794;v10314 v1\
      3526 v14654 v14819;v10319 v13533 v14666 v14812;v10340 v13545 v14675 v14801;v10326 v1348\
      4 v14666 v14752;v10333 v13538 v14670 v14805;v01433 v02266;v05037 v05332 v07451 v07541;v0\
      1391 v02187;v05055 v05395 v07462 v07552;v01357 v02138;v05008 v05255 v07425 v07515;v0505\
      5 v05360 v07457 v07547;v05471 v08325 v06375 v08880;v05459 v08284 v06326 v08782;v05435 v0\
      8260 v06291 v08740;v05485 v08320 v06389 v08873;v06347 v08824 v09161 v12114;v06368 v0889\
      4 v09147 v12125;v06319 v08789 v09135 v12072;v06242 v08698 v09118 v12049;v06389 v08873 v0\
      9173 v12120;v05658 v06627 v08472 v09082;v05637 v06578 v08431 v09021"

/-- The serialization and relabeling witnesses for row 000 from column 000. -/
noncomputable def Row000From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    "v01430/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
      .maskMove0 v02260/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0000.maskMove28;v01388/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0000.maskMove0 v02181/EN.Certificate.ReplayGluingRows.Block092.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove28;v01351/EN.Certificate.ReplayGluingRows.\
      Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1 v02128/EN.Certificate.Repla\
      yGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove29;v02526/EN.Cert\
      ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove12 v\
      02738/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
      .maskMove35;v02539/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0000.maskMove12 v02751/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657c\
      aa4c1b7.MaskMoves.Part0000.maskMove35;v02539/EN.Certificate.ReplayGluingRows.Block092.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove16 v02675/EN.Certificate.ReplayGluingRow\
      s.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove34;v02696/EN.Certificate.Re\
      playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove19 v03000/EN.C\
      ertificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove3\
      6;v02751/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove18 v03076/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Ma\
      skMoves.Part0000.maskMove36;v02607/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0000.maskMove18 v02903/EN.Certificate.ReplayGluingRows.Block092\
      .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove36;v02751/EN.Certificate.ReplayGluing\
      Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove19 v02979/EN.Certificate\
      .ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove37;v10281/E\
      N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
      ve49 v13465/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0000.maskMove56 v14659/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0000.maskMove64 v14794/EN.Certificate.ReplayGluingRows.Block092.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0000.maskMove74;v10314/EN.Certificate.ReplayGluingRows.Block\
      092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v13526/EN.Certificate.ReplayGlu\
      ingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v14654/EN.Certific\
      ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove64 v1481\
      9/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mas\
      kMove74;v10319/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0000.maskMove49 v13533/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c\
      1b7.MaskMoves.Part0000.maskMove56 v14666/EN.Certificate.ReplayGluingRows.Block092.Shared\
      Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v14812/EN.Certificate.ReplayGluingRows.Bl\
      ock092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove74;v10340/EN.Certificate.Replay\
      GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove49 v13545/EN.Certi\
      ficate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v1\
      4675/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
      maskMove64 v14801/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0000.maskMove75;v10326/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
      a4c1b7.MaskMoves.Part0000.maskMove49 v13484/EN.Certificate.ReplayGluingRows.Block092.Sha\
      redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v14666/EN.Certificate.ReplayGluingRows\
      .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v14752/EN.Certificate.Rep\
      layGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove75;v10333/EN.Ce\
      rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove4\
      9 v13538/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove56 v14670/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Ma\
      skMoves.Part0000.maskMove64 v14805/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0000.maskMove74;v01433/EN.Certificate.ReplayGluingRows.Block092\
      .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove0 v02266/EN.Certificate.ReplayGluingR\
      ows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove28;v05037/EN.Certificate.\
      ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove81 v05332/EN\
      .Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
      e116 v07451/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0001.maskMove140 v07541/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0001.maskMove171;v01391/EN.Certificate.ReplayGluingRows.Block092.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0000.maskMove0 v02187/EN.Certificate.ReplayGluingRows.Bloc\
      k092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove28;v05055/EN.Certificate.ReplayGl\
      uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v05395/EN.Certifi\
      cate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v07\
      462/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
      askMove140 v07552/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0001.maskMove171;v01357/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657c\
      aa4c1b7.MaskMoves.Part0000.maskMove1 v02138/EN.Certificate.ReplayGluingRows.Block092.Sha\
      redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove29;v05008/EN.Certificate.ReplayGluingRows\
      .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v05255/EN.Certificate.Rep\
      layGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v07425/EN.C\
      ertificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
      41 v07515/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part\
      0001.maskMove172;v05055/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0000.maskMove81 v05360/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
      b657caa4c1b7.MaskMoves.Part0000.maskMove116 v07457/EN.Certificate.ReplayGluingRows.Block\
      092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove140 v07547/EN.Certificate.ReplayGl\
      uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove171;v05471/EN.Certif\
      icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v08\
      325/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
      askMove118 v06375/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0001.maskMove144 v08880/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657c\
      aa4c1b7.MaskMoves.Part0001.maskMove175;v05459/EN.Certificate.ReplayGluingRows.Block092.S\
      haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v08284/EN.Certificate.ReplayGluingRo\
      ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove118 v06326/EN.Certificate.\
      ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v08782/E\
      N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
      ve175;v05435/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0000.maskMove82 v08260/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0000.maskMove117 v06291/EN.Certificate.ReplayGluingRows.Block092.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v08740/EN.Certificate.ReplayGluingRows.Bl\
      ock092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175;v05485/EN.Certificate.Repla\
      yGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v08320/EN.Cert\
      ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove118 \
      v06389/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      1.maskMove144 v08873/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0001.maskMove175;v06347/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0000.maskMove84 v08824/EN.Certificate.ReplayGluingRows.Block092\
      .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v09161/EN.Certificate.ReplayGluin\
      gRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove145 v12114/EN.Certifica\
      te.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove176;v0636\
      8/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mas\
      kMove84 v08894/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0000.maskMove119 v09147/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0001.maskMove145 v12125/EN.Certificate.ReplayGluingRows.Block092.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove176;v06319/EN.Certificate.ReplayGluingRows\
      .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v08789/EN.Certificate.Rep\
      layGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v09135/EN.C\
      ertificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
      45 v12072/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part\
      0001.maskMove176;v06242/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0000.maskMove84 v08698/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
      b657caa4c1b7.MaskMoves.Part0000.maskMove119 v09118/EN.Certificate.ReplayGluingRows.Block\
      092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove146 v12049/EN.Certificate.ReplayGl\
      uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove177;v06389/EN.Certif\
      icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v08\
      873/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
      askMove119 v09173/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMo\
      ves.Part0001.maskMove145 v12120/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657c\
      aa4c1b7.MaskMoves.Part0001.maskMove176;v05658/EN.Certificate.ReplayGluingRows.Block092.S\
      haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v06627/EN.Certificate.ReplayGluingRo\
      ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v08472/EN.Certificate.\
      ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149 v09082/E\
      N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
      ve182;v05637/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0000.maskMove85 v06578/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0000.maskMove122 v08431/EN.Certificate.ReplayGluingRows.Block092.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0001.maskMove149 v09021/EN.Certificate.ReplayGluingRows.Bl\
      ock092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove182"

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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark0
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
    ";v01372 v02149;v01309 v02065;v02539 v02751;v02513 v02772;v02526 v02696;v02675 v02979;v02717 v0\
    3055;v02586 v02882;v02738 v03000;v10288 v13484 v14670 v14851;v10319 v13538 v14666 v14876;v1035\
    4 v13519 v14649 v14869;v10359 v13552 v14654 v14819;v10359 v13465 v14654 v14773;v10366 v13526 v\
    14659 v14862;v01394 v02191;v05030 v05325 v07462 v07552;v01375 v02155;v05044 v05388 v07469 v075\
    59;v01315 v02075;v05001 v05248 v07432 v07522;v05051 v05353 v07462 v07552;v05454 v08291 v06312 \
    v08796;v05449 v08274 v06298 v08761;v05421 v08239 v06263 v08719;v05459 v08284 v06319 v08789;v06\
    305 v08768 v09135 v12072;v06312 v08796 v09130 v12079;v06298 v08761 v09125 v12062;v06221 v0867\
    0 v09099 v12030;v06326 v08782 v09135 v12072;v05623 v06564 v08431 v09021;v05616 v06550 v08418 v\
    09002"

/-- The serialization and relabeling witnesses for row 001 from column 000. -/
noncomputable def Row001From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";v01372/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mas\
    kMove0 v02149/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove28;v01309/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove1 v02065/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove29;v02539/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove11 v02751/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove34;v02513/EN.Certificate.ReplayGluingRows.Block092.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove14 v02772/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v02526/EN.Certificate.ReplayGluingRows.\
    Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove14 v02696/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove34;v02675/EN.Certificate.Rep\
    layGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove19 v02979/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove36;v02717/EN.C\
    ertificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v030\
    55/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    36;v02586/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove18 v02882/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove36;v02738/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove18 v03000/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove37;v10288/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove48 v13484/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v14670/EN.Certificate.ReplayGluingRows.Block092.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v14851/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove75;v10319/EN.Certificate.ReplayGluingR\
    ows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v13538/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v14666/EN.Certificate\
    .ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v14876/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove75;v10354/\
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 \
    v13519/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move57 v14649/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove66 v14869/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove74;v10359/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove48 v13552/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove57 v14654/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove65 v14819/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove75;v10359/EN.Certificate.ReplayGluingRows.Block0\
    92.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove49 v13465/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v14654/EN.Certificate.ReplayGlu\
    ingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove66 v14773/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove75;v10366/EN.Certifi\
    cate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove49 v13526/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v14\
    659/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e66 v14862/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove74;v01394/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove1 v02191/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove29;v05030/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove81 v05325/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove116 v07462/EN.Certificate.ReplayGluingRows.Block092.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove141 v07552/EN.Certificate.ReplayGluingRows.Block092\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172;v01375/EN.Certificate.ReplayGluingRows.\
    Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove0 v02155/EN.Certificate.ReplayGluin\
    gRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove28;v05044/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v05388/EN.Certifica\
    te.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v07469/EN.C\
    ertificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove140 v07\
    559/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e171;v01315/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove1 v02075/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove29;v05001/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove80 v05248/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove116 v07432/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove141 v07522/EN.Certificate.ReplayGluingRows.Block092.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove172;v05051/EN.Certificate.ReplayGluingRows.Block0\
    92.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v05353/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v07462/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove143 v07552/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove174;v05454/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v08291/\
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11\
    8 v06312/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove144 v08796/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove175;v05449/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove82 v08274/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove118 v06298/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove144 v08761/EN.Certificate.ReplayGluingRows.Block092.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175;v05421/EN.Certificate.ReplayGluingRows.Block0\
    92.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove82 v08239/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove117 v06263/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v08719/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175;v05459/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v08284/\
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11\
    7 v06319/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove144 v08789/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove175;v06305/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove84 v08768/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove119 v09135/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove146 v12072/EN.Certificate.ReplayGluingRows.Block092.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove177;v06312/EN.Certificate.ReplayGluingRows.Block0\
    92.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v08796/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v09130/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove145 v12079/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove176;v06298/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v08761/\
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove11\
    9 v09125/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove145 v12062/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove176;v06221/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove84 v08670/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove119 v09099/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove146 v12030/EN.Certificate.ReplayGluingRows.Block092.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove177;v06326/EN.Certificate.ReplayGluingRows.Block0\
    92.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v08782/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v09135/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove148 v12072/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove179;v05623/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v06564/\
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove12\
    2 v08431/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove150 v09021/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove183;v05616/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove85 v06550/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove122 v08418/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove149 v09002/EN.Certificate.ReplayGluingRows.Block092.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove182"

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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark1
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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

end EN.Certificate.ReplayGluingRows.Block092.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block092.Rows000From000

open EN.Certificate.ReplayGluingRows.Block092
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
noncomputable def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;v01293 v02049;v02539 v02675;v02526 v02696;v02539 v02662;v02662 v02958;v02641 v03034;v02565 v\
    02861;v02675 v02958;v10300 v13512 v14681 v14833;v10333 v13592 v14670 v14851;v10366 v13559 v146\
    59 v14844;v10380 v13611 v14659 v14794;v10392 v13512 v14670 v14745;v10406 v13592 v14681 v14837;\
    v01354 v02134;v05026 v05318 v07425 v07515;v01312 v02071;v05019 v05374 v07432 v07522;v01296 v02\
    055;v04994 v05241 v07420 v07510;v05030 v05346 v07425 v07515;v05428 v08267 v06235 v08705;v0542\
    1 v08239 v06221 v08670;v05416 v08234 v06214 v08663;v05435 v08260 v06242 v08698;v06270 v08726 v\
    09118 v12049;v06277 v08754 v09105 v12056;v06263 v08719 v09099 v12030;v06214 v08663 v09094 v120\
    25;v06291 v08740 v09118 v12049;v05560 v06487 v08385 v08963;v05553 v06473 v08357 v08928"

/-- The serialization and relabeling witnesses for row 002 from column 000. -/
noncomputable def Row002From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;v01293/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove0 v02049/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove28;v02539/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove15 v02675/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove35;v02526/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove13 v02696/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove35;v02539/EN.Certificate.ReplayGluingRows.Block092.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove17 v02662/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove35;v02662/EN.Certificate.ReplayGluingRow\
    s.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v02958/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove36;v02641/EN.Certificate.R\
    eplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v03034/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove36;v02565/EN\
    .Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove18 v0\
    2861/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve36;v02675/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove18 v02958/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove37;v10300/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove48 v13512/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove56 v14681/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove63 v14833/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove75;v10333/EN.Certificate.ReplayGluingRows.Block092\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v13592/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove56 v14670/EN.Certificate.ReplayGluin\
    gRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove63 v14851/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove74;v10366/EN.Certifica\
    te.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v13559/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v1465\
    9/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove6\
    5 v14844/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove74;v10380/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove48 v13611/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove56 v14659/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove67 v14794/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove75;v10392/EN.Certificate.ReplayGluingRows.Block092.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove49 v13512/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v14670/EN.Certificate.ReplayGluingRows.Bloc\
    k092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v14745/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove75;v10406/EN.Certificate.ReplayG\
    luingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove48 v13592/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove57 v14681/EN.Certi\
    ficate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove68 v14837/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove74;v\
    01354/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove0 v02134/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove28;v05026/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove80 v05318/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove116 v07425/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove140 v07515/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove171;v01312/EN.Certificate.ReplayGluingRows.Block092.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove0 v02071/EN.Certificate.ReplayGluingRows.Block0\
    92.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove28;v05019/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove80 v05374/EN.Certificate.ReplayGlu\
    ingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v07432/EN.Certificate.R\
    eplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove140 v07522/EN.Certi\
    ficate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove171;v01296/\
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove0 v\
    02055/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove28;v04994/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove80 v05241/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove116 v07420/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove140 v07510/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove171;v05030/EN.Certificate.ReplayGluingRows.Block092.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove80 v05346/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove116 v07425/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove142 v07515/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove173;v05428/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v08267/EN.Certifica\
    te.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove118 v06235/EN.C\
    ertificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v08\
    705/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e175;v05421/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove83 v08239/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove118 v06221/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove144 v08670/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove175;v05416/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove82 v08234/EN.Certificate.ReplayGluingRows.Block092.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove118 v06214/EN.Certificate.ReplayGluingRows.Bloc\
    k092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v08663/EN.Certificate.ReplayGluingR\
    ows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove175;v05435/EN.Certificate.Repla\
    yGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove83 v08260/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove118 v06242/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove144 v086\
    98/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    175;v06270/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove84 v08726/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove119 v09118/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove145 v12049/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove176;v06277/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove84 v08754/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v09105/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove145 v12056/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove176;v06263/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove84 v08719/EN.Certificate\
    .ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v09099/EN.Cer\
    tificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove145 v1203\
    0/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    76;v06214/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove84 v08663/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove119 v09094/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove145 v12025/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove176;v06291/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove84 v08740/EN.Certificate.ReplayGluingRows.Block092.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove119 v09118/EN.Certificate.ReplayGluingRows.Block0\
    92.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove147 v12049/EN.Certificate.ReplayGluingRow\
    s.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove178;v05560/EN.Certificate.ReplayG\
    luingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove85 v06487/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove122 v08385/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove149 v08963\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove18\
    2;v05553/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove85 v06473/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove122 v08357/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove149 v08928/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove182"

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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template0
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template1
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template2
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template3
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template4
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template5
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template6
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template7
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark2
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template8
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
    ";;;v01430 v02260;v01388 v02181;v01351 v02128;v02696 v03000;v02751 v03076;v02751 v02979;v0\
      2607 v02903;v07828 v10642 v12972 v13755;v07848 v10712 v13011 v13814;v07768 v10607 v1294\
      7 v13781;v07854 v10691 v12991 v13788;v07736 v10460 v12861 v13649;v07808 v10565 v12915 v1\
      3748;v02527 v02745;v05442 v05602 v07607 v07691;v02540 v02761;v05485 v05672 v07616 v07700\
      \x3bv02542 v02690;v05435 v05567 v07581 v07665;v05459 v05630 v07612 v07696;v09496 v09785 \
      v09581 v09960;v09504 v09774 v09593 v09974;v09501 v09770 v09586 v09967;v09504 v09781 v095\
      53 v09953;v09513 v09827 v12780 v13089;v09541 v09988 v12789 v13098;v09560 v10002 v12773 v\
      13082;v09548 v09918 v12766 v13075;v09553 v09953 v12785 v13094;v09567 v09699 v10347 v1060\
      0;v09560 v09725 v10333 v10614"

/-- The serialization and relabeling witnesses for row 003 from column 000. -/
noncomputable def Row003From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;v01430/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove20 v02260/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove38;v01388/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove20 v02181/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove38;v01351/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove21 v02128/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove39;v02696/EN.Certificate.ReplayGluingRows.Block092.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23 v03000/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove40;v02751/EN.Certificate.ReplayGluingR\
    ows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22 v03076/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove40;v02751/EN.Certificate\
    .ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove23 v02979/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove41;v02607/\
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22 \
    v02903/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move40;v07828/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove50 v10642/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove58 v12972/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove69 v13755/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove77;v07848/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove50 v10712/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v13011/EN.Certificate.ReplayGluingRows.Block0\
    92.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v13814/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76;v07768/EN.Certificate.ReplayGlu\
    ingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50 v10607/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v12947/EN.Certifi\
    cate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v13781/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76;v07\
    854/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e50 v10691/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove58 v12991/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove69 v13788/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove77;v07736/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove50 v10460/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove58 v12861/EN.Certificate.ReplayGluingRows.Block092.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v13649/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76;v07808/EN.Certificate.ReplayGluingRows.Bl\
    ock092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v10565/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v12915/EN.Certificate.Repla\
    yGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v13748/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76;v02527/EN.Cer\
    tificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove2 v02745/\
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove30;\
    v05442/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move86 v05602/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove123 v07607/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove151 v07691/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove184;v02540/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove2 v02761/EN.Certificate.ReplayGluingRows.Block092.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove30;v05485/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v05672/EN.Certificate.ReplayGluingRows.Bloc\
    k092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v07616/EN.Certificate.ReplayGluingR\
    ows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151 v07700/EN.Certificate.Repla\
    yGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184;v02542/EN.Certifica\
    te.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove6 v02690/EN.Cer\
    tificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove31;v05435\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove8\
    7 v05567/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove123 v07581/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove152 v07665/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove185;v05459/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove87 v05630/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove123 v07612/EN.Certificate.ReplayGluingRows.Block092.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151 v07696/EN.Certificate.ReplayGluingRows.Block0\
    92.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184;v09496/EN.Certificate.ReplayGluingRow\
    s.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove89 v09785/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove126 v09581/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove156 v09960/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove188;v09504\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9\
    0 v09774/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove126 v09593/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove156 v09974/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove188;v09501/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove91 v09770/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove124 v09586/EN.Certificate.ReplayGluingRows.Block092.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove156 v09967/EN.Certificate.ReplayGluingRows.Block0\
    92.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove188;v09504/EN.Certificate.ReplayGluingRow\
    s.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove89 v09781/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove125 v09553/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove155 v09953/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove188;v09513\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9\
    5 v09827/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove128 v12780/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove157 v13089/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove189;v09541/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove95 v09988/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove128 v12789/EN.Certificate.ReplayGluingRows.Block092.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157 v13098/EN.Certificate.ReplayGluingRows.Block0\
    92.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189;v09560/EN.Certificate.ReplayGluingRow\
    s.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v10002/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove128 v12773/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157 v13082/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189;v09548\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9\
    5 v09918/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove128 v12766/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove157 v13075/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove189;v09553/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove95 v09953/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove128 v12785/EN.Certificate.ReplayGluingRows.Block092.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157 v13094/EN.Certificate.ReplayGluingRows.Block0\
    92.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189;v09567/EN.Certificate.ReplayGluingRow\
    s.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove105 v09699/EN.Certificate.ReplayG\
    luingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove133 v10347/EN.Certificate\
    .ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove166 v10600/EN.Cer\
    tificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198;v0956\
    0/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1\
    04 v09725/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove133 v10333/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove166 v10614/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove198"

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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark3
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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

end EN.Certificate.ReplayGluingRows.Block092.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block092.Rows000From000

open EN.Certificate.ReplayGluingRows.Block092
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
noncomputable def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;v01372 v02149;v01309 v02065;v02675 v02979;v02717 v03055;v02738 v03000;v02586 v02882;v0776\
    2 v10586 v12935 v13741;v07768 v10614 v12947 v13795;v07749 v10579 v12929 v13769;v07775 v10600 v\
    12941 v13776;v07717 v10432 v12843 v13642;v07755 v10537 v12887 v13729;v02542 v02766;v05435 v056\
    09 v07616 v07700;v02514 v02779;v05478 v05679 v07623 v07707;v02527 v02711;v05442 v05574 v07588 \
    v07672;v05459 v05637 v07616 v07700;v09501 v09796 v09586 v10023;v09492 v09792 v09600 v10044;v09\
    496 v09785 v09607 v10037;v09504 v09774 v09560 v10002;v09527 v09848 v12773 v13082;v09586 v1002\
    3 v12822 v13131;v09600 v10044 v12818 v13127;v09567 v09939 v12806 v13115;v09593 v09974 v12773 v\
    13082;v09548 v09678 v10406 v10698;v09534 v09706 v10399 v10719"

/-- The serialization and relabeling witnesses for row 004 from column 000. -/
noncomputable def Row004From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;v01372/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove20 v02149/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove38;v01309/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove21 v02065/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove39;v02675/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove23 v02979/EN.Certificate.ReplayGluingRows.Block092.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove40;v02717/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22 v03055/EN.Certificate.ReplayGluingRows.Bl\
    ock092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove40;v02738/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22 v03000/EN.Certificate.Repla\
    yGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove41;v02586/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22 v02882/EN.Cer\
    tificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove40;v07762\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove5\
    0 v10586/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove58 v12935/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove69 v13741/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove77;v07768/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove51 v10614/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove58 v12947/EN.Certificate.ReplayGluingRows.Block092.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove70 v13795/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76;v07749/EN.Certificate.ReplayGluingRows.Bloc\
    k092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50 v10579/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v12929/EN.Certificate.ReplayG\
    luingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v13769/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76;v07775/EN.Certi\
    ficate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50 v10600/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v\
    12941/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove69 v13776/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove77;v07717/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove50 v10432/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove58 v12843/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove69 v13642/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove76;v07755/EN.Certificate.ReplayGluingRows.Block092.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove51 v10537/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v12887/EN.Certificate.ReplayGluingRows.\
    Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove70 v13729/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76;v02542/EN.Certificate.Rep\
    layGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove3 v02766/EN.Certifica\
    te.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove31;v05435/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v0560\
    9/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove1\
    23 v07616/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove152 v07700/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove185;v02514/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove4 v02779/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove30;v05478/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0000.maskMove86 v05679/EN.Certificate.ReplayGluingRows.Block092.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v07623/EN.Certificate.ReplayGluingRows.Block092\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151 v07707/EN.Certificate.ReplayGluingRows.\
    Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184;v02527/EN.Certificate.ReplayGlu\
    ingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove4 v02711/EN.Certificate.Rep\
    layGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove31;v05442/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v05574/EN.C\
    ertificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v07\
    588/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e152 v07672/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove185;v05459/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove86 v05637/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove123 v07616/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove154 v07700/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove187;v09501/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v09796/EN.Certificate.ReplayGluingRows.Bloc\
    k092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove124 v09586/EN.Certificate.ReplayGluingR\
    ows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove155 v10023/EN.Certificate.Repla\
    yGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove188;v09492/EN.Certifica\
    te.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove90 v09792/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove125 v096\
    00/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    155 v10044/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove188;v09496/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove94 v09785/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove124 v09607/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove156 v10037/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove188;v09504/EN.Certificate.ReplayGluingRows.Block092.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove93 v09774/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove125 v09560/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove155 v10002/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove188;v09527/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v09848/EN.Cer\
    tificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove128 v1277\
    3/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    58 v13082/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove190;v09586/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove95 v10023/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove128 v12822/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove157 v13131/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove189;v09600/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove95 v10044/EN.Certificate.ReplayGluingRows.Block0\
    92.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove128 v12818/EN.Certificate.ReplayGluingRow\
    s.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157 v13127/EN.Certificate.ReplayG\
    luingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189;v09567/EN.Certificate\
    .ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v09939/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove128 v12806\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove15\
    8 v13115/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove190;v09593/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove96 v09974/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove128 v12773/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove159 v13082/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove191;v09548/EN.Certificate.ReplayGluingRows.Block092.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v09678/EN.Certificate.ReplayGluingRows.Block0\
    92.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove133 v10406/EN.Certificate.ReplayGluingRow\
    s.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove166 v10698/EN.Certificate.ReplayG\
    luingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198;v09534/EN.Certificate\
    .ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v09706/EN.Cer\
    tificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove133 v1039\
    9/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    66 v10719/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove198"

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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark4
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
    ";;;;;v01293 v02049;v02662 v02958;v02641 v03034;v02675 v02958;v02565 v02861;v07794 v10495 \
      v12894 v13687;v07808 v10523 v12915 v13715;v07755 v10488 v12887 v13675;v07815 v10509 v129\
      01 v13694;v07723 v10418 v12836 v13628;v07788 v10481 v12881 v13668;v02546 v02685;v05428 v\
      05595 v07581 v07665;v02530 v02706;v05471 v05658 v07588 v07672;v02546 v02669;v05428 v0556\
      0 v07577 v07661;v05454 v05623 v07581 v07665;v09504 v09774 v09553 v09925;v09496 v09785 v0\
      9567 v09939;v09504 v09781 v09560 v09932;v09501 v09770 v09548 v09918;v09527 v09841 v1276\
      6 v13075;v09593 v10016 v12812 v13121;v09607 v10037 v12806 v13115;v09560 v09932 v12802 v1\
      3111;v09586 v09967 v12766 v13075;v09560 v09692 v10333 v10558;v09567 v09720 v10347 v10572"

/-- The serialization and relabeling witnesses for row 005 from column 000. -/
noncomputable def Row005From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;v01293/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove20 v02049/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove38;v02662/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove22 v02958/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove40;v02641/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove22 v03034/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove40;v02675/EN.Certificate.ReplayGluingRows.Block092\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22 v02958/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove41;v02565/EN.Certificate.ReplayGluin\
    gRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove22 v02861/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove40;v07794/EN.Certifica\
    te.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50 v10495/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v1289\
    4/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove6\
    9 v13687/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove76;v07808/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove50 v10523/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove58 v12915/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove69 v13715/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove76;v07755/EN.Certificate.ReplayGluingRows.Block092.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove50 v10488/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v12887/EN.Certificate.ReplayGluingRows.Bloc\
    k092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v13675/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76;v07815/EN.Certificate.ReplayG\
    luingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove50 v10509/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove58 v12901/EN.Certi\
    ficate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v13694/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76;v\
    07723/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove50 v10418/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove58 v12836/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove69 v13628/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove76;v07788/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove50 v10481/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove58 v12881/EN.Certificate.ReplayGluingRows.Block092.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove69 v13668/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove76;v02546/EN.Certificate.ReplayGluingRows.\
    Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove7 v02685/EN.Certificate.ReplayGluin\
    gRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove30;v05428/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove86 v05595/EN.Certifica\
    te.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v07581/EN.C\
    ertificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151 v07\
    665/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e184;v02530/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove5 v02706/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove30;v05471/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove86 v05658/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0000.maskMove123 v07588/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove151 v07672/EN.Certificate.ReplayGluingRows.Block092.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184;v02546/EN.Certificate.ReplayGluingRows.Block0\
    92.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove8 v02669/EN.Certificate.ReplayGluingRows.\
    Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove30;v05428/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove87 v05560/EN.Certificate.Rep\
    layGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove123 v07577/EN.Certifi\
    cate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove151 v07661/EN\
    .Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove184;v\
    05454/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove86 v05623/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove123 v07581/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove153 v07665/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove186;v09504/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove88 v09774/EN.Certificate.ReplayGluingRows.Block092.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove127 v09553/EN.Certificate.ReplayGluingRows.Block092.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove156 v09925/EN.Certificate.ReplayGluingRows.Bl\
    ock092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove188;v09496/EN.Certificate.ReplayGluin\
    gRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove92 v09785/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove127 v09567/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove156 v09939/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove188;v0\
    9504/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve92 v09781/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove124 v09560/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove156 v09932/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove188;v09501/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove93 v09770/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove125 v09548/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove156 v09918/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove188;v09527/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v09841/EN.Certificate.Repla\
    yGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove128 v12766/EN.Certifica\
    te.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove158 v13075/EN.C\
    ertificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove190;v09\
    593/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
    e95 v10016/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove128 v12812/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove157 v13121/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove189;v09607/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove95 v10037/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove128 v12806/EN.Certificate.ReplayGluingRows.Block092.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157 v13115/EN.Certificate.ReplayGluingRows.Bloc\
    k092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189;v09560/EN.Certificate.ReplayGluingR\
    ows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove96 v09932/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove128 v12802/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove157 v13111/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove189;v095\
    86/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    96 v09967/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove128 v12766/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove159 v13075/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove191;v09560/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove105 v09692/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove133 v10333/EN.Certificate.ReplayGluingRows.Block092.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167 v10558/EN.Certificate.ReplayGluingRows.Bloc\
    k092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198;v09567/EN.Certificate.ReplayGluingR\
    ows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove104 v09720/EN.Certificate.Repla\
    yGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove134 v10347/EN.Certifica\
    te.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove167 v10572/EN.C\
    ertificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove198"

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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template9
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template10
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template11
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template12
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template13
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template14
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template15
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark5
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template16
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

end EN.Certificate.ReplayGluingRows.Block092.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block092.Rows000From000

open EN.Certificate.ReplayGluingRows.Block092
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
noncomputable def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;v03234 v03480;v03246 v03492;v03176 v03422;v03176 v03422;v11203 v13972 v14759 v14995;v112\
    09 v13978 v14773 v15009;v11095 v13907 v14752 v14988;v11223 v13999 v14766 v15002;v11142 v13860 \
    v14741 v14974;v11176 v13939 v14745 v14981;v02702 v03006;v06284 v06536 v07801 v08001;v02681 v02\
    985;v06389 v06641 v07815 v08015;v02665 v02964;v06242 v06494 v07794 v07994;v06319 v06571 v0780\
    8 v08008;v09567 v09939 v09699 v10171;v09553 v09925 v09685 v10157;v09548 v09918 v09678 v10150;v\
    09560 v09932 v09692 v10164;v12521 v12614 v12908 v13267;v12549 v12703 v12922 v13281;v12559 v126\
    89 v12901 v13260;v12556 v12685 v12894 v13253;v12559 v12696 v12915 v13274;v09720 v10271 v10572 \
    v10865;v09692 v10264 v10558 v10851"

/-- The serialization and relabeling witnesses for row 006 from column 000. -/
noncomputable def Row006From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;v03234/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove24 v03480/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove42;v03246/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove24 v03492/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove42;v03176/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove25 v03422/EN.Certificate.ReplayGluingRows.Block092.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove43;v03176/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27 v03422/EN.Certificate.ReplayGluingRows.\
    Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove45;v11203/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v13972/EN.Certificate.Rep\
    layGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v14759/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove72 v14995/EN.C\
    ertificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78;v112\
    09/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    52 v13978/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove59 v14773/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove72 v15009/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove78;v11095/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0000.maskMove52 v13907/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0000.maskMove59 v14752/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove72 v14988/EN.Certificate.ReplayGluingRows.Block092.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78;v11223/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v13999/EN.Certificate.ReplayGluingR\
    ows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v14766/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove72 v15002/EN.Certificate\
    .ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78;v11142/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v13860/\
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 \
    v14741/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move72 v14974/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove78;v11176/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove52 v13939/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove59 v14745/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0000.maskMove72 v14981/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0000.maskMove78;v02702/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10 v03006/EN.Certificate.ReplayGluingRows.Block0\
    92.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v06284/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v06536/EN.Certificate.ReplayGlu\
    ingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129 v07801/EN.Certificate.R\
    eplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160 v08001/EN.Certi\
    ficate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192;v02681/\
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10 \
    v02985/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.mask\
    Move32;v06389/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    00.maskMove97 v06641/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove129 v07815/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove160 v08015/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove192;v02665/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v02964/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v06242/EN.Certificate.ReplayGluingRows.Bloc\
    k092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v06494/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129 v07794/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160 v07994/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192;v06319/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v0657\
    1/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    29 v07808/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove160 v08008/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove192;v09567/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove99 v09939/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove130 v09699/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove162 v10171/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194;v09553/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v09925/EN.Certificate.ReplayGluingRow\
    s.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130 v09685/EN.Certificate.ReplayG\
    luingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162 v10157/EN.Certificate\
    .ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194;v09548/EN.Cer\
    tificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v09918\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove13\
    0 v09678/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove162 v10150/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove194;v09560/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0000.maskMove99 v09932/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove130 v09692/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove162 v10164/EN.Certificate.ReplayGluingRows.Block092.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194;v12521/EN.Certificate.ReplayGluingRows.Block0\
    92.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v12614/EN.Certificate.ReplayGluingRow\
    s.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131 v12908/EN.Certificate.ReplayG\
    luingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164 v13267/EN.Certificate\
    .ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196;v12549/EN.Cer\
    tificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v1270\
    3/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
    32 v12922/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove164 v13281/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0001.maskMove196;v12559/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove103 v12689/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove132 v12901/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove164 v13260/EN.Certificate.ReplayGluingRows.Block092.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196;v12556/EN.Certificate.ReplayGluingRows.Bloc\
    k092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v12685/EN.Certificate.ReplayGluingR\
    ows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove132 v12894/EN.Certificate.Repla\
    yGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164 v13253/EN.Certifica\
    te.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196;v12559/EN.C\
    ertificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove100 v12\
    696/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e132 v12915/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove164 v13274/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove196;v09720/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove107 v10271/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove138 v10572/EN.Certificate.ReplayGluingRows.Block092.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove168 v10865/EN.Certificate.ReplayGluingRows.Block092.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove199;v09692/EN.Certificate.ReplayGluingRows.Bl\
    ock092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v10264/EN.Certificate.ReplayGluin\
    gRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove138 v10558/EN.Certificate.Rep\
    layGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove168 v10851/EN.Certifi\
    cate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove199"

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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark6
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
    ";;;;;;;v03262 v03508;v03197 v03443;v03197 v03443;v11095 v13907 v14805 v15088;v11102 v1391\
      4 v14812 v15114;v11076 v13895 v14780 v15102;v11108 v13926 v14819 v15109;v11082 v13839 v1\
      4727 v15057;v11089 v13901 v14787 v15076;v02754 v03080;v06291 v06543 v07854 v08054;v0272\
      0 v03061;v06396 v06648 v07861 v08061;v02644 v03040;v06249 v06501 v07835 v08035;v06326 v0\
      6578 v07854 v08054;v09586 v10023 v09739 v10211;v09574 v10009 v09732 v10204;v09541 v0998\
      8 v09713 v10185;v09593 v10016 v09725 v10197;v12538 v12639 v12991 v13350;v12578 v12742 v1\
      2998 v13357;v12566 v12735 v12985 v13344;v12549 v12703 v12966 v13325;v12582 v12728 v1299\
      1 v13350;v09678 v10259 v10698 v10924;v09666 v10247 v10684 v10917"

/-- The serialization and relabeling witnesses for row 007 from column 000. -/
noncomputable def Row007From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;v03262/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0000.maskMove24 v03508/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0000.maskMove42;v03197/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
      wsb657caa4c1b7.MaskMoves.Part0000.maskMove25 v03443/EN.Certificate.ReplayGluingRows.Bloc\
      k092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove43;v03197/EN.Certificate.ReplayGl\
      uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove27 v03443/EN.Certifi\
      cate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove45;v110\
      95/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
      skMove53 v13907/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0000.maskMove60 v14805/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0000.maskMove71 v15088/EN.Certificate.ReplayGluingRows.Block092.Share\
      dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79;v11102/EN.Certificate.ReplayGluingRows.B\
      lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v13914/EN.Certificate.Repla\
      yGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v14812/EN.Cert\
      ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v\
      15114/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
      .maskMove78;v11076/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
      oves.Part0000.maskMove52 v13895/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657c\
      aa4c1b7.MaskMoves.Part0000.maskMove59 v14780/EN.Certificate.ReplayGluingRows.Block092.Sh\
      aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v15102/EN.Certificate.ReplayGluingRow\
      s.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78;v11108/EN.Certificate.Re\
      playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v13926/EN.C\
      ertificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove6\
      0 v14819/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      000.maskMove71 v15109/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Ma\
      skMoves.Part0000.maskMove79;v11082/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0000.maskMove53 v13839/EN.Certificate.ReplayGluingRows.Block092\
      .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v14727/EN.Certificate.ReplayGluing\
      Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v15057/EN.Certificate\
      .ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78;v11089/E\
      N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
      ve52 v13901/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0000.maskMove59 v14787/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
      .MaskMoves.Part0000.maskMove71 v15076/EN.Certificate.ReplayGluingRows.Block092.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0000.maskMove78;v02754/EN.Certificate.ReplayGluingRows.Block\
      092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v03080/EN.Certificate.ReplayGlui\
      ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v06291/EN.Certifica\
      te.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v06543\
      /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
      Move129 v07854/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
      .Part0001.maskMove160 v08054/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0001.maskMove192;v02720/EN.Certificate.ReplayGluingRows.Block092.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v03061/EN.Certificate.ReplayGluingRows.B\
      lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v06396/EN.Certificate.Repla\
      yGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v06648/EN.Cert\
      ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129 \
      v07861/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      1.maskMove160 v08061/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0001.maskMove192;v02644/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0000.maskMove9 v03040/EN.Certificate.ReplayGluingRows.Block092.\
      SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v06249/EN.Certificate.ReplayGluingR\
      ows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v06501/EN.Certificate.\
      ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129 v07835/E\
      N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
      ve160 v08035/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
      art0001.maskMove192;v06326/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
      b7.MaskMoves.Part0000.maskMove97 v06578/EN.Certificate.ReplayGluingRows.Block092.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0001.maskMove129 v07854/EN.Certificate.ReplayGluingRows.Bl\
      ock092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161 v08054/EN.Certificate.Repla\
      yGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove193;v09586/EN.Cer\
      tificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 \
      v10023/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
      1.maskMove130 v09739/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
      kMoves.Part0001.maskMove162 v10211/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
      57caa4c1b7.MaskMoves.Part0001.maskMove194;v09574/EN.Certificate.ReplayGluingRows.Block09\
      2.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v10009/EN.Certificate.ReplayGluin\
      gRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130 v09732/EN.Certifica\
      te.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162 v1020\
      4/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mas\
      kMove194;v09541/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0000.maskMove98 v09988/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
      c1b7.MaskMoves.Part0001.maskMove130 v09713/EN.Certificate.ReplayGluingRows.Block092.Shar\
      edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162 v10185/EN.Certificate.ReplayGluingRows\
      .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194;v09593/EN.Certificate.Re\
      playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v10016/EN.C\
      ertificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove1\
      30 v09725/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part\
      0001.maskMove163 v10197/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.\
      MaskMoves.Part0001.maskMove195;v12538/EN.Certificate.ReplayGluingRows.Block092.SharedRow\
      sb657caa4c1b7.MaskMoves.Part0000.maskMove100 v12639/EN.Certificate.ReplayGluingRows.Bloc\
      k092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131 v12991/EN.Certificate.ReplayG\
      luingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164 v13350/EN.Certi\
      ficate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196;v\
      12578/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
      .maskMove102 v12742/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mask\
      Moves.Part0001.maskMove132 v12998/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb65\
      7caa4c1b7.MaskMoves.Part0001.maskMove164 v13357/EN.Certificate.ReplayGluingRows.Block092\
      .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196;v12566/EN.Certificate.ReplayGluin\
      gRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove102 v12735/EN.Certifica\
      te.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove132 v1298\
      5/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mas\
      kMove164 v13344/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMove\
      s.Part0001.maskMove196;v12549/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa\
      4c1b7.MaskMoves.Part0000.maskMove102 v12703/EN.Certificate.ReplayGluingRows.Block092.Sha\
      redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove131 v12966/EN.Certificate.ReplayGluingRow\
      s.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164 v13325/EN.Certificate.R\
      eplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196;v12582/EN\
      .Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMov\
      e102 v12728/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Pa\
      rt0001.maskMove131 v12991/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b\
      7.MaskMoves.Part0001.maskMove165 v13350/EN.Certificate.ReplayGluingRows.Block092.SharedR\
      owsb657caa4c1b7.MaskMoves.Part0001.maskMove197;v09678/EN.Certificate.ReplayGluingRows.Bl\
      ock092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v10259/EN.Certificate.Repla\
      yGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove137 v10698/EN.Cer\
      tificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove16\
      8 v10924/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
      001.maskMove199;v09666/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
      askMoves.Part0000.maskMove106 v10247/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
      b657caa4c1b7.MaskMoves.Part0001.maskMove135 v10684/EN.Certificate.ReplayGluingRows.Block\
      092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove168 v10917/EN.Certificate.ReplayGl\
      uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove199"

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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark7
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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

end EN.Certificate.ReplayGluingRows.Block092.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block092.Rows008From000

open EN.Certificate.ReplayGluingRows.Block092
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
noncomputable def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;v03147 v03393;v03163 v03409;v11223 v13999 v14837 v15026;v11236 v14018 v14851 v15040;v1\
    1108 v13926 v14794 v15033;v11250 v14045 v14844 v15033;v11163 v13888 v14745 v15021;v11189 v1395\
    8 v14833 v15026;v02610 v02909;v06270 v06522 v07736 v07936;v02589 v02888;v06354 v06606 v07743 v\
    07943;v02568 v02867;v06228 v06480 v07730 v07930;v06305 v06557 v07736 v07936;v09527 v09848 v096\
    59 v10105;v09520 v09834 v09645 v10091;v09513 v09827 v09638 v10084;v09527 v09841 v09652 v10098;\
    v12535 v12628 v12861 v13176;v12538 v12639 v12868 v13183;v12528 v12621 v12855 v13170;v12521 v12\
    614 v12849 v13164;v12538 v12632 v12861 v13176;v09652 v10240 v10467 v10787;v09631 v10233 v1045\
    3 v10773"

/-- The serialization and relabeling witnesses for row 008 from column 000. -/
noncomputable def Row008From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;v03147/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    000.maskMove24 v03393/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0000.maskMove42;v03163/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove24 v03409/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove42;v11223/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove53 v13999/EN.Certificate.ReplayGluingRows.Block092.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v14837/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove72 v15026/EN.Certificate.ReplayGluingRow\
    s.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79;v11236/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v14018/EN.Certificate.R\
    eplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v14851/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove72 v15040/EN\
    .Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79;v1\
    1108/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve52 v13926/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000\
    .maskMove59 v14794/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove71 v15033/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0000.maskMove78;v11250/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove52 v14045/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove59 v14844/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove72 v15033/EN.Certificate.ReplayGluingRows.Block092\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79;v11163/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove53 v13888/EN.Certificate.ReplayGluin\
    gRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove60 v14745/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v15021/EN.Certifica\
    te.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove79;v11189/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v1395\
    8/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove5\
    9 v14833/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove72 v15026/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove78;v02610/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove9 v02909/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove32;v06270/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove97 v06522/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove129 v07736/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160 v07936/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192;v02589/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v02888/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove32;v06354/EN.Certificate\
    .ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v06606/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129 v07743\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove16\
    0 v07943/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove192;v02568/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove9 v02867/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove32;v06228/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove97 v06480/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove129 v07730/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove160 v07930/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192;v06305/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v06557/EN.Certificate.ReplayGluin\
    gRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129 v07736/EN.Certificate.Rep\
    layGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161 v07936/EN.Certifi\
    cate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove193;v09527/EN\
    .Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v0\
    9848/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve130 v09659/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove162 v10105/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove194;v09520/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0000.maskMove98 v09834/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove130 v09645/EN.Certificate.ReplayGluingRows.Block092.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove162 v10091/EN.Certificate.ReplayGluingRows.Block092.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194;v09513/EN.Certificate.ReplayGluingRows.Bl\
    ock092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v09827/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130 v09638/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove162 v10084/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove194;v09527/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v09\
    841/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e130 v09652/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove162 v10098/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove194;v12535/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0000.maskMove103 v12628/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove132 v12861/EN.Certificate.ReplayGluingRows.Block092.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove164 v13176/EN.Certificate.ReplayGluingRows.Block092.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196;v12538/EN.Certificate.ReplayGluingRows.Bl\
    ock092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove102 v12639/EN.Certificate.ReplayGluin\
    gRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove132 v12868/EN.Certificate.Rep\
    layGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164 v13183/EN.Certifi\
    cate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196;v12528/EN\
    .Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove102 v\
    12621/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove132 v12855/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove164 v13170/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove196;v12521/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove102 v12614/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove132 v12849/EN.Certificate.ReplayGluingRows.Block092.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove164 v13164/EN.Certificate.ReplayGluingRows.Block092\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196;v12538/EN.Certificate.ReplayGluingRows.\
    Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v12632/EN.Certificate.ReplayGlu\
    ingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove132 v12861/EN.Certificate.R\
    eplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove165 v13176/EN.Certi\
    ficate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197;v09652/\
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove10\
    7 v10240/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove136 v10467/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove168 v10787/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove199;v09631/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove107 v10233/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove136 v10453/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove168 v10773/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove199"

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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark8
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
    ";;;;;;;;;v03147 v03393;v11142 v13860 v14709 v14934;v11149 v13867 v14713 v14948;v11082 v13839 v\
    14695 v14927;v11163 v13888 v14713 v14941;v11122 v13833 v14688 v14913;v11128 v13846 v14702 v149\
    20;v02757 v02989;v06277 v06529 v07768 v07968;v02741 v03010;v06375 v06627 v07775 v07975;v02678 \
    v02968;v06235 v06487 v07762 v07962;v06312 v06564 v07768 v07968;v09593 v09974 v09685 v10157;v09\
    581 v09960 v09699 v10171;v09553 v09953 v09692 v10164;v09586 v09967 v09678 v10150;v12538 v1263\
    2 v12947 v13306;v12582 v12728 v12954 v13313;v12573 v12717 v12941 v13300;v12559 v12696 v12935 v\
    13294;v12578 v12724 v12947 v13306;v09725 v10264 v10614 v10851;v09699 v10271 v10600 v10865"

/-- The serialization and relabeling witnesses for row 009 from column 000. -/
noncomputable def Row009From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;v03147/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove26 v03393/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0000.maskMove44;v11142/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0000.maskMove52 v13860/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0000.maskMove59 v14709/EN.Certificate.ReplayGluingRows.Block092.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0000.maskMove72 v14934/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78;v11149/EN.Certificate.ReplayGluingRows.Bloc\
    k092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v13867/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v14713/EN.Certificate.ReplayG\
    luingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v14948/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78;v11082/EN.Certi\
    ficate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v13839/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v\
    14695/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskM\
    ove71 v14927/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    0.maskMove78;v11163/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0000.maskMove52 v13888/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0000.maskMove59 v14713/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0000.maskMove72 v14941/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0000.maskMove78;v11122/EN.Certificate.ReplayGluingRows.Block092.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v13833/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v14688/EN.Certificate.ReplayGluingRows.\
    Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v14913/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove78;v11128/EN.Certificate.Rep\
    layGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove52 v13846/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove59 v14702/EN.C\
    ertificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove71 v149\
    20/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    78;v02757/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove10 v02989/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove33;v06277/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0000.maskMove97 v06529/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove129 v07768/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove160 v07968/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove192;v02741/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove9 v03010/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove33;v06375/EN.Certificate.ReplayGluin\
    gRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v06627/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129 v07775/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove160 v07975/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove192;v0\
    2678/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMo\
    ve9 v02968/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.\
    maskMove33;v06235/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0000.maskMove97 v06487/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove129 v07762/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove160 v07962/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove192;v06312/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove97 v06564/EN.Certificate.ReplayGluingRows.Block0\
    92.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove129 v07768/EN.Certificate.ReplayGluingRow\
    s.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove161 v07968/EN.Certificate.ReplayG\
    luingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove193;v09593/EN.Certificate\
    .ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v09974/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130 v09685\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove16\
    3 v10157/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove195;v09581/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove99 v09960/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove130 v09699/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove163 v10171/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove195;v09553/EN.Certificate.ReplayGluingRows.Block092.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0000.maskMove98 v09953/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130 v09692/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove163 v10164/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove195;v09586/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove99 v09967/EN.Certi\
    ficate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove130 v09678/\
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove16\
    3 v10150/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove195;v12538/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove101 v12632/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove131 v12947/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove164 v13306/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove196;v12582/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v12728/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove132 v12954/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove164 v13313/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove196;v12573/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v12717/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove132 v129\
    41/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    164 v13300/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove196;v12559/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0000.maskMove102 v12696/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove131 v12935/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove164 v13294/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove196;v12578/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0000.maskMove103 v12724/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove132 v12947/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove165 v13306/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove197;v09725/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove106 v10264/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove139 v1\
    0614/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve168 v10851/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove200;v09699/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0000.maskMove106 v10271/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove139 v10600/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove168 v10865/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove200"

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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template17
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template18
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template19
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template20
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template21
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template22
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark9
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template23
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

end EN.Certificate.ReplayGluingRows.Block092.Rows008From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block092.Rows008From000

open EN.Certificate.ReplayGluingRows.Block092
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7



/-- The pattern keys and flag relabelings for row 010 starting at column 000. -/
noncomputable def Row010From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;v20711 v24040 v30118 v34251 v30118 v34251 v41385 v42015 v35527 v44999 v41701 v45528 \
    v41701 v45528 v46429 v46589;v20712 v24041 v30119 v34252 v30126 v34260 v41387 v42019 v35523 v44\
    993 v41693 v45530 v41708 v45549 v46433 v46593;v20693 v24028 v30083 v34223 v30084 v34224 v4137\
    0 v42003 v35502 v44988 v41655 v45508 v41656 v45511 v46421 v46588;v20714 v24044 v30123 v34257 v\
    30127 v34262 v41390 v42017 v35529 v45003 v41706 v45529 v41711 v45541 v46431 v46590;v20700 v240\
    21 v30093 v34212 v30073 v34201 v41361 v41984 v35517 v44981 v41676 v45475 v41667 v45465 v46402 \
    v46579;v20706 v24034 v30102 v34233 v30111 v34243 v41377 v41996 v35510 v44971 v41643 v45487 v41\
    686 v45501 v46414 v46587;v10283 v13467 v14662 v14800;v26067 v26177 v29712 v29778 v26289 v2634\
    1 v30002 v30045 v33321 v33402 v36151 v36192 v33359 v33480 v36264 v36313;v10289 v13486 v14671 v\
    14856;v26097 v26207 v29716 v29782 v26310 v26370 v30014 v30057 v33334 v33438 v36153 v36197 v333\
    72 v33516 v36266 v36318;v10301 v13514 v14682 v14836;v26075 v26185 v29713 v29779 v26295 v26349 \
    v30010 v30053 v33313 v33393 v36150 v36191 v33351 v33471 v36263 v36312;v26082 v26192 v29714 v29\
    780 v26300 v26356 v30011 v30054 v33327 v33410 v36152 v36193 v33365 v33488 v36265 v36314;v2843\
    4 v31377 v37038 v38797 v33307 v33558 v41139 v41171 v37213 v40974 v37277 v41037 v40985 v41579 v\
    41251 v41689;v28436 v31379 v37041 v38800 v33311 v33560 v41140 v41173 v37212 v40975 v37298 v410\
    40 v40983 v41581 v41253 v41691;v28439 v31379 v37048 v38805 v33308 v33532 v41127 v41158 v37218 \
    v40975 v37303 v41041 v40982 v41580 v41252 v41690;v28440 v31380 v37050 v38806 v33310 v33549 v41\
    128 v41159 v37218 v40973 v37285 v41036 v40984 v41578 v41250 v41688;v28534 v31408 v37251 v3895\
    5 v33337 v33589 v41190 v41281 v40963 v45135 v42065 v45647 v45110 v45191 v45785 v45837;v28544 v\
    31420 v37252 v38956 v33345 v33636 v41233 v41324 v40956 v45168 v42059 v45654 v45117 v45248 v458\
    08 v45867;v28546 v31425 v37255 v38959 v33349 v33638 v41235 v41326 v40972 v45163 v42068 v45651 \
    v45120 v45251 v45807 v45864;v28549 v31422 v37259 v38964 v33346 v33610 v41211 v41302 v40973 v45\
    145 v42070 v45649 v45118 v45212 v45795 v45847;v28550 v31423 v37260 v38965 v33348 v33627 v4122\
    0 v41311 v40975 v45145 v42067 v45648 v45119 v45221 v45786 v45838;v32588 v37069 v39124 v40929 v\
    37238 v37355 v41213 v41304 v41126 v41923 v42115 v42252 v41256 v41965 v42491 v42617;v32599 v370\
    67 v39126 v40927 v37237 v37376 v41215 v41306 v41128 v41922 v42113 v42250 v41247 v41972 v42493 \
    v42619"

/-- Consecutive entries of Row010From000Witnesses, part 0. -/
noncomputable def Row010From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;v20711/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Par\
    t0001.maskMove201 v24040/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove204 v30118/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove207 v34251/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove208 v30118/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v34251/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v41385/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove212 v42015/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v35527/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v44999/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove218 v417\
    01/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    221 v45528/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove222 v41701/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove223 v45528/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove224 v46429/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove226 v46589/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove230;v20712/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v24041/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v30119/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove207 v34252/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v30126/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v34260/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v4\
    1387/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve211 v42019/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove213 v35523/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove216 v44993/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove219 v41693/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove221 v45530/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v41708/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v45549/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v46433/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v46593/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229;v20693/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v24028/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 \
    v30083/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move207 v34223/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove208 v30084/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove209 v34224/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove210 v41370/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove211 v42003/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v35502/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v44988/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove218 v41655/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v45508/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v41656/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v45511\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove22\
    4 v46421/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove225 v46588/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove229;v20714/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove201 v24044/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove204 v30123/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove207 v34257/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v30127/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v34262/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v41390/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove211 v42017/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove213 v35529/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v450\
    03/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    218 v41706/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove221 v45529/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove222 v41711/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove223 v45541/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove224 v46431/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove225 v46590/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove229;v20700/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v24021/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove206 v30093/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove207 v34212/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v30073/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v3\
    4201/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve210 v41361/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove212 v41984/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove214 v35517/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove217 v44981/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove220 v41676/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v45475/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v41667/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v45465/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v46402/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v46579/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228;v20706/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 \
    v24034/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move205 v30102/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove207 v34233/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove208 v30111/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove209 v34243/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove210 v41377/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove212 v41996/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v35510/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove216 v44971/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove219 v41643/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v45487/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v41686\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove22\
    3 v45501/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove224 v46414/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove226 v46587/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove229;v10283/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0000.maskMove47 v13467/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0000.maskMove61 v14662/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0000.maskMove109 v14800/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169;v26067/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v26177/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v29712/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v29778/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v26289\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove31\
    0 v26341/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove333 v30002/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove351 v30045/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove388 v33321/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove424 v33402/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove452 v36151/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove478 v36192/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove500 v33359/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v33480/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v36264/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove566 v36313/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove602;v102\
    89/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove\
    46 v13486/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.m\
    askMove61 v14671/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0000.maskMove110 v14856/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove170;v26097/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove232 v26207/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove251 v29716/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v29782/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v26310/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v26370/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v30014/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove352 v30057/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v333\
    34/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    423 v33438/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove452 v36153/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove477 v36197/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove500 v33372/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0004.maskMove522 v33516/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove546 v36266/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove565 v36318/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove602;v10301/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46 v13514/EN.Certificate.Repla\
    yGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove61 v14682/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove110 v14836/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170;v260\
    75/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    232 v26185/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove251 v29713/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove271 v29779/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove291 v26295/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove311 v26349/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove333 v30010/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove352 v30053/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v33313/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove424 v33393/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove452 v36150/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove478 v36191/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove500 v3\
    3351/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMo\
    ve523 v33471/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove546 v36263/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove566 v36312/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove602;v26082/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove232 v26192/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v29714/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v29780/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v26300/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove311 v26356/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v30011/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove352 v30054/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 \
    v33327/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move424 v33410/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove452 v36152/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove478 v36193/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove500 v33365/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0004.maskMove523 v33488/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v36265/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove566 v36314/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove602"

/-- Consecutive entries of Row010From000Witnesses, part 1. -/
noncomputable def Row010From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v28434/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v31377/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v37038/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v38797\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove29\
    2 v33307/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove312 v33558/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove334 v41139/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove353 v41171/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0003.maskMove390 v37213/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove426 v40974/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v37277/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481 v41037/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove502 v40985/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove525 v41579/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 v41251/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove569 v416\
    89/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    604;v28436/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove233 v31379/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove252 v37041/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0002.maskMove273 v38800/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove292 v33311/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove312 v33560/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v41140/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v41173/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v37212/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v40975/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v37298/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481 v4\
    1040/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve502 v40983/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    4.maskMove525 v41581/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove548 v41253/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove569 v41691/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove604;v28439/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v31379/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v37048/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v38805/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v33308/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v33532/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v41127/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 \
    v41158/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.mask\
    Move390 v37218/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove425 v40975/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove454 v37303/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove481 v41041/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove502 v40982/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0004.maskMove525 v41580/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 v41252/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove569 v41690/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove604;v28440/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v31380/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v37050\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove27\
    2 v38806/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove292 v33310/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove312 v33549/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove334 v41128/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove354 v41159/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0003.maskMove391 v37218/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove428 v40973/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove453 v37285/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481 v41036/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove502 v40984/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove525 v41578/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove548 v412\
    50/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    569 v41688/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove604;v28534/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove234 v31408/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove254 v37251/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0002.maskMove276 v38955/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove294 v33337/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v33589/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v41190/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove357 v41281/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v40963/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove430 v45135/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455 v4\
    2065/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve483 v45647/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove503 v45110/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0004.maskMove527 v45191/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove549 v45785/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove571 v45837/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove605;v28544/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v31420/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v37252/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v38956/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v33345/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v33636/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 \
    v41233/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move357 v41324/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    003.maskMove392 v40956/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove429 v45168/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove455 v42059/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove482 v45654/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove503 v45117/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v45248/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove549 v45808/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove570 v45867/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove605;v28546/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v31425\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove25\
    4 v37255/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove276 v38959/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove294 v33349/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove314 v33638/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove335 v41235/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove357 v41326/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v40972/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v45163/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove456 v42068/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove482 v45651/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove503 v45120/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v452\
    51/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    549 v45807/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove570 v45864/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove605;v28549/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove234 v31422/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove254 v37259/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0002.maskMove276 v38964/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v33346/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v33610/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v41211/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove357 v41302/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v40973/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v4\
    5145/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve455 v42070/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove482 v45649/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove503 v45118/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0004.maskMove529 v45212/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove549 v45795/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove571 v45847/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove605;v28550/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v31423/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v37260/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v38965/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v33348/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 \
    v33627/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.mask\
    Move335 v41220/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    002.maskMove357 v41311/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0003.maskMove392 v40975/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0003.maskMove430 v45145/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0003.maskMove456 v42067/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0003.maskMove483 v45648/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove503 v45119/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove527 v45221/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove549 v45786/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove572 v45838/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove606;v32588\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove23\
    5 v37069/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.ma\
    skMove256 v39124/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0002.maskMove277 v40929/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0002.maskMove295 v37238/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0002.maskMove317 v37355/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0002.maskMove336 v41213/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v41304/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v41126/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v41923/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove460 v42115/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove486 v42252/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove505 v412\
    56/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove\
    532 v41965/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.\
    maskMove550 v42491/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0004.maskMove574 v42617/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0004.maskMove607"

/-- Consecutive entries of Row010From000Witnesses, part 2. -/
noncomputable def Row010From000WitnessesChunk2 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v32599/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove235 v37067/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove255 v39126/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v40927/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove295 v37237/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove316 v37376/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v41215/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v41306/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v4\
    1128/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMo\
    ve432 v41922/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    3.maskMove460 v42113/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0003.maskMove486 v42250/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0003.maskMove505 v41247/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0004.maskMove532 v41972/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v42493/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove574 v42619/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove607"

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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark10
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
    ";;;;;;;;;;;v20716 v24046 v30131 v34266 v30131 v34266 v41393 v42031 v35522 v44994 v41695 v4555\
    6 v41695 v45556 v46448 v46599;v20694 v24029 v30086 v34226 v30085 v34225 v41371 v42006 v35501 v\
    44987 v41657 v45514 v41654 v45513 v46424 v46596;v20717 v24048 v30138 v34275 v30132 v34268 v413\
    96 v42029 v35524 v44997 v41717 v45553 v41698 v45543 v46445 v46597;v20701 v24022 v30096 v34215 \
    v30074 v34202 v41363 v41988 v35515 v44979 v41678 v45481 v41665 v45467 v46406 v46582;v20708 v24\
    036 v30105 v34236 v30112 v34244 v41379 v42000 v35509 v44972 v41645 v45493 v41684 v45503 v4641\
    8 v46592;v10315 v13528 v14656 v14825;v26069 v26179 v29738 v29804 v26291 v26345 v30007 v30050 v\
    33317 v33398 v36161 v36206 v33355 v33476 v36278 v36333;v10320 v13541 v14667 v14879;v26099 v262\
    09 v29752 v29818 v26314 v26380 v30023 v30066 v33322 v33424 v36163 v36214 v33360 v33502 v36280 \
    v36341;v10334 v13594 v14672 v14857;v26077 v26187 v29743 v29809 v26297 v26353 v30014 v30057 v33\
    309 v33389 v36157 v36201 v33347 v33467 v36274 v36328;v26084 v26194 v29747 v29813 v26302 v2636\
    0 v30019 v30062 v33318 v33406 v36162 v36207 v33356 v33484 v36279 v36334;v28443 v31383 v37039 v\
    38808 v33316 v33564 v41134 v41181 v37214 v40987 v37279 v41057 v40969 v41575 v41225 v41715;v284\
    51 v31388 v37042 v38810 v33319 v33566 v41132 v41183 v37211 v40989 v37300 v41065 v40966 v41573 \
    v41227 v41717;v28454 v31385 v37053 v38821 v33309 v33533 v41131 v41162 v37217 v40988 v37305 v41\
    066 v40965 v41572 v41226 v41716;v28455 v31386 v37054 v38822 v33318 v33550 v41133 v41164 v3721\
    9 v40983 v37287 v41052 v40970 v41574 v41224 v41714;v28536 v31409 v37263 v38968 v33338 v33590 v\
    41194 v41285 v40962 v45132 v42072 v45667 v45109 v45188 v45790 v45842;v28553 v31429 v37272 v389\
    78 v33354 v33642 v41255 v41346 v40955 v45154 v42060 v45684 v45111 v45230 v45792 v45882;v28561 \
    v31434 v37282 v38989 v33357 v33644 v41257 v41348 v40964 v45157 v42075 v45680 v45114 v45233 v45\
    789 v45878;v28564 v31431 v37286 v38994 v33347 v33611 v41215 v41306 v40965 v45142 v42077 v4567\
    3 v45112 v45209 v45788 v45851;v28565 v31432 v37287 v38995 v33356 v33628 v41224 v41315 v40970 v\
    45147 v42074 v45668 v45113 v45218 v45791 v45843;v32589 v37070 v39135 v40947 v37239 v37357 v412\
    48 v41339 v41122 v41912 v42124 v42264 v41205 v41943 v42486 v42647;v32607 v37068 v39145 v40946 \
    v37236 v37378 v41257 v41348 v41123 v41910 v42125 v42262 v41203 v41946 v42484 v42649"

/-- Consecutive entries of Row011From000Witnesses, part 0. -/
noncomputable def Row011From000WitnessesChunk0 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    ";;;;;;;;;;;v20716/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMove\
    s.Pa\
    rt0001.maskMove201 v24046/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0001.maskMove204 v30131/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0001.maskMove207 v34266/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0001.maskMove208 v30131/EN.Certificate.ReplayGluingRows.Block092.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v34266/EN.Certificate.ReplayGluingRows.Bloc\
    k092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v41393/EN.Certificate.ReplayGluingR\
    ows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove212 v42031/EN.Certificate.Repla\
    yGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v35522/EN.Certifica\
    te.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove215 v44994/EN.C\
    ertificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove218 v41\
    695/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMov\
    e221 v45556/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001\
    .maskMove222 v41695/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0001.maskMove223 v45556/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0001.maskMove224 v46448/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0001.maskMove226 v46599/EN.Certificate.ReplayGluingRows.Block092.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0001.maskMove228;v20694/EN.Certificate.ReplayGluingRows.Block092.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove201 v24029/EN.Certificate.ReplayGluingRows.Bl\
    ock092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove204 v30086/EN.Certificate.ReplayGluin\
    gRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove207 v34226/EN.Certificate.Rep\
    layGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v30085/EN.Certifi\
    cate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v34225/EN\
    .Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v\
    41371/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove211 v42006/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove213 v35501/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0001.maskMove215 v44987/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0001.maskMove218 v41657/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0001.maskMove221 v45514/EN.Certificate.ReplayGluingRows.Block092.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v41654/EN.Certificate.ReplayGluingRows.Block092\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v45513/EN.Certificate.ReplayGluingRows.\
    Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v46424/EN.Certificate.ReplayGlu\
    ingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove225 v46596/EN.Certificate.R\
    eplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove227;v20717/EN.Certi\
    ficate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove203 v24048/\
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove20\
    6 v30138/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.ma\
    skMove207 v34275/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0001.maskMove208 v30132/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0001.maskMove209 v34268/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0001.maskMove210 v41396/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove211 v42029/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v35524/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v44997/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove220 v41717/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v45553/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v41698/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v455\
    43/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove\
    224 v46445/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.\
    maskMove226 v46597/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0001.maskMove231;v20701/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0001.maskMove203 v24022/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0001.maskMove206 v30096/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0001.maskMove207 v34215/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v30074/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 v34202/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove210 v41363/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove212 v41988/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove214 v35515/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove217 v4\
    4979/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve220 v41678/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove221 v45481/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0001.maskMove222 v41665/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0001.maskMove223 v45467/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0001.maskMove224 v46406/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v46582/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228;v20708/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove202 v24036/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove205 v30105/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove207 v34236/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove208 v30112/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove209 \
    v34244/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.mask\
    Move210 v41379/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove212 v42000/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove214 v35509/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove216 v44972/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove219 v41645/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0001.maskMove221 v45493/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove222 v41684/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove223 v45503/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove224 v46418/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove226 v46592/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove228;v10315\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove4\
    6 v13528/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.ma\
    skMove61 v14656/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part\
    0000.maskMove108 v14825/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMo\
    ves.Part0001.maskMove169;v26069/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b\
    7.MaskMoves.Part0001.maskMove232 v26179/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb65\
    7caa4c1b7.MaskMoves.Part0001.maskMove251 v29738/EN.Certificate.ReplayGluingRows.Block092.Share\
    dRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v29804/EN.Certificate.ReplayGluingRows.Block0\
    92.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v26291/EN.Certificate.ReplayGluingRow\
    s.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove310 v26345/EN.Certificate.ReplayG\
    luingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v30007/EN.Certificate\
    .ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v30050/EN.Cer\
    tificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v3331\
    7/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove4\
    23 v33398/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.m\
    askMove452 v36161/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0003.maskMove477 v36206/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0003.maskMove500 v33355/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0004.maskMove522 v33476/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0004.maskMove546 v36278/EN.Certificate.ReplayGluingRows.Block092.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0004.maskMove565 v36333/EN.Certificate.ReplayGluingRows.Bloc\
    k092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove602;v10320/EN.Certificate.ReplayGluingR\
    ows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove46 v13541/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove62 v14667/EN.Certificate\
    .ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0000.maskMove110 v14879/EN.Cer\
    tificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove170;v2609\
    9/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove2\
    32 v26209/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.m\
    askMove251 v29752/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Pa\
    rt0002.maskMove271 v29818/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mask\
    Moves.Part0002.maskMove291 v26314/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c\
    1b7.MaskMoves.Part0002.maskMove310 v26380/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb\
    657caa4c1b7.MaskMoves.Part0002.maskMove333 v30023/EN.Certificate.ReplayGluingRows.Block092.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0002.maskMove352 v30066/EN.Certificate.ReplayGluingRows.Bloc\
    k092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove389 v33322/EN.Certificate.ReplayGluingR\
    ows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v33424/EN.Certificate.Repla\
    yGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove452 v36163/EN.Certifica\
    te.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove477 v36214/EN.C\
    ertificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove500 v33\
    360/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMov\
    e522 v33502/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004\
    .maskMove546 v36280/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0004.maskMove565 v36341/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0004.maskMove602;v10334/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0000.maskMove46 v13594/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0000.maskMove61 v14672/EN.Certificate.ReplayGluingRows.Block092.Sha\
    redRowsb657caa4c1b7.MaskMoves.Part0000.maskMove114 v14857/EN.Certificate.ReplayGluingRows.Bloc\
    k092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove169;v26077/EN.Certificate.ReplayGluingR\
    ows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove232 v26187/EN.Certificate.Repla\
    yGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove251 v29743/EN.Certifica\
    te.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove271 v29809/EN.C\
    ertificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove291 v26\
    297/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMov\
    e311 v26353/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002\
    .maskMove333 v30014/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.\
    Part0002.maskMove351 v30057/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Ma\
    skMoves.Part0003.maskMove388 v33309/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa\
    4c1b7.MaskMoves.Part0003.maskMove424 v33389/EN.Certificate.ReplayGluingRows.Block092.SharedRow\
    sb657caa4c1b7.MaskMoves.Part0003.maskMove452 v36157/EN.Certificate.ReplayGluingRows.Block092.S\
    haredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove478 v36201/EN.Certificate.ReplayGluingRows.Bl\
    ock092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove500 v33347/EN.Certificate.ReplayGluin\
    gRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove523 v33467/EN.Certificate.Rep\
    layGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove546 v36274/EN.Certifi\
    cate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove566 v36328/EN\
    .Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove602;v\
    26084/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskM\
    ove232 v26194/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part00\
    01.maskMove251 v29747/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMove\
    s.Part0002.maskMove271 v29813/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.\
    MaskMoves.Part0002.maskMove291 v26302/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657c\
    aa4c1b7.MaskMoves.Part0002.maskMove311 v26360/EN.Certificate.ReplayGluingRows.Block092.SharedR\
    owsb657caa4c1b7.MaskMoves.Part0002.maskMove333 v30019/EN.Certificate.ReplayGluingRows.Block092\
    .SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove351 v30062/EN.Certificate.ReplayGluingRows.\
    Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove388 v33318/EN.Certificate.ReplayGlu\
    ingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove423 v33406/EN.Certificate.R\
    eplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove452 v36162/EN.Certi\
    ficate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove477 v36207/\
    EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove50\
    1 v33356/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.ma\
    skMove522 v33484/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove546 v36279/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove565 v36334/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove603;v28443/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0001.maskMove233 v31383/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove252 v37039/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v38808/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v33316/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v33564/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v41134/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove355 v411\
    81/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove\
    390 v37214/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove426 v40987/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove454 v37279/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove481 v41057/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove502 v40969/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0004.maskMove524 v41575/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove547 v41225/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove569 v41715/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove604"

/-- Consecutive entries of Row011From000Witnesses, part 1. -/
noncomputable def Row011From000WitnessesChunk1 :
    Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
  replayRowMoves%
    "v28451/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v31388/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v37042/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove273 v3\
    8810/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve293 v33319/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove312 v33566/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove334 v41132/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove355 v41183/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0003.maskMove390 v37211/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove425 v40989/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454 v37300/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove481 v41065/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove502 v40966/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove524 v41573/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove547 v41227/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove569 \
    v41717/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move604;v28454/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    001.maskMove233 v31385/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove253 v37053/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0002.maskMove272 v38821/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove292 v33309/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove313 v33533/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v41131/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove353 v41162/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove390 v37217/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove427 v40988/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove454 v37305\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove48\
    1 v41066/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove502 v40965/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0004.maskMove524 v41572/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove547 v41226/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove569 v41716/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove604;v28455/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0001.maskMove233 v31386/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove253 v37054/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove272 v38822/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove292 v33318/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove312 v33550/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove334 v411\
    33/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    354 v41164/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.\
    maskMove391 v37219/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove428 v40983/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove453 v37287/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove481 v41052/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove502 v40970/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0004.maskMove524 v41574/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove547 v41224/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove569 v41714/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove604;v28536/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v31409/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v3\
    7263/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMo\
    ve276 v38968/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove294 v33338/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove314 v33590/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove335 v41194/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove357 v41285/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v40962/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v45132/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455 v42072/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove482 v45667/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove503 v45109/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v45188/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove549 \
    v45790/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move570 v45842/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove605;v28553/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0001.maskMove234 v31429/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove254 v37272/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0002.maskMove276 v38978/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v33354/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v33642/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v41255/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove357 v41346/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v40955/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v45154\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove45\
    5 v42060/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove482 v45684/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove503 v45111/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0004.maskMove526 v45230/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove549 v45792/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove570 v45882/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove605;v28561/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v31434/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove254 v37282/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v38989/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v33357/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v336\
    44/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    335 v41257/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove357 v41348/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0003.maskMove392 v40964/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove429 v45157/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove455 v42075/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove482 v45680/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove503 v45114/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove526 v45233/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove549 v45789/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove570 v45878/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove605;v28564/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove234 v3\
    1431/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve254 v37286/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    2.maskMove276 v38994/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove294 v33347/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove315 v33611/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove335 v41215/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove357 v41306/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v40965/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove429 v45142/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove455 v42077/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove482 v45673/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove503 v45112/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove528 \
    v45209/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move549 v45788/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove570 v45851/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove605;v28565/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0001.maskMove234 v31432/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657\
    caa4c1b7.MaskMoves.Part0001.maskMove254 v37287/EN.Certificate.ReplayGluingRows.Block092.Shared\
    Rowsb657caa4c1b7.MaskMoves.Part0002.maskMove276 v38995/EN.Certificate.ReplayGluingRows.Block09\
    2.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove294 v33356/EN.Certificate.ReplayGluingRows\
    .Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove314 v33628/EN.Certificate.ReplayGl\
    uingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove335 v41224/EN.Certificate.\
    ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove357 v41315/EN.Cert\
    ificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove392 v40970\
    /EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove42\
    9 v45147/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.ma\
    skMove456 v42074/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Par\
    t0003.maskMove482 v45668/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskM\
    oves.Part0003.maskMove504 v45113/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1\
    b7.MaskMoves.Part0004.maskMove528 v45218/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb6\
    57caa4c1b7.MaskMoves.Part0004.maskMove549 v45791/EN.Certificate.ReplayGluingRows.Block092.Shar\
    edRowsb657caa4c1b7.MaskMoves.Part0004.maskMove570 v45843/EN.Certificate.ReplayGluingRows.Block\
    092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove606;v32589/EN.Certificate.ReplayGluingRo\
    ws.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMove235 v37070/EN.Certificate.Replay\
    GluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove256 v39135/EN.Certificat\
    e.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove277 v40947/EN.Ce\
    rtificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove296 v372\
    39/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove\
    317 v37357/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0002.\
    maskMove336 v41248/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.P\
    art0002.maskMove358 v41339/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Mas\
    kMoves.Part0003.maskMove393 v41122/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4\
    c1b7.MaskMoves.Part0003.maskMove431 v41912/EN.Certificate.ReplayGluingRows.Block092.SharedRows\
    b657caa4c1b7.MaskMoves.Part0003.maskMove457 v42124/EN.Certificate.ReplayGluingRows.Block092.Sh\
    aredRowsb657caa4c1b7.MaskMoves.Part0003.maskMove485 v42264/EN.Certificate.ReplayGluingRows.Blo\
    ck092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove505 v41205/EN.Certificate.ReplayGluing\
    Rows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove532 v41943/EN.Certificate.Repl\
    ayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove550 v42486/EN.Certific\
    ate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove573 v42647/EN.\
    Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.maskMove607;v3\
    2607/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0001.maskMo\
    ve235 v37068/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part000\
    1.maskMove255 v39145/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves\
    .Part0002.maskMove277 v40946/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.M\
    askMoves.Part0002.maskMove295 v37236/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657ca\
    a4c1b7.MaskMoves.Part0002.maskMove316 v37378/EN.Certificate.ReplayGluingRows.Block092.SharedRo\
    wsb657caa4c1b7.MaskMoves.Part0002.maskMove336 v41257/EN.Certificate.ReplayGluingRows.Block092.\
    SharedRowsb657caa4c1b7.MaskMoves.Part0002.maskMove358 v41348/EN.Certificate.ReplayGluingRows.B\
    lock092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove393 v41123/EN.Certificate.ReplayGlui\
    ngRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove431 v41910/EN.Certificate.Re\
    playGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove457 v42125/EN.Certif\
    icate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove485 v42262/E\
    N.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0003.maskMove505 \
    v41203/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0004.mask\
    Move532 v41946/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMoves.Part0\
    004.maskMove550 v42484/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.MaskMov\
    es.Part0004.maskMove573 v42649/EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7\
    .MaskMoves.Part0004.maskMove607"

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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark12
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark13
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark14
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark15
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template24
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark16
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark17
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark18
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark19
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark20
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template25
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark21
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark22
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template26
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark23
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark24
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark25
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark26
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template27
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark27
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark28
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark29
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark30
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark31
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template28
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark32
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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
      EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000.mark11
        EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001.mark33
        ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.Templates.Part0000.template29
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

end EN.Certificate.ReplayGluingRows.Block092.Rows008From000
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block092 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block092



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block092.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block092.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩


/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block092.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block092.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block092.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block092.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block092.Rows000From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block092.Rows000From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block092.Rows000From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block092.Rows000From000.Row007From000,
  EN.Certificate.ReplayGluingRows.Block092.Rows008From000.Row008From000,
  EN.Certificate.ReplayGluingRows.Block092.Rows008From000.Row009From000,
  EN.Certificate.ReplayGluingRows.Block092.Rows008From000.Row010From000,
  EN.Certificate.ReplayGluingRows.Block092.Rows008From000.Row011From000,
  EN.Certificate.ReplayGluingRows.Block092.Rows008From000.Row012From000,
  EN.Certificate.ReplayGluingRows.Block092.Rows008From000.Row013From000,
  EN.Certificate.ReplayGluingRows.Block092.Rows008From000.Row014From000,
  EN.Certificate.ReplayGluingRows.Block092.Rows008From000.Row015From000,
  EN.Certificate.ReplayGluingRows.Block092.Rows016From000.Row016From000,
  EN.Certificate.ReplayGluingRows.Block092.Rows016From000.Row017From000,
  EN.Certificate.ReplayGluingRows.Block092.Rows016From000.Row018From000,
  EN.Certificate.ReplayGluingRows.Block092.Rows016From000.Row019From000,
  EN.Certificate.ReplayGluingRows.Block092.Rows016From000.Row020From000,
  EN.Certificate.ReplayGluingRows.Block092.Rows016From000.Row021From000,
  EN.Certificate.ReplayGluingRows.Block092.Rows016From000.Row022From000,
  EN.Certificate.ReplayGluingRows.Block092.Rows016From000.Row023From000,
  EN.Certificate.ReplayGluingRows.Block092.Rows024From000.Row024From000,
  EN.Certificate.ReplayGluingRows.Block092.Rows024From000.Row025From000,
  EN.Certificate.ReplayGluingRows.Block092.Rows024From000.Row026From000,
  EN.Certificate.ReplayGluingRows.Block092.Rows024From000.Row027From000,
  EN.Certificate.ReplayGluingRows.Block092.Rows024From000.Row028From000,
  EN.Certificate.ReplayGluingRows.Block092.Rows024From000.Row029From000,
  EN.Certificate.ReplayGluingRows.Block092.Rows024From000.Row030From000,
  EN.Certificate.ReplayGluingRows.Block092.Rows024From000.Row031From000,
  EN.Certificate.ReplayGluingRows.Block092.Rows032From000.Row032From000,
  EN.Certificate.ReplayGluingRows.Block092.Rows032From000.Row033From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block092.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block092.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block092.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block092.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block092.Rows000From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block092.Rows000From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block092.Rows000From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block092.Rows000From000.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block092.Rows008From000.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block092.Rows008From000.Row009From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block092.Rows008From000.Row010From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block092.Rows008From000.Row011From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block092.Rows008From000.Row012From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block092.Rows008From000.Row013From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block092.Rows008From000.Row014From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block092.Rows008From000.Row015From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block092.Rows016From000.Row016From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block092.Rows016From000.Row017From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block092.Rows016From000.Row018From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block092.Rows016From000.Row019From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block092.Rows016From000.Row020From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block092.Rows016From000.Row021From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block092.Rows016From000.Row022From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block092.Rows016From000.Row023From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block092.Rows024From000.Row024From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block092.Rows024From000.Row025From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block092.Rows024From000.Row026From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block092.Rows024From000.Row027From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block092.Rows024From000.Row028From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block092.Rows024From000.Row029From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block092.Rows024From000.Row030From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block092.Rows024From000.Row031From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block092.Rows032From000.Row032From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block092.Rows032From000.Row033From000OK j hupper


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
    EN.Certificate.ReplaySquareRows.Block092.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block092.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block092.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block092.matrixQ (reflectUpperKeys keys)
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


end EN.Certificate.ReplayVerifiedBlock.Block092
end
end
