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
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
noncomputable section

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows032From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 032 starting at column 000. -/
noncomputable def Row032From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07213 v11967;v07187 v11972;v06147 v08784;v06084 v08672;v0614\
    0 v08763;v06115 v08721;v06153 v08777;v08772 v12075;v08793 v12075;v08674 v12032;v08765 v12064;v\
    08723 v12032;v08779 v12069;v01924;v05984 v09594;v01852;v05990 v09568;v01905;v05971 v09601;v059\
    77 v09608;v09533 v12776;v09566 v12776;v09572 v12808;v09606 v12820;v09611 v12808;v12311 v12583;\
    v12294 v12551;v12288 v12568;v12300 v12530;v12305 v12575;v12544 v12994;v12562 v12904;v12553 v12\
    968;v12570 v12987;v12532 v12857;v12576 v12943;v07237 v09975;v07260 v09940;v07278 v10045;v0726\
    6 v09898;v07283 v10038;v09853 v13085;v10007 v13085;v09944 v13117;v10049 v13129;v09902 v13049;v\
    10042 v13117;v12370 v12729;v12396 v12704;v12435 v12737;v12429 v12623;v12402 v12666;v12441 v127\
    19;v12644 v13353;v12692 v13263;v12708 v13327;v12738 v13346;v12624 v13172;v12667 v13216;v12720 \
    v13302;v01923;v01851;v01904"

/-- The serialization and relabeling witnesses for row 032 from column 000. -/
noncomputable def Row032From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07213/EN.Certificate.ReplayGluingRows.Block324.SharedRow\
      sc2abe0806c6e.MaskMoves.Part0000.maskMove96 v11967/EN.Certificate.ReplayGluingRows.Block\
      324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove371;v07187/EN.Certificate.ReplayGl\
      uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove97 v11972/EN.Certifi\
      cate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove371;v06\
      147/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.m\
      askMove100 v08784/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMo\
      ves.Part0002.maskMove373;v06084/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe\
      0806c6e.MaskMoves.Part0000.maskMove101 v08672/EN.Certificate.ReplayGluingRows.Block324.S\
      haredRowsc2abe0806c6e.MaskMoves.Part0002.maskMove373;v06140/EN.Certificate.ReplayGluingR\
      ows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove101 v08763/EN.Certificate\
      .ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove373;v06115/\
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskM\
      ove101 v08721/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.\
      Part0002.maskMove373;v06153/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806\
      c6e.MaskMoves.Part0000.maskMove101 v08777/EN.Certificate.ReplayGluingRows.Block324.Share\
      dRowsc2abe0806c6e.MaskMoves.Part0002.maskMove373;v08772/EN.Certificate.ReplayGluingRows.\
      Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove103 v12075/EN.Certificate.Rep\
      layGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove378;v08793/EN.C\
      ertificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove1\
      03 v12075/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part\
      0002.maskMove379;v08674/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.\
      MaskMoves.Part0000.maskMove103 v12032/EN.Certificate.ReplayGluingRows.Block324.SharedRow\
      sc2abe0806c6e.MaskMoves.Part0002.maskMove380;v08765/EN.Certificate.ReplayGluingRows.Bloc\
      k324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove103 v12064/EN.Certificate.ReplayG\
      luingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove380;v08723/EN.Certi\
      ficate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove103 v\
      12032/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002\
      .maskMove381;v08779/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mask\
      Moves.Part0000.maskMove103 v12069/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2a\
      be0806c6e.MaskMoves.Part0002.maskMove380;v01924/EN.Certificate.ReplayGluingRows.Block324\
      .SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove10;v05984/EN.Certificate.ReplayGluing\
      Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove139 v09594/EN.Certificat\
      e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove429;v01852\
      /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.mask\
      Move11;v05990/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.\
      Part0001.maskMove140 v09568/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806\
      c6e.MaskMoves.Part0003.maskMove429;v01905/EN.Certificate.ReplayGluingRows.Block324.Share\
      dRowsc2abe0806c6e.MaskMoves.Part0000.maskMove11;v05971/EN.Certificate.ReplayGluingRows.B\
      lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove140 v09601/EN.Certificate.Repl\
      ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove428;v05977/EN.Ce\
      rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove14\
      0 v09608/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
      003.maskMove429;v09533/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
      askMoves.Part0001.maskMove143 v12776/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
      c2abe0806c6e.MaskMoves.Part0003.maskMove435;v09566/EN.Certificate.ReplayGluingRows.Block\
      324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove143 v12776/EN.Certificate.ReplayGl\
      uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove434;v09572/EN.Certif\
      icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove144 v1\
      2808/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.\
      maskMove437;v09606/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
      oves.Part0001.maskMove143 v12820/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
      e0806c6e.MaskMoves.Part0003.maskMove436;v09611/EN.Certificate.ReplayGluingRows.Block324.\
      SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove144 v12808/EN.Certificate.ReplayGluing\
      Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove436;v12311/EN.Certificat\
      e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove159 v12583\
      /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.mask\
      Move449;v12294/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
      .Part0001.maskMove161 v12551/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
      6c6e.MaskMoves.Part0003.maskMove446;v12288/EN.Certificate.ReplayGluingRows.Block324.Shar\
      edRowsc2abe0806c6e.MaskMoves.Part0001.maskMove161 v12568/EN.Certificate.ReplayGluingRows\
      .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove446;v12300/EN.Certificate.Re\
      playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove161 v12530/EN.\
      Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove\
      446;v12305/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
      t0001.maskMove161 v12575/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
      .MaskMoves.Part0003.maskMove446;v12544/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
      wsc2abe0806c6e.MaskMoves.Part0001.maskMove166 v12994/EN.Certificate.ReplayGluingRows.Blo\
      ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove452;v12562/EN.Certificate.Replay\
      GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove169 v12904/EN.Cert\
      ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove452;\
      v12553/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
      1.maskMove168 v12968/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
      kMoves.Part0003.maskMove453;v12570/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
      abe0806c6e.MaskMoves.Part0001.maskMove168 v12987/EN.Certificate.ReplayGluingRows.Block32\
      4.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove453;v12532/EN.Certificate.ReplayGlui\
      ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove168 v12857/EN.Certific\
      ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove453;v125\
      76/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.ma\
      skMove169 v12943/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
      es.Part0003.maskMove453;v07237/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
      806c6e.MaskMoves.Part0001.maskMove204 v09975/EN.Certificate.ReplayGluingRows.Block324.Sh\
      aredRowsc2abe0806c6e.MaskMoves.Part0003.maskMove495;v07260/EN.Certificate.ReplayGluingRo\
      ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove206 v09940/EN.Certificate.\
      ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove495;v07278/E\
      N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMo\
      ve206 v10045/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
      art0003.maskMove495;v07266/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
      6e.MaskMoves.Part0001.maskMove207 v09898/EN.Certificate.ReplayGluingRows.Block324.Shared\
      Rowsc2abe0806c6e.MaskMoves.Part0003.maskMove495;v07283/EN.Certificate.ReplayGluingRows.B\
      lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove206 v10038/EN.Certificate.Repl\
      ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove495;v09853/EN.Ce\
      rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove20\
      9 v13085/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
      003.maskMove501;v10007/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
      askMoves.Part0001.maskMove209 v13085/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
      c2abe0806c6e.MaskMoves.Part0003.maskMove500;v09944/EN.Certificate.ReplayGluingRows.Block\
      324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove209 v13117/EN.Certificate.ReplayGl\
      uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove503;v10049/EN.Certif\
      icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove209 v1\
      3129/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.\
      maskMove502;v09902/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
      oves.Part0001.maskMove209 v13049/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
      e0806c6e.MaskMoves.Part0003.maskMove502;v10042/EN.Certificate.ReplayGluingRows.Block324.\
      SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove209 v13117/EN.Certificate.ReplayGluing\
      Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove502;v12370/EN.Certificat\
      e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove220 v12729\
      /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.mask\
      Move515;v12396/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
      .Part0001.maskMove222 v12704/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
      6c6e.MaskMoves.Part0004.maskMove515;v12435/EN.Certificate.ReplayGluingRows.Block324.Shar\
      edRowsc2abe0806c6e.MaskMoves.Part0001.maskMove222 v12737/EN.Certificate.ReplayGluingRows\
      .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove514;v12429/EN.Certificate.Re\
      playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove222 v12623/EN.\
      Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove\
      514;v12402/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
      t0001.maskMove223 v12666/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
      .MaskMoves.Part0004.maskMove514;v12441/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
      wsc2abe0806c6e.MaskMoves.Part0001.maskMove222 v12719/EN.Certificate.ReplayGluingRows.Blo\
      ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove514;v12644/EN.Certificate.Replay\
      GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove225 v13353/EN.Cert\
      ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove518;\
      v12692/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
      1.maskMove226 v13263/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
      kMoves.Part0004.maskMove518;v12708/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
      abe0806c6e.MaskMoves.Part0001.maskMove225 v13327/EN.Certificate.ReplayGluingRows.Block32\
      4.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove519;v12738/EN.Certificate.ReplayGlui\
      ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove226 v13346/EN.Certific\
      ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove519;v126\
      24/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.ma\
      skMove226 v13172/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
      es.Part0004.maskMove519;v12667/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
      806c6e.MaskMoves.Part0001.maskMove226 v13216/EN.Certificate.ReplayGluingRows.Block324.Sh\
      aredRowsc2abe0806c6e.MaskMoves.Part0004.maskMove519;v12720/EN.Certificate.ReplayGluingRo\
      ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove226 v13302/EN.Certificate.\
      ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove519;v01923/E\
      N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMo\
      ve10;v01851/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Pa\
      rt0000.maskMove11;v01904/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
      .MaskMoves.Part0000.maskMove11"

/-- The block column at an offset from column 000 in row 032. -/
noncomputable def Row032From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 032 from column 000. -/
abbrev Row032From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 32) (Row032From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row032From000Witnesses[j.val]?.getD []) (Row032From000[j.val]?.getD ([], [])).1 = true

theorem Row032From000Slice0Cell0 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (0 : Fin ((63 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template143
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice0Cell1 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (0 : Fin ((63 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template143
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice0Cell2 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (0 : Fin ((63 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template144
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice0Cell3 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (0 : Fin ((63 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template144
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice0Cell4 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (0 : Fin ((63 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template144
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice0Cell5 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (0 : Fin ((63 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template144
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice0Cell6 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (0 : Fin ((63 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template144
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice0Cell7 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (0 : Fin ((63 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template145
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice0Cell8 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (0 : Fin ((63 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template145
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice0Cell9 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (0 : Fin ((63 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template145
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice0Cell10 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (0 : Fin ((63 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template145
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice0Cell11 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (0 : Fin ((63 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template145
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice0Cell12 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (0 : Fin ((63 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template145
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice0Cell13 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (0 : Fin ((63 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template146
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice0Cell14 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (0 : Fin ((63 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template147
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice0Cell15 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (0 : Fin ((63 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template146
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice0 : ∀ j : Fin (indexSliceWidth 63 (0 : Fin ((63 + 15) / 16))),
    Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice (0 : Fin ((63 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row032From000Slice0Cell0
  · exact Row032From000Slice0Cell1
  · exact Row032From000Slice0Cell2
  · exact Row032From000Slice0Cell3
  · exact Row032From000Slice0Cell4
  · exact Row032From000Slice0Cell5
  · exact Row032From000Slice0Cell6
  · exact Row032From000Slice0Cell7
  · exact Row032From000Slice0Cell8
  · exact Row032From000Slice0Cell9
  · exact Row032From000Slice0Cell10
  · exact Row032From000Slice0Cell11
  · exact Row032From000Slice0Cell12
  · exact Row032From000Slice0Cell13
  · exact Row032From000Slice0Cell14
  · exact Row032From000Slice0Cell15

theorem Row032From000Slice1Cell0 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (1 : Fin ((63 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template147
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice1Cell1 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (1 : Fin ((63 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template146
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice1Cell2 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (1 : Fin ((63 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template147
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice1Cell3 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (1 : Fin ((63 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template147
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice1Cell4 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (1 : Fin ((63 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template148
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice1Cell5 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (1 : Fin ((63 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template148
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice1Cell6 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (1 : Fin ((63 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template148
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice1Cell7 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (1 : Fin ((63 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template148
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice1Cell8 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (1 : Fin ((63 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template148
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice1Cell9 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (1 : Fin ((63 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template149
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice1Cell10 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (1 : Fin ((63 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template149
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice1Cell11 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (1 : Fin ((63 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template149
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice1Cell12 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (1 : Fin ((63 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template149
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice1Cell13 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (1 : Fin ((63 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template149
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice1Cell14 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (1 : Fin ((63 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template150
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice1Cell15 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (1 : Fin ((63 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template150
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice1 : ∀ j : Fin (indexSliceWidth 63 (1 : Fin ((63 + 15) / 16))),
    Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice (1 : Fin ((63 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row032From000Slice1Cell0
  · exact Row032From000Slice1Cell1
  · exact Row032From000Slice1Cell2
  · exact Row032From000Slice1Cell3
  · exact Row032From000Slice1Cell4
  · exact Row032From000Slice1Cell5
  · exact Row032From000Slice1Cell6
  · exact Row032From000Slice1Cell7
  · exact Row032From000Slice1Cell8
  · exact Row032From000Slice1Cell9
  · exact Row032From000Slice1Cell10
  · exact Row032From000Slice1Cell11
  · exact Row032From000Slice1Cell12
  · exact Row032From000Slice1Cell13
  · exact Row032From000Slice1Cell14
  · exact Row032From000Slice1Cell15

theorem Row032From000Slice2Cell0 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (2 : Fin ((63 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template150
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice2Cell1 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (2 : Fin ((63 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template150
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice2Cell2 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (2 : Fin ((63 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template150
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice2Cell3 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (2 : Fin ((63 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template150
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice2Cell4 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (2 : Fin ((63 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template151
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice2Cell5 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (2 : Fin ((63 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template151
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice2Cell6 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (2 : Fin ((63 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template151
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice2Cell7 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (2 : Fin ((63 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template151
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice2Cell8 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (2 : Fin ((63 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template151
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice2Cell9 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (2 : Fin ((63 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template152
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice2Cell10 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (2 : Fin ((63 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template152
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice2Cell11 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (2 : Fin ((63 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template152
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice2Cell12 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (2 : Fin ((63 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template152
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice2Cell13 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (2 : Fin ((63 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template152
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice2Cell14 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (2 : Fin ((63 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template152
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice2Cell15 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (2 : Fin ((63 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template153
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice2 : ∀ j : Fin (indexSliceWidth 63 (2 : Fin ((63 + 15) / 16))),
    Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice (2 : Fin ((63 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row032From000Slice2Cell0
  · exact Row032From000Slice2Cell1
  · exact Row032From000Slice2Cell2
  · exact Row032From000Slice2Cell3
  · exact Row032From000Slice2Cell4
  · exact Row032From000Slice2Cell5
  · exact Row032From000Slice2Cell6
  · exact Row032From000Slice2Cell7
  · exact Row032From000Slice2Cell8
  · exact Row032From000Slice2Cell9
  · exact Row032From000Slice2Cell10
  · exact Row032From000Slice2Cell11
  · exact Row032From000Slice2Cell12
  · exact Row032From000Slice2Cell13
  · exact Row032From000Slice2Cell14
  · exact Row032From000Slice2Cell15

theorem Row032From000Slice3Cell0 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (3 : Fin ((63 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template153
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice3Cell1 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (3 : Fin ((63 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template153
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice3Cell2 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (3 : Fin ((63 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template153
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice3Cell3 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (3 : Fin ((63 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template153
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice3Cell4 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (3 : Fin ((63 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template153
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice3Cell5 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (3 : Fin ((63 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template154
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice3Cell6 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (3 : Fin ((63 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template154
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice3Cell7 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (3 : Fin ((63 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template154
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice3Cell8 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (3 : Fin ((63 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template154
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice3Cell9 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (3 : Fin ((63 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template154
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice3Cell10 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (3 : Fin ((63 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template154
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice3Cell11 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (3 : Fin ((63 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template154
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice3Cell12 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (3 : Fin ((63 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template155
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice3Cell13 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (3 : Fin ((63 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template155
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice3Cell14 : Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice
    (3 : Fin ((63 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 32) (Row032From000Column (indexAfter
    (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark32
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template155
      (Row032From000Witnesses[(indexAfter (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row032From000[(indexAfter (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row032From000Slice3 : ∀ j : Fin (indexSliceWidth 63 (3 : Fin ((63 + 15) / 16))),
    Row032From000Claim (indexAfter (n := 95) 32 (indexFromSlice (3 : Fin ((63 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row032From000Slice3Cell0
  · exact Row032From000Slice3Cell1
  · exact Row032From000Slice3Cell2
  · exact Row032From000Slice3Cell3
  · exact Row032From000Slice3Cell4
  · exact Row032From000Slice3Cell5
  · exact Row032From000Slice3Cell6
  · exact Row032From000Slice3Cell7
  · exact Row032From000Slice3Cell8
  · exact Row032From000Slice3Cell9
  · exact Row032From000Slice3Cell10
  · exact Row032From000Slice3Cell11
  · exact Row032From000Slice3Cell12
  · exact Row032From000Slice3Cell13
  · exact Row032From000Slice3Cell14

theorem Row032From000Tail : ∀ j : Fin 63, Row032From000Claim (indexAfter (n := 95) 32 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row032From000Slice0
  · exact Row032From000Slice1
  · exact Row032From000Slice2
  · exact Row032From000Slice3

theorem Row032From000Check : ∀ j : Fin 95, 32 ≤ j.val + 0 → Row032From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 32) Row032From000Tail j hupper


theorem Row032From000OK (j : Fin 95) (hupper : 32 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 32).val] = some F ∧
      decodeFlag root block.flags[(Row032From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row032From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row032From000Check j hupper)



/-- The pattern keys and flag relabelings for row 033 starting at column 000. -/
noncomputable def Row033From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07166 v11990;v06172 v08819;v06090 v08679;v06146 v08770;v0612\
    1 v08728;v06178 v08812;v08821 v12110;v08877 v12122;v08695 v12044;v08786 v12074;v08744 v12051;v\
    08849 v12091;v01979;v06034 v09521;v01868;v06040 v09514;v01921;v05983 v09528;v06008 v09528;v095\
    25 v12755;v09559 v12787;v09546 v12761;v09598 v12775;v09591 v12768;v12299 v12529;v12293 v12522;\
    v12310 v12539;v12310 v12536;v12314 v12539;v12533 v13013;v12565 v12918;v12554 v12974;v12585 v12\
    993;v12541 v12863;v12580 v12949;v07223 v09821;v07229 v09814;v07236 v09849;v07229 v09807;v0723\
    6 v09842;v09825 v13064;v09958 v13096;v09916 v13070;v09979 v13084;v09874 v13036;v09972 v13077;v\
    12349 v12608;v12342 v12601;v12366 v12640;v12360 v12629;v12342 v12594;v12366 v12633;v12612 v133\
    72;v12699 v13277;v12683 v13333;v12733 v13352;v12635 v13178;v12662 v13222;v12726 v13308;v01978;\
    v01867;v01920"

/-- The serialization and relabeling witnesses for row 033 from column 000. -/
noncomputable def Row033From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v07166/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
      wsc2abe0806c6e.MaskMoves.Part0000.maskMove96 v11990/EN.Certificate.ReplayGluingRows.Bloc\
      k324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove371;v06172/EN.Certificate.ReplayG\
      luingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove101 v08819/EN.Certi\
      ficate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove373;v\
      06090/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000\
      .maskMove101 v08679/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mask\
      Moves.Part0002.maskMove373;v06146/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2a\
      be0806c6e.MaskMoves.Part0000.maskMove101 v08770/EN.Certificate.ReplayGluingRows.Block324\
      .SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove373;v06121/EN.Certificate.ReplayGluin\
      gRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove101 v08728/EN.Certifica\
      te.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove373;v0617\
      8/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.mas\
      kMove101 v08812/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMove\
      s.Part0002.maskMove373;v08821/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe08\
      06c6e.MaskMoves.Part0000.maskMove103 v12110/EN.Certificate.ReplayGluingRows.Block324.Sha\
      redRowsc2abe0806c6e.MaskMoves.Part0002.maskMove380;v08877/EN.Certificate.ReplayGluingRow\
      s.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove103 v12122/EN.Certificate.R\
      eplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove380;v08695/EN\
      .Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMov\
      e103 v12044/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Pa\
      rt0002.maskMove380;v08786/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6\
      e.MaskMoves.Part0000.maskMove103 v12074/EN.Certificate.ReplayGluingRows.Block324.SharedR\
      owsc2abe0806c6e.MaskMoves.Part0002.maskMove380;v08744/EN.Certificate.ReplayGluingRows.Bl\
      ock324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove103 v12051/EN.Certificate.Repla\
      yGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove381;v08849/EN.Cer\
      tificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove10\
      3 v12091/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
      002.maskMove380;v01979/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
      askMoves.Part0000.maskMove11;v06034/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc\
      2abe0806c6e.MaskMoves.Part0001.maskMove140 v09521/EN.Certificate.ReplayGluingRows.Block3\
      24.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove429;v01868/EN.Certificate.ReplayGlu\
      ingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove11;v06040/EN.Certific\
      ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove140 v095\
      14/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.ma\
      skMove429;v01921/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
      es.Part0000.maskMove11;v05983/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe08\
      06c6e.MaskMoves.Part0001.maskMove140 v09528/EN.Certificate.ReplayGluingRows.Block324.Sha\
      redRowsc2abe0806c6e.MaskMoves.Part0003.maskMove428;v06008/EN.Certificate.ReplayGluingRow\
      s.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove140 v09528/EN.Certificate.R\
      eplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove429;v09525/EN\
      .Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMov\
      e144 v12755/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Pa\
      rt0003.maskMove437;v09559/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6\
      e.MaskMoves.Part0001.maskMove143 v12787/EN.Certificate.ReplayGluingRows.Block324.SharedR\
      owsc2abe0806c6e.MaskMoves.Part0003.maskMove437;v09546/EN.Certificate.ReplayGluingRows.Bl\
      ock324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove144 v12761/EN.Certificate.Repla\
      yGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove437;v09598/EN.Cer\
      tificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove14\
      4 v12775/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
      003.maskMove437;v09591/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
      askMoves.Part0001.maskMove144 v12768/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
      c2abe0806c6e.MaskMoves.Part0003.maskMove437;v12299/EN.Certificate.ReplayGluingRows.Block\
      324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove163 v12529/EN.Certificate.ReplayGl\
      uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove449;v12293/EN.Certif\
      icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove163 v1\
      2522/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.\
      maskMove449;v12310/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
      oves.Part0001.maskMove163 v12539/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
      e0806c6e.MaskMoves.Part0003.maskMove448;v12310/EN.Certificate.ReplayGluingRows.Block324.\
      SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove164 v12536/EN.Certificate.ReplayGluing\
      Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove448;v12314/EN.Certificat\
      e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove163 v12539\
      /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.mask\
      Move449;v12533/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
      .Part0001.maskMove167 v13013/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
      6c6e.MaskMoves.Part0003.maskMove453;v12565/EN.Certificate.ReplayGluingRows.Block324.Shar\
      edRowsc2abe0806c6e.MaskMoves.Part0001.maskMove166 v12918/EN.Certificate.ReplayGluingRows\
      .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove452;v12554/EN.Certificate.Re\
      playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove167 v12974/EN.\
      Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove\
      453;v12585/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
      t0001.maskMove168 v12993/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
      .MaskMoves.Part0003.maskMove453;v12541/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
      wsc2abe0806c6e.MaskMoves.Part0001.maskMove169 v12863/EN.Certificate.ReplayGluingRows.Blo\
      ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove453;v12580/EN.Certificate.Replay\
      GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove169 v12949/EN.Cert\
      ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove453;\
      v07223/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
      1.maskMove206 v09821/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
      kMoves.Part0003.maskMove495;v07229/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
      abe0806c6e.MaskMoves.Part0001.maskMove206 v09814/EN.Certificate.ReplayGluingRows.Block32\
      4.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove495;v07236/EN.Certificate.ReplayGlui\
      ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove206 v09849/EN.Certific\
      ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove495;v072\
      29/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.ma\
      skMove207 v09807/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
      es.Part0003.maskMove495;v07236/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
      806c6e.MaskMoves.Part0001.maskMove207 v09842/EN.Certificate.ReplayGluingRows.Block324.Sh\
      aredRowsc2abe0806c6e.MaskMoves.Part0003.maskMove495;v09825/EN.Certificate.ReplayGluingRo\
      ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove209 v13064/EN.Certificate.\
      ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove503;v09958/E\
      N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMo\
      ve209 v13096/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
      art0003.maskMove503;v09916/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
      6e.MaskMoves.Part0001.maskMove209 v13070/EN.Certificate.ReplayGluingRows.Block324.Shared\
      Rowsc2abe0806c6e.MaskMoves.Part0003.maskMove503;v09979/EN.Certificate.ReplayGluingRows.B\
      lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove209 v13084/EN.Certificate.Repl\
      ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove503;v09874/EN.Ce\
      rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove20\
      9 v13036/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
      003.maskMove503;v09972/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
      askMoves.Part0001.maskMove209 v13077/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
      c2abe0806c6e.MaskMoves.Part0003.maskMove503;v12349/EN.Certificate.ReplayGluingRows.Block\
      324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove222 v12608/EN.Certificate.ReplayGl\
      uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove515;v12342/EN.Certif\
      icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove222 v1\
      2601/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.\
      maskMove515;v12366/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
      oves.Part0001.maskMove222 v12640/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
      e0806c6e.MaskMoves.Part0004.maskMove515;v12360/EN.Certificate.ReplayGluingRows.Block324.\
      SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove222 v12629/EN.Certificate.ReplayGluing\
      Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove515;v12342/EN.Certificat\
      e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove223 v12594\
      /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.mask\
      Move515;v12366/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
      .Part0001.maskMove223 v12633/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
      6c6e.MaskMoves.Part0004.maskMove515;v12612/EN.Certificate.ReplayGluingRows.Block324.Shar\
      edRowsc2abe0806c6e.MaskMoves.Part0001.maskMove225 v13372/EN.Certificate.ReplayGluingRows\
      .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove519;v12699/EN.Certificate.Re\
      playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove226 v13277/EN.\
      Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove\
      518;v12683/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
      t0001.maskMove225 v13333/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
      .MaskMoves.Part0004.maskMove519;v12733/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
      wsc2abe0806c6e.MaskMoves.Part0001.maskMove225 v13352/EN.Certificate.ReplayGluingRows.Blo\
      ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove519;v12635/EN.Certificate.Replay\
      GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove226 v13178/EN.Cert\
      ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove519;\
      v12662/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
      1.maskMove225 v13222/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
      kMoves.Part0004.maskMove519;v12726/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
      abe0806c6e.MaskMoves.Part0001.maskMove226 v13308/EN.Certificate.ReplayGluingRows.Block32\
      4.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove519;v01978/EN.Certificate.ReplayGlui\
      ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove11;v01867/EN.Certifica\
      te.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove11;v01920\
      /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.mask\
      Move11"

/-- The block column at an offset from column 000 in row 033. -/
noncomputable def Row033From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 033 from column 000. -/
abbrev Row033From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 33) (Row033From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row033From000Witnesses[j.val]?.getD []) (Row033From000[j.val]?.getD ([], [])).1 = true

theorem Row033From000Slice0Cell0 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (0 : Fin ((62 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template143
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice0Cell1 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (0 : Fin ((62 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template144
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice0Cell2 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (0 : Fin ((62 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template144
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice0Cell3 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (0 : Fin ((62 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template144
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice0Cell4 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (0 : Fin ((62 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template144
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice0Cell5 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (0 : Fin ((62 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template144
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice0Cell6 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (0 : Fin ((62 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template145
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice0Cell7 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (0 : Fin ((62 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template145
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice0Cell8 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (0 : Fin ((62 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template145
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice0Cell9 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (0 : Fin ((62 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template145
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice0Cell10 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (0 : Fin ((62 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template145
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice0Cell11 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (0 : Fin ((62 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template145
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice0Cell12 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (0 : Fin ((62 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template146
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice0Cell13 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (0 : Fin ((62 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template147
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice0Cell14 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (0 : Fin ((62 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template146
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice0Cell15 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (0 : Fin ((62 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template147
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice0 : ∀ j : Fin (indexSliceWidth 62 (0 : Fin ((62 + 15) / 16))),
    Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice (0 : Fin ((62 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row033From000Slice0Cell0
  · exact Row033From000Slice0Cell1
  · exact Row033From000Slice0Cell2
  · exact Row033From000Slice0Cell3
  · exact Row033From000Slice0Cell4
  · exact Row033From000Slice0Cell5
  · exact Row033From000Slice0Cell6
  · exact Row033From000Slice0Cell7
  · exact Row033From000Slice0Cell8
  · exact Row033From000Slice0Cell9
  · exact Row033From000Slice0Cell10
  · exact Row033From000Slice0Cell11
  · exact Row033From000Slice0Cell12
  · exact Row033From000Slice0Cell13
  · exact Row033From000Slice0Cell14
  · exact Row033From000Slice0Cell15

theorem Row033From000Slice1Cell0 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (1 : Fin ((62 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template146
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice1Cell1 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (1 : Fin ((62 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template147
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice1Cell2 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (1 : Fin ((62 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template147
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice1Cell3 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (1 : Fin ((62 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template148
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice1Cell4 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (1 : Fin ((62 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template148
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice1Cell5 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (1 : Fin ((62 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template148
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice1Cell6 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (1 : Fin ((62 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template148
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice1Cell7 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (1 : Fin ((62 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template148
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice1Cell8 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (1 : Fin ((62 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template149
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice1Cell9 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (1 : Fin ((62 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template149
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice1Cell10 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (1 : Fin ((62 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template149
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice1Cell11 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (1 : Fin ((62 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template149
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice1Cell12 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (1 : Fin ((62 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template149
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice1Cell13 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (1 : Fin ((62 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template150
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice1Cell14 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (1 : Fin ((62 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template150
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice1Cell15 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (1 : Fin ((62 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template150
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice1 : ∀ j : Fin (indexSliceWidth 62 (1 : Fin ((62 + 15) / 16))),
    Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice (1 : Fin ((62 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row033From000Slice1Cell0
  · exact Row033From000Slice1Cell1
  · exact Row033From000Slice1Cell2
  · exact Row033From000Slice1Cell3
  · exact Row033From000Slice1Cell4
  · exact Row033From000Slice1Cell5
  · exact Row033From000Slice1Cell6
  · exact Row033From000Slice1Cell7
  · exact Row033From000Slice1Cell8
  · exact Row033From000Slice1Cell9
  · exact Row033From000Slice1Cell10
  · exact Row033From000Slice1Cell11
  · exact Row033From000Slice1Cell12
  · exact Row033From000Slice1Cell13
  · exact Row033From000Slice1Cell14
  · exact Row033From000Slice1Cell15

theorem Row033From000Slice2Cell0 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (2 : Fin ((62 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template150
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice2Cell1 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (2 : Fin ((62 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template150
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice2Cell2 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (2 : Fin ((62 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template150
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice2Cell3 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (2 : Fin ((62 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template151
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice2Cell4 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (2 : Fin ((62 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template151
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice2Cell5 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (2 : Fin ((62 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template151
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice2Cell6 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (2 : Fin ((62 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template151
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice2Cell7 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (2 : Fin ((62 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template151
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice2Cell8 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (2 : Fin ((62 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template152
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice2Cell9 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (2 : Fin ((62 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template152
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice2Cell10 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (2 : Fin ((62 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template152
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice2Cell11 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (2 : Fin ((62 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template152
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice2Cell12 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (2 : Fin ((62 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template152
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice2Cell13 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (2 : Fin ((62 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template152
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice2Cell14 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (2 : Fin ((62 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template153
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice2Cell15 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (2 : Fin ((62 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template153
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice2 : ∀ j : Fin (indexSliceWidth 62 (2 : Fin ((62 + 15) / 16))),
    Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice (2 : Fin ((62 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row033From000Slice2Cell0
  · exact Row033From000Slice2Cell1
  · exact Row033From000Slice2Cell2
  · exact Row033From000Slice2Cell3
  · exact Row033From000Slice2Cell4
  · exact Row033From000Slice2Cell5
  · exact Row033From000Slice2Cell6
  · exact Row033From000Slice2Cell7
  · exact Row033From000Slice2Cell8
  · exact Row033From000Slice2Cell9
  · exact Row033From000Slice2Cell10
  · exact Row033From000Slice2Cell11
  · exact Row033From000Slice2Cell12
  · exact Row033From000Slice2Cell13
  · exact Row033From000Slice2Cell14
  · exact Row033From000Slice2Cell15

theorem Row033From000Slice3Cell0 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (3 : Fin ((62 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template153
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice3Cell1 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (3 : Fin ((62 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template153
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice3Cell2 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (3 : Fin ((62 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template153
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice3Cell3 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (3 : Fin ((62 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template153
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice3Cell4 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (3 : Fin ((62 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template154
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice3Cell5 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (3 : Fin ((62 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template154
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice3Cell6 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (3 : Fin ((62 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template154
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice3Cell7 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (3 : Fin ((62 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template154
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice3Cell8 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (3 : Fin ((62 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template154
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice3Cell9 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (3 : Fin ((62 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template154
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice3Cell10 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (3 : Fin ((62 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template154
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice3Cell11 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (3 : Fin ((62 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template155
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice3Cell12 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (3 : Fin ((62 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template155
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice3Cell13 : Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice
    (3 : Fin ((62 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 33) (Row033From000Column (indexAfter
    (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark33
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template155
      (Row033From000Witnesses[(indexAfter (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row033From000[(indexAfter (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row033From000Slice3 : ∀ j : Fin (indexSliceWidth 62 (3 : Fin ((62 + 15) / 16))),
    Row033From000Claim (indexAfter (n := 95) 33 (indexFromSlice (3 : Fin ((62 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row033From000Slice3Cell0
  · exact Row033From000Slice3Cell1
  · exact Row033From000Slice3Cell2
  · exact Row033From000Slice3Cell3
  · exact Row033From000Slice3Cell4
  · exact Row033From000Slice3Cell5
  · exact Row033From000Slice3Cell6
  · exact Row033From000Slice3Cell7
  · exact Row033From000Slice3Cell8
  · exact Row033From000Slice3Cell9
  · exact Row033From000Slice3Cell10
  · exact Row033From000Slice3Cell11
  · exact Row033From000Slice3Cell12
  · exact Row033From000Slice3Cell13

theorem Row033From000Tail : ∀ j : Fin 62, Row033From000Claim (indexAfter (n := 95) 33 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row033From000Slice0
  · exact Row033From000Slice1
  · exact Row033From000Slice2
  · exact Row033From000Slice3

theorem Row033From000Check : ∀ j : Fin 95, 33 ≤ j.val + 0 → Row033From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 33) Row033From000Tail j hupper


theorem Row033From000OK (j : Fin 95) (hupper : 33 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 33).val] = some F ∧
      decodeFlag root block.flags[(Row033From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row033From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row033From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows032From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 034 starting at column 000. -/
noncomputable def Row034From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04309 v05949;v04267 v05896;v04315 v05955;v04303 v05936\
      \x3bv04286 v05919;v06616 v09077;v06630 v09084;v06441 v08951;v06567 v09023;v06490 v08965;\
      v06595 v09043;v01242;v05144 v08275;v01145;v05081 v08240;v01262;v05151 v08285;v05158 v082\
      92;v09536 v10400;v09569 v10349;v09515 v10367;v09550 v10407;v09562 v10334;v06138 v08762;v\
      06082 v08671;v06144 v08783;v06144 v08769;v06157 v08797;v09709 v10721;v09722 v10574;v0964\
      1 v10651;v09681 v10700;v09655 v10469;v09728 v10616;v05617 v08419;v05512 v08358;v05624 v0\
      8432;v05554 v08358;v05638 v08432;v09668 v10685;v09701 v10601;v09626 v10636;v09680 v10699\
      \x3bv09632 v10454;v09694 v10559;v06551 v09003;v06425 v08929;v06565 v09022;v06558 v09009;\
      v06474 v08929;v06579 v09022;v10249 v10918;v10273 v10867;v10228 v10885;v10261 v10925;v102\
      43 v10789;v10234 v10774;v10265 v10852;v01239;v01142;v01260"

/-- The serialization and relabeling witnesses for row 034 from column 000. -/
noncomputable def Row034From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04309/EN.Certificate.ReplayGluingRows.Block324.SharedR\
      owsc2abe0806c6e.MaskMoves.Part0000.maskMove106 v05949/EN.Certificate.ReplayGluingRows.Bl\
      ock324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove384;v04267/EN.Certificate.Repla\
      yGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove106 v05896/EN.Cer\
      tificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove384\
      \x3bv04315/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
      t0000.maskMove106 v05955/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
      .MaskMoves.Part0003.maskMove384;v04303/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
      wsc2abe0806c6e.MaskMoves.Part0000.maskMove105 v05936/EN.Certificate.ReplayGluingRows.Blo\
      ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove383;v04286/EN.Certificate.Replay\
      GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove107 v05919/EN.Cert\
      ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove385;\
      v06616/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
      0.maskMove108 v09077/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
      kMoves.Part0003.maskMove386;v06630/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
      abe0806c6e.MaskMoves.Part0000.maskMove108 v09084/EN.Certificate.ReplayGluingRows.Block32\
      4.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove386;v06441/EN.Certificate.ReplayGlui\
      ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove108 v08951/EN.Certific\
      ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove386;v065\
      67/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.ma\
      skMove108 v09023/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
      es.Part0003.maskMove386;v06490/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
      806c6e.MaskMoves.Part0000.maskMove108 v08965/EN.Certificate.ReplayGluingRows.Block324.Sh\
      aredRowsc2abe0806c6e.MaskMoves.Part0003.maskMove387;v06595/EN.Certificate.ReplayGluingRo\
      ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove108 v09043/EN.Certificate.\
      ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove386;v01242/E\
      N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMo\
      ve13;v05144/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Pa\
      rt0001.maskMove145 v08275/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6\
      e.MaskMoves.Part0003.maskMove438;v01145/EN.Certificate.ReplayGluingRows.Block324.SharedR\
      owsc2abe0806c6e.MaskMoves.Part0000.maskMove13;v05081/EN.Certificate.ReplayGluingRows.Blo\
      ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove145 v08240/EN.Certificate.Replay\
      GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove438;v01262/EN.Cert\
      ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove13;v\
      05151/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001\
      .maskMove145 v08285/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mask\
      Moves.Part0003.maskMove438;v05158/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2a\
      be0806c6e.MaskMoves.Part0001.maskMove145 v08292/EN.Certificate.ReplayGluingRows.Block324\
      .SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove438;v09536/EN.Certificate.ReplayGluin\
      gRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove149 v10400/EN.Certifica\
      te.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove442;v0956\
      9/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.mas\
      kMove149 v10349/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMove\
      s.Part0003.maskMove441;v09515/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe08\
      06c6e.MaskMoves.Part0001.maskMove149 v10367/EN.Certificate.ReplayGluingRows.Block324.Sha\
      redRowsc2abe0806c6e.MaskMoves.Part0003.maskMove442;v09550/EN.Certificate.ReplayGluingRow\
      s.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove149 v10407/EN.Certificate.R\
      eplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove442;v09562/EN\
      .Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMov\
      e149 v10334/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Pa\
      rt0003.maskMove442;v06138/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6\
      e.MaskMoves.Part0001.maskMove170 v08762/EN.Certificate.ReplayGluingRows.Block324.SharedR\
      owsc2abe0806c6e.MaskMoves.Part0003.maskMove454;v06082/EN.Certificate.ReplayGluingRows.Bl\
      ock324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove170 v08671/EN.Certificate.Repla\
      yGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove454;v06144/EN.Cer\
      tificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove17\
      0 v08783/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
      003.maskMove454;v06144/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
      askMoves.Part0001.maskMove171 v08769/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
      c2abe0806c6e.MaskMoves.Part0003.maskMove454;v06157/EN.Certificate.ReplayGluingRows.Block\
      324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove170 v08797/EN.Certificate.ReplayGl\
      uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove454;v09709/EN.Certif\
      icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove176 v1\
      0721/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.\
      maskMove457;v09722/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
      oves.Part0001.maskMove176 v10574/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
      e0806c6e.MaskMoves.Part0003.maskMove457;v09641/EN.Certificate.ReplayGluingRows.Block324.\
      SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove176 v10651/EN.Certificate.ReplayGluing\
      Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove457;v09681/EN.Certificat\
      e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove176 v10700\
      /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.mask\
      Move457;v09655/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
      .Part0001.maskMove177 v10469/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
      6c6e.MaskMoves.Part0003.maskMove457;v09728/EN.Certificate.ReplayGluingRows.Block324.Shar\
      edRowsc2abe0806c6e.MaskMoves.Part0001.maskMove176 v10616/EN.Certificate.ReplayGluingRows\
      .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove457;v05617/EN.Certificate.Re\
      playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove210 v08419/EN.\
      Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove\
      504;v05512/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
      t0001.maskMove210 v08358/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
      .MaskMoves.Part0003.maskMove504;v05624/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
      wsc2abe0806c6e.MaskMoves.Part0001.maskMove210 v08432/EN.Certificate.ReplayGluingRows.Blo\
      ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove504;v05554/EN.Certificate.Replay\
      GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove210 v08358/EN.Cert\
      ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove505;\
      v05638/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
      1.maskMove210 v08432/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
      kMoves.Part0003.maskMove505;v09668/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
      abe0806c6e.MaskMoves.Part0001.maskMove212 v10685/EN.Certificate.ReplayGluingRows.Block32\
      4.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove510;v09701/EN.Certificate.ReplayGlui\
      ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove212 v10601/EN.Certific\
      ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove510;v096\
      26/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.ma\
      skMove212 v10636/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
      es.Part0003.maskMove510;v09680/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
      806c6e.MaskMoves.Part0001.maskMove212 v10699/EN.Certificate.ReplayGluingRows.Block324.Sh\
      aredRowsc2abe0806c6e.MaskMoves.Part0003.maskMove510;v09632/EN.Certificate.ReplayGluingRo\
      ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove213 v10454/EN.Certificate.\
      ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove510;v09694/E\
      N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMo\
      ve212 v10559/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
      art0003.maskMove510;v06551/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
      6e.MaskMoves.Part0001.maskMove227 v09003/EN.Certificate.ReplayGluingRows.Block324.Shared\
      Rowsc2abe0806c6e.MaskMoves.Part0004.maskMove520;v06425/EN.Certificate.ReplayGluingRows.B\
      lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove227 v08929/EN.Certificate.Repl\
      ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove520;v06565/EN.Ce\
      rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove22\
      7 v09022/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
      004.maskMove520;v06558/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
      askMoves.Part0001.maskMove227 v09009/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
      c2abe0806c6e.MaskMoves.Part0004.maskMove520;v06474/EN.Certificate.ReplayGluingRows.Block\
      324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove227 v08929/EN.Certificate.ReplayGl\
      uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove521;v06579/EN.Certif\
      icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove227 v0\
      9022/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.\
      maskMove521;v10249/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
      oves.Part0001.maskMove232 v10918/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
      e0806c6e.MaskMoves.Part0004.maskMove531;v10273/EN.Certificate.ReplayGluingRows.Block324.\
      SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove232 v10867/EN.Certificate.ReplayGluing\
      Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove530;v10228/EN.Certificat\
      e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove232 v10885\
      /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.mask\
      Move531;v10261/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
      .Part0001.maskMove232 v10925/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
      6c6e.MaskMoves.Part0004.maskMove531;v10243/EN.Certificate.ReplayGluingRows.Block324.Shar\
      edRowsc2abe0806c6e.MaskMoves.Part0001.maskMove231 v10789/EN.Certificate.ReplayGluingRows\
      .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove530;v10234/EN.Certificate.Re\
      playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove234 v10774/EN.\
      Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove\
      531;v10265/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
      t0001.maskMove235 v10852/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
      .MaskMoves.Part0004.maskMove531;v01239/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
      wsc2abe0806c6e.MaskMoves.Part0000.maskMove13;v01142/EN.Certificate.ReplayGluingRows.Bloc\
      k324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove13;v01260/EN.Certificate.ReplayGl\
      uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove13"

/-- The block column at an offset from column 000 in row 034. -/
noncomputable def Row034From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 034 from column 000. -/
abbrev Row034From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 34) (Row034From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row034From000Witnesses[j.val]?.getD []) (Row034From000[j.val]?.getD ([], [])).1 = true

theorem Row034From000Slice0Cell0 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (0 : Fin ((61 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template156
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice0Cell1 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (0 : Fin ((61 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template156
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice0Cell2 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (0 : Fin ((61 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template156
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice0Cell3 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (0 : Fin ((61 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template156
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice0Cell4 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (0 : Fin ((61 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template156
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice0Cell5 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (0 : Fin ((61 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template157
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice0Cell6 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (0 : Fin ((61 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template157
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice0Cell7 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (0 : Fin ((61 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template157
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice0Cell8 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (0 : Fin ((61 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template157
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice0Cell9 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (0 : Fin ((61 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template157
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice0Cell10 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (0 : Fin ((61 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template157
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice0Cell11 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (0 : Fin ((61 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template158
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice0Cell12 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (0 : Fin ((61 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template159
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice0Cell13 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (0 : Fin ((61 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template158
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice0Cell14 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (0 : Fin ((61 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template159
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice0Cell15 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (0 : Fin ((61 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template158
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice0 : ∀ j : Fin (indexSliceWidth 61 (0 : Fin ((61 + 15) / 16))),
    Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice (0 : Fin ((61 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row034From000Slice0Cell0
  · exact Row034From000Slice0Cell1
  · exact Row034From000Slice0Cell2
  · exact Row034From000Slice0Cell3
  · exact Row034From000Slice0Cell4
  · exact Row034From000Slice0Cell5
  · exact Row034From000Slice0Cell6
  · exact Row034From000Slice0Cell7
  · exact Row034From000Slice0Cell8
  · exact Row034From000Slice0Cell9
  · exact Row034From000Slice0Cell10
  · exact Row034From000Slice0Cell11
  · exact Row034From000Slice0Cell12
  · exact Row034From000Slice0Cell13
  · exact Row034From000Slice0Cell14
  · exact Row034From000Slice0Cell15

theorem Row034From000Slice1Cell0 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (1 : Fin ((61 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template159
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice1Cell1 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (1 : Fin ((61 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template159
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice1Cell2 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (1 : Fin ((61 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template160
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice1Cell3 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (1 : Fin ((61 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template160
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice1Cell4 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (1 : Fin ((61 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template160
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice1Cell5 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (1 : Fin ((61 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template160
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice1Cell6 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (1 : Fin ((61 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template160
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice1Cell7 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (1 : Fin ((61 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template161
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice1Cell8 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (1 : Fin ((61 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template161
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice1Cell9 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (1 : Fin ((61 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template161
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice1Cell10 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (1 : Fin ((61 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template161
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice1Cell11 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (1 : Fin ((61 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template161
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice1Cell12 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (1 : Fin ((61 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template162
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice1Cell13 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (1 : Fin ((61 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template162
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice1Cell14 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (1 : Fin ((61 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template162
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice1Cell15 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (1 : Fin ((61 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template162
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice1 : ∀ j : Fin (indexSliceWidth 61 (1 : Fin ((61 + 15) / 16))),
    Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice (1 : Fin ((61 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row034From000Slice1Cell0
  · exact Row034From000Slice1Cell1
  · exact Row034From000Slice1Cell2
  · exact Row034From000Slice1Cell3
  · exact Row034From000Slice1Cell4
  · exact Row034From000Slice1Cell5
  · exact Row034From000Slice1Cell6
  · exact Row034From000Slice1Cell7
  · exact Row034From000Slice1Cell8
  · exact Row034From000Slice1Cell9
  · exact Row034From000Slice1Cell10
  · exact Row034From000Slice1Cell11
  · exact Row034From000Slice1Cell12
  · exact Row034From000Slice1Cell13
  · exact Row034From000Slice1Cell14
  · exact Row034From000Slice1Cell15

theorem Row034From000Slice2Cell0 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (2 : Fin ((61 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template162
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice2Cell1 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (2 : Fin ((61 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template162
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice2Cell2 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (2 : Fin ((61 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template163
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice2Cell3 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (2 : Fin ((61 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template163
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice2Cell4 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (2 : Fin ((61 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template163
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice2Cell5 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (2 : Fin ((61 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template163
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice2Cell6 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (2 : Fin ((61 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template163
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice2Cell7 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (2 : Fin ((61 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template164
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice2Cell8 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (2 : Fin ((61 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template164
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice2Cell9 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (2 : Fin ((61 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template164
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice2Cell10 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (2 : Fin ((61 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template164
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice2Cell11 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (2 : Fin ((61 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template164
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice2Cell12 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (2 : Fin ((61 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template164
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice2Cell13 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (2 : Fin ((61 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template165
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice2Cell14 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (2 : Fin ((61 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template165
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice2Cell15 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (2 : Fin ((61 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template165
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice2 : ∀ j : Fin (indexSliceWidth 61 (2 : Fin ((61 + 15) / 16))),
    Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice (2 : Fin ((61 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row034From000Slice2Cell0
  · exact Row034From000Slice2Cell1
  · exact Row034From000Slice2Cell2
  · exact Row034From000Slice2Cell3
  · exact Row034From000Slice2Cell4
  · exact Row034From000Slice2Cell5
  · exact Row034From000Slice2Cell6
  · exact Row034From000Slice2Cell7
  · exact Row034From000Slice2Cell8
  · exact Row034From000Slice2Cell9
  · exact Row034From000Slice2Cell10
  · exact Row034From000Slice2Cell11
  · exact Row034From000Slice2Cell12
  · exact Row034From000Slice2Cell13
  · exact Row034From000Slice2Cell14
  · exact Row034From000Slice2Cell15

theorem Row034From000Slice3Cell0 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (3 : Fin ((61 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (3 : Fin ((61 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template165
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (3 : Fin ((61 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (3 : Fin ((61 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice3Cell1 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (3 : Fin ((61 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (3 : Fin ((61 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template165
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (3 : Fin ((61 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (3 : Fin ((61 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice3Cell2 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (3 : Fin ((61 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (3 : Fin ((61 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template165
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (3 : Fin ((61 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (3 : Fin ((61 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice3Cell3 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (3 : Fin ((61 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (3 : Fin ((61 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template166
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (3 : Fin ((61 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (3 : Fin ((61 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice3Cell4 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (3 : Fin ((61 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (3 : Fin ((61 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template166
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (3 : Fin ((61 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (3 : Fin ((61 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice3Cell5 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (3 : Fin ((61 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (3 : Fin ((61 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template166
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (3 : Fin ((61 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (3 : Fin ((61 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice3Cell6 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (3 : Fin ((61 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (3 : Fin ((61 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template166
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (3 : Fin ((61 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (3 : Fin ((61 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice3Cell7 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (3 : Fin ((61 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (3 : Fin ((61 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template166
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (3 : Fin ((61 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (3 : Fin ((61 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice3Cell8 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (3 : Fin ((61 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (3 : Fin ((61 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template166
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (3 : Fin ((61 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (3 : Fin ((61 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice3Cell9 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (3 : Fin ((61 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (3 : Fin ((61 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template166
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (3 : Fin ((61 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (3 : Fin ((61 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice3Cell10 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (3 : Fin ((61 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (3 : Fin ((61 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template167
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (3 : Fin ((61 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (3 : Fin ((61 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice3Cell11 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (3 : Fin ((61 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (3 : Fin ((61 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template167
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (3 : Fin ((61 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (3 : Fin ((61 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice3Cell12 : Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice
    (3 : Fin ((61 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 34) (Row034From000Column (indexAfter
    (n := 95) 34 (indexFromSlice (3 : Fin ((61 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark34
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template167
      (Row034From000Witnesses[(indexAfter (n := 95) 34 (indexFromSlice (3 : Fin ((61 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row034From000[(indexAfter (n := 95) 34 (indexFromSlice (3 : Fin ((61 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row034From000Slice3 : ∀ j : Fin (indexSliceWidth 61 (3 : Fin ((61 + 15) / 16))),
    Row034From000Claim (indexAfter (n := 95) 34 (indexFromSlice (3 : Fin ((61 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row034From000Slice3Cell0
  · exact Row034From000Slice3Cell1
  · exact Row034From000Slice3Cell2
  · exact Row034From000Slice3Cell3
  · exact Row034From000Slice3Cell4
  · exact Row034From000Slice3Cell5
  · exact Row034From000Slice3Cell6
  · exact Row034From000Slice3Cell7
  · exact Row034From000Slice3Cell8
  · exact Row034From000Slice3Cell9
  · exact Row034From000Slice3Cell10
  · exact Row034From000Slice3Cell11
  · exact Row034From000Slice3Cell12

theorem Row034From000Tail : ∀ j : Fin 61, Row034From000Claim (indexAfter (n := 95) 34 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row034From000Slice0
  · exact Row034From000Slice1
  · exact Row034From000Slice2
  · exact Row034From000Slice3

theorem Row034From000Check : ∀ j : Fin 95, 34 ≤ j.val + 0 → Row034From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 34) Row034From000Tail j hupper


theorem Row034From000OK (j : Fin 95) (hupper : 34 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 34).val] = some F ∧
      decodeFlag root block.flags[(Row034From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row034From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row034From000Check j hupper)



/-- The pattern keys and flag relabelings for row 035 starting at column 000. -/
noncomputable def Row035From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04256 v05885;v04268 v05897;v04261 v05890;v04260 v0588\
      9;v06441 v08951;v06455 v08965;v06406 v08910;v06427 v08930;v06413 v08917;v06434 v08937;v0\
      1145;v05081 v08240;v01110;v05067 v08228;v01145;v05088 v08254;v05095 v08268;v09515 v10367\
      \x3bv09530 v10321;v09510 v10355;v09516 v10368;v09529 v10320;v06082 v08671;v06070 v08657;\
      v06088 v08692;v06088 v08678;v06101 v08706;v09641 v10651;v09655 v10546;v09615 v10623;v096\
      27 v10637;v09621 v10441;v09662 v10588;v05512 v08358;v05491 v08338;v05519 v08372;v05498 v\
      08345;v05533 v08386;v09626 v10636;v09661 v10587;v09614 v10622;v09640 v10650;v09620 v1044\
      0;v09654 v10545;v06425 v08929;v06404 v08909;v06439 v08950;v06432 v08936;v06411 v08916;v0\
      6453 v08964;v10228 v10885;v10243 v10839;v10218 v10873;v10229 v10886;v10223 v10761;v1022\
      2 v10760;v10242 v10838;v01142;v01108;v01144"

/-- The serialization and relabeling witnesses for row 035 from column 000. -/
noncomputable def Row035From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04256/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc\
    2abe0806c6e.MaskMoves.Part0000.maskMove106 v05885/EN.Certificate.ReplayGluingRows.Block324.Sha\
    redRowsc2abe0806c6e.MaskMoves.Part0003.maskMove384;v04268/EN.Certificate.ReplayGluingRows.Bloc\
    k324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove104 v05897/EN.Certificate.ReplayGluingR\
    ows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove382;v04261/EN.Certificate.Repla\
    yGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove105 v05890/EN.Certifica\
    te.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove383;v04260/EN.C\
    ertificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove107 v05\
    889/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMov\
    e385;v06441/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000\
    .maskMove108 v08951/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.\
    Part0003.maskMove386;v06455/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Ma\
    skMoves.Part0000.maskMove108 v08965/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe08\
    06c6e.MaskMoves.Part0003.maskMove386;v06406/EN.Certificate.ReplayGluingRows.Block324.SharedRow\
    sc2abe0806c6e.MaskMoves.Part0000.maskMove108 v08910/EN.Certificate.ReplayGluingRows.Block324.S\
    haredRowsc2abe0806c6e.MaskMoves.Part0003.maskMove386;v06427/EN.Certificate.ReplayGluingRows.Bl\
    ock324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove108 v08930/EN.Certificate.ReplayGluin\
    gRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove386;v06413/EN.Certificate.Rep\
    layGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove108 v08917/EN.Certifi\
    cate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove386;v06434/EN\
    .Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove108 v\
    08937/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskM\
    ove386;v01145/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part00\
    00.maskMove13;v05081/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0001.maskMove145 v08240/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0003.maskMove438;v01110/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0000.maskMove13;v05067/EN.Certificate.ReplayGluingRows.Block324.SharedRow\
    sc2abe0806c6e.MaskMoves.Part0001.maskMove145 v08228/EN.Certificate.ReplayGluingRows.Block324.S\
    haredRowsc2abe0806c6e.MaskMoves.Part0003.maskMove438;v01145/EN.Certificate.ReplayGluingRows.Bl\
    ock324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove12;v05088/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove145 v08254/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove438;v05095/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove145 v08268/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove438;v0\
    9515/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMo\
    ve149 v10367/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    3.maskMove442;v09530/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0001.maskMove148 v10321/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0003.maskMove441;v09510/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0001.maskMove149 v10355/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0003.maskMove442;v09516/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove148 v10368/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove441;v09529/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove149 v10320/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove442;v06082/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove170 v08671/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove454;\
    v06070/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.mask\
    Move170 v08657/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    003.maskMove454;v06088/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0001.maskMove170 v08692/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0003.maskMove454;v06088/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0001.maskMove171 v08678/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0003.maskMove454;v06101/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove170 v08706/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove454;v09641/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove176 v10651/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove457;v09655/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove176 v10546\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove45\
    7;v09615/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.ma\
    skMove176 v10623/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0003.maskMove457;v09627/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0001.maskMove176 v10637/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0003.maskMove457;v09621/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0001.maskMove176 v10441/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0003.maskMove457;v09662/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove176 v10588/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove457;v05512/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove210 v08358/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove504;v05491/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove210 v083\
    38/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove\
    504;v05519/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.\
    maskMove210 v08372/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0003.maskMove504;v05498/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0001.maskMove210 v08345/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0003.maskMove504;v05533/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0001.maskMove210 v08386/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0003.maskMove504;v09626/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove212 v10636/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove510;v09661/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove212 v10587/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove510;v09614/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove212 v1\
    0622/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMo\
    ve510;v09640/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    1.maskMove212 v10650/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0003.maskMove510;v09620/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0001.maskMove213 v10440/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0003.maskMove510;v09654/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0001.maskMove212 v10545/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove510;v06425/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove227 v08929/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove520;v06404/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove227 v08909/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove520;v06439/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove227 \
    v08950/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.mask\
    Move520;v06432/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    001.maskMove227 v08936/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0004.maskMove520;v06411/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0001.maskMove227 v08916/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0004.maskMove520;v06453/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0001.maskMove227 v08964/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove520;v10228/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove232 v10885/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove531;v10243/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove230 v10839/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove530;v10218\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove23\
    2 v10873/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.ma\
    skMove531;v10229/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0001.maskMove230 v10886/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0004.maskMove530;v10223/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0001.maskMove230 v10761/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0004.maskMove530;v10222/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0001.maskMove234 v10760/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove531;v10242/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove232 v10838/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove531;v01142/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove13;v01108/EN.Cer\
    tificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove13;v01144\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove12"

/-- The block column at an offset from column 000 in row 035. -/
noncomputable def Row035From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 035 from column 000. -/
abbrev Row035From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 35) (Row035From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row035From000Witnesses[j.val]?.getD []) (Row035From000[j.val]?.getD ([], [])).1 = true

theorem Row035From000Slice0Cell0 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (0 : Fin ((60 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template156
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice0Cell1 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (0 : Fin ((60 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template156
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice0Cell2 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (0 : Fin ((60 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template156
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice0Cell3 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (0 : Fin ((60 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template156
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice0Cell4 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (0 : Fin ((60 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template157
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice0Cell5 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (0 : Fin ((60 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template157
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice0Cell6 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (0 : Fin ((60 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template157
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice0Cell7 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (0 : Fin ((60 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template157
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice0Cell8 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (0 : Fin ((60 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template157
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice0Cell9 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (0 : Fin ((60 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template157
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice0Cell10 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (0 : Fin ((60 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template158
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice0Cell11 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (0 : Fin ((60 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template159
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice0Cell12 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (0 : Fin ((60 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template158
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice0Cell13 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (0 : Fin ((60 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template159
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice0Cell14 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (0 : Fin ((60 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template158
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice0Cell15 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (0 : Fin ((60 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template159
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice0 : ∀ j : Fin (indexSliceWidth 60 (0 : Fin ((60 + 15) / 16))),
    Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice (0 : Fin ((60 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row035From000Slice0Cell0
  · exact Row035From000Slice0Cell1
  · exact Row035From000Slice0Cell2
  · exact Row035From000Slice0Cell3
  · exact Row035From000Slice0Cell4
  · exact Row035From000Slice0Cell5
  · exact Row035From000Slice0Cell6
  · exact Row035From000Slice0Cell7
  · exact Row035From000Slice0Cell8
  · exact Row035From000Slice0Cell9
  · exact Row035From000Slice0Cell10
  · exact Row035From000Slice0Cell11
  · exact Row035From000Slice0Cell12
  · exact Row035From000Slice0Cell13
  · exact Row035From000Slice0Cell14
  · exact Row035From000Slice0Cell15

theorem Row035From000Slice1Cell0 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (1 : Fin ((60 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template159
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice1Cell1 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (1 : Fin ((60 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template160
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice1Cell2 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (1 : Fin ((60 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template160
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice1Cell3 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (1 : Fin ((60 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template160
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice1Cell4 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (1 : Fin ((60 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template160
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice1Cell5 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (1 : Fin ((60 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template160
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice1Cell6 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (1 : Fin ((60 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template161
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice1Cell7 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (1 : Fin ((60 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template161
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice1Cell8 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (1 : Fin ((60 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template161
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice1Cell9 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (1 : Fin ((60 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template161
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice1Cell10 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (1 : Fin ((60 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template161
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice1Cell11 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (1 : Fin ((60 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template162
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice1Cell12 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (1 : Fin ((60 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template162
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice1Cell13 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (1 : Fin ((60 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template162
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice1Cell14 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (1 : Fin ((60 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template162
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice1Cell15 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (1 : Fin ((60 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template162
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice1 : ∀ j : Fin (indexSliceWidth 60 (1 : Fin ((60 + 15) / 16))),
    Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice (1 : Fin ((60 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row035From000Slice1Cell0
  · exact Row035From000Slice1Cell1
  · exact Row035From000Slice1Cell2
  · exact Row035From000Slice1Cell3
  · exact Row035From000Slice1Cell4
  · exact Row035From000Slice1Cell5
  · exact Row035From000Slice1Cell6
  · exact Row035From000Slice1Cell7
  · exact Row035From000Slice1Cell8
  · exact Row035From000Slice1Cell9
  · exact Row035From000Slice1Cell10
  · exact Row035From000Slice1Cell11
  · exact Row035From000Slice1Cell12
  · exact Row035From000Slice1Cell13
  · exact Row035From000Slice1Cell14
  · exact Row035From000Slice1Cell15

theorem Row035From000Slice2Cell0 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (2 : Fin ((60 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template162
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice2Cell1 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (2 : Fin ((60 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template163
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice2Cell2 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (2 : Fin ((60 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template163
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice2Cell3 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (2 : Fin ((60 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template163
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice2Cell4 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (2 : Fin ((60 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template163
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice2Cell5 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (2 : Fin ((60 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template163
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice2Cell6 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (2 : Fin ((60 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template164
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice2Cell7 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (2 : Fin ((60 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template164
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice2Cell8 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (2 : Fin ((60 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template164
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice2Cell9 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (2 : Fin ((60 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template164
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice2Cell10 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (2 : Fin ((60 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template164
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice2Cell11 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (2 : Fin ((60 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template164
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice2Cell12 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (2 : Fin ((60 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template165
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice2Cell13 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (2 : Fin ((60 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template165
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice2Cell14 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (2 : Fin ((60 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template165
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice2Cell15 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (2 : Fin ((60 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template165
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice2 : ∀ j : Fin (indexSliceWidth 60 (2 : Fin ((60 + 15) / 16))),
    Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice (2 : Fin ((60 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row035From000Slice2Cell0
  · exact Row035From000Slice2Cell1
  · exact Row035From000Slice2Cell2
  · exact Row035From000Slice2Cell3
  · exact Row035From000Slice2Cell4
  · exact Row035From000Slice2Cell5
  · exact Row035From000Slice2Cell6
  · exact Row035From000Slice2Cell7
  · exact Row035From000Slice2Cell8
  · exact Row035From000Slice2Cell9
  · exact Row035From000Slice2Cell10
  · exact Row035From000Slice2Cell11
  · exact Row035From000Slice2Cell12
  · exact Row035From000Slice2Cell13
  · exact Row035From000Slice2Cell14
  · exact Row035From000Slice2Cell15

theorem Row035From000Slice3Cell0 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (3 : Fin ((60 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (3 : Fin ((60 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template165
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (3 : Fin ((60 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (3 : Fin ((60 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice3Cell1 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (3 : Fin ((60 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (3 : Fin ((60 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template165
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (3 : Fin ((60 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (3 : Fin ((60 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice3Cell2 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (3 : Fin ((60 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (3 : Fin ((60 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template166
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (3 : Fin ((60 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (3 : Fin ((60 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice3Cell3 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (3 : Fin ((60 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (3 : Fin ((60 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template166
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (3 : Fin ((60 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (3 : Fin ((60 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice3Cell4 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (3 : Fin ((60 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (3 : Fin ((60 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template166
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (3 : Fin ((60 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (3 : Fin ((60 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice3Cell5 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (3 : Fin ((60 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (3 : Fin ((60 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template166
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (3 : Fin ((60 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (3 : Fin ((60 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice3Cell6 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (3 : Fin ((60 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (3 : Fin ((60 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template166
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (3 : Fin ((60 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (3 : Fin ((60 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice3Cell7 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (3 : Fin ((60 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (3 : Fin ((60 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template166
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (3 : Fin ((60 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (3 : Fin ((60 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice3Cell8 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (3 : Fin ((60 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (3 : Fin ((60 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template166
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (3 : Fin ((60 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (3 : Fin ((60 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice3Cell9 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (3 : Fin ((60 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (3 : Fin ((60 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template167
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (3 : Fin ((60 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (3 : Fin ((60 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice3Cell10 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (3 : Fin ((60 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (3 : Fin ((60 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template167
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (3 : Fin ((60 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (3 : Fin ((60 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice3Cell11 : Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice
    (3 : Fin ((60 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 35) (Row035From000Column (indexAfter
    (n := 95) 35 (indexFromSlice (3 : Fin ((60 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark35
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template167
      (Row035From000Witnesses[(indexAfter (n := 95) 35 (indexFromSlice (3 : Fin ((60 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row035From000[(indexAfter (n := 95) 35 (indexFromSlice (3 : Fin ((60 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row035From000Slice3 : ∀ j : Fin (indexSliceWidth 60 (3 : Fin ((60 + 15) / 16))),
    Row035From000Claim (indexAfter (n := 95) 35 (indexFromSlice (3 : Fin ((60 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row035From000Slice3Cell0
  · exact Row035From000Slice3Cell1
  · exact Row035From000Slice3Cell2
  · exact Row035From000Slice3Cell3
  · exact Row035From000Slice3Cell4
  · exact Row035From000Slice3Cell5
  · exact Row035From000Slice3Cell6
  · exact Row035From000Slice3Cell7
  · exact Row035From000Slice3Cell8
  · exact Row035From000Slice3Cell9
  · exact Row035From000Slice3Cell10
  · exact Row035From000Slice3Cell11

theorem Row035From000Tail : ∀ j : Fin 60, Row035From000Claim (indexAfter (n := 95) 35 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row035From000Slice0
  · exact Row035From000Slice1
  · exact Row035From000Slice2
  · exact Row035From000Slice3

theorem Row035From000Check : ∀ j : Fin 95, 35 ≤ j.val + 0 → Row035From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 35) Row035From000Tail j hupper


theorem Row035From000OK (j : Fin 95) (hupper : 35 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 35).val] = some F ∧
      decodeFlag root block.flags[(Row035From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row035From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row035From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows032From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 036 starting at column 000. -/
noncomputable def Row036From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04310 v05950;v04287 v05920;v04302 v05935;v06567 v090\
      23;v06581 v09023;v06427 v08930;v06553 v09004;v06476 v08930;v06560 v09010;v01262;v05151 v\
      08285;v01145;v05088 v08254;v01242;v05172 v08314;v05179 v08326;v09550 v10407;v09563 v1033\
      5;v09516 v10368;v09537 v10401;v09570 v10348;v06144 v08783;v06088 v08692;v06163 v08867;v0\
      6170 v08818;v06183 v08881;v09681 v10700;v09695 v10560;v09627 v10637;v09669 v10686;v0963\
      4 v10455;v09702 v10602;v05624 v08432;v05519 v08372;v05645 v08466;v05561 v08386;v05659 v0\
      8473;v09680 v10699;v09727 v10615;v09640 v10650;v09708 v10720;v09653 v10468;v09721 v10573\
      \x3bv06565 v09022;v06439 v08950;v06614 v09076;v06593 v09042;v06488 v08964;v06628 v09083;\
      v10261 v10925;v10266 v10853;v10229 v10886;v10250 v10919;v10236 v10775;v10241 v10788;v102\
      72 v10866;v01260;v01144;v01241"

/-- The serialization and relabeling witnesses for row 036 from column 000. -/
noncomputable def Row036From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04310/EN.Certificate.ReplayGluingRows.Block324.Share\
      dRowsc2abe0806c6e.MaskMoves.Part0000.maskMove104 v05950/EN.Certificate.ReplayGluingRows.\
      Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove382;v04287/EN.Certificate.Rep\
      layGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove105 v05920/EN.C\
      ertificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0002.maskMove3\
      83;v04302/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part\
      0000.maskMove107 v05935/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.\
      MaskMoves.Part0003.maskMove385;v06567/EN.Certificate.ReplayGluingRows.Block324.SharedRow\
      sc2abe0806c6e.MaskMoves.Part0000.maskMove108 v09023/EN.Certificate.ReplayGluingRows.Bloc\
      k324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove386;v06581/EN.Certificate.ReplayG\
      luingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove108 v09023/EN.Certi\
      ficate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove387;v\
      06427/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000\
      .maskMove108 v08930/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mask\
      Moves.Part0003.maskMove386;v06553/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2a\
      be0806c6e.MaskMoves.Part0000.maskMove108 v09004/EN.Certificate.ReplayGluingRows.Block324\
      .SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove386;v06476/EN.Certificate.ReplayGluin\
      gRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove108 v08930/EN.Certifica\
      te.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove387;v0656\
      0/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.mas\
      kMove108 v09010/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMove\
      s.Part0003.maskMove386;v01262/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe08\
      06c6e.MaskMoves.Part0000.maskMove13;v05151/EN.Certificate.ReplayGluingRows.Block324.Shar\
      edRowsc2abe0806c6e.MaskMoves.Part0001.maskMove145 v08285/EN.Certificate.ReplayGluingRows\
      .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove438;v01145/EN.Certificate.Re\
      playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove12;v05088/EN.C\
      ertificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove1\
      45 v08254/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part\
      0003.maskMove438;v01242/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.\
      MaskMoves.Part0000.maskMove12;v05172/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
      c2abe0806c6e.MaskMoves.Part0001.maskMove145 v08314/EN.Certificate.ReplayGluingRows.Block\
      324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove438;v05179/EN.Certificate.ReplayGl\
      uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove145 v08326/EN.Certif\
      icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove438;v0\
      9550/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.\
      maskMove149 v10407/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
      oves.Part0003.maskMove442;v09563/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
      e0806c6e.MaskMoves.Part0001.maskMove148 v10335/EN.Certificate.ReplayGluingRows.Block324.\
      SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove441;v09516/EN.Certificate.ReplayGluing\
      Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove148 v10368/EN.Certificat\
      e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove441;v09537\
      /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.mask\
      Move148 v10401/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
      .Part0003.maskMove441;v09570/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
      6c6e.MaskMoves.Part0001.maskMove148 v10348/EN.Certificate.ReplayGluingRows.Block324.Shar\
      edRowsc2abe0806c6e.MaskMoves.Part0003.maskMove442;v06144/EN.Certificate.ReplayGluingRows\
      .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove170 v08783/EN.Certificate.Re\
      playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove454;v06088/EN.\
      Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove\
      170 v08692/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
      t0003.maskMove454;v06163/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
      .MaskMoves.Part0001.maskMove170 v08867/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
      wsc2abe0806c6e.MaskMoves.Part0003.maskMove454;v06170/EN.Certificate.ReplayGluingRows.Blo\
      ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove170 v08818/EN.Certificate.Replay\
      GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove454;v06183/EN.Cert\
      ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove170 \
      v08881/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
      3.maskMove454;v09681/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
      kMoves.Part0001.maskMove176 v10700/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
      abe0806c6e.MaskMoves.Part0003.maskMove457;v09695/EN.Certificate.ReplayGluingRows.Block32\
      4.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove176 v10560/EN.Certificate.ReplayGlui\
      ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove457;v09627/EN.Certific\
      ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove176 v106\
      37/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.ma\
      skMove457;v09669/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
      es.Part0001.maskMove176 v10686/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
      806c6e.MaskMoves.Part0003.maskMove457;v09634/EN.Certificate.ReplayGluingRows.Block324.Sh\
      aredRowsc2abe0806c6e.MaskMoves.Part0001.maskMove177 v10455/EN.Certificate.ReplayGluingRo\
      ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove457;v09702/EN.Certificate.\
      ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove176 v10602/E\
      N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMo\
      ve457;v05624/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
      art0001.maskMove210 v08432/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
      6e.MaskMoves.Part0003.maskMove504;v05519/EN.Certificate.ReplayGluingRows.Block324.Shared\
      Rowsc2abe0806c6e.MaskMoves.Part0001.maskMove210 v08372/EN.Certificate.ReplayGluingRows.B\
      lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove504;v05645/EN.Certificate.Repl\
      ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove210 v08466/EN.Ce\
      rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove50\
      4;v05561/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
      001.maskMove210 v08386/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
      askMoves.Part0003.maskMove505;v05659/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
      c2abe0806c6e.MaskMoves.Part0001.maskMove210 v08473/EN.Certificate.ReplayGluingRows.Block\
      324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove504;v09680/EN.Certificate.ReplayGl\
      uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove212 v10699/EN.Certif\
      icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove510;v0\
      9727/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.\
      maskMove212 v10615/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
      oves.Part0003.maskMove510;v09640/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
      e0806c6e.MaskMoves.Part0001.maskMove212 v10650/EN.Certificate.ReplayGluingRows.Block324.\
      SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove510;v09708/EN.Certificate.ReplayGluing\
      Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove212 v10720/EN.Certificat\
      e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove510;v09653\
      /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.mask\
      Move213 v10468/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
      .Part0003.maskMove510;v09721/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
      6c6e.MaskMoves.Part0001.maskMove213 v10573/EN.Certificate.ReplayGluingRows.Block324.Shar\
      edRowsc2abe0806c6e.MaskMoves.Part0003.maskMove510;v06565/EN.Certificate.ReplayGluingRows\
      .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove227 v09022/EN.Certificate.Re\
      playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove520;v06439/EN.\
      Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove\
      227 v08950/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
      t0004.maskMove520;v06614/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
      .MaskMoves.Part0001.maskMove227 v09076/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
      wsc2abe0806c6e.MaskMoves.Part0004.maskMove520;v06593/EN.Certificate.ReplayGluingRows.Blo\
      ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove227 v09042/EN.Certificate.Replay\
      GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove520;v06488/EN.Cert\
      ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove227 \
      v08964/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
      4.maskMove521;v06628/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
      kMoves.Part0001.maskMove227 v09083/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
      abe0806c6e.MaskMoves.Part0004.maskMove520;v10261/EN.Certificate.ReplayGluingRows.Block32\
      4.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove232 v10925/EN.Certificate.ReplayGlui\
      ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove531;v10266/EN.Certific\
      ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove233 v108\
      53/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.ma\
      skMove530;v10229/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
      es.Part0001.maskMove230 v10886/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
      806c6e.MaskMoves.Part0004.maskMove530;v10250/EN.Certificate.ReplayGluingRows.Block324.Sh\
      aredRowsc2abe0806c6e.MaskMoves.Part0001.maskMove230 v10919/EN.Certificate.ReplayGluingRo\
      ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove530;v10236/EN.Certificate.\
      ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove231 v10775/E\
      N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMo\
      ve530;v10241/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
      art0001.maskMove234 v10788/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
      6e.MaskMoves.Part0004.maskMove531;v10272/EN.Certificate.ReplayGluingRows.Block324.Shared\
      Rowsc2abe0806c6e.MaskMoves.Part0001.maskMove235 v10866/EN.Certificate.ReplayGluingRows.B\
      lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove531;v01260/EN.Certificate.Repl\
      ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove13;v01144/EN.Cer\
      tificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove12;\
      v01241/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
      0.maskMove12"

/-- The block column at an offset from column 000 in row 036. -/
noncomputable def Row036From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 036 from column 000. -/
abbrev Row036From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 36) (Row036From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row036From000Witnesses[j.val]?.getD []) (Row036From000[j.val]?.getD ([], [])).1 = true

theorem Row036From000Slice0Cell0 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (0 : Fin ((59 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template156
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice0Cell1 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (0 : Fin ((59 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template156
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice0Cell2 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (0 : Fin ((59 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template156
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice0Cell3 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (0 : Fin ((59 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template157
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice0Cell4 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (0 : Fin ((59 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template157
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice0Cell5 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (0 : Fin ((59 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template157
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice0Cell6 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (0 : Fin ((59 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template157
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice0Cell7 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (0 : Fin ((59 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template157
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice0Cell8 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (0 : Fin ((59 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template157
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice0Cell9 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (0 : Fin ((59 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template158
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice0Cell10 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (0 : Fin ((59 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template159
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice0Cell11 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (0 : Fin ((59 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template158
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice0Cell12 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (0 : Fin ((59 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template159
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice0Cell13 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (0 : Fin ((59 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template158
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice0Cell14 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (0 : Fin ((59 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template159
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice0Cell15 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (0 : Fin ((59 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template159
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice0 : ∀ j : Fin (indexSliceWidth 59 (0 : Fin ((59 + 15) / 16))),
    Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice (0 : Fin ((59 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row036From000Slice0Cell0
  · exact Row036From000Slice0Cell1
  · exact Row036From000Slice0Cell2
  · exact Row036From000Slice0Cell3
  · exact Row036From000Slice0Cell4
  · exact Row036From000Slice0Cell5
  · exact Row036From000Slice0Cell6
  · exact Row036From000Slice0Cell7
  · exact Row036From000Slice0Cell8
  · exact Row036From000Slice0Cell9
  · exact Row036From000Slice0Cell10
  · exact Row036From000Slice0Cell11
  · exact Row036From000Slice0Cell12
  · exact Row036From000Slice0Cell13
  · exact Row036From000Slice0Cell14
  · exact Row036From000Slice0Cell15

theorem Row036From000Slice1Cell0 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (1 : Fin ((59 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template160
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice1Cell1 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (1 : Fin ((59 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template160
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice1Cell2 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (1 : Fin ((59 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template160
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice1Cell3 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (1 : Fin ((59 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template160
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice1Cell4 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (1 : Fin ((59 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template160
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice1Cell5 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (1 : Fin ((59 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template161
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice1Cell6 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (1 : Fin ((59 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template161
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice1Cell7 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (1 : Fin ((59 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template161
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice1Cell8 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (1 : Fin ((59 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template161
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice1Cell9 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (1 : Fin ((59 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template161
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice1Cell10 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (1 : Fin ((59 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template162
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice1Cell11 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (1 : Fin ((59 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template162
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice1Cell12 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (1 : Fin ((59 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template162
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice1Cell13 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (1 : Fin ((59 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template162
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice1Cell14 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (1 : Fin ((59 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template162
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice1Cell15 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (1 : Fin ((59 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template162
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice1 : ∀ j : Fin (indexSliceWidth 59 (1 : Fin ((59 + 15) / 16))),
    Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice (1 : Fin ((59 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row036From000Slice1Cell0
  · exact Row036From000Slice1Cell1
  · exact Row036From000Slice1Cell2
  · exact Row036From000Slice1Cell3
  · exact Row036From000Slice1Cell4
  · exact Row036From000Slice1Cell5
  · exact Row036From000Slice1Cell6
  · exact Row036From000Slice1Cell7
  · exact Row036From000Slice1Cell8
  · exact Row036From000Slice1Cell9
  · exact Row036From000Slice1Cell10
  · exact Row036From000Slice1Cell11
  · exact Row036From000Slice1Cell12
  · exact Row036From000Slice1Cell13
  · exact Row036From000Slice1Cell14
  · exact Row036From000Slice1Cell15

theorem Row036From000Slice2Cell0 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (2 : Fin ((59 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template163
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice2Cell1 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (2 : Fin ((59 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template163
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice2Cell2 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (2 : Fin ((59 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template163
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice2Cell3 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (2 : Fin ((59 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template163
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice2Cell4 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (2 : Fin ((59 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template163
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice2Cell5 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (2 : Fin ((59 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template164
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice2Cell6 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (2 : Fin ((59 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template164
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice2Cell7 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (2 : Fin ((59 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template164
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice2Cell8 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (2 : Fin ((59 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template164
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice2Cell9 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (2 : Fin ((59 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template164
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice2Cell10 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (2 : Fin ((59 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template164
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice2Cell11 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (2 : Fin ((59 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template165
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice2Cell12 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (2 : Fin ((59 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template165
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice2Cell13 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (2 : Fin ((59 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template165
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice2Cell14 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (2 : Fin ((59 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template165
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice2Cell15 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (2 : Fin ((59 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template165
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice2 : ∀ j : Fin (indexSliceWidth 59 (2 : Fin ((59 + 15) / 16))),
    Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice (2 : Fin ((59 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row036From000Slice2Cell0
  · exact Row036From000Slice2Cell1
  · exact Row036From000Slice2Cell2
  · exact Row036From000Slice2Cell3
  · exact Row036From000Slice2Cell4
  · exact Row036From000Slice2Cell5
  · exact Row036From000Slice2Cell6
  · exact Row036From000Slice2Cell7
  · exact Row036From000Slice2Cell8
  · exact Row036From000Slice2Cell9
  · exact Row036From000Slice2Cell10
  · exact Row036From000Slice2Cell11
  · exact Row036From000Slice2Cell12
  · exact Row036From000Slice2Cell13
  · exact Row036From000Slice2Cell14
  · exact Row036From000Slice2Cell15

theorem Row036From000Slice3Cell0 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (3 : Fin ((59 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (3 : Fin ((59 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template165
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (3 : Fin ((59 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (3 : Fin ((59 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice3Cell1 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (3 : Fin ((59 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (3 : Fin ((59 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template166
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (3 : Fin ((59 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (3 : Fin ((59 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice3Cell2 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (3 : Fin ((59 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (3 : Fin ((59 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template166
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (3 : Fin ((59 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (3 : Fin ((59 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice3Cell3 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (3 : Fin ((59 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (3 : Fin ((59 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template166
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (3 : Fin ((59 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (3 : Fin ((59 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice3Cell4 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (3 : Fin ((59 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (3 : Fin ((59 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template166
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (3 : Fin ((59 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (3 : Fin ((59 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice3Cell5 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (3 : Fin ((59 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (3 : Fin ((59 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template166
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (3 : Fin ((59 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (3 : Fin ((59 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice3Cell6 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (3 : Fin ((59 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (3 : Fin ((59 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template166
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (3 : Fin ((59 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (3 : Fin ((59 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice3Cell7 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (3 : Fin ((59 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (3 : Fin ((59 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template166
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (3 : Fin ((59 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (3 : Fin ((59 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice3Cell8 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (3 : Fin ((59 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (3 : Fin ((59 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template167
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (3 : Fin ((59 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (3 : Fin ((59 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice3Cell9 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (3 : Fin ((59 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (3 : Fin ((59 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template167
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (3 : Fin ((59 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (3 : Fin ((59 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice3Cell10 : Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice
    (3 : Fin ((59 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 36) (Row036From000Column (indexAfter
    (n := 95) 36 (indexFromSlice (3 : Fin ((59 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark36
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template167
      (Row036From000Witnesses[(indexAfter (n := 95) 36 (indexFromSlice (3 : Fin ((59 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row036From000[(indexAfter (n := 95) 36 (indexFromSlice (3 : Fin ((59 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row036From000Slice3 : ∀ j : Fin (indexSliceWidth 59 (3 : Fin ((59 + 15) / 16))),
    Row036From000Claim (indexAfter (n := 95) 36 (indexFromSlice (3 : Fin ((59 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row036From000Slice3Cell0
  · exact Row036From000Slice3Cell1
  · exact Row036From000Slice3Cell2
  · exact Row036From000Slice3Cell3
  · exact Row036From000Slice3Cell4
  · exact Row036From000Slice3Cell5
  · exact Row036From000Slice3Cell6
  · exact Row036From000Slice3Cell7
  · exact Row036From000Slice3Cell8
  · exact Row036From000Slice3Cell9
  · exact Row036From000Slice3Cell10

theorem Row036From000Tail : ∀ j : Fin 59, Row036From000Claim (indexAfter (n := 95) 36 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row036From000Slice0
  · exact Row036From000Slice1
  · exact Row036From000Slice2
  · exact Row036From000Slice3

theorem Row036From000Check : ∀ j : Fin 95, 36 ≤ j.val + 0 → Row036From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 36) Row036From000Tail j hupper


theorem Row036From000OK (j : Fin 95) (hupper : 36 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 36).val] = some F ∧
      decodeFlag root block.flags[(Row036From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row036From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row036From000Check j hupper)



/-- The pattern keys and flag relabelings for row 037 starting at column 000. -/
noncomputable def Row037From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04281 v05914;v04298 v05931;v06532 v08997;v06546 v08997;v\
    06420 v08923;v06518 v08978;v06469 v08923;v06525 v08984;v01221;v05165 v08280;v01124;v05102 v082\
    47;v01187;v05186 v08302;v05200 v08309;v09555 v10394;v09589 v10328;v09523 v10361;v09544 v10382;\
    v09596 v10341;v06151 v08776;v06095 v08685;v06176 v08846;v06176 v08811;v06196 v08860;v09695 v10\
    679;v09681 v10553;v09634 v10630;v09675 v10665;v09627 v10448;v09688 v10595;v05631 v08425;v0552\
    6 v08365;v05652 v08446;v05568 v08379;v05673 v08459;v09687 v10692;v09740 v10608;v09647 v10643;v\
    09715 v10713;v09660 v10461;v09726 v10566;v06572 v09015;v06446 v08943;v06621 v09056;v06600 v090\
    35;v06495 v08957;v06642 v09069;v10266 v10912;v10261 v10846;v10236 v10879;v10256 v10900;v10229 \
    v10768;v10241 v10781;v10267 v10859;v01220;v01123;v01186"

/-- The serialization and relabeling witnesses for row 037 from column 000. -/
noncomputable def Row037From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04281/EN.Certificate.ReplayGluingRows.Block324.SharedRow\
    sc2abe0806c6e.MaskMoves.Part0000.maskMove104 v05914/EN.Certificate.ReplayGluingRows.Block324.S\
    haredRowsc2abe0806c6e.MaskMoves.Part0002.maskMove382;v04298/EN.Certificate.ReplayGluingRows.Bl\
    ock324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove107 v05931/EN.Certificate.ReplayGluin\
    gRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove385;v06532/EN.Certificate.Rep\
    layGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove108 v08997/EN.Certifi\
    cate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove386;v06546/EN\
    .Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove108 v\
    08997/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskM\
    ove387;v06420/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part00\
    00.maskMove108 v08923/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMove\
    s.Part0003.maskMove386;v06518/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.\
    MaskMoves.Part0000.maskMove108 v08978/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe\
    0806c6e.MaskMoves.Part0003.maskMove386;v06469/EN.Certificate.ReplayGluingRows.Block324.SharedR\
    owsc2abe0806c6e.MaskMoves.Part0000.maskMove108 v08923/EN.Certificate.ReplayGluingRows.Block324\
    .SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove387;v06525/EN.Certificate.ReplayGluingRows.\
    Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove108 v08984/EN.Certificate.ReplayGlu\
    ingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove386;v01221/EN.Certificate.R\
    eplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove12;v05165/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove145 v08280/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove438;\
    v01124/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.mask\
    Move12;v05102/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part00\
    01.maskMove145 v08247/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMove\
    s.Part0003.maskMove438;v01187/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.\
    MaskMoves.Part0000.maskMove12;v05186/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0001.maskMove145 v08302/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0003.maskMove438;v05200/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove145 v08309/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove438;v09555/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove149 v10394/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove441;v09589/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove148 v10328/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove441;\
    v09523/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.mask\
    Move148 v10361/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    003.maskMove441;v09544/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0001.maskMove148 v10382/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0003.maskMove441;v09596/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0001.maskMove148 v10341/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0003.maskMove442;v06151/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove170 v08776/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove454;v06095/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove170 v08685/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove454;v06176/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove170 v08846\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove45\
    4;v06176/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.ma\
    skMove171 v08811/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0003.maskMove454;v06196/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0001.maskMove170 v08860/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0003.maskMove454;v09695/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0001.maskMove177 v10679/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0003.maskMove457;v09681/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove177 v10553/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove457;v09634/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove176 v10630/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove457;v09675/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove176 v106\
    65/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove\
    457;v09627/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.\
    maskMove177 v10448/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0003.maskMove457;v09688/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0001.maskMove177 v10595/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0003.maskMove457;v05631/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0001.maskMove210 v08425/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0003.maskMove504;v05526/EN.Certificate.ReplayGluingRows.Blo\
    ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove210 v08365/EN.Certificate.ReplayGluing\
    Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove504;v05652/EN.Certificate.Repl\
    ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove210 v08446/EN.Certific\
    ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove504;v05568/EN.\
    Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove210 v0\
    8379/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMo\
    ve505;v05673/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
    1.maskMove210 v08459/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
    .Part0003.maskMove504;v09687/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
    askMoves.Part0001.maskMove212 v10692/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
    806c6e.MaskMoves.Part0003.maskMove510;v09740/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
    wsc2abe0806c6e.MaskMoves.Part0001.maskMove213 v10608/EN.Certificate.ReplayGluingRows.Block324.\
    SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove510;v09647/EN.Certificate.ReplayGluingRows.B\
    lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove212 v10643/EN.Certificate.ReplayGlui\
    ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove510;v09715/EN.Certificate.Re\
    playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove212 v10713/EN.Certif\
    icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove510;v09660/E\
    N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove213 \
    v10461/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.mask\
    Move510;v09726/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
    001.maskMove213 v10566/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
    es.Part0003.maskMove510;v06572/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
    .MaskMoves.Part0001.maskMove227 v09015/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
    e0806c6e.MaskMoves.Part0004.maskMove520;v06446/EN.Certificate.ReplayGluingRows.Block324.Shared\
    Rowsc2abe0806c6e.MaskMoves.Part0001.maskMove227 v08943/EN.Certificate.ReplayGluingRows.Block32\
    4.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove520;v06621/EN.Certificate.ReplayGluingRows\
    .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove227 v09056/EN.Certificate.ReplayGl\
    uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove520;v06600/EN.Certificate.\
    ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove227 v09035/EN.Cert\
    ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove520;v06495\
    /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove22\
    7 v08957/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.ma\
    skMove521;v06642/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
    t0001.maskMove227 v09069/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
    oves.Part0004.maskMove520;v10266/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
    6e.MaskMoves.Part0001.maskMove232 v10912/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
    abe0806c6e.MaskMoves.Part0004.maskMove530;v10261/EN.Certificate.ReplayGluingRows.Block324.Shar\
    edRowsc2abe0806c6e.MaskMoves.Part0001.maskMove233 v10846/EN.Certificate.ReplayGluingRows.Block\
    324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove530;v10236/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove230 v10879/EN.Certificate.Replay\
    GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove530;v10256/EN.Certificat\
    e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove230 v10900/EN.Ce\
    rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove530;v102\
    29/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove\
    231 v10768/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.\
    maskMove530;v10241/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
    art0001.maskMove235 v10781/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
    kMoves.Part0004.maskMove531;v10267/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
    6c6e.MaskMoves.Part0001.maskMove231 v10859/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
    c2abe0806c6e.MaskMoves.Part0004.maskMove531;v01220/EN.Certificate.ReplayGluingRows.Block324.Sh\
    aredRowsc2abe0806c6e.MaskMoves.Part0000.maskMove12;v01123/EN.Certificate.ReplayGluingRows.Bloc\
    k324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove12;v01186/EN.Certificate.ReplayGluingRo\
    ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove12"

/-- The block column at an offset from column 000 in row 037. -/
noncomputable def Row037From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 037 from column 000. -/
abbrev Row037From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 37) (Row037From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row037From000Witnesses[j.val]?.getD []) (Row037From000[j.val]?.getD ([], [])).1 = true

theorem Row037From000Slice0Cell0 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (0 : Fin ((58 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template156
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice0Cell1 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (0 : Fin ((58 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template156
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice0Cell2 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (0 : Fin ((58 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template157
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice0Cell3 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (0 : Fin ((58 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template157
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice0Cell4 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (0 : Fin ((58 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template157
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice0Cell5 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (0 : Fin ((58 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template157
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice0Cell6 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (0 : Fin ((58 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template157
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice0Cell7 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (0 : Fin ((58 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template157
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice0Cell8 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (0 : Fin ((58 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template158
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice0Cell9 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (0 : Fin ((58 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template159
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice0Cell10 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (0 : Fin ((58 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template158
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice0Cell11 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (0 : Fin ((58 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template159
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice0Cell12 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (0 : Fin ((58 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template158
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice0Cell13 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (0 : Fin ((58 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template159
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice0Cell14 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (0 : Fin ((58 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template159
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice0Cell15 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (0 : Fin ((58 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template160
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice0 : ∀ j : Fin (indexSliceWidth 58 (0 : Fin ((58 + 15) / 16))),
    Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice (0 : Fin ((58 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row037From000Slice0Cell0
  · exact Row037From000Slice0Cell1
  · exact Row037From000Slice0Cell2
  · exact Row037From000Slice0Cell3
  · exact Row037From000Slice0Cell4
  · exact Row037From000Slice0Cell5
  · exact Row037From000Slice0Cell6
  · exact Row037From000Slice0Cell7
  · exact Row037From000Slice0Cell8
  · exact Row037From000Slice0Cell9
  · exact Row037From000Slice0Cell10
  · exact Row037From000Slice0Cell11
  · exact Row037From000Slice0Cell12
  · exact Row037From000Slice0Cell13
  · exact Row037From000Slice0Cell14
  · exact Row037From000Slice0Cell15

theorem Row037From000Slice1Cell0 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (1 : Fin ((58 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template160
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice1Cell1 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (1 : Fin ((58 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template160
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice1Cell2 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (1 : Fin ((58 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template160
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice1Cell3 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (1 : Fin ((58 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template160
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice1Cell4 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (1 : Fin ((58 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template161
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice1Cell5 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (1 : Fin ((58 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template161
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice1Cell6 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (1 : Fin ((58 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template161
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice1Cell7 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (1 : Fin ((58 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template161
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice1Cell8 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (1 : Fin ((58 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template161
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice1Cell9 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (1 : Fin ((58 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template162
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice1Cell10 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (1 : Fin ((58 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template162
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice1Cell11 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (1 : Fin ((58 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template162
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice1Cell12 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (1 : Fin ((58 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template162
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice1Cell13 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (1 : Fin ((58 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template162
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice1Cell14 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (1 : Fin ((58 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template162
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice1Cell15 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (1 : Fin ((58 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template163
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice1 : ∀ j : Fin (indexSliceWidth 58 (1 : Fin ((58 + 15) / 16))),
    Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice (1 : Fin ((58 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row037From000Slice1Cell0
  · exact Row037From000Slice1Cell1
  · exact Row037From000Slice1Cell2
  · exact Row037From000Slice1Cell3
  · exact Row037From000Slice1Cell4
  · exact Row037From000Slice1Cell5
  · exact Row037From000Slice1Cell6
  · exact Row037From000Slice1Cell7
  · exact Row037From000Slice1Cell8
  · exact Row037From000Slice1Cell9
  · exact Row037From000Slice1Cell10
  · exact Row037From000Slice1Cell11
  · exact Row037From000Slice1Cell12
  · exact Row037From000Slice1Cell13
  · exact Row037From000Slice1Cell14
  · exact Row037From000Slice1Cell15

theorem Row037From000Slice2Cell0 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (2 : Fin ((58 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template163
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice2Cell1 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (2 : Fin ((58 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template163
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice2Cell2 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (2 : Fin ((58 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template163
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice2Cell3 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (2 : Fin ((58 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template163
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice2Cell4 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (2 : Fin ((58 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template164
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice2Cell5 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (2 : Fin ((58 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template164
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice2Cell6 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (2 : Fin ((58 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template164
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice2Cell7 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (2 : Fin ((58 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template164
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice2Cell8 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (2 : Fin ((58 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template164
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice2Cell9 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (2 : Fin ((58 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template164
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice2Cell10 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (2 : Fin ((58 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template165
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice2Cell11 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (2 : Fin ((58 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template165
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice2Cell12 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (2 : Fin ((58 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template165
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice2Cell13 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (2 : Fin ((58 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template165
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice2Cell14 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (2 : Fin ((58 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template165
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice2Cell15 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (2 : Fin ((58 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template165
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice2 : ∀ j : Fin (indexSliceWidth 58 (2 : Fin ((58 + 15) / 16))),
    Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice (2 : Fin ((58 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row037From000Slice2Cell0
  · exact Row037From000Slice2Cell1
  · exact Row037From000Slice2Cell2
  · exact Row037From000Slice2Cell3
  · exact Row037From000Slice2Cell4
  · exact Row037From000Slice2Cell5
  · exact Row037From000Slice2Cell6
  · exact Row037From000Slice2Cell7
  · exact Row037From000Slice2Cell8
  · exact Row037From000Slice2Cell9
  · exact Row037From000Slice2Cell10
  · exact Row037From000Slice2Cell11
  · exact Row037From000Slice2Cell12
  · exact Row037From000Slice2Cell13
  · exact Row037From000Slice2Cell14
  · exact Row037From000Slice2Cell15

theorem Row037From000Slice3Cell0 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (3 : Fin ((58 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (3 : Fin ((58 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template166
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (3 : Fin ((58 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (3 : Fin ((58 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice3Cell1 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (3 : Fin ((58 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (3 : Fin ((58 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template166
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (3 : Fin ((58 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (3 : Fin ((58 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice3Cell2 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (3 : Fin ((58 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (3 : Fin ((58 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template166
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (3 : Fin ((58 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (3 : Fin ((58 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice3Cell3 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (3 : Fin ((58 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (3 : Fin ((58 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template166
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (3 : Fin ((58 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (3 : Fin ((58 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice3Cell4 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (3 : Fin ((58 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (3 : Fin ((58 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template166
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (3 : Fin ((58 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (3 : Fin ((58 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice3Cell5 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (3 : Fin ((58 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (3 : Fin ((58 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template166
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (3 : Fin ((58 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (3 : Fin ((58 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice3Cell6 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (3 : Fin ((58 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (3 : Fin ((58 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template166
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (3 : Fin ((58 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (3 : Fin ((58 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice3Cell7 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (3 : Fin ((58 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (3 : Fin ((58 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template167
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (3 : Fin ((58 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (3 : Fin ((58 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice3Cell8 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (3 : Fin ((58 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (3 : Fin ((58 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template167
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (3 : Fin ((58 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (3 : Fin ((58 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice3Cell9 : Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice
    (3 : Fin ((58 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 37) (Row037From000Column (indexAfter
    (n := 95) 37 (indexFromSlice (3 : Fin ((58 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark37
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template167
      (Row037From000Witnesses[(indexAfter (n := 95) 37 (indexFromSlice (3 : Fin ((58 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row037From000[(indexAfter (n := 95) 37 (indexFromSlice (3 : Fin ((58 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row037From000Slice3 : ∀ j : Fin (indexSliceWidth 58 (3 : Fin ((58 + 15) / 16))),
    Row037From000Claim (indexAfter (n := 95) 37 (indexFromSlice (3 : Fin ((58 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row037From000Slice3Cell0
  · exact Row037From000Slice3Cell1
  · exact Row037From000Slice3Cell2
  · exact Row037From000Slice3Cell3
  · exact Row037From000Slice3Cell4
  · exact Row037From000Slice3Cell5
  · exact Row037From000Slice3Cell6
  · exact Row037From000Slice3Cell7
  · exact Row037From000Slice3Cell8
  · exact Row037From000Slice3Cell9

theorem Row037From000Tail : ∀ j : Fin 58, Row037From000Claim (indexAfter (n := 95) 37 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row037From000Slice0
  · exact Row037From000Slice1
  · exact Row037From000Slice2
  · exact Row037From000Slice3

theorem Row037From000Check : ∀ j : Fin 95, 37 ≤ j.val + 0 → Row037From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 37) Row037From000Tail j hupper


theorem Row037From000OK (j : Fin 95) (hupper : 37 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 37).val] = some F ∧
      decodeFlag root block.flags[(Row037From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row037From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row037From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows032From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block324.Rows032From000

open EN.Certificate.ReplayGluingRows.Block324
    EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e



/-- The pattern keys and flag relabelings for row 038 starting at column 000. -/
noncomputable def Row038From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04280 v05913;v06623 v09057;v06644 v09070;v06448 v0\
      8944;v06574 v09016;v06497 v08958;v06602 v09036;v01187;v05116 v08240;v01124;v05074 v08235\
      \x3bv01221;v05123 v08261;v05130 v08268;v09543 v10381;v09595 v10342;v09522 v10360;v09556 \
      v10393;v09588 v10327;v06113 v08720;v06076 v08664;v06119 v08741;v06119 v08727;v06132 v087\
      55;v09716 v10714;v09728 v10567;v09648 v10644;v09688 v10693;v09662 v10462;v09741 v10609;v\
      05589 v08399;v05505 v08351;v05596 v08412;v05547 v08351;v05610 v08412;v09674 v10664;v0968\
      6 v10594;v09633 v10629;v09693 v10678;v09625 v10447;v09679 v10552;v06516 v08977;v06418 v0\
      8922;v06530 v08996;v06523 v08983;v06467 v08922;v06544 v08996;v10255 v10899;v10265 v10860\
      \x3bv10235 v10878;v10267 v10911;v10242 v10782;v10227 v10767;v10260 v10845;v01184;v01121;\
      v01218"

/-- The serialization and relabeling witnesses for row 038 from column 000. -/
noncomputable def Row038From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v04280/EN.Certificate.ReplayGluingRows.Block324.Sha\
      redRowsc2abe0806c6e.MaskMoves.Part0000.maskMove106 v05913/EN.Certificate.ReplayGluingRow\
      s.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove384;v06623/EN.Certificate.R\
      eplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove108 v09057/EN\
      .Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMov\
      e386;v06644/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Pa\
      rt0000.maskMove108 v09070/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6\
      e.MaskMoves.Part0003.maskMove386;v06448/EN.Certificate.ReplayGluingRows.Block324.SharedR\
      owsc2abe0806c6e.MaskMoves.Part0000.maskMove108 v08944/EN.Certificate.ReplayGluingRows.Bl\
      ock324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove386;v06574/EN.Certificate.Repla\
      yGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove108 v09016/EN.Cer\
      tificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove386\
      \x3bv06497/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
      t0000.maskMove108 v08958/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
      .MaskMoves.Part0003.maskMove387;v06602/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
      wsc2abe0806c6e.MaskMoves.Part0000.maskMove108 v09036/EN.Certificate.ReplayGluingRows.Blo\
      ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove386;v01187/EN.Certificate.Replay\
      GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove13;v05116/EN.Certi\
      ficate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove145 v\
      08240/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003\
      .maskMove439;v01124/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mask\
      Moves.Part0000.maskMove13;v05074/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
      e0806c6e.MaskMoves.Part0001.maskMove145 v08235/EN.Certificate.ReplayGluingRows.Block324.\
      SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove438;v01221/EN.Certificate.ReplayGluing\
      Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove13;v05123/EN.Certificate\
      .ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove145 v08261/\
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskM\
      ove439;v05130/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.\
      Part0001.maskMove145 v08268/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806\
      c6e.MaskMoves.Part0003.maskMove439;v09543/EN.Certificate.ReplayGluingRows.Block324.Share\
      dRowsc2abe0806c6e.MaskMoves.Part0001.maskMove149 v10381/EN.Certificate.ReplayGluingRows.\
      Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove442;v09595/EN.Certificate.Rep\
      layGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove149 v10342/EN.C\
      ertificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove4\
      41;v09522/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part\
      0001.maskMove149 v10360/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.\
      MaskMoves.Part0003.maskMove442;v09556/EN.Certificate.ReplayGluingRows.Block324.SharedRow\
      sc2abe0806c6e.MaskMoves.Part0001.maskMove148 v10393/EN.Certificate.ReplayGluingRows.Bloc\
      k324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove442;v09588/EN.Certificate.ReplayG\
      luingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove149 v10327/EN.Certi\
      ficate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove442;v\
      06113/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001\
      .maskMove170 v08720/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mask\
      Moves.Part0003.maskMove454;v06076/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2a\
      be0806c6e.MaskMoves.Part0001.maskMove170 v08664/EN.Certificate.ReplayGluingRows.Block324\
      .SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove454;v06119/EN.Certificate.ReplayGluin\
      gRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove170 v08741/EN.Certifica\
      te.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove454;v0611\
      9/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.mas\
      kMove171 v08727/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMove\
      s.Part0003.maskMove454;v06132/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe08\
      06c6e.MaskMoves.Part0001.maskMove170 v08755/EN.Certificate.ReplayGluingRows.Block324.Sha\
      redRowsc2abe0806c6e.MaskMoves.Part0003.maskMove454;v09716/EN.Certificate.ReplayGluingRow\
      s.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove176 v10714/EN.Certificate.R\
      eplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove457;v09728/EN\
      .Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMov\
      e177 v10567/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Pa\
      rt0003.maskMove457;v09648/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6\
      e.MaskMoves.Part0001.maskMove176 v10644/EN.Certificate.ReplayGluingRows.Block324.SharedR\
      owsc2abe0806c6e.MaskMoves.Part0003.maskMove457;v09688/EN.Certificate.ReplayGluingRows.Bl\
      ock324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove176 v10693/EN.Certificate.Repla\
      yGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove457;v09662/EN.Cer\
      tificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove17\
      7 v10462/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
      003.maskMove457;v09741/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
      askMoves.Part0001.maskMove176 v10609/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
      c2abe0806c6e.MaskMoves.Part0003.maskMove457;v05589/EN.Certificate.ReplayGluingRows.Block\
      324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove210 v08399/EN.Certificate.ReplayGl\
      uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove504;v05505/EN.Certif\
      icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove210 v0\
      8351/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.\
      maskMove504;v05596/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
      oves.Part0001.maskMove210 v08412/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
      e0806c6e.MaskMoves.Part0003.maskMove504;v05547/EN.Certificate.ReplayGluingRows.Block324.\
      SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove210 v08351/EN.Certificate.ReplayGluing\
      Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove505;v05610/EN.Certificat\
      e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove210 v08412\
      /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.mask\
      Move505;v09674/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
      .Part0001.maskMove213 v10664/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
      6c6e.MaskMoves.Part0003.maskMove510;v09686/EN.Certificate.ReplayGluingRows.Block324.Shar\
      edRowsc2abe0806c6e.MaskMoves.Part0001.maskMove213 v10594/EN.Certificate.ReplayGluingRows\
      .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove510;v09633/EN.Certificate.Re\
      playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove212 v10629/EN.\
      Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove\
      510;v09693/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
      t0001.maskMove213 v10678/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
      .MaskMoves.Part0003.maskMove510;v09625/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
      wsc2abe0806c6e.MaskMoves.Part0001.maskMove213 v10447/EN.Certificate.ReplayGluingRows.Blo\
      ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove510;v09679/EN.Certificate.Replay\
      GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove213 v10552/EN.Cert\
      ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove510;\
      v06516/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
      1.maskMove227 v08977/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
      kMoves.Part0004.maskMove520;v06418/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
      abe0806c6e.MaskMoves.Part0001.maskMove227 v08922/EN.Certificate.ReplayGluingRows.Block32\
      4.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove520;v06530/EN.Certificate.ReplayGlui\
      ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove227 v08996/EN.Certific\
      ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove520;v065\
      23/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.ma\
      skMove227 v08983/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
      es.Part0004.maskMove520;v06467/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
      806c6e.MaskMoves.Part0001.maskMove227 v08922/EN.Certificate.ReplayGluingRows.Block324.Sh\
      aredRowsc2abe0806c6e.MaskMoves.Part0004.maskMove521;v06544/EN.Certificate.ReplayGluingRo\
      ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove227 v08996/EN.Certificate.\
      ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove521;v10255/E\
      N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMo\
      ve234 v10899/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
      art0004.maskMove531;v10265/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
      6e.MaskMoves.Part0001.maskMove234 v10860/EN.Certificate.ReplayGluingRows.Block324.Shared\
      Rowsc2abe0806c6e.MaskMoves.Part0004.maskMove530;v10235/EN.Certificate.ReplayGluingRows.B\
      lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove232 v10878/EN.Certificate.Repl\
      ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove531;v10267/EN.Ce\
      rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove23\
      0 v10911/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
      004.maskMove531;v10242/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
      askMoves.Part0001.maskMove233 v10782/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
      c2abe0806c6e.MaskMoves.Part0004.maskMove530;v10227/EN.Certificate.ReplayGluingRows.Block\
      324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove234 v10767/EN.Certificate.ReplayGl\
      uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove531;v10260/EN.Certif\
      icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove234 v1\
      0845/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.\
      maskMove531;v01184/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
      oves.Part0000.maskMove13;v01121/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe\
      0806c6e.MaskMoves.Part0000.maskMove13;v01218/EN.Certificate.ReplayGluingRows.Block324.Sh\
      aredRowsc2abe0806c6e.MaskMoves.Part0000.maskMove13"

/-- The block column at an offset from column 000 in row 038. -/
noncomputable def Row038From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 038 from column 000. -/
abbrev Row038From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 38) (Row038From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row038From000Witnesses[j.val]?.getD []) (Row038From000[j.val]?.getD ([], [])).1 = true

theorem Row038From000Slice0Cell0 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (0 : Fin ((57 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template156
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice0Cell1 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (0 : Fin ((57 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template157
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice0Cell2 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (0 : Fin ((57 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template157
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice0Cell3 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (0 : Fin ((57 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template157
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice0Cell4 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (0 : Fin ((57 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template157
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice0Cell5 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (0 : Fin ((57 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template157
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice0Cell6 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (0 : Fin ((57 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template157
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice0Cell7 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (0 : Fin ((57 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template158
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice0Cell8 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (0 : Fin ((57 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template159
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice0Cell9 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (0 : Fin ((57 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template158
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice0Cell10 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (0 : Fin ((57 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template159
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice0Cell11 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (0 : Fin ((57 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template158
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice0Cell12 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (0 : Fin ((57 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template159
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice0Cell13 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (0 : Fin ((57 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0004.template159
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice0Cell14 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (0 : Fin ((57 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template160
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice0Cell15 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (0 : Fin ((57 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template160
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice0 : ∀ j : Fin (indexSliceWidth 57 (0 : Fin ((57 + 15) / 16))),
    Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice (0 : Fin ((57 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row038From000Slice0Cell0
  · exact Row038From000Slice0Cell1
  · exact Row038From000Slice0Cell2
  · exact Row038From000Slice0Cell3
  · exact Row038From000Slice0Cell4
  · exact Row038From000Slice0Cell5
  · exact Row038From000Slice0Cell6
  · exact Row038From000Slice0Cell7
  · exact Row038From000Slice0Cell8
  · exact Row038From000Slice0Cell9
  · exact Row038From000Slice0Cell10
  · exact Row038From000Slice0Cell11
  · exact Row038From000Slice0Cell12
  · exact Row038From000Slice0Cell13
  · exact Row038From000Slice0Cell14
  · exact Row038From000Slice0Cell15

theorem Row038From000Slice1Cell0 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (1 : Fin ((57 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template160
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice1Cell1 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (1 : Fin ((57 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template160
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice1Cell2 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (1 : Fin ((57 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template160
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice1Cell3 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (1 : Fin ((57 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template161
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice1Cell4 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (1 : Fin ((57 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template161
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice1Cell5 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (1 : Fin ((57 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template161
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice1Cell6 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (1 : Fin ((57 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template161
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice1Cell7 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (1 : Fin ((57 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template161
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice1Cell8 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (1 : Fin ((57 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template162
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice1Cell9 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (1 : Fin ((57 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template162
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice1Cell10 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (1 : Fin ((57 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template162
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice1Cell11 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (1 : Fin ((57 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template162
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice1Cell12 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (1 : Fin ((57 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template162
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice1Cell13 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (1 : Fin ((57 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template162
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice1Cell14 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (1 : Fin ((57 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template163
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice1Cell15 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (1 : Fin ((57 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template163
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice1 : ∀ j : Fin (indexSliceWidth 57 (1 : Fin ((57 + 15) / 16))),
    Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice (1 : Fin ((57 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row038From000Slice1Cell0
  · exact Row038From000Slice1Cell1
  · exact Row038From000Slice1Cell2
  · exact Row038From000Slice1Cell3
  · exact Row038From000Slice1Cell4
  · exact Row038From000Slice1Cell5
  · exact Row038From000Slice1Cell6
  · exact Row038From000Slice1Cell7
  · exact Row038From000Slice1Cell8
  · exact Row038From000Slice1Cell9
  · exact Row038From000Slice1Cell10
  · exact Row038From000Slice1Cell11
  · exact Row038From000Slice1Cell12
  · exact Row038From000Slice1Cell13
  · exact Row038From000Slice1Cell14
  · exact Row038From000Slice1Cell15

theorem Row038From000Slice2Cell0 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (2 : Fin ((57 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template163
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice2Cell1 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (2 : Fin ((57 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template163
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice2Cell2 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (2 : Fin ((57 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template163
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice2Cell3 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (2 : Fin ((57 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template164
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice2Cell4 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (2 : Fin ((57 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template164
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice2Cell5 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (2 : Fin ((57 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template164
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice2Cell6 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (2 : Fin ((57 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template164
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice2Cell7 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (2 : Fin ((57 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template164
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice2Cell8 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (2 : Fin ((57 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template164
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice2Cell9 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (2 : Fin ((57 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template165
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice2Cell10 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (2 : Fin ((57 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template165
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice2Cell11 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (2 : Fin ((57 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template165
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice2Cell12 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (2 : Fin ((57 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template165
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice2Cell13 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (2 : Fin ((57 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template165
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice2Cell14 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (2 : Fin ((57 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template165
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice2Cell15 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (2 : Fin ((57 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template166
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice2 : ∀ j : Fin (indexSliceWidth 57 (2 : Fin ((57 + 15) / 16))),
    Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice (2 : Fin ((57 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row038From000Slice2Cell0
  · exact Row038From000Slice2Cell1
  · exact Row038From000Slice2Cell2
  · exact Row038From000Slice2Cell3
  · exact Row038From000Slice2Cell4
  · exact Row038From000Slice2Cell5
  · exact Row038From000Slice2Cell6
  · exact Row038From000Slice2Cell7
  · exact Row038From000Slice2Cell8
  · exact Row038From000Slice2Cell9
  · exact Row038From000Slice2Cell10
  · exact Row038From000Slice2Cell11
  · exact Row038From000Slice2Cell12
  · exact Row038From000Slice2Cell13
  · exact Row038From000Slice2Cell14
  · exact Row038From000Slice2Cell15

theorem Row038From000Slice3Cell0 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (3 : Fin ((57 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (3 : Fin ((57 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template166
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (3 : Fin ((57 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (3 : Fin ((57 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice3Cell1 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (3 : Fin ((57 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (3 : Fin ((57 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template166
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (3 : Fin ((57 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (3 : Fin ((57 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice3Cell2 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (3 : Fin ((57 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (3 : Fin ((57 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template166
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (3 : Fin ((57 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (3 : Fin ((57 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice3Cell3 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (3 : Fin ((57 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (3 : Fin ((57 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template166
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (3 : Fin ((57 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (3 : Fin ((57 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice3Cell4 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (3 : Fin ((57 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (3 : Fin ((57 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template166
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (3 : Fin ((57 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (3 : Fin ((57 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice3Cell5 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (3 : Fin ((57 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (3 : Fin ((57 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template166
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (3 : Fin ((57 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (3 : Fin ((57 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice3Cell6 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (3 : Fin ((57 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (3 : Fin ((57 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template167
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (3 : Fin ((57 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (3 : Fin ((57 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice3Cell7 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (3 : Fin ((57 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (3 : Fin ((57 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template167
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (3 : Fin ((57 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (3 : Fin ((57 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice3Cell8 : Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice
    (3 : Fin ((57 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 38) (Row038From000Column (indexAfter
    (n := 95) 38 (indexFromSlice (3 : Fin ((57 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark38
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template167
      (Row038From000Witnesses[(indexAfter (n := 95) 38 (indexFromSlice (3 : Fin ((57 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row038From000[(indexAfter (n := 95) 38 (indexFromSlice (3 : Fin ((57 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row038From000Slice3 : ∀ j : Fin (indexSliceWidth 57 (3 : Fin ((57 + 15) / 16))),
    Row038From000Claim (indexAfter (n := 95) 38 (indexFromSlice (3 : Fin ((57 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row038From000Slice3Cell0
  · exact Row038From000Slice3Cell1
  · exact Row038From000Slice3Cell2
  · exact Row038From000Slice3Cell3
  · exact Row038From000Slice3Cell4
  · exact Row038From000Slice3Cell5
  · exact Row038From000Slice3Cell6
  · exact Row038From000Slice3Cell7
  · exact Row038From000Slice3Cell8

theorem Row038From000Tail : ∀ j : Fin 57, Row038From000Claim (indexAfter (n := 95) 38 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row038From000Slice0
  · exact Row038From000Slice1
  · exact Row038From000Slice2
  · exact Row038From000Slice3

theorem Row038From000Check : ∀ j : Fin 95, 38 ≤ j.val + 0 → Row038From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 38) Row038From000Tail j hupper


theorem Row038From000OK (j : Fin 95) (hupper : 38 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 38).val] = some F ∧
      decodeFlag root block.flags[(Row038From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row038From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row038From000Check j hupper)



/-- The pattern keys and flag relabelings for row 039 starting at column 000. -/
noncomputable def Row039From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) :=
    replayRowKeys%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09301 v12225;v09315 v12231;v09200 v12164;v09281 v\
      12194;v09241 v12176;v09308 v12212;v02243;v08645 v10010;v02111;v08625 v09989;v02185;v0856\
      5 v10017;v08591 v10024;v12752 v13620;v12765 v13561;v12784 v13562;v12772 v13595;v12779 v1\
      3594;v12436 v12736;v12397 v12705;v12367 v12730;v12367 v12641;v12419 v12743;v13008 v13823\
      \x3bv12976 v13764;v12912 v13765;v12951 v13798;v12865 v13658;v12995 v13797;v09947 v11048;\
      v09870 v11009;v09968 v11059;v09912 v11009;v09975 v11059;v13602 v14040;v13554 v13928;v135\
      01 v13994;v13581 v14020;v13507 v13883;v13587 v13960;v12711 v13444;v12658 v13427;v12725 v\
      13455;v12634 v13412;v12679 v13427;v12729 v13455;v13805 v14316;v13757 v14204;v13704 v1427\
      0;v13784 v14296;v13652 v14097;v13710 v14159;v13790 v14236;v02242;v02110;v02184"

/-- The serialization and relabeling witnesses for row 039 from column 000. -/
noncomputable def Row039From000Witnesses : Array (List (VerifiedReplayKey × CheckedMaskMove)) :=
    replayRowMoves%
    ";;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;v09301/EN.Certificate.ReplayGluingRows.Block324.Sh\
      aredRowsc2abe0806c6e.MaskMoves.Part0000.maskMove109 v12225/EN.Certificate.ReplayGluingRo\
      ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove388;v09315/EN.Certificate.\
      ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove110 v12231/E\
      N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMo\
      ve389;v09200/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
      art0000.maskMove109 v12164/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
      6e.MaskMoves.Part0003.maskMove388;v09281/EN.Certificate.ReplayGluingRows.Block324.Shared\
      Rowsc2abe0806c6e.MaskMoves.Part0000.maskMove109 v12194/EN.Certificate.ReplayGluingRows.B\
      lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove388;v09241/EN.Certificate.Repl\
      ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove110 v12176/EN.Ce\
      rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove39\
      1;v09308/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
      000.maskMove110 v12212/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
      askMoves.Part0003.maskMove389;v02243/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
      c2abe0806c6e.MaskMoves.Part0000.maskMove14;v08645/EN.Certificate.ReplayGluingRows.Block3\
      24.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove146 v10010/EN.Certificate.ReplayGlu\
      ingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove440;v02111/EN.Certifi\
      cate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove14;v086\
      25/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.ma\
      skMove146 v09989/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
      es.Part0003.maskMove440;v02185/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
      806c6e.MaskMoves.Part0000.maskMove14;v08565/EN.Certificate.ReplayGluingRows.Block324.Sha\
      redRowsc2abe0806c6e.MaskMoves.Part0001.maskMove146 v10017/EN.Certificate.ReplayGluingRow\
      s.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove440;v08591/EN.Certificate.R\
      eplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove146 v10024/EN\
      .Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMov\
      e440;v12752/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Pa\
      rt0001.maskMove150 v13620/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6\
      e.MaskMoves.Part0003.maskMove444;v12765/EN.Certificate.ReplayGluingRows.Block324.SharedR\
      owsc2abe0806c6e.MaskMoves.Part0001.maskMove150 v13561/EN.Certificate.ReplayGluingRows.Bl\
      ock324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove444;v12784/EN.Certificate.Repla\
      yGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove152 v13562/EN.Cer\
      tificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove443\
      \x3bv12772/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
      t0001.maskMove150 v13595/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
      .MaskMoves.Part0003.maskMove443;v12779/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
      wsc2abe0806c6e.MaskMoves.Part0001.maskMove150 v13594/EN.Certificate.ReplayGluingRows.Blo\
      ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove444;v12436/EN.Certificate.Replay\
      GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove172 v12736/EN.Cert\
      ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove456;\
      v12397/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
      1.maskMove172 v12705/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
      kMoves.Part0003.maskMove455;v12367/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
      abe0806c6e.MaskMoves.Part0001.maskMove172 v12730/EN.Certificate.ReplayGluingRows.Block32\
      4.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove455;v12367/EN.Certificate.ReplayGlui\
      ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove173 v12641/EN.Certific\
      ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove455;v124\
      19/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.ma\
      skMove172 v12743/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
      es.Part0003.maskMove456;v13008/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
      806c6e.MaskMoves.Part0001.maskMove178 v13823/EN.Certificate.ReplayGluingRows.Block324.Sh\
      aredRowsc2abe0806c6e.MaskMoves.Part0003.maskMove459;v12976/EN.Certificate.ReplayGluingRo\
      ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove178 v13764/EN.Certificate.\
      ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove459;v12912/E\
      N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMo\
      ve178 v13765/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
      art0003.maskMove458;v12951/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
      6e.MaskMoves.Part0001.maskMove178 v13798/EN.Certificate.ReplayGluingRows.Block324.Shared\
      Rowsc2abe0806c6e.MaskMoves.Part0003.maskMove458;v12865/EN.Certificate.ReplayGluingRows.B\
      lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove178 v13658/EN.Certificate.Repl\
      ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove459;v12995/EN.Ce\
      rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove17\
      8 v13797/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
      003.maskMove459;v09947/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
      askMoves.Part0001.maskMove211 v11048/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
      c2abe0806c6e.MaskMoves.Part0003.maskMove506;v09870/EN.Certificate.ReplayGluingRows.Block\
      324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove211 v11009/EN.Certificate.ReplayGl\
      uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove506;v09968/EN.Certif\
      icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove211 v1\
      1059/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.\
      maskMove506;v09912/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskM\
      oves.Part0001.maskMove211 v11009/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2ab\
      e0806c6e.MaskMoves.Part0003.maskMove508;v09975/EN.Certificate.ReplayGluingRows.Block324.\
      SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove211 v11059/EN.Certificate.ReplayGluing\
      Rows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove508;v13602/EN.Certificat\
      e.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove214 v14040\
      /EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.mask\
      Move511;v13554/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves\
      .Part0001.maskMove215 v13928/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe080\
      6c6e.MaskMoves.Part0003.maskMove511;v13501/EN.Certificate.ReplayGluingRows.Block324.Shar\
      edRowsc2abe0806c6e.MaskMoves.Part0001.maskMove214 v13994/EN.Certificate.ReplayGluingRows\
      .Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove511;v13581/EN.Certificate.Re\
      playGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove214 v14020/EN.\
      Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove\
      511;v13507/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Par\
      t0001.maskMove215 v13883/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e\
      .MaskMoves.Part0003.maskMove511;v13587/EN.Certificate.ReplayGluingRows.Block324.SharedRo\
      wsc2abe0806c6e.MaskMoves.Part0001.maskMove215 v13960/EN.Certificate.ReplayGluingRows.Blo\
      ck324.SharedRowsc2abe0806c6e.MaskMoves.Part0003.maskMove511;v12711/EN.Certificate.Replay\
      GluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove229 v13444/EN.Cert\
      ificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove526;\
      v12658/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part000\
      1.maskMove229 v13427/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Mas\
      kMoves.Part0004.maskMove526;v12725/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2\
      abe0806c6e.MaskMoves.Part0001.maskMove229 v13455/EN.Certificate.ReplayGluingRows.Block32\
      4.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove526;v12634/EN.Certificate.ReplayGlui\
      ngRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove228 v13412/EN.Certific\
      ate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove522;v126\
      79/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.ma\
      skMove229 v13427/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
      es.Part0004.maskMove528;v12729/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0\
      806c6e.MaskMoves.Part0001.maskMove229 v13455/EN.Certificate.ReplayGluingRows.Block324.Sh\
      aredRowsc2abe0806c6e.MaskMoves.Part0004.maskMove528;v13805/EN.Certificate.ReplayGluingRo\
      ws.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove236 v14316/EN.Certificate.\
      ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove532;v13757/E\
      N.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMo\
      ve237 v14204/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.P\
      art0004.maskMove532;v13704/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c\
      6e.MaskMoves.Part0001.maskMove236 v14270/EN.Certificate.ReplayGluingRows.Block324.Shared\
      Rowsc2abe0806c6e.MaskMoves.Part0004.maskMove532;v13784/EN.Certificate.ReplayGluingRows.B\
      lock324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove236 v14296/EN.Certificate.Repl\
      ayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove532;v13652/EN.Ce\
      rtificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove23\
      6 v14097/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0\
      004.maskMove532;v13710/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.M\
      askMoves.Part0001.maskMove237 v14159/EN.Certificate.ReplayGluingRows.Block324.SharedRows\
      c2abe0806c6e.MaskMoves.Part0004.maskMove532;v13790/EN.Certificate.ReplayGluingRows.Block\
      324.SharedRowsc2abe0806c6e.MaskMoves.Part0001.maskMove237 v14236/EN.Certificate.ReplayGl\
      uingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0004.maskMove532;v02242/EN.Certif\
      icate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.maskMove14;v02\
      110/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMoves.Part0000.m\
      askMove14;v02184/EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.MaskMov\
      es.Part0000.maskMove14"

/-- The block column at an offset from column 000 in row 039. -/
noncomputable def Row039From000Column (j : Fin 95) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

/-- The replay condition for the selected cell in row 039 from column 000. -/
abbrev Row039From000Claim (j : Fin 95) : Prop :=
    treeMaskGluingCellOK block root (blockIndex 39) (Row039From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row039From000Witnesses[j.val]?.getD []) (Row039From000[j.val]?.getD ([], [])).1 = true

theorem Row039From000Slice0Cell0 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (0 : Fin ((56 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template168
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice0Cell1 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (0 : Fin ((56 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark40
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template168
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice0Cell2 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (0 : Fin ((56 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark41
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template168
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice0Cell3 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (0 : Fin ((56 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark42
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template168
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice0Cell4 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (0 : Fin ((56 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark43
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template168
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice0Cell5 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (0 : Fin ((56 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark44
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template168
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice0Cell6 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (0 : Fin ((56 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark45
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template169
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice0Cell7 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (0 : Fin ((56 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark46
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template170
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice0Cell8 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (0 : Fin ((56 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark47
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template169
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice0Cell9 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (0 : Fin ((56 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark48
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template170
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice0Cell10 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (0 : Fin ((56 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark49
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template169
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice0Cell11 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (0 : Fin ((56 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark50
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template170
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice0Cell12 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (0 : Fin ((56 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark51
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template170
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice0Cell13 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (0 : Fin ((56 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark52
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template171
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice0Cell14 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (0 : Fin ((56 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark53
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template171
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice0Cell15 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (0 : Fin ((56 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark54
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template171
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice0 : ∀ j : Fin (indexSliceWidth 56 (0 : Fin ((56 + 15) / 16))),
    Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice (0 : Fin ((56 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row039From000Slice0Cell0
  · exact Row039From000Slice0Cell1
  · exact Row039From000Slice0Cell2
  · exact Row039From000Slice0Cell3
  · exact Row039From000Slice0Cell4
  · exact Row039From000Slice0Cell5
  · exact Row039From000Slice0Cell6
  · exact Row039From000Slice0Cell7
  · exact Row039From000Slice0Cell8
  · exact Row039From000Slice0Cell9
  · exact Row039From000Slice0Cell10
  · exact Row039From000Slice0Cell11
  · exact Row039From000Slice0Cell12
  · exact Row039From000Slice0Cell13
  · exact Row039From000Slice0Cell14
  · exact Row039From000Slice0Cell15

theorem Row039From000Slice1Cell0 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (1 : Fin ((56 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark55
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template171
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice1Cell1 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (1 : Fin ((56 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark56
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template171
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice1Cell2 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (1 : Fin ((56 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark57
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template172
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice1Cell3 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (1 : Fin ((56 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark58
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template172
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice1Cell4 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (1 : Fin ((56 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark59
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template172
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice1Cell5 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (1 : Fin ((56 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark60
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template172
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice1Cell6 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (1 : Fin ((56 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark61
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template172
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice1Cell7 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (1 : Fin ((56 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark62
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template173
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice1Cell8 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (1 : Fin ((56 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark63
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template173
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice1Cell9 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (1 : Fin ((56 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark64
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template173
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice1Cell10 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (1 : Fin ((56 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark65
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template173
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice1Cell11 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (1 : Fin ((56 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark66
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template173
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice1Cell12 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (1 : Fin ((56 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark67
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template173
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice1Cell13 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (1 : Fin ((56 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark68
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template174
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice1Cell14 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (1 : Fin ((56 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark69
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template174
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice1Cell15 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (1 : Fin ((56 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark70
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template174
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice1 : ∀ j : Fin (indexSliceWidth 56 (1 : Fin ((56 + 15) / 16))),
    Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice (1 : Fin ((56 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row039From000Slice1Cell0
  · exact Row039From000Slice1Cell1
  · exact Row039From000Slice1Cell2
  · exact Row039From000Slice1Cell3
  · exact Row039From000Slice1Cell4
  · exact Row039From000Slice1Cell5
  · exact Row039From000Slice1Cell6
  · exact Row039From000Slice1Cell7
  · exact Row039From000Slice1Cell8
  · exact Row039From000Slice1Cell9
  · exact Row039From000Slice1Cell10
  · exact Row039From000Slice1Cell11
  · exact Row039From000Slice1Cell12
  · exact Row039From000Slice1Cell13
  · exact Row039From000Slice1Cell14
  · exact Row039From000Slice1Cell15

theorem Row039From000Slice2Cell0 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (2 : Fin ((56 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part002.mark71
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template174
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice2Cell1 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (2 : Fin ((56 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark72
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template174
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice2Cell2 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (2 : Fin ((56 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark73
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template175
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice2Cell3 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (2 : Fin ((56 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark74
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template175
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice2Cell4 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (2 : Fin ((56 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark75
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template175
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice2Cell5 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (2 : Fin ((56 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark76
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template175
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice2Cell6 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (2 : Fin ((56 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark77
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template175
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice2Cell7 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (2 : Fin ((56 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark78
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template175
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice2Cell8 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (2 : Fin ((56 + 15) / 16)) ⟨8, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) / 16)) ⟨8, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark79
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template176
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) /
        16)) ⟨8, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) / 16)) ⟨8, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice2Cell9 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (2 : Fin ((56 + 15) / 16)) ⟨9, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) / 16)) ⟨9, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark80
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template176
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) /
        16)) ⟨9, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) / 16)) ⟨9, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice2Cell10 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (2 : Fin ((56 + 15) / 16)) ⟨10, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) / 16)) ⟨10, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark81
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template176
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) /
        16)) ⟨10, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) / 16)) ⟨10, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice2Cell11 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (2 : Fin ((56 + 15) / 16)) ⟨11, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) / 16)) ⟨11, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark82
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template176
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) /
        16)) ⟨11, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) / 16)) ⟨11, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice2Cell12 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (2 : Fin ((56 + 15) / 16)) ⟨12, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) / 16)) ⟨12, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark83
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template176
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) /
        16)) ⟨12, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) / 16)) ⟨12, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice2Cell13 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (2 : Fin ((56 + 15) / 16)) ⟨13, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) / 16)) ⟨13, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark84
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template176
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) /
        16)) ⟨13, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) / 16)) ⟨13, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice2Cell14 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (2 : Fin ((56 + 15) / 16)) ⟨14, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) / 16)) ⟨14, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark85
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) /
        16)) ⟨14, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) / 16)) ⟨14, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice2Cell15 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (2 : Fin ((56 + 15) / 16)) ⟨15, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) / 16)) ⟨15, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark86
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) /
        16)) ⟨15, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) / 16)) ⟨15, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice2 : ∀ j : Fin (indexSliceWidth 56 (2 : Fin ((56 + 15) / 16))),
    Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice (2 : Fin ((56 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row039From000Slice2Cell0
  · exact Row039From000Slice2Cell1
  · exact Row039From000Slice2Cell2
  · exact Row039From000Slice2Cell3
  · exact Row039From000Slice2Cell4
  · exact Row039From000Slice2Cell5
  · exact Row039From000Slice2Cell6
  · exact Row039From000Slice2Cell7
  · exact Row039From000Slice2Cell8
  · exact Row039From000Slice2Cell9
  · exact Row039From000Slice2Cell10
  · exact Row039From000Slice2Cell11
  · exact Row039From000Slice2Cell12
  · exact Row039From000Slice2Cell13
  · exact Row039From000Slice2Cell14
  · exact Row039From000Slice2Cell15

theorem Row039From000Slice3Cell0 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (3 : Fin ((56 + 15) / 16)) ⟨0, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (3 : Fin ((56 + 15) / 16)) ⟨0, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark87
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (3 : Fin ((56 + 15) /
        16)) ⟨0, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (3 : Fin ((56 + 15) / 16)) ⟨0, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice3Cell1 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (3 : Fin ((56 + 15) / 16)) ⟨1, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (3 : Fin ((56 + 15) / 16)) ⟨1, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark88
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (3 : Fin ((56 + 15) /
        16)) ⟨1, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (3 : Fin ((56 + 15) / 16)) ⟨1, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice3Cell2 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (3 : Fin ((56 + 15) / 16)) ⟨2, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (3 : Fin ((56 + 15) / 16)) ⟨2, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark89
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (3 : Fin ((56 + 15) /
        16)) ⟨2, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (3 : Fin ((56 + 15) / 16)) ⟨2, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice3Cell3 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (3 : Fin ((56 + 15) / 16)) ⟨3, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (3 : Fin ((56 + 15) / 16)) ⟨3, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark90
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (3 : Fin ((56 + 15) /
        16)) ⟨3, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (3 : Fin ((56 + 15) / 16)) ⟨3, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice3Cell4 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (3 : Fin ((56 + 15) / 16)) ⟨4, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (3 : Fin ((56 + 15) / 16)) ⟨4, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark91
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template177
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (3 : Fin ((56 + 15) /
        16)) ⟨4, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (3 : Fin ((56 + 15) / 16)) ⟨4, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice3Cell5 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (3 : Fin ((56 + 15) / 16)) ⟨5, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (3 : Fin ((56 + 15) / 16)) ⟨5, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark92
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template178
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (3 : Fin ((56 + 15) /
        16)) ⟨5, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (3 : Fin ((56 + 15) / 16)) ⟨5, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice3Cell6 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (3 : Fin ((56 + 15) / 16)) ⟨6, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (3 : Fin ((56 + 15) / 16)) ⟨6, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark93
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template178
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (3 : Fin ((56 + 15) /
        16)) ⟨6, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (3 : Fin ((56 + 15) / 16)) ⟨6, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice3Cell7 : Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice
    (3 : Fin ((56 + 15) / 16)) ⟨7, by decide⟩)) := by
  have h : checkedMarkGluingCellOK block root (blockIndex 39) (Row039From000Column (indexAfter
    (n := 95) 39 (indexFromSlice (3 : Fin ((56 + 15) / 16)) ⟨7, by decide⟩)))
      EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part001.mark39
        EN.Certificate.ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.FlagMarks.Part003.mark94
        ReplayGluingRows.Block324.SharedRowsc2abe0806c6e.Templates.Part0005.template178
      (Row039From000Witnesses[(indexAfter (n := 95) 39 (indexFromSlice (3 : Fin ((56 + 15) /
        16)) ⟨7, by decide⟩)).val]?.getD [])
      (Row039From000[(indexAfter (n := 95) 39 (indexFromSlice (3 : Fin ((56 + 15) / 16)) ⟨7, by
        decide⟩)).val]?.getD ([], [])).1 = true := by
    decide +kernel
  exact treeMaskGluingCellOK_of_checkedMarks _ _ _ _ _ _ _ _ _ h

theorem Row039From000Slice3 : ∀ j : Fin (indexSliceWidth 56 (3 : Fin ((56 + 15) / 16))),
    Row039From000Claim (indexAfter (n := 95) 39 (indexFromSlice (3 : Fin ((56 + 15) / 16)) j)) := by
  intro j
  fin_cases j
  · exact Row039From000Slice3Cell0
  · exact Row039From000Slice3Cell1
  · exact Row039From000Slice3Cell2
  · exact Row039From000Slice3Cell3
  · exact Row039From000Slice3Cell4
  · exact Row039From000Slice3Cell5
  · exact Row039From000Slice3Cell6
  · exact Row039From000Slice3Cell7

theorem Row039From000Tail : ∀ j : Fin 56, Row039From000Claim (indexAfter (n := 95) 39 j) := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact Row039From000Slice0
  · exact Row039From000Slice1
  · exact Row039From000Slice2
  · exact Row039From000Slice3

theorem Row039From000Check : ∀ j : Fin 95, 39 ≤ j.val + 0 → Row039From000Claim j := by
  intro j hupper
  exact forallFin_of_offset (start := 39) Row039From000Tail j hupper


theorem Row039From000OK (j : Fin 95) (hupper : 39 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 39).val] = some F ∧
      decodeFlag root block.flags[(Row039From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row039From000[j.val]?.getD ([], [])).1 :=
  treeMaskGluingCellOK_sound block root rootTree _ _ _ _ _ _ (Row039From000Check j hupper)

end EN.Certificate.ReplayGluingRows.Block324.Rows032From000
end
