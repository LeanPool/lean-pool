/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Certificate.Numeral

meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Replay.ReplayPlan000325
meta import LeanPool.ErdosNesetril.Replay.ReplayLiteral
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge08Part0001Slice051
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge03Part0119Slice013
public import LeanPool.ErdosNesetril.Certificate.ReplayMergePageWindow
public import LeanPool.ErdosNesetril.Replay.PrefixCheckMain
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge08Part0002DataPage000

public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge08Part0002DataPage036

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

/- ENReplay.Coefficients.Merge08Part0002Slice011 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice011



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage011.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 5224).take 418) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice010.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice011.rows).drop 104).take 418 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 104 418
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice010.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice011.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 1370).take 382) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice002.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.rows).drop 346).take 382 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 346 382 (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice002.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 800
    (certificateNumeral% "119846208795925816307038150575156456948672518071260494040246815135921\
    8327636404348942381529123786332105211099203078676449738343190965163607900045922745017212\
    7060676588034563794022042289915432994704911099971186599827143871516073794753734029677606\
    2261256035228507514114093103495123392318788032476515525100964136")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 5224).take 418)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 1370).take 382) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice011
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice012



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage012.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 5642).take 450) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice011.rows).drop 10).take 450 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 10 450 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice011.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 1752).take 186) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.rows).drop 216).take 186 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 216 186 (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 636
    (certificateNumeral% "712187608961958514649540387617919853868915946302923070704178802758912\
    1505257489627736302295781595807811958496375448517884501549603602391834308048869940195419\
    4312737248539822318385596460959624286265534561544480877779571671373582916528731083527491\
    01790886647570217827147252532953269274708761018838282143402")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 5642).take 450)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 1752).take 186) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice012
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice013



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage013.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 6092).take 450) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice011.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice012.rows).drop 460).take 450 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 460 450 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice011.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice012.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 1938).take 138) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.rows).drop 402).take 138 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 402 138 (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 588
    (certificateNumeral% "295856991630831789074596816857504558472060626916773084983208232751026\
    8851106065654706856724097106037035388622449658059672626989002061355493543766985926632453\
    2205193331208189179164213881820735620877373217593795974213869506204339230614926046127531\
    871583872116804263137582271399980461399618865674719287018826368")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 6092).take 450)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 1938).take 138) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice013
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice014



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage014.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 6542).take 442) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice012.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice013.rows).drop 398).take 442 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 398 442 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice012.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice013.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 2076).take 225) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.rows).drop 28).take 225 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 28 225 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 667
    (certificateNumeral% "102751004174421865586514768127425085945053702668079331154874885871799\
    0143429394495230416251262316255902862234122723362175665699858530784352258672301453302314\
    0414093534569422562004889829549778184292937345111389991994830281370558117572417531269886\
    4836077476416015139282254741966582900971820468489517817810954794")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 6542).take 442)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 2076).take 225) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice014
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice015



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage015.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 6984).take 341) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice013.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice014.rows).drop 328).take 341 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 328
    341 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice013.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice014.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 2301).take 462) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice005.rows).drop 253).take 462 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 253
    462 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice005.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 803
    (certificateNumeral% "170141436254788427979333244338915941389741570318790418076925445137487\
    7215525307329919882550791926690630770205502508825457683841666646686964374236838226493996\
    8401168699200302781835496298866239253655279060088076978909587782027380577102745823109352\
    18486295316314972717942143886922239461077787147064666")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 6984).take 341)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 2301).take 462) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice015
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice016



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage016.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 7325).take 232) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice014.rows).drop 157).take 232 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 157
    232 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice014.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 2763).take 384) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice005.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.rows).drop 203).take 384 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 203 384
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice005.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 616
    (certificateNumeral% "499187807031569084768284475959804101509398933466273355723143218529925\
    2928630467884746728919874691475657095988231954674361278586323739171284150168806528877239\
    6927692975931560256915543362827436722458349654351983807774846080529389283280347334823398\
    19894883166979413")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 7325).take 232)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 2763).take 384) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice016
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice017



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage017.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 7557).take 458) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice014.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice015.rows).drop 389).take 458 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 389 458
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice014.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice015.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 3147).take 201) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.rows).drop 75).take 201 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 75 201 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 659
    (certificateNumeral% "468127818364086915113680758521012571988429782891210889780185145033050\
    8961871098365306052568603677004238909024283232287006642885270816156021574068898880729628\
    9531077501075934357366961832460320928764845622372189110240870749707154130692528711918247\
    0371626022736935984752642133718321162522883962162162362875904")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 7557).take 458)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 3147).take 201) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice017
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice018



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage018.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 8015).take 401) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice015.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice016.rows).drop 335).take 401 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 335 401 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice015.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice016.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 3348).take 363) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.rows).drop 276).take 363 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 276 363 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 764
    (certificateNumeral% "704969228208409830213169337342744283925619127965194410406846169150665\
    5995173835998306614033520059172461765620870863920747796688745813912792562634723421872946\
    7547215328961676432926542197095515022013547618779721024118042603100894740928958880391611\
    39339205339958694232616729449853972215108538867083728562159616")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 8015).take 401)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 3348).take 363) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice018
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice019



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage019.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 8416).take 483) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice016.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice017.rows).drop 224).take 483 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 224 483 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice016.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice017.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 3711).take 207) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.rows).drop 127).take 207 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 127 207 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 690
    (certificateNumeral% "468147914380851698793809134456290363181295489205223495153442430310719\
    7894438313871654469212928436003819181744654396694895445142034878085174493759827275232782\
    6929444527977441529854433421698027725550342667187082546761847756562224993023487348660582\
    6005449263223349387306857502605108284196907321937275590628693")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 8416).take 483)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 3711).take 207) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice019
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice020



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage020.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 8899).take 368) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice017.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice018.rows).drop 195).take 368 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 195
    368 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice017.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice018.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 3918).take 321) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.rows).drop 334).take 321 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 334 321 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 689
    (certificateNumeral% "141052561697973065318349362359710180934258462793815499901100893685532\
    3499191042501800997310099743889196686734433376582300997295469665493834556388932097771254\
    0643812723977091002567735551162433738548193696997601217446703664141011337569402422162359\
    53648470992786193543755143792437893929403141412880384")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 8899).take 368)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 3918).take 321) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice020
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice021



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage021.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 9267).take 330) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice018.rows).drop 51).take 330 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 51
    330 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice018.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 4239).take 304) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.rows).drop 143).take 304 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 143 304 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 634
    (certificateNumeral% "438317904027674901430853703458280992131957990786505628858408053327426\
    6486687445709912820035892967746374799144089342970818442858425902576805383434795419109620\
    98680934477133671208064208965373665622710685623735637")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 9267).take 330)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 4239).take 304) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice021
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice022



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage022.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 9597).take 451) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice018.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice019.rows).drop 381).take 451 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 381 451
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice018.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice019.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 4543).take 259) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice009.rows).drop 447).take 259 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 447
    259 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice009.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 710
    (certificateNumeral% "299498933393896300660898365825204946802956284042791630642724705094431\
    6917897129811940022849809207144981339259632322541376178000880029316735770431590352446743\
    8850447811632921054683958045873844518052565189559123112363164338424910671470900571561822\
    698433961797770625764282448655597901216490826533164046675345408")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 9597).take 451)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 4543).take 259) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice022
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice023



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage023.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 10048).take 442) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice019.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice020.rows).drop 320).take 442 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 320 442 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice019.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice020.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 4802).take 367) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice009.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.rows).drop 194).take 367 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 194 367
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice009.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 809
    (certificateNumeral% "114228364368945883532345286833804189844995164801500697628499891654980\
    3404302082851576801864709023834563157218131034901109421120709219642996642502089389013591\
    5669933202410847285700861106661208828198646411304117575863809178847610589096245529988648\
    5521732934208517151007758009041327346533086668754749668326681242")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 10048).take 442)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 4802).take 367) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice023
end
end

/- ENReplay.Coefficients.Merge08Part0002Slice024 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice024



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage024.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 10490).take 275) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice020.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice021.rows).drop 250).take 275 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 250 275 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice020.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice021.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 5169).take 438) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.rows).drop 49).take 438 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 49 438 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 713
    (certificateNumeral% "119654097361622332474461442630600793626209637773646420444223317080620\
    4986109139680008613642128282768957517636401110629501138209972526088931370391620862486085\
    8268732568520675705628294787535046374212709469471629726273263987620662753421947434870557\
    7251616593872274124703252273181624437874337847679536014765468330")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 10490).take 275)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 5169).take 438) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice024
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice025



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage025.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 10765).take 276) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice021.rows).drop 13).take 276 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 13 276 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice021.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 5607).take 476) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice011.rows).drop 487).take 476 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 487 476 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice011.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 752
    (certificateNumeral% "103797586976701092659052127081455229905774152584373526989959898300385\
    3370902879171374541290985047417554154074542665738540831823376903445886898503533281489648\
    0283598684637602328563896327789982509893393867998579755234217112201038625778643954684272\
    2105248371151096269103552888430288339761190229")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 10765).take 276)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 5607).take 476) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice025
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice026



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage026.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 11041).take 321) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice021.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice022.rows).drop 289).take 321 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 289
    321 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice021.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice022.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 6083).take 374) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice011.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.rows).drop 451).take 374 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 451 374 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice011.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 695
    (certificateNumeral% "151591068534132194714035562105045347323097661904544717171556905400282\
    7320918169931984157043944773883689523917573459799969123033243435240574115896782710234792\
    3361279506394808369018145890944514094816008414822763840412033977376786983001985130783750\
    042676523282706193768544509434288009900711338655038519479277653")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 11041).take 321)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 6083).take 374) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice026
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice027



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage027.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 11362).take 443) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice022.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice023.rows).drop 98).take 443 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 98 443 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice022.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice023.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 6457).take 192) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.rows).drop 313).take 192 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 313 192 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 635
    (certificateNumeral% "812109058891953900465169409525756304702815383912111112688236738878749\
    3074741218266294534835426821539564746447660492762197347925026379042450392494951165989468\
    1624025559801490113909954615036140998008087145568948365111699995848320090650745970056371\
    2868691790676162875623474065249196928492901")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 11362).take 443)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 6457).take 192) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice027
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice028



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage028.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 11805).take 430) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice023.rows).drop 29).take 430 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 29 430 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice023.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 6649).take 254) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice013.rows).drop 505).take 254 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 505
    254 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice013.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 684
    (certificateNumeral% "119844837454571804995153302778208510220700237836244807617704330694565\
    3522168348763921475340412051787465942587502858670271306161423873017139176456566583753492\
    8618783325241320050035635819525408985735042184200874695898243828407043953654857940174727\
    7810005950072038772972194192307693729379738351832806280998682624")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 11805).take 430)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 6649).take 254) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice028
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice029



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage029.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 12235).take 349) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice023.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice024.rows).drop 459).take 349 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 459 349 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice023.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice024.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 6903).take 410) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice013.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice014.rows).drop 247).take 410 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 247 410
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice013.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice014.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 759
    (certificateNumeral% "110776676329965607899532511460896024093538902226346652556687240320453\
    2173624393385446925691981017593850183570178166172923843359689549593359383419782482134615\
    4062708312362666598014850759374231146248589663812103279214269222047539402610872906766879\
    8695844928563572948893306580360818735052374710250227890825888")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 12235).take 349)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 6903).take 410) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice029
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice030



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage030.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 12584).take 154) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice024.rows).drop 296).take 154 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 296 154 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice024.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 7313).take 498) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice014.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice015.rows).drop 145).take 498 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 145 498 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice014.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice015.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 652
    (certificateNumeral% "164126545058077837518711104557744327993500430731454811570675719078875\
    1462928980268480216381834090148834461749250222698945613255122249733391590881418222618434\
    2043491761038796893415678217949075979280076985707874136372891343109072267298590077365145\
    37071725992429569099972935099251038602042698254549271044248917")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 12584).take 154)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 7313).take 498) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice030
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice031



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage031.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 12738).take 272) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice024.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice025.rows).drop 450).take 272 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 450 272 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice024.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice025.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 7811).take 491) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice015.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice016.rows).drop 131).take 491 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 131 491 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice015.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice016.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 763
    (certificateNumeral% "599679074217697232831594932165590056111985691244772042921895859068320\
    6656733154647467553288765392351921978841014643909133717040927653510652984813890559795898\
    6804100811115509130789413263445037684891758474761220102294541629678779867137564172381155\
    16979490973544170809166065949954190227688791417818170986419541")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 12738).take 272)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 7811).take 491) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice031
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice032



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage032.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 13010).take 304) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice025.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice026.rows).drop 210).take 304 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 210
    304 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice025.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice026.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 8302).take 477) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice016.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.rows).drop 110).take 477 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 110
    477 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice016.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 781
    (certificateNumeral% "299066025964365229406126718464757529979155375672172653419713369353536\
    7642999392880522839227061999062055807020009590334287152004428501095850638011075032313380\
    3151715526957021683325402393286604317493633733620509127526338991906678517073155127683659\
    616696411916642368142970949914035962193419891711155834792350344")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 13010).take 304)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 8302).take 477) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice032
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice033



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage033.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 13314).take 375) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice026.rows).drop 2).take 375 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 2 375
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice026.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 8779).take 317) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.rows).drop 75).take 317 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 75
    317 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 692
    (certificateNumeral% "116979709122202368402415150850076565565555775458414608117774649283628\
    9622692779083457845202009280055378189649521607615832632989271223993138464627092343511972\
    1744733555277464195557998123128094064076838179057144160846066608708642265715041011310777\
    1976196079746656233608459674049883236605025697820342257079113045")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 13314).take 375)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 8779).take 317) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice033
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice034



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage034.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 13689).take 354) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice026.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice027.rows).drop 377).take 354 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 377 354
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice026.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice027.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 9096).take 366) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice018.rows).drop 392).take 366 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 392 366
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice018.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 720
    (certificateNumeral% "104919579098565028734527634783881386679499678020511518262188287018298\
    1513028780630865421233429883201986065060917995957634100279631976094334627946001362985156\
    2085370934495935494122011698543207417735098546660152320674309374048700749365240291222160\
    1285781314045433302488598820570010376716487374531042899263836518")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 13689).take 354)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 9096).take 366) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice034
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice035



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage035.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 14043).take 321) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice027.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice028.rows).drop 219).take 321 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 219 321 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice027.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice028.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 9462).take 413) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice018.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice019.rows).drop 246).take 413 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 246 413 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice018.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice019.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 734
    (certificateNumeral% "318102708371864682342525209376935957559591237934839691468788103986139\
    7967549747167421260719088620999810576459202594375304248050341702774166704316565745747531\
    0637016810033840430401665714651695654851256093843319393817801366641346922499887104446516\
    99314294123336436940470563056762485286426")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 14043).take 321)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 9462).take 413) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice035
end
end

/- ENReplay.Coefficients.Merge08Part0002Slice036 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice036



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage036.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 14364).take 298) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice028.rows).drop 28).take 298 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 28 298 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice028.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 9875).take 421) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice019.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.rows).drop 147).take 421 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 147 421 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice019.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 719
    (certificateNumeral% "118394850233588883471412935777585434963386413548461978730864018683625\
    6008621548238257186806109124485730867223703570148941117905648653660754119141741777478801\
    8864525952749426827835900466682679855472980379833493291507869215967308224395508168133105\
    5419440622791278973097158939310008065770362284674496769197167957")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 14364).take 298)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 9875).take 421) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice036
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice037



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage037.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 14662).take 268) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice028.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice029.rows).drop 326).take 268 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 326 268 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice028.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice029.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 10296).take 346) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.rows).drop 56).take 346 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 56 346 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 614
    (certificateNumeral% "186893870653842797855401713270304976270674419441195001947653110320648\
    4228379427989545412525564396534977138221696435272652863392276378328185598184541822271846\
    9446022349620034564307026722605267039712156975561493181719020654127037879872008381227078\
    35076159444583046680878409977879975626658548735649240157104804")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 14662).take 268)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 10296).take 346) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice037
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice038



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage038.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 14930).take 247) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice029.rows).drop 82).take 247 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 82 247 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice029.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 10642).take 342) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice021.rows).drop 402).take 342 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 402
    342 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice021.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 589
    (certificateNumeral% "104912108507193055387474986278736195284722471065934723372824134847496\
    5493532069472460394266728226384676487832616841872485105250392972108013043978520593540151\
    3797816335739888146979711226407825592576640327736025713142822883106689339706382914300138\
    2133144697371491534124491230759820504565876197963593056838309205")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 14930).take 247)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 10642).take 342) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice038
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice039



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage039.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 15177).take 298) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice029.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice030.rows).drop 329).take 298 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 329
    298 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice029.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice030.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 10984).take 433) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice021.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice022.rows).drop 232).take 433 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 232 433
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice021.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice022.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 731
    (certificateNumeral% "118791833624888546746744154749814415826471716073323573890452678337507\
    7152745856911445473223859195732179494127834246789420609018243756081584021126021205983107\
    1261187612096077633371050781586214739100128832607725280470138412810360424853936171376999\
    0905555240855135612601335502259759374112484238318018171944457573")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 15177).take 298)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 10984).take 433) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice039
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice040



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage040.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 15475).take 275) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice030.rows).drop 115).take 275 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 115
    275 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice030.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 11417).take 384) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice022.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.rows).drop 153).take 384 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 153 384 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice022.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 659
    (certificateNumeral% "102891338943317000336538402725015542815087582981214360179978138875007\
    5065605860171968733518517649421750466359669541794518589526039870391402634857613936648881\
    8459741236797423100968716430853320118680777469966939109248476635247117585580662294348900\
    4755131848294855689656392716445916789274467401210401743349743616")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 15475).take 275)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 11417).take 384) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice040
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice041



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage041.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 15750).take 253) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice030.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice031.rows).drop 390).take 253 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 390 253
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice030.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice031.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 11801).take 448) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.rows).drop 25).take 448 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 25 448 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 701
    (certificateNumeral% "119845948477623644141974153317935754981136622551413344441034767645824\
    6513028658543988852711383739254909819999387094276426768298681331128213901965137956167350\
    7384471189471513398655614034037916503986990491385521288199430474195087616603859194866487\
    5449037747009313819745918724129676730768285615166141012868504210")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 15750).take 253)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 11801).take 448) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice041
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice042



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage042.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 16003).take 270) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice031.rows).drop 131).take 270 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 131 270
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice031.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 12249).take 421) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice024.rows).drop 473).take 421 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 473 421 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice024.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 691
    (certificateNumeral% "697034140136223105668024940207374855683839771300729140850732611535210\
    5094154914550145200471192569354283983884866416716804772162271035520407059993246809697779\
    2252197105505760495528371208282052432980008637505461017088825928371846811193855959856444\
    80324960602807714408662597933820389931657738439783521539410")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 16003).take 270)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 12249).take 421) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice042
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice043



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage043.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 16273).take 357) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice031.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice032.rows).drop 401).take 357 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 401 357 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice031.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice032.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 12670).take 399) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice024.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.rows).drop 382).take 399 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 382
    399 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice024.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 756
    (certificateNumeral% "727025461216921738199554922769452697614112650420428079812094205860995\
    1627947844337077911026358805767471432474907379080208429018734438624339283763824353746612\
    1042185636797747912741995998144245219335521065722870100038575624508159539129435669324330\
    91870121207913301534109957771021232471147239353487432489194837")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 16273).take 357)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 12670).take 399) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice043
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice044



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage044.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 16630).take 375) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice032.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.rows).drop 246).take 375 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 246 375 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice032.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 13069).take 349) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.rows).drop 269).take 349 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 269 349
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 724
    (certificateNumeral% "297384891575565852855678926026148883032302876960207375945859839745548\
    5493042762740428775314848148310852824722923862751408496274656492717641244518229707661315\
    7497240166563738404605210493121956627660857083875580282122773683431864065940236985957994\
    153091940587704334512876409533940284180645385981966641230402837")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 16630).take 375)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 13069).take 349) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice044
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice045



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage045.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 17005).take 270) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.rows).drop 109).take 270 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 109 270 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 13418).take 374) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.rows).drop 106).take 374 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 106 374
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 644
    (certificateNumeral% "283985603996752587575923991694031436158168708817546754890351793508723\
    1868881855316855117330335426456587623744337280863669689649213040980596770453982323429512\
    7749812514758005903523630791003162969696504370601375053633775131026235278435810436793155\
    733519393047407718290594722811109484655196756441889329423530")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 17005).take 270)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 13418).take 374) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice045
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice046



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage046.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 17275).take 361) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.rows).drop 379).take 361 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 379
    361 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 13792).take 331) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.rows).drop 480).take 331 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 480 331 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 692
    (certificateNumeral% "223230906608064104271738725466169573535904406323204919408777331700803\
    8515571844294161458550973005372554340979389651798405808197682846992733693591372597197901\
    9135624245534436535884865034293328468037683199034401390242766660601637270510957155486483\
    3730540415577970845522454465403558247188015023633204561")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 17275).take 361)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 13792).take 331) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice046
end
end
