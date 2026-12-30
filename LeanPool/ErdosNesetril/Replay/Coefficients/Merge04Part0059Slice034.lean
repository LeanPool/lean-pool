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
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge08Part0002DataPage036
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge08Part0002DataPage060
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge01Part0476Slice010
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0961
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge03Part0118
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge03Part0116
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge02Part0240Slice015
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge02Part0241Slice005
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge02Part0241Slice032
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge02Part0242Slice008
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge02Part0242Slice038
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge02Part0243Slice008
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge02Part0243Slice033
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge02Part0243Slice055
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge08Part0002Slice011

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

/- ENReplay.Coefficients.Merge08Part0002Slice047 -/
section
/- ENReplay.Coefficients.Merge08Part0002Slice047 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice047



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage047.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 17636).take 439) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.rows).drop 228).take 439 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 228 439
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.prefixPageLength (by decide))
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
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 14123).take 191) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.rows).drop 299).take 191 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 299 191 (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.prefixPageLength)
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

theorem checked : ReplayPlan000325.merge 630
    (certificateNumeral% "562328253330905977064521781431176955067719464858342308802117717752074\
    4911071384881185900646174556685018839830303229709062716173496943058658992784354165289388\
    4094868395960909575768067418537589676411239977371083836985428512650480230578498111963471\
    11055380466583073407939530975986533707487382441655672684675072")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 17636).take 439)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 14123).take 191) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice047
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice048



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage048.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 18075).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.rows).drop 155).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 155 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.prefixPageLength (by decide))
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
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 14314).take 145) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.rows).drop 490).take 145 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 490 145 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.prefixPageLength (by decide))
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

theorem checked : ReplayPlan000325.merge 657
    (certificateNumeral% "219458408941867744306250584096089317435781116448373837729109315037155\
    8691878576491061280242231838711859254857217819086145321385053240477527380643864246672186\
    2059273750194432610819914247218516355085091085689642063389143349801071634811380703919972\
    996189804360546481947122332276357373528171367654785762197632")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 18075).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 14314).take 145) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice048
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice049



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage049.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 18587).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.rows).drop 155).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 155 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.prefixPageLength (by decide))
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
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 14459).take 268) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.rows).drop 123).take 268 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 123 268 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.prefixPageLength (by decide))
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

theorem checked : ReplayPlan000325.merge 780
    (certificateNumeral% "119844751739109856863902952272349646755192244041568856219877134944112\
    7785955864258196660267549566640129958656846391400514468288824193264987885374612294397869\
    2756132306503725466582533546267049519146641842218927659704941859721320647332322232309664\
    5661600606263071825480647559605781238673297139006811310320157186")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 18587).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 14459).take 268) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice049
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice050



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage050.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 19099).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.rows).drop 155).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 155
    512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.prefixPageLength (by decide))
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
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 14727).take 247) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.rows).drop 391).take 247 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 391
    247 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.prefixPageLength (by decide))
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
    (certificateNumeral% "898901442066728606731764523821220134288134900841380729545949476002106\
    3416153850577700835677502666813101878994097323529826583234358824384710581567833511421778\
    5044627635675171350243582517537176583840069306742769687884769453998397350129186437040600\
    283639258138666272760843272391705942378096837967173500722129578")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 19099).take 512)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 14727).take 247) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice050
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice051



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage051.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 19611).take 317) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.rows).drop 155).take 317 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 155
    317 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.prefixPageLength (by decide))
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
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 14974).take 418) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.rows).drop 126).take 418 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 126 418
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.prefixPageLength (by decide))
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

theorem checked : ReplayPlan000325.merge 735
    (certificateNumeral% "105043184767932013368517545197569021160756196690096881862812113895836\
    6733201465188934292900847946214537247869775869181170075518622797628939768112538862197448\
    5952415265024139883345573690277240049202001227409053698689430380482896912043505847796009\
    0557919863117932727693216439459902859713915804895051696971459104")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 19611).take 317)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 14974).take 418) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice051
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice052



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage052.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 19928).take 347) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.rows).drop 472).take 347 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 472 347
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.prefixPageLength (by decide))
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
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 15392).take 426) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.rows).drop 32).take 426 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 32 426 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.prefixPageLength (by decide))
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

theorem checked : ReplayPlan000325.merge 773
    (certificateNumeral% "116993423637847927813714193922774878160535691901549045112649493461063\
    4957420555072889869298169196346406757925444189416352187268647417132545669493666610459389\
    4234425503293534087216876725147137136960300147715724554875835194133563943560056598677360\
    0980152773718773359603318081362695824404390278431626312159946069")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 19928).take 347)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 15392).take 426) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice052
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice053



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage053.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 20275).take 317) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.rows).drop 307).take 317 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 307 317 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.prefixPageLength (by decide))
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
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 15818).take 408) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.rows).drop 458).take 408 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 458 408 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.prefixPageLength (by decide))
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

theorem checked : ReplayPlan000325.merge 725
    (certificateNumeral% "112445371314634977011448012361381019249689102720787893549144677456190\
    1071380638463025622080088872057289114893330698003746265352803427827548472801499163178805\
    6117283892271037745477013184540564324892033816189075822632376447577424507602905926244217\
    1981982458328692264934228623892992109314169995443234988913953112")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 20275).take 317)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 15818).take 408) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice053
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice054



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage054.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 20592).take 318) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.rows).drop 112).take 318 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 112 318 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.prefixPageLength (by decide))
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
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 16226).take 431) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.rows).drop 354).take 431 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 354 431 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.prefixPageLength (by decide))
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

theorem checked : ReplayPlan000325.merge 749
    (certificateNumeral% "169352627730223778705825320295135455004281974015418800125470521957343\
    7557105791184712259250022798056774650889907828702338397164536635051310476530620113652404\
    7198265064385420654612773202242156732042568464551349262067517661933958103006028861887137\
    50710388850122968750235252425015676863401869581942125336472234")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 20592).take 318)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 16226).take 431) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice054
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice055



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage055.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 20910).take 387) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.rows).drop 430).take 387 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 430 387 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.prefixPageLength (by decide))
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
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 16657).take 432) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.rows).drop 273).take 432 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 273
    432 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.prefixPageLength (by decide))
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

theorem checked : ReplayPlan000325.merge 819
    (certificateNumeral% "108609937730974577015392613307691593411836959107461986023923354744554\
    0145605273119150581068628345818870421290843800898816462833351577102132176597163124758352\
    4167861539473487203787182794395209577991669779434552646947592031363331130762179464508913\
    0139261567985580690966301734046950012567292945682441078698289514")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 20910).take 387)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 16657).take 432) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice055
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice056



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage056.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 21297).take 370) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.rows).drop 305).take 370 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 305
    370 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.prefixPageLength (by decide))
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
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 17089).take 435) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.rows).drop 193).take 435 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 193 435
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.prefixPageLength (by decide))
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

theorem checked : ReplayPlan000325.merge 805
    (certificateNumeral% "973750015052118670614754352711533721009177393549538804662146997948828\
    0866952575223524944174549802763488564299065851626804820336132256341182504552315917163624\
    8374125635395205262819853490126315071196921113399723171578659114730658597126892536564426\
    060328387101480306679714339253119761673004986544480257235921578")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 21297).take 370)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 17089).take 435) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice056
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice057



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage057.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 21667).take 366) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.rows).drop 163).take 366 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 163 366
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.prefixPageLength (by decide))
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
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 17524).take 410) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.rows).drop 116).take 410 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 116 410 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 776
    (certificateNumeral% "945400841636002556703588352169560404055910313545610348489464922128438\
    8919176851833460921174269839145717313976816473813541807496347896497359614212602707585676\
    9159935921271798720121205758848259422210145481816108695754692303184037401167505341214438\
    490354896689594685207137751613079119363423917295572031427471882")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 21667).take 366)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 17524).take 410) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice057
end
end

/- ENReplay.Coefficients.Merge08Part0002Slice058 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice058



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage058.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 22033).take 391) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.rows).drop 17).take 391 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 17 391 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.prefixPageLength (by decide))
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
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 17934).take 378) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.rows).drop 14).take 378 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 14 378 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 769
    (certificateNumeral% "119829567739930566073197632306597533461241635234854253309567836233038\
    8934639041515282671469324116282826391655729245157658932636089028393323069084209786362006\
    6280460103864708121087563690791091516610954038887157234939649471695824367916403173504120\
    3678200520397491635175720545533894395990205178235262640059995544")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 22033).take 391)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 17934).take 378) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice058
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice059



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage059.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 22424).take 332) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.rows).drop 408).take 332 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 408 332 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.prefixPageLength (by decide))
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
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 18312).take 436) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows).drop 392).take 436 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 392 436 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 768
    (certificateNumeral% "285128614528436138798286297353656347424962746840543555062225909785008\
    5302084585160459013802434013871874564065894533206123621643287198131221853221937293791862\
    1946909490019279050999767583523685052411453501785306425670602704864155382433858413584651\
    800544913579002748419539989844802489551134056357412512503343638")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 22424).take 332)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 18312).take 436) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice059
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice060



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage060.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 22756).take 427) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.rows).drop 228).take 427 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 228 427 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 18748).take 314) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows).drop 316).take 314 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 316
    314 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 741
    (certificateNumeral% "107807914151274234383988037662219713025958050986546681159097873285702\
    8371616642774372782022633274638274100730502943869503982887025008741320842049904495509585\
    7076021870322879436462254968135033280795797385530065287511955645325700592850337879733361\
    3444824742053691545163213975356598656489710285255946570823663785")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 22756).take 427)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 18748).take 314) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice060
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice061



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage061.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 23183).take 405) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.rows).drop 143).take 405 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 143
    405 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 19062).take 358) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows).drop 118).take 358 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 118
    358 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 763
    (certificateNumeral% "224766557563548064976413936942321107243675225311360849856446943945428\
    8081206205385098253358986739542461483739357867807480705179028461295874661197342871665868\
    9091517853294683649866360744711460761171454709068690866083382922304723863624814916405883\
    292627032913313413261832643887428575680591881447765093251635234")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 23183).take 405)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 19062).take 358) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice061
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice062



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage062.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 23588).take 411) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.rows).drop 36).take 411 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 36
    411 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 19420).take 350) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows).drop 476).take 350 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 476 350
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 761
    (certificateNumeral% "140995691199429819052718870895629676859038677956603275637080445721723\
    1073312911811242383813811594265917196303761140989384912941782928832678786242402576241147\
    1499964599341038262439504063788219620979226030644248135101129580447391662783615121354881\
    48467407529155570238350670992962609802472781128547608601921058")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 23588).take 411)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 19420).take 350) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice062
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice063



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage063.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 23999).take 411) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows).drop 447).take 411 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 447 411
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 19770).take 295) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows).drop 314).take 295 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 314 295 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 706
    (certificateNumeral% "108555398471777031457733220956283276571559652650399233957042157563449\
    2660745530191198629219994088753235580146354164963706219633495548358046172613506342580361\
    4104660817191965041527287160145826237341272914875590079863382849916566305786495261132152\
    4063590176312543360607321460041121627773282973259662315583738376")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 23999).take 411)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 19770).take 295) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice063
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice064



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage064.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 24410).take 395) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows).drop 346).take 395 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 346 395 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 20065).take 332) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows).drop 97).take 332 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 97 332 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 727
    (certificateNumeral% "297745738065684192844404592839668131070686978210278759148367073469151\
    1849174596256447413567430411405663344036051227002079355226172354767630808575572819901962\
    0599515264990259882880985201907494801206527567959525393944050744334100193261182061450910\
    006061643036962625641941825817068233890262266927557994353150310")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 24410).take 395)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 20065).take 332) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice064
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice065



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage065.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 24805).take 419) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows).drop 229).take 419 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 229 419 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 20397).take 388) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows).drop 429).take 388 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 429 388 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 807
    (certificateNumeral% "119471330983843314438216671817848176273806963525639018553748991286761\
    4831845576976580431339448188909691937328160238594069989202998518327333601764718637410026\
    4325721417010444122524026776189816931314325742188535854287088028699442054356482117462527\
    2071107470064156858509102658949499927799188443170054955183155802")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 24805).take 419)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 20397).take 388) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice065
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice066



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage066.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 25224).take 420) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows).drop 136).take 420 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 136 420
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 20785).take 400) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows).drop 305).take 400 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 305 400
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 820
    (certificateNumeral% "740086887229352333623059053984182743609895572139388520280033793787718\
    5197959659000048909851300886264318070942714820459382747307430710305392331973837169440370\
    5772771332852614247875391029208974353494130170395219177187782093216049093773775073408461\
    69178086462972322313925959000493358339304060090893225429084288")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 25224).take 420)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 20785).take 400) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice066
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice067



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage067.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 25644).take 448) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows).drop 44).take 448 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 44 448
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 21185).take 321) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows).drop 193).take 321 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.two 193 321 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 769
    (certificateNumeral% "119824082157557704336615705825927384866169875645957961892309321441272\
    2706425104929212839535938843246311476274785061191978763443521889665165938513952699398612\
    6376979150188579678800559746560645377765351440653271031501540671079597545303046035369801\
    5677806342659094204535930216701996846583403201855314850585665561")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 25644).take 448)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 21185).take 321) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice067
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice068



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage068.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 26092).take 433) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows).drop 492).take 433 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.two 492 433 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 21506).take 355) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows).drop 2).take 355 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.one 2 355 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 788
    (certificateNumeral% "902375745169298305937571902632369307038348946383523467726522767158064\
    9316861502115170888021351715197954637433245741980229043584262761120878390684488715348827\
    0874182307525630476911093606932133474362616102742388498709423662263650691529822621577731\
    175292277731100737606682532951454330874880091295149594904271142")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 26092).take 433)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 21506).take 355) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice068
end
end

/- ENReplay.Coefficients.Merge08Part0002Slice069 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice069



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage069.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 26525).take 455) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows).drop 413).take 455 := by
  have h := PrefixCheckMain.two 413 455 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.prefixPageLength (by decide)
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 21861).take 387) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.rows ++
        EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows).drop 357).take 387 := by
  have h := PrefixCheckMain.two 357 387 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.prefixPageLength (by decide)
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 842
    (certificateNumeral% "107905488513510063266511133648477675892336551471776340909791350712963\
    3195312091254602742679870199626807736890826140644191540805290843641134377513822721540323\
    0153596998639193038964725354647575712302000330188230163764110008692291258605687235740994\
    8807577342998151133112070571734972692651728593524059229674185256")
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 26525).take 455)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 21861).take 387) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice069
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002Slice070



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002DataPage070.rows

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 26980).take 71) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.rows).drop 356).take 71 := by
  have h := PrefixCheckMain.one 356 71 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.prefixPageLength (by decide)
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 22248).take 49) =
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.rows).drop 232).take 49 := by
  have h := PrefixCheckMain.one 232 49 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.prefixPageLength (by decide)
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 120 14823423878870496165918638278379161063696038
    ((EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 26980).take 71)
      ((EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 22248).take 49) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge08Part0002Slice070
end
end
end

/- ENReplay.Coefficients.Merge02Part0241Slice057 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0241Slice057



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "13703849709429 -51 27023236577394688;\
    -12448152616795 -51 27023236577366016;-8447755541059 -50 27023236577362432;-2930047507395 \
    -50 27023236577361928;-7179908980091 -50 27023236577361921;-6731893586985 -49 270232365773\
    61920;64382910729 -49 27023236575297536;12819373359629 -50 27023236575268864;-304440820467\
    69 -50 27023236575265280;3358907494727 -51 27023236575264776;-6152255326645 -51 2702323657\
    5264769;10904826710741 -50 27023236575264768;4399351070051 -51 27023236573200384;-20391920\
    02273 -48 27023236573171712;34299380461993 -51 27023236573168128;-8854011001631 -50 270232\
    36573167624;15017476876567 -51 27023236573167617;1757785224813 -47 27023236573167616;-9521\
    44681229 -51 27023236571103232;22483394263333 -51 27023236571074560;-7131373037357 -51 270\
    23236571070976;1754513008439 -48 27023236571070472;22520934064447 -51 27023236571070465;35\
    19405391427 -48 27023236571070464;50167966509083 -51 27023236514480128;501764382773 -45 27\
    023236514451456;14844573550801 -51 27023236514447872;-447126020553 -48 27023236514447368;3\
    5120103345479 -51 27023236514447361;37001057590169 -51 27023236514447360;2413198681465 -4\
    9 27023236510285824;13180247721563 -50 27023236510257152;-2038158508001 -49 27023236510253\
    568;7914076399915 -50 27023236510253064;-12851146002711 -50 27023236510253057;-48674667698\
    37 -51 27023236510253056;25226109749045 -51 27023236508188672;10936064301969 -51 270232365\
    08160000;-7100087387973 -50 27023236508156416;2756612323389 -50 27023236508155912;-2352098\
    772117 -51 27023236508155905;-5873634852081 -49 27023236508155904;-225309062319 -46 270232\
    36506091520;7160375638575 -49 27023236506062848;-26332627500761 -51 27023236506059264;2347\
    7735084087 -51 27023236506058760;19614915889785 -50 27023236506058753;33617780004443 -50 2\
    7023236506058752;8299110963295 -51 27023236503994368;42327251858733 -51 27023236503965696;\
    -4511513135901 -49 27023236503962112;-8107967037237 -50 27023236503961608;-23504283986759 \
    -51 27023236503961601;1531345205801 -51 27023236503961600;30316022836457 -51 2702323650189\
    7216;3249771026789 -51 27023236501868544;-1167105823761 -49 27023236501864960;-19302536179\
    63 -50 27023236501864456;24169371778701 -51 27023236501864449;27994953360535 -49 270232365\
    01864448;-41577116574873 -51 27023236380262400;-10821188916591 -50 27023236380233728;-5384\
    10102795 -50 27023236380230144;5858012191253 -49 27023236380229640;-6259188870303 -51 2702\
    3236380229633;-35156987601891 -51 27023236380229632;15499938099149 -50 27023236376068096;1\
    0828438742613 -50 27023236376039424;29646552840347 -51 27023236376035840;-1288954834869 -4\
    8 27023236376035336;10092049278301 -51 27023236376035329;-4145792576595 -49 27023236376035\
    328;20241109396797 -51 27023236373970944;26575823032523 -51 27023236373942272;176865841261\
    03 -51 27023236373938688;-3423640354289 -51 27023236373938184;3745128721339 -51 2702323637\
    3938177;-32999149267501 -50 27023236373938176;-3096219121883 -48 27023236371873792;-158325\
    04438777 -51 27023236371845120;-12596619804521 -51 27023236371841536;-4994492803293 -49 27\
    023236371841032;-15381772412059 -51 27023236371841025;-73860947339887 -51 2702323637184102\
    4;-12601679850699 -51 27023236369776640;-17014196369229 -51 27023236369747968;-23625487153\
    541 -51 27023236369744384;-1457961225927 -48 27023236369743880;-35140448464449 -51 2702323\
    6369743873;-53678496460371 -51 27023236369743872;-778954370299 -46 27023236367679488;-5819\
    154781593 -49 27023236367650816;1384234395365 -51 27023236367647232;-13486408456373 -51 27\
    023236367646728;-14447012169591 -51 27023236367646721;-20099226943535 -48 2702323636764672\
    0;97924379045 -43 27023236363485184;-13530978466659 -51 27023236363456512;21814970028573 -\
    50 27023236363452928;13365099336497 -51 27023236363452424;5903862351515 -50 27023236363452\
    417;42265603440225 -50 27023236363452416;408221466951 -48 27023236313153536;539900970989 -\
    49 27023236313124864;-1200796619901 -50 27023236313121280;452761947905 -47 270232363131207\
    76;-508496981545 -46 27023236313120769;-3674763521853 -51 27023236313120768;164808720089 -\
    46 27023236308959232;-1677903862187 -49 27023236308930560;-5758586054593 -51 2702323630892\
    6976;-12558533391475 -51 27023236308926472;-2686152859829 -51 27023236308926465;-129197976\
    0485 -47 27023236308926464;7032417154987 -51 27023236306862080;375086473097 -50 2702323630\
    6833408;9710093213179 -51 27023236306829824;-16765123198287 -51 27023236306829320;51889631\
    04011 -51 27023236306829313;-24516002024967 -51 27023236306829312;18793508487231 -51 27023\
    236304764928;2326351412825 -49 27023236304736256;6699819717281 -51 27023236304732672;74437\
    59496221 -51 27023236304732168;6349452665939 -51 27023236304732161;4727529939747 -50 27023\
    236304732160;-3810114332659 -51 27023236302667776;-28185745287451 -51 27023236302639104;-1\
    4043840897715 -49 27023236302635520;8568347913577 -51 27023236302635016;3767931234375 -51 \
    27023236302635009;-13378911399741 -51 27023236302635008;-3366680775043 -50 270232363005706\
    24;-19963229054015 -51 27023236300541952;2068652193415 -51 27023236300538368;1529375873444\
    5 -51 27023236300537864;2916253182587 -51 27023236300537857;3538148739811 -50 270232363005\
    37856;-4534762298029 -49 27023236296376320;7728531221437 -51 27023236296347648;-5197097301\
    135 -50 27023236296344064;-1220814188797 -50 27023236296343560;194793996627 -47 2702323629\
    6343553;2848378800461 -50 27023236296343552;19943508527087 -50 27023236294279168;-11460045\
    460161 -51 27023236294250496;12393573618363 -51 27023236294246912;331765001779 -50 2702323\
    6294246408;-3571426067391 -49 27023236294246401;-20657336221617 -51 27023236294246400;-155\
    47419713153 -48 27023234635431936;-111066855128715 -51 27023234635403264;-26087271302091 -\
    50 27023234635399680;5807758538521 -49 27023234635399176;-90732711553245 -50 2702323463539\
    9169;-55154762860723727920173 -77 27023234635399168;44434817578013 -50 27023234631237632;-\
    85606560531107 -50 27023234631208960;-17821928677185 -50 27023234631205376;-7341086512754\
    1 -50 27023234631204872;42268410073129 -51 27023234631204865;17625175582790355845811 -76 2\
    7023234631204864;-20337193629917 -50 27023234564128768;-152056811788221 -51 27023234564100\
    096;-1474787415619 -46 27023234564096512;-55789555057871 -51 27023234564096008;45498942035\
    295 -51 27023234564096001;-8514864406505001571845 -75 27023234564096000;86397497491699 -5\
    1 27023234501214208;30102975367141 -49 27023234501185536;-57495161996061 -51 2702323450118\
    1952;35848153298275 -51 27023234501181448;-33867734701109 -51 27023234501181441;4265076816\
    2357074433805 -77 27023234501181440;38825223107363 -51 27023234497019904;-54933793132435 -\
    49 27023234496991232;-70138584302751 -51 27023234496987648;-241624799109891 -51 2702323449\
    6987144;-80019788000555 -50 27023234496987137;-5404150670289786900303 -76 2702323449698713\
    6;-9381681365415 -51 27023234494922752;-44686952238391 -50 27023234494894080;-374313470717\
    19 -51 27023234494890496;14299115208539 -50 27023234494889992;8015856160953 -51 2702323449\
    4889985;-19146148791066863799051 -77 27023234494889984;64425278185563 -51 2702323449282560\
    0;-174222714809 -48 27023234492796928;-21493494872149 -51 27023234492793344;-3923673814158\
    9 -50 27023234492792840;-4731667362785 -51 27023234492792833;28350805582044506517957 -77 2\
    7023234492792832;-2706150837489 -45 27023234434105344;-78726229801461 -51 2702323443407667\
    2;-29745730927893 -50 27023234434073088;-23846693332319 -50 27023234434072584;107897030374\
    951 -51 27023234434072577;-8218548493239578513565 -77 27023234434072576;5678745593255 -49 \
    27023234429911040;-191074886958365 -51 27023234429882368;-87484687298403 -51 2702323442987\
    8784;-240999260168545 -51 27023234429878280;-34641894377873 -49 27023234429878273;-8094732\
    966539599263975 -77 27023234429878272;-54877980557467 -51 27023234427813888;-5466875455904\
    9 -51 27023234427785216;19552185054671 -50 27023234427781632;33782083245857 -50 2702323442\
    7781128;295065568181565 -51 27023234427781121;19139818552309217691201 -77 2702323442778112\
    0;23807020353437 -49 27023234425716736;-47115797253813 -51 27023234425688064;9464310308082\
    9 -51 27023234425684480;-31538671575363 -49 27023234425683976;-34513157328411 -49 27023234\
    425683969;11061441061971190011849 -76 27023234425683968;94564528237371 -51 270232344236195\
    84;-9687849534909 -50 27023234423590912;85059741617303 -51 27023234423587328;-321733837034\
    9 -47 27023234423586824;-44999242303419 -50 27023234423586817;7837112853757466281275 -77 2\
    7023234423586816;-21943202563539 -49 27023234366996480;-494635320657 -44 27023234366967808\
    \x3b27721313969767 -49 27023234366964224;14488610947351 -49 27023234366963720;-44563014900\
    3 -50 27023234366963713;3589320103063353251213 -76 27023234366963712;-4098159833283 -47 27\
    023234362802176;-151125823817717 -50 27023234362773504;-27868663658941 -50 270232343627699\
    20;-73880858071747 -50 27023234362769416;-14261156693827 -47 27023234362769409;-1141774625\
    4000159385537 -75 27023234362769408;-26236842931601 -51 27023234360705024;-79904404328475 \
    -50 27023234360676352;3638252523449 -48 27023234360672768;39589531948079 -51 2702323436067\
    2264;36871740222849 -51 27023234360672257;520888328069918212947 -78 27023234360672256;1447\
    88088244005 -51 27023234358607872;-59812657367315 -51 27023234358579200;142542288486931 -5\
    1 27023234358575616;12188388387029 -49 27023234358575112;6377551498799 -51 270232343585751\
    05;27974592542289616127117 -77 27023234358575104;-55130468515945 -51 27023234356510720;-48\
    461329456275 -51 27023234356482048;207782059257299 -51 27023234356478464;-41361826380583 -\
    49 27023234356477960;-9292439246957 -49 27023234356477953;-4903909669693400150585 -78 2702\
    3234356477952;27053209948793 -51 27023234354413568;-41408079774389 -51 27023234354384896;7\
    9302483681275 -51 27023234354381312;-87019354211725 -50 27023234354380808;52017242235143 -\
    51 27023234354380801;1710498889707986168463 -73 27023234354380800;78669349246089 -51 27023\
    234232778752;23814677952307 -51 27023234232750080;-23564099290527 -50 27023234232746496;-1\
    48541873313921 -51 27023234232745992;70878045452721 -51 27023234232745985;8259515805452033\
    559649 -77 27023234232745984;14939305262251 -49 27023234228584448;-12582217074255 -49 2702\
    3234228555776;-23467055426011 -48 27023234228552192;107322929651847 -50 27023234228551688;\
    -1951936721307 -50 27023234228551681;44999140602033724231567 -77 27023234228551680;8379501\
    2447157 -51 27023234226487296;-57174397301573 -51 27023234226458624;-4621026719157 -51 270\
    23234226455040;-15551590535503 -51 27023234226454536;70412643492123 -51 27023234226454529;\
    24327498530534631376335 -77 27023234226454528;-79659770831005 -51 27023234224390144;-14342\
    7012790397 -51 27023234224361472;-80061414302665 -51 27023234224357888;-28501673398319 -5\
    1 27023234224357384;-137438708768917 -51 27023234224357377;-5309040940117310894011 -78 270\
    23234224357376;27812321463785 -50 27023234222292992;-66869706647087 -51 27023234222264320;\
    -63078130471657 -49 27023234222260736;18887440624977 -48 27023234222260232;-1504064912206\
    5 -47 27023234222260225;-20666369716487289193011 -78 27023234222260224;-13374377222781 -5\
    0 27023234220195840;-127936698600243 -51 27023234220167168;22792409060519 -49 270232342201\
    63584;44491329015275 -50 27023234220163080;-153086313261645 -51 27023234220163073;-5698568\
    8791975725800803 -77 27023234220163072;108765043782967 -51 27023234216001536;-323706279270\
    87 -51 27023234215972864;-146552296992659 -51 27023234215969280;46024037311739 -51 2702323\
    4215968776;-30733560341 -42 27023234215968769;25564705534373108536115 -77 2702323421596876\
    8;-817115646123 -51 27023226179682368;-503253303867 -48 27023225844138048;-2348639108195 -\
    51 27023225839943744;27386506357275 -51 27023225642811904;-4518735720451 -50 2702322564281\
    1456;2416542530297 -51 27023225638617600;1526255222383 -49 27023225638617152;1263863921035\
    3 -51 27023225636520000;11664786080881 -51 27023225634423296;-4719541696959 -50 2702322563\
    4422848;-6973819547893 -50 27023225632326144;1505507385019 -47 27023225632325696;269074747\
    6735 -50 27023225628131392;-318920064865 -49 27023225626034688;-2418518343695 -51 27023225\
    626034240;5745567843135 -51 27023107933896704;-317257052535 -48 27023107933864448;42030274\
    54383 -49 27023107933863944;-26341398540667 -51 27023107933863937;-31942334873219 -51 2702\
    3107933863936;-5352326188905 -50 27023107929702400;-17528122266737 -51 27023107929673728;2\
    172332141209 -49 27023107929670144;-67232703127 -43 27023107929669640;-2254370638643 -51 2\
    7023107929669633;32975115761467 -51 27023107929669632;9889838590657 -51 27023107795484672;\
    -7864088344313 -50 27023107795456000;9686273965361 -50 27023107795452416;18717440379619 -5\
    1 27023107795451968;34511171783841 -51 27023107795451912;-4666860524463 -48 27023107795451\
    905;47979176585249 -50 27023107795451904;14119053019801 -51 27023107791290368;-13147769412\
    507 -51 27023107791258112;676395243109 -49 27023107791257608;944967883355 -47 270231077912\
    57601;6339385090929 -48 27023107791257600;26532341508515 -51 27023107728375808;-2048980003\
    7491 -51 27023107728347136;-2507645666893 -48 27023107728343552;-3054236495051 -51 2702310\
    7728343104;-6945755396825 -50 27023107728343048;175183550235 -45 27023107728343041;-551803\
    24887031 -51 27023107728343040;-19824716730219 -51 27023107724181504;902930238953 -50 2702\
    3107724149248;-7131408590173 -51 27023107724148744;-4082363983219 -50 27023107724148737;-4\
    1651005459347 -51 27023107724148736;-1137013191053 -48 27023107722084352;-1643651371453 -5\
    0 27023107722052096;15684570131621 -51 27023107722051592;3600210704287 -50 270231077220515\
    85;-33056573520505 -51 27023107722051584;30083159147 -48 27023107598352384;-2016617688740\
    7 -51 27023107598323712;-5341905060723 -49 27023107598320128;27071242367801 -51 2702310759\
    8319680;-3346923025185 -48 27023107598319617;-75998737750583 -51 27023107598319616;9258294\
    317493 -51 27023107594158080;1113375636723 -51 27023107594129408;6202256818051 -49 2702310\
    7594125824;93784698299 -47 27023107594125376;-4623320522813 -50 27023107594125320;17866494\
    346361 -51 27023107594125313;-28533644703945 -51 27023107594125312;-36365727485317 -51 270\
    23107589963776;-3282545020929 -47 27023107589935104;5108449632645 -51 27023107589931520;-2\
    6744553643365 -51 27023107589931072;-2064127116733 -49 27023107589931016;10272645334519 -4\
    9 27023107589931009;23202474863383 -50 27023107589931008;26645334119891 -51 27023107587866\
    624;67980568910657 -51 27023107587837952;-7730848263959 -50 27023107587834368;743204844816\
    1 -51 27023107587833920;16004239047729 -51 27023107587833864;35239697445647 -51 2702310758\
    7833857;243983009837 -45 27023107587833856;14624166011135 -51 27023107585769472;-192939364\
    0019 -48 27023107585737216;12556571598041 -51 27023107585736712;40042423151 -48 2702310758\
    5736705;-27996180535387 -50 27023107585736704;20328383185377 -50 27023107583672320;1650718\
    1632467 -51 27023107583643648;8521192251019 -51 27023107583640064;-7356864673759 -51 27023\
    107583639616;4496279126827 -49 27023107583639553;-2061296467945 -50 27023107583639552;5844\
    5512226935 -51 27023107464134656;-6414566520769 -49 27023107464105984;9868457873329 -50 27\
    023107464102400;11501227716641 -50 27023107464101952;17228058418423 -51 27023107464101896;\
    -706715515089 -47 27023107464101889;-24349684153549 -51 27023107464101888;-4293469660367 -\
    50 27023107459940352;7806239221471 -51 27023107459911680;-14999767972051 -51 2702310745990\
    8096;-4924545811537 -49 27023107459907648;-2593709565487 -50 27023107459907592;-5348639286\
    607 -51 27023107459907585;27307839783165 -51 27023107459907584;7914239073151 -51 270231074\
    55746048;1486409157661 -51 27023107455717376;-20030369008765 -50 27023107455713792;-398387\
    97261479 -51 27023107455713344;5332304330953 -50 27023107455713288;-15011650400445 -51 270\
    23107455713281;-13609997885699 -51 27023107455713280;-1343618874569 -48 27023107453648896;\
    -50756835587399 -51 27023107453620224;12761340173203 -51 27023107453616640;27461275884483 \
    -51 27023107453616192;-6032845647541 -50 27023107453616136;-16645687236361 -51 27023107453\
    616129;7755908218231 -50 27023107453616128;2048797273231 -51 27023107451551744;-1849248513\
    8639 -50 27023107451523072;-6842138508817 -51 27023107451519488;14252609362815 -51 2702310\
    7451519040;-11470650221745 -51 27023107451518984;18378213605071 -50 27023107451518977;6889\
    7465054747 -51 27023107451518976;-833981958631 -48 27023107449454592;-6975729179607 -50 27\
    023107449425920;12551277818155 -50 27023107449422336;-897626704453 -48 27023107449421888;-\
    3602476734025 -50 27023107449421832;-727888673179 -51 27023107449421825;-66799589411441 -5\
    1 27023107449421824;-52960788487641 -51 27023107447357440;-3303134395639 -49 2702310744732\
    5184;13332852194215 -51 27023107447324680;-3925199325619 -51 27023107447324673;-3632474122\
    8401 -50 27023107447324672;34863330372033 -51 27023107445260288;7039203144631 -50 27023107\
    445231616;-19919431529269 -51 27023107445228032;-29659756807275 -51 27023107445227584;-942\
    8166380481 -50 27023107445227528;-24257310195193 -51 27023107445227521;29858841876763 -50 \
    27023107445227520;19702730924241 -50 27023103773147136;-475863849357 -46 27023103773118464\
    \x3b51123197311603 -49 27023103773114880;167810843867431 -51 27023103773114432;81393998239\
    347 -51 27023103773114369;4808070455241117170925 -75 27023103773114368;-28903575191139 -5\
    0 27023103638929408;-89963492567625 -51 27023103638900736"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "15587044151869 -50 2702310363889\
    7152;79871301590465 -51 27023103638896704;-57415556070097 -50 27023103638896641;-143188632\
    31266955846485 -76 27023103638896640;-73228351868561 -49 27023103504711680;13852979151119 \
    -49 27023103504683008;-23807272390079 -50 27023103504679424;-62803298461265 -51 2702310350\
    4678976;5601327480741 -47 27023103504678913;-68112933003742537568385 -77 27023103504678912\
    \x3b-103651048816795 -51 27023103500517376;-2418727940781 -48 27023103500488704;7396391529\
    2279 -51 27023103500485120;20814636173465 -50 27023103500484672;-1416580336595 -49 2702310\
    3500484609;-16645018342016519868777 -77 27023103500484608;-2249353976155 -49 2702310349632\
    3072;30653283059319 -51 27023103496294400;17201067682197 -50 27023103496290816;11151104553\
    745 -50 27023103496290368;90938603732563 -51 27023103496290305;15554426417747031869145 -7\
    6 27023103496290304;72657749578049 -51 27023103437602816;55119867557269 -51 27023103437574\
    144;17119385917809 -49 27023103437570560;15036453658281 -51 27023103437570112;104912455924\
    121 -50 27023103437570049;-11059719619200148743483 -76 27023103437570048;-190334876424663 \
    -51 27023103433408512;57139019769985 -50 27023103433379840;20284799578321 -49 270231034333\
    76256;85352067839863 -50 27023103433375808;53313156260527 -49 27023103433375745;1584320670\
    099908997165 -77 27023103433375744;10526183977613 -51 27023103429214208;-102649644492867 -\
    51 27023103429185536;121107180210563 -51 27023103429181952;94020374120423 -51 270231034291\
    81504;-2209303599131 -50 27023103429181441;-2486076822193618420767 -76 27023103429181440;5\
    4187269358703 -50 27023103427117056;105449800224663 -51 27023103427088384;52969085975389 -\
    51 27023103427084800;27459506235603 -51 27023103427084352;117799354989667 -50 270231034270\
    84289;29165692235428408683933 -77 27023103427084288;-38503890467689 -49 27023103370493952;\
    -8911030632279 -48 27023103370465280;12371852370627 -49 27023103370461696;3342568375605 -4\
    9 27023103370461248;54498970957545 -51 27023103370461185;-20895340326060151605381 -77 2702\
    3103370461184;-37504265783005 -51 27023103362105344;42509791916341 -51 27023103362076672;2\
    39408192162697 -51 27023103362073088;9164779115071 -50 27023103362072640;-50461638159813 -\
    51 27023103362072577"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0482.rows.drop 28223).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0482Slice055.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0482Slice056.rows).drop 63).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.two 63 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice043.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice044.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice045.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice046.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice047.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice048.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice049.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice050.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice051.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice052.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice053.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice054.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice055.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0482Slice056.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice057.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice060.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge01Part0482.rows.drop 28223).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0241Slice057
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0241Slice058



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "2058314150190588032925 -74 2702310336\
    2072576;-175497051543877 -51 27023103360008192;122651438374949 -51 27023103359979520;66837\
    51862825 -49 27023103359975936;118200757448691 -51 27023103359975488;-22184446743313 -50 2\
    7023103359975425;-9024524920935271893873 -77 27023103359975424;-106198084199925 -51 270231\
    03303385088;-70218199774051 -49 27023103303356416;76961639434963 -51 27023103303352832;-25\
    692418304705 -50 27023103303352384;-59855727001473 -51 27023103303352321;-6062953911823811\
    856873 -73 27023103303352320;37684491803759 -51 27023103299190784;-17627706272741 -51 2702\
    3103299162112;133203606837391 -51 27023103299158528;18540923783131 -51 27023103299158080;1\
    38062117032457 -51 27023103299158017;21602799134600926150731 -78 27023103299158016;-890854\
    60759419 -51 27023103294996480;356665702721 -47 27023103294967808;4799255138709 -51 270231\
    03294964224;46837064108471 -50 27023103294963776;1861342081889 -51 27023103294963713;-9222\
    86557311670274177 -74 27023103294963712;-28589415401543 -51 27023103292899328;100337534800\
    377 -51 27023103292870656;-28719002168747 -51 27023103292867072;-39279153818153 -50 270231\
    03292866624;379128713129039 -51 27023103292866561;29846568951630205099133 -77 270231032928\
    66560;-65069979629385 -50 27023103290802176;49946819545649 -51 27023103290773504;-46511718\
    94827 -51 27023103290769920;53178980620417 -51 27023103290769472;-4275750790327 -51 270231\
    03290769409;-42469197389141662180683 -78 27023103290769408;-6478633460029 -48 270231032887\
    05024;32605843540777 -51 27023103288676352;80157249879503 -51 27023103288672768;-221361053\
    65743 -49 27023103288672320;60279851813589 -50 27023103288672257;8895195839070405722565 -7\
    7 27023103288672256;4965134633505 -51 27023103169167360;32800891443243 -51 270231031691386\
    88;164582014989689 -51 27023103169135104;24083420458811 -51 27023103169134656;792928554149\
    71 -51 27023103169134593;-10885677402002646293019 -76 27023103169134592;158020709451 -46 2\
    7023103164973056;-3306488313341 -50 27023103164944384;191573173990557 -51 2702310316494080\
    0;-31140444627487 -51 27023103164940352;24285096852599 -49 27023103164940289;-327471624553\
    19749804453 -78 27023103164940288;-41742330735811 -50 27023103160778752;-35023812127011 -5\
    0 27023103160750080;14799082773295 -48 27023103160746496;-56741525310729 -51 2702310316074\
    6048;107332544193009 -51 27023103160745985;-3654767569901351194541 -77 27023103160745984;-\
    53230783537313 -51 27023103158681600;6021875659395 -51 27023103158652928;-18909228925027 -\
    50 27023103158649344;63148833196751 -51 27023103158648896;104167802232753 -50 270231031586\
    48833;3783569002121936738315 -77 27023103158648832;3956380172521 -49 27023103156584448;-13\
    270569914855 -49 27023103156555776;30722354473417 -48 27023103156552192;-5643704599053 -5\
    1 27023103156551744;41589450403255 -51 27023103156551681;24705053555624148483559 -77 27023\
    103156551680;52934587555883 -51 27023103154487296;-93654502120557 -51 27023103154458624;-1\
    199155651315 -50 27023103154455040;-35614647809599 -50 27023103154454592;67529756423209 -5\
    0 27023103154454529;-27974167478521383494495 -78 27023103154454528;-503775074189 -47 27023\
    103150292992;-34698536389115 -51 27023103150264320;-21125474594587 -51 27023103150260736;-\
    44004462537869 -50 27023103150260288;37613311693109 -51 27023103150260225;3566282703696454\
    303703 -76 27023103150260224;1235148321171 -48 27023090888245248;4468359164165 -49 2702309\
    0888216576;12463636919413 -50 27023090888212992;2050532016095 -51 27023090888212544;256526\
    516809 -47 27023090888212481;62717557811939 -51 27023090888212480;-9331112226961 -50 27023\
    090754027520;-26199683691337 -51 27023090753998848;6388711456701 -51 27023090753995264;153\
    80833788307 -51 27023090753994816;-48297487530211 -51 27023090753994753;-12195414487655 -5\
    0 27023090753994752;-18405606430057 -51 27023090619809792;13728926061545 -50 2702309061978\
    1120;42291010070803 -51 27023090619777536;13496624580271 -51 27023090619777088;-1183191344\
    9385 -50 27023090619777025;13135171540507 -49 27023090619777024;164800155419 -49 270230906\
    15615488;-4053254072039 -51 27023090615586816;-557925705533 -48 27023090615583232;14732752\
    140981 -51 27023090615582784;1603357342175 -46 27023090615582721;-234995702947 -51 2702309\
    0615582720;14866687919101 -51 27023090611421184;1083689860669 -49 27023090611392512;-17137\
    062095291 -51 27023090611388928;17742495876475 -51 27023090611388480;-8686624784861 -51 27\
    023090611388417;3155668769941 -49 27023090611388416;-2427475356935 -49 27023090552700928;-\
    56946379533207 -50 27023090552672256;2848453228631 -50 27023090552668672;-28192135385251 -\
    51 27023090552668224;-40124547898481 -51 27023090552668161;-122299898202691 -50 2702309055\
    2668160;2257224593437 -50 27023090548506624;-19152485628919 -51 27023090548477952;16474475\
    409027 -51 27023090548474368;5607761318161 -51 27023090548473920;18749308947229 -51 270230\
    90548473857;3423976021063 -51 27023090548473856;-2509213611899 -51 27023090544312320;-2515\
    763820729 -48 27023090544283648;3041715430647 -48 27023090544280064;-52313074674509 -51 27\
    023090544279616;17325791137875 -49 27023090544279553;39723091994131 -51 27023090544279552;\
    -18340177344927 -51 27023090542215168;23103873296581 -51 27023090542186496;1859701885823 -\
    51 27023090542182912;46131602657359 -51 27023090542182464;1075933653199 -47 27023090542182\
    401;134620825276433 -51 27023090542182400;-9182001363631 -51 27023090418483200;-2424921399\
    3883 -50 27023090418454528;-9884231985791 -50 27023090418450944;-12244558273813 -50 270230\
    90418450496;7631376941805 -49 27023090418450433;-25902752991381 -50 27023090418450432;1062\
    0300971609 -50 27023090414288896;-4707920732503 -49 27023090414260224;-6849290554597 -50 2\
    7023090414256640;4446748490881 -51 27023090414256192;3238156149305 -50 27023090414256129;2\
    7843449104417 -50 27023090414256128;-4305203668317 -49 27023090410094592;-1400874838283 -5\
    1 27023090410065920;46882168742793 -51 27023090410062336;-35183513201267 -51 2702309041006\
    1888;-194015917903 -51 27023090410061825;-34081879561859 -50 27023090410061824;-5099566894\
    541 -49 27023090407997440;27378718724917 -51 27023090407968768;37755496421655 -51 27023090\
    407965184;1143398833177 -51 27023090407964736;40332986766731 -51 27023090407964673;1413099\
    8267005 -49 27023090407964672;-5079525802367 -51 27023090403803136;1768419487195 -50 27023\
    090403774464;6234932965699 -49 27023090403770880;-257616877887 -51 27023090403770432;17052\
    78896185 -50 27023090403770369;6557856669081 -51 27023090403770368;-19504177726513 -51 270\
    23090351374336;7907824154139 -51 27023090351345664;-33861840926251 -51 27023090351342080;-\
    7991668034965 -51 27023090351341632;-6096210864591 -50 27023090351341569;-135244271717 -4\
    6 27023090351341568;9081227490813 -50 27023090347180032;-5541462207471 -51 270230903471513\
    60;-3915542056027 -50 27023090347147776;7573590767851 -51 27023090347147328;-705713774283\
    1 -50 27023090347147265;2189589588169 -49 27023090347147264;-4387701018975 -49 27023090342\
    985728;-4617711642827 -50 27023090342957056;18932133099871 -49 27023090342953472;487435250\
    7953 -51 27023090342953024;-10785467167507 -51 27023090342952961;5493572217303 -50 2702309\
    0342952960;-4375760745983 -49 27023090340888576;-24940432021327 -51 27023090340859904;-183\
    2315612173 -50 27023090340856320;18750617997363 -49 27023090340855872;-6799476030765 -51 2\
    7023090340855809;-89847059301321 -51 27023090340855808;28987865817633 -51 2702309033669427\
    2;13586862134433 -50 27023090336665600;-1580323658821 -49 27023090336662016;4730985345505 \
    -49 27023090336661568;3793259377267 -51 27023090336661505;-5430767925223 -50 2702309033666\
    1504;-34357084623553 -51 27023090334597120;-3555615869683 -49 27023090334568448;-135077284\
    10267 -51 27023090334564864;-13092337119661 -51 27023090334564416;8104806670519 -51 270230\
    90334564353;20112553425301 -50 27023090334564352;71671546827 -44 27023090284265472;-560459\
    8992169 -50 27023090284236800;12464378505163 -51 27023090284233216;-10213229291579 -50 270\
    23090284232768;205026288283 -50 27023090284232705;-77919110841155 -51 27023090284232704;-4\
    3687349002909 -51 27023090280071168;1267702572783 -49 27023090280042496;-3627419994689 -5\
    0 27023090280038912;1113573079729 -50 27023090280038464;-30558428093843 -51 27023090280038\
    401;-38313007302139 -50 27023090280038400;-42495719925049 -51 27023090275876864;8626027406\
    905 -50 27023090275848192;20418839797119 -51 27023090275844608;-26056983275027 -50 2702309\
    0275844160;-25855111032403 -51 27023090275844097;-72300628995603 -51 27023090275844096;-15\
    74681521769 -48 27023090273779712;17124953772861 -50 27023090273751040;-3175912087963 -49 \
    27023090273747456;2698837020791 -50 27023090273747008;-27019068032739 -51 2702309027374694\
    5;63021087040231 -51 27023090273746944;-16111024419163 -51 27023090269585408;478020060556\
    7 -51 27023090269556736;881090590351 -51 27023090269553152;12260531567583 -50 270230902695\
    52704;-2457708507801 -51 27023090269552641;-97522055729493 -51 27023090269552640;-95536161\
    73817 -50 27023090267488256;12439186784047 -50 27023090267459584;-13832247100395 -50 27023\
    090267456000;452636990369 -49 27023090267455552;-18213807411961 -51 27023090267455489;4425\
    935241647 -48 27023090267455488;779536654921 -48 27023090265391104;3298294448801 -50 27023\
    090265362432;-1371786755947 -50 27023090265358848;3127753865041 -50 27023090265358400;-845\
    8957760469 -51 27023090265358337;33079475369431 -49 27023090265358336;345177483243277 -51 \
    27023086593249280;16579604424419 -49 27023086593245248;-41515310771967 -51 270230865932451\
    85;-10017006806523258020661 -75 27023086593245184;47939284822779 -50 27023086257733632;-30\
    992522702917 -50 27023086257704960;208686504937815 -51 27023086257701376;320649189037519 -\
    51 27023086257700928;-600611367041411 -51 27023086257700872;266176304667783 -51 2702308625\
    7700865;-133115495240208273345189 -77 27023086257700864;-71159721286659 -49 27023086253510\
    656;-103153056718671 -50 27023086253506624;105686292131827 -49 27023086253506561;-20856630\
    695032493374377 -76 27023086253506560;132803949363801 -51 27023086247247872;2084876967696\
    7 -49 27023086247219200;-92106742226629 -49 27023086247215616;281179143009053 -51 27023086\
    247215168;67544057221053 -49 27023086247215105;13166150163026260923705 -75 270230862472151\
    04;-4882432435937 -47 27023086123515904;612033047388677 -51 27023086123487232;707516244552\
    249 -51 27023086123483648;289090592474517 -50 27023086123483200;-290672676404365 -51 27023\
    086123483144;8621793509183 -48 27023086123483137;-29072813440921500702225 -76 270230861234\
    83136;307601530826783 -50 27023086119321600;240164416501921 -51 27023086119292928;35917239\
    0830035 -50 27023086119289344;52801627085235 -51 27023086119288896;353405613469567 -51 270\
    23086119288840;82923502178981 -49 27023086119288833;267869299561960754135511 -78 270230861\
    19288832;579798112468497 -51 27023086115098624;172912308334175 -49 27023086115094592;-3033\
    67736202027 -51 27023086115094529;2270698692418179909941 -75 27023086115094528;16760175332\
    8137 -50 27023086113030144;106481633127843 -49 27023086113001472;2413687233463 -51 2702308\
    6112997888;649899480681249 -51 27023086112997440;-214182523818093 -51 27023086112997384;37\
    263439538867 -48 27023086112997377;20425154839069622601141 -78 27023086112997376;118046195\
    459901 -51 27023086108835840;67348324311681 -50 27023086108807168;222351247247609 -51 2702\
    3086108803584;485582172469471 -51 27023086108803136;81793606589729 -50 27023086108803080;3\
    1705203804291 -51 27023086108803073;-10626974627647811394375 -76 27023086108803072;9711416\
    6176779 -51 27023085989269504;130321836102273 -50 27023085989265472;23680077486647 -50 270\
    23085989265409;-46511196233246521328791 -77 27023085989265408;464841549202427 -51 27023085\
    978812416;146300847015747 -49 27023085978783744;-66964319741575 -51 27023085978780160;4728\
    87536347731 -51 27023085978779712;52906510001107 -49 27023085978779656;824477941188351 -5\
    1 27023085978779649;-688429945202595686733 -76 27023085978779648;165647130746325 -50 27023\
    085974618112;16398605038199 -49 27023085974589440;203073820653311 -51 27023085974585856;55\
    955303456179 -49 27023085974585408;-142633551057709 -50 27023085974585352;361218172021371 \
    -51 27023085974585345;-44448191497645401709431 -78 27023085974585344;131196007295069 -50 2\
    7023085970395136;-47329679428787 -51 27023085970391104;208581080517011 -51 270230859703910\
    41;70717906179842407024791 -78 27023085970391040;-7634877819593 -51 27022961837867520;4720\
    8052943493 -52 27022961831579648;7512670095207 -49 27022961831576064;8267340573891 -51 270\
    22961764470784;-2814884597723 -51 27022961764467200;56412274428599 -52 27022961762370048;-\
    6827900811563 -50 27022961630253056;-8988026440835 -50 27022961630249472;-5268221237593 -5\
    0 27022961628152320;95419917971161 -52 27022961626055168;-365572707367 -50 270229614352179\
    20;-8886261845443 -51 27022961435214336;-1665855290669 -50 27022961428926464;219986747419 \
    -51 27022961428922880;3086347178893 -50 27022961426829312;1723167372213 -51 27022961426825\
    728;-12359561615839 -50 27022961422635008;-134318668905 -51 27022961422631424;-11817801019\
    45 -49 27022961418437120;37126523900947 -51 27022961416343552;46297391684521 -52 270229614\
    16339968;-25945510040219 -50 27022695208062976;12032412869521 -51 27022695208058944;-30398\
    524965839 -50 27022695208058881;-131273559773329 -51 27022695208058880;6283646836787 -51 2\
    7022695205965824;-29472580568061 -51 27022695205962240;-28966062375939 -51 270226952059617\
    29;-447645057689 -44 27022695205961728;29147236838569 -52 27022695199703040;9864550286749 \
    -49 27022695199674368;-5458283017237 -51 27022695199670336;50691837716039 -51 270226951996\
    70273;13221129525721 -51 27022695199670272;79632394192453 -52 27022695197605888;7303740978\
    1711 -52 27022695197577216;20299280820801 -51 27022695197573632;-3393955213741 -50 2702269\
    5197573121;25948690834077 -49 27022695197573120;-47897103257941 -51 27022695130497024;7269\
    320785607 -49 27022695130468352;34000767461545 -51 27022695130464768;17608450002877 -51 27\
    022695130464257;-49685022970653 -51 27022695130464256;42823713729975 -52 27022695128371200\
    \x3b160217133367 -47 27022695128367105;-2010387698809 -50 27022695128367104;30902635345590\
    99962345 -77 27022693060579328;-5876080064811814341917 -77 27022693060575296;7336268414552\
    841831669 -77 27022693060575233;-851227310728607190312861107655 -103 27022693060575232;-65\
    7389497357259018777 -77 27022693058482176;-550368739182537703927 -77 27022693058478592;-14\
    30466066726884684211 -77 27022693058478081;-543353676478028862581424045183 -103 2702269305\
    8478080;16020472763263826322797 -77 27022693052219392;5067122869740765529827 -76 270226930\
    52190720;-629119973013138601023 -77 27022693052186688;26140724783256907766945 -77 27022693\
    052186625;1629403495817216576535007288455 -103 27022693052186624;2802213687109480800747 -7\
    7 27022693050122240;12390651286740115797353 -77 27022693050093568;1944377256994389269839 -\
    75 27022693050089984;8389039565272770553741 -77 27022693050089473;-66611865354980894149701\
    624087 -102 27022693050089472;20647823397611 -51 27022145720713216;-36949524056291 -51 270\
    22145720684544;-701876212017 -49 27022145720680512;9385539419499 -51 27022145720680456;-29\
    48625960391 -49 27022145720680449;22824265696197 -51 27022145720680448;28170744949039 -50 \
    27022145718616064;-1812186658623 -51 27022145718587392;896471353517 -51 27022145718583808;\
    87483367631 -46 27022145718583304;18439071540447 -51 27022145718583297;5001841581 -45 2702\
    2145718583296;-7869974408935 -50 27022145651507200;-1899217457097 -49 27022145651478528;-1\
    8688683843141 -49 27022145651474944;-58245558705039 -51 27022145651474440;-3914385515393 -\
    51 27022145651474433;-331757146037129 -51 27022145651474432;-24920750298697 -51 2702214564\
    9410048;290164146763 -47 27022145649381376;26072332662833 -50 27022145649377288;1381158273\
    7917 -51 27022145649377281;38892881971169 -50 27022145649377280;46481272135443 -51 2702214\
    5452277760;18349347628927 -51 27022145452249088;3186636654653 -50 27022145452245504;-36381\
    063035183 -51 27022145452245056;51167435335755 -51 27022145452245000;5990029074673 -48 270\
    22145452244993;3374887411323 -47 27022145452244992;2067345249537 -50 27022145450180608;197\
    57353931299 -51 27022145450151936;-20739541732893 -51 27022145450148352;-28043143746953 -4\
    9 27022145450147848;-20218057398059 -51 27022145450147841;-11652416102673 -47 270221454501\
    47840;-15116995836213 -51 27022145448083456;2579826908631 -47 27022145448054784;5320402266\
    577 -51 27022145448051200;12031426026197 -48 27022145448050696;-5281236334347 -51 27022145\
    448050689;94883269049913 -50 27022145448050688;9182698020763 -50 27022145443889152;-104185\
    09354343 -49 27022145443860480;-19962378183681 -51 27022145443856448;-18703830210183 -51 2\
    7022145443856392;-22919680098713 -51 27022145443856385;-148802486296087 -51 27022145443856\
    384;-26733678167269 -51 27022145441792000;32920903097573 -51 27022145441763328;-6103600058\
    125 -50 27022145441759744;-7139470450041 -51 27022145441759240;13793182501577 -51 27022145\
    441759233;203693017347249 -51 27022145441759232;-1080333520125 -49 27022145383071744;27310\
    087247337 -51 27022145383043072;-13050753252557 -50 27022145383039488;26357686468431 -51 2\
    7022145383038984;8657765645235 -51 27022145383038977;-7975018641635 -49 27022145383038976;\
    -4817181990493 -50 27022145380974592;512559030847 -51 27022145380945920"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "8189624835979 -49 \
    27022145380941832;7687665636707 -51 27022145380941825;-32510814899391 -50 2702214538094182\
    4;-475463792423 -47 27022145374683136;-5130811848965 -49 27022145374654464;7508960541199 -\
    49 27022145374650880;34300495685309 -51 27022145374650376;25602476569955 -51 2702214537465\
    0369;102878911371709 -51 27022145374650368;-10615036522303 -50 27022145372585984;-12234689\
    931273 -51 27022145372557312;10158745604435 -50 27022145372553224;-1968132443223 -50 27022\
    145372553217;-11012849229471 -50 27022145372553216;-2236494776932773506033 -76 27022143573\
    229568;4553096356461747711207 -76 27022143573200896;-25677865781886589264621 -77 270221435\
    73196864;-5392314318242809544185 -76 27022143573196808;8865800094728554139069 -77 27022143\
    573196801;-5330955130942464215270312616291 -103 27022143573196800;15838330578434053146317 \
    -77 27022143571132416;1426545764252658172707 -77 27022143571103744;-114975952784035407833\
    1 -76 27022143571100160;-1469500838160338883541 -75 27022143571099656;53358443674484428328\
    47 -76 27022143571099649;4759936114572070042612826400303 -103 27022143571099648;1329178246\
    3139654735723 -77 27022143504023552;30169419592944391950541 -77 27022143503994880;-5149689\
    463615937729565 -75 27022143503991296;-27480056985230610316979 -77 27022143503990792;-2787\
    3315926830975395595 -77 27022143503990785;-427188911093443716419444359845 -100 27022143503\
    990784;592553588937900934619 -76 27022143501926400;-630889113076382456907 -75 270221435018\
    97728;2588925097294618796245 -75 27022143501893640;3392732464788100388785 -76 270221435018\
    93633;507995464583890985040096159129 -103 27022143501893632;11474484397715618802375 -77 27\
    022143304794112;-24938389525115975546189 -77 27022143304765440;5727526999954503038687 -76 \
    27022143304761856;-3397884580463671941279 -74 27022143304761408;-22960803621597782398991 -\
    76 27022143304761352;36797558218115453535 -71 27022143304761345;-3820073853610311951675885\
    461437 -104 27022143304761344;6153975527598224140313 -76 27022143302696960;-12260003929510\
    514126355 -77 27022143302668288;-10377949918445004530617 -77 27022143302664704;-1274369166\
    6397376343263 -77 27022143302664200;-2826408303254697272107 -76 27022143302664193;-4402610\
    58473441646918800577899 -104 27022143302664192;25691758997498050166355 -77 270221433005998\
    08;-4486398671451306388451 -76 27022143300571136;-6635651805046699283425 -77 2702214330056\
    7552;4928367250950891388991 -77 27022143300567048;2661323745047051055817 -76 2702214330056\
    7041;1982239199537338896333273816623 -103 27022143300567040;599984018180143694087 -73 2702\
    2143296405504;-29910890225299128854521 -77 27022143296376832;616160137019022929017 -77 270\
    22143296372800;-1330173486853159392605 -76 27022143296372744;-1723451029089156582069 -76 2\
    7022143296372737;-320599862533490521176523248803 -101 27022143296372736;170010070093388616\
    923 -72 27022143294308352"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0482.rows.drop 28735).take 491) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0482Slice056.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0482Slice057.rows).drop 63).take 491 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.two 63 491 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice043.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice044.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice045.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice046.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice047.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice048.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice049.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice050.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice051.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice052.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice053.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice054.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice055.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice056.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0482Slice057.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice058.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice060.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0483.rows.drop 10219).take 140) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0483Slice019.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0483Slice020.rows).drop 491).take 140 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.two 491 140 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice019.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0483Slice020.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice021.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 631
    (certificateNumeral% "114227046078430908926584570085193304961133881515458455184828739348004\
    8616503390925434059725041460682339830374135853225179877844725726777872135628585374589292\
    8606225024029980427615301285865305696593937380487726175339790126472743339961118212632043\
    0691526788254310964811041116790365164908755774524734019096018944")
    ((EN.Certificate.ReplayResidualRows.Merge01Part0482.rows.drop 28735).take 491)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0483.rows.drop 10219).take 140) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0241Slice058
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0241Slice059



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-16932376578243550427045 -77 27022143\
    294279680;-765736175361275568011 -74 27022143294276096;719961240862889031071 -76 270221432\
    94275592;7060961130252034111403 -77 27022143294275585;2275600177933479180098671992435 -10\
    4 27022143294275584;1013538777601 -49 27022128475803648;-11010668124823 -51 27022128475799\
    616;892825064079 -48 27022128475799553;-5858054612983 -50 27022128475799552;-221276039095 \
    -50 27022128469540864;4524547976499 -50 27022128469512192;-442882371251 -46 27022128469508\
    160;-804610071645 -51 27022128469508097;-21471393033931 -51 27022128469508096;265570778734\
    01 -50 27022128274505728;10984004248275 -50 27022128274477056;6147934679803 -49 2702212827\
    4473472;6231431278857 -51 27022128274473024;2433881445471 -49 27022128274472968;-322674833\
    7073 -50 27022128274472961;-24060931890967 -51 27022128274472960;23461527543255 -51 270221\
    28272379904;-14367831413 -50 27022128272375872;-7569060210695 -51 27022128272375809;-15081\
    506217433 -51 27022128272375808;-2219285501873 -51 27022128270282752;-12755705905387 -51 2\
    7022128270279168;-661257794815 -49 27022128270278720;-2677452144233 -50 27022128270278657;\
    3892962707269 -48 27022128270278656;-3363434211937 -49 27022128268214272;8878734585327 -4\
    9 27022128268185600;1267896256373 -50 27022128268182016;-8038911611799 -49 270221282681815\
    68;3598089478449 -49 27022128268181512;40566463553 -46 27022128268181505;-32837283627665 -\
    50 27022128268181504;-284171029863 -45 27022128264019968;393830318893 -49 2702212826399129\
    6;880607718411 -47 27022128263987264;9886019164169 -51 27022128263987208;-2446757955865 -4\
    9 27022128263987201;-6394177816181 -47 27022128263987200;-6625634632589 -50 27022128261922\
    816;-880922591493 -48 27022128261894144;-21258680765231 -51 27022128261890560;-29745890377\
    557 -50 27022128261890112;9398858754245 -51 27022128261890056;-1758678296465 -50 270221282\
    61890049;24310625996815 -50 27022128261890048;-2312097984009 -48 27022128201105408;-466811\
    93814517 -51 27022128201076736;4638503137135 -49 27022128201072704;12332731838411 -51 2702\
    2128201072648;-2538001784277 -49 27022128201072641;25319340351937 -51 27022128201072640;-2\
    67861459061 -49 27022128194813952;6014672966595 -49 27022128194785280;10252708217569 -51 2\
    7022128194781696;11456278386509 -51 27022128194781248;-3323126126071 -51 27022128194781192\
    \x3b-14155891718675 -51 27022128194781185;373471766965 -51 27022128194781184;2365367085524\
    5 -51 27022128192688128;243666564001 -51 27022128192684096;-43883364215 -51 27022128192684\
    033;-2346836611205 -49 27022128192684032;69333115164907 -49 27022126328320000;432751178272\
    133 -50 27022126328315968;1940979712083371 -51 27022126328315905;40947874889798692602969 -\
    75 27022126328315904;-320093046651751 -51 27022126322057216;-18207752028367 -49 2702212632\
    2028544;5276813392705 -51 27022126322024512;122613066618659 -51 27022126322024449;-2615795\
    4997557202572207 -77 27022126322024448;330923924414415 -51 27022126127022080;-334940453544\
    575 -51 27022126126993408;726129379423 -43 27022126126989824;462394474281801 -51 270221261\
    26989376;87200345220879 -48 27022126126989320;385051063541237 -50 27022126126989313;269539\
    536319875538155997 -78 27022126126989312;1171931654678927 -51 27022126124896256;2769185462\
    60195 -50 27022126124892224;183904560191105 -51 27022126124892161;-4210151635673209528597 \
    -76 27022126124892160;604336959202589 -51 27022126122799104;8928940297761 -49 270221261227\
    95520;-196740728253119 -51 27022126122795072;158758789811033 -50 27022126122795009;-871109\
    35231241691661161 -78 27022126122795008;-1203771127107 -44 27022126120730624;7085668356536\
    5 -50 27022126120701952;-351683713512049 -50 27022126120698368;501163734866801 -51 2702212\
    6120697920;136220166059239 -49 27022126120697864;705926296693847 -51 27022126120697857;-44\
    1089030393558235463277 -78 27022126120697856;365197304414603 -51 27022126116536320;2759230\
    26165759 -51 27022126116507648;141152357626745 -51 27022126116503616;12694938322661 -51 27\
    022126116503560;-31176143066141 -51 27022126116503553;-114440162162024964093769 -77 270221\
    26116503552;335613615706433 -51 27022126114439168;84060830441867 -50 27022126114410496;-77\
    55210859905 -49 27022126114406912;-46041556769665 -51 27022126114406464;-32931831350625 -5\
    1 27022126114406408;54285991666283 -49 27022126114406401;-58714442835778670125781 -78 2702\
    2126114406400;-7801700495165 -51 27021870842806272;-14009803947459 -50 27021870842777600;8\
    554147599471 -50 27021870842773568;-5561011473571 -51 27021870842773505;-36668889942723 -5\
    1 27021870842773504;60315985282547 -52 27021870840709120;111086119872389 -52 2702187084068\
    0448;-8504986462447 -51 27021870840676864;-9426198438103 -51 27021870840676416;76886795493\
    19 -51 27021870840676353;-111529276921 -51 27021870840676352;19581290282629 -51 2702187070\
    6491392;-50121883930695 -51 27021870706462720;1169320244417 -51 27021870706459136;68084845\
    11267 -49 27021870706458688;-5302608124507 -50 27021870706458632;-668443138917 -48 2702187\
    0706458625;55809964935219 -50 27021870706458624;18952297469265 -52 27021870704394240;21382\
    659448707 -51 27021870704365568;-23923376063767 -51 27021870704361536;-4025579767543 -50 2\
    7021870704361473;-4656220918297 -51 27021870704361472;2200982866705 -49 27021870702297088;\
    -4864482110739 -50 27021870702268416;-12640973698323 -50 27021870702264384;130445279535 -4\
    6 27021870702264328;16312919891449 -50 27021870702264320;46634658807689 -51 27021870574370\
    816;34693222071649 -51 27021870574342144;79982527153023 -51 27021870574338560;498969900668\
    5 -49 27021870574338112;3925788421991 -48 27021870574338049;12255993082187 -49 27021870574\
    338048;-1533960820767 -48 27021870572273664;-27027383029337 -51 27021870572244992;-3659127\
    030319 -48 27021870572241408;-6495281714093 -50 27021870572240960;-22209535986237 -51 2702\
    1870572240897;-15710837532519 -51 27021870572240896;3118599315789 -47 27021870568079360;31\
    829745381015 -51 27021870568050688;2775110639229 -51 27021870568047104;-31118906771115 -5\
    1 27021870568046656;1946817080033 -49 27021870568046600;742913003939 -51 27021870568046593\
    \x3b-9990883917901 -47 27021870568046592;8196434374897 -51 27021870565982208;-347377034025\
    7 -50 27021870565953536;2070564922091 -50 27021870565949504;-19115032079095 -51 2702187056\
    5949441;-242527187204199 -51 27021870565949440;20500250820765 -50 27021870563885056;113296\
    785915419 -52 27021870563856384;1661611929789 -51 27021870563852800;-8578230863931 -50 270\
    21870563852352;12645294132727 -50 27021870563852289;212914934902483 -51 27021870563852288;\
    9665436489823 -50 27021870505164800;2337220316783 -49 27021870505136128;5811907603845 -49 \
    27021870505132544;-4738792989579 -50 27021870505132096;5926999770071 -51 27021870505132033\
    \x3b-5824926484145 -50 27021870505132032;-2059355894657 -49 27021870500970496;-26129429547\
    03 -50 27021870500941824;-27932338064229 -50 27021870500937792;-3527255661101 -51 27021870\
    500937736;-153939393575 -47 27021870500937729;22665801446793 -51 27021870500937728;-455799\
    90621773 -51 27021870496776192;8386313000797 -50 27021870496747520;24730912499209 -51 2702\
    1870496743936;-18427577816645 -51 27021870496743488;11138450540437 -50 27021870496743425;-\
    38070308522103 -51 27021870496743424;1190439717401 -47 27021870494679040;8735195424995 -5\
    1 27021870494650368;-2107428092255 -51 27021870494646336;646038286821 -51 2702187049464627\
    3;180656216451 -49 27021870494646272;1385631408267603005267 -76 27021868695322624;11410561\
    119559747963957 -76 27021868695293952;8142449460387214946591 -77 27021868695289920;9299235\
    999909752190441 -77 27021868695289857;-1867063704114264278194037064963 -102 27021868695289\
    856;12827670191376571862929 -76 27021868693225472;28742934436265231189585 -77 270218686931\
    96800;15418504197496258865847 -77 27021868693193216;288952954309344951509 -72 270218686931\
    92768;-28512779092238303921073 -77 27021868693192705;-1259815601903191122299027772891 -10\
    3 27021868693192704;20505740828059872171303 -77 27021868559007744;-159997156392586354591 -\
    70 27021868558979072;21306075760945236248643 -76 27021868558975488;2734643659769330567250\
    3 -77 27021868558975040;19533216243161344608037 -76 27021868558974984;-2547337712253284332\
    5509 -77 27021868558974977;2607713929926468120610428572997 -102 27021868558974976;11358430\
    44700889323109 -74 27021868556910592;-1046233854397042000505 -76 27021868556881920;2336011\
    0362884952449077 -77 27021868556877888;-20558718329708847744751 -76 27021868556877825;-115\
    5335619484319766953797534197 -102 27021868556877824;-8719716377548447245191 -77 2702186855\
    4813440;7462252339305772734129 -77 27021868554784768;5365553579282859414315 -77 2702186855\
    4780736;24432057289221830902627 -77 27021868554780680;1501638337157702618869737448251 -10\
    3 27021868554780672;23897377392376891784903 -77 27021868426887168;20915218161675610759933 \
    -76 27021868426858496;24402019066767136857499 -77 27021868426854912;1713115694099240568053\
    9 -77 27021868426854464;133408507799829684701 -76 27021868426854401;1090625651325057004896\
    224195655 -104 27021868426854400;12632404334349252529863 -76 27021868424790016;21117867920\
    331399854737 -76 27021868424761344;19913559263821244494691 -77 27021868424757760;215087732\
    4503346354381 -76 27021868424757312;-15581505913286999733919 -77 27021868424757249;3290521\
    771333925204408827462287 -104 27021868424757248;22706784276836696886399 -77 27021868420595\
    712;15768124522941289475191 -77 27021868420567040;8187051359877567983673 -76 2702186842056\
    3456;3198386251881202835271 -74 27021868420563008;10900646081378833420935 -76 270218684205\
    62952;-11748299106680460489453 -76 27021868420562945;-343026420896569421457819666033 -104 \
    27021868420562944;7311813106156283516737 -76 27021868418498560;8658971383367390026271 -76 \
    27021868418469888;7233064724115733998991 -76 27021868418465856;-4455198803221833854081 -7\
    7 27021868418465793;-6379262602566232344474758922613 -104 27021868418465792;90274905769337\
    77761729 -76 27021868416401408;22796887258058963832181 -77 27021868416372736;9552765222838\
    836857537 -77 27021868416369152;-758358815373876915251 -77 27021868416368704;2066231850905\
    113827977 -75 27021868416368641;474206476172524965731653467385 -102 27021868416368640;-426\
    3406408747 -49 22519095647801856;-58423239432993 -50 22519095647798272;1826908866199 -47 2\
    2519095647797824;1111285944111 -50 22519095647797768;-50961094880947 -49 22519095647797761\
    \x3b83558393146775 -51 22519095647797760;-3880878907991 -48 22519095647797376;723135798634\
    3 -51 22519095647797313;-45845388914759 -50 22519095647797312;-26374903187185 -51 22519095\
    645704704;-36255321259001 -50 22519095645701120;-3293285618473 -51 22519095645700672;40381\
    75540351 -49 22519095645700616;1863207460357 -48 22519095645700609;-26511674044063 -51 225\
    19095645700608;-270385099481 -47 22519095645700224;-3376384386903 -49 22519095645700168;-8\
    779515422559 -50 22519095645700161;92205187971417 -51 22519095645700160;-2605424864301 -4\
    8 22519095641513984;7797562144337 -50 22519095641509952;10399695687287 -51 225190956415098\
    89;21961337980383 -51 22519095641509888;-2922348947469 -49 22519095641505920;817856193980\
    3 -50 22519095641505857;4451602837887 -50 22519095641505856;256412685059 -46 2251909563941\
    6832;375647461733 -48 22519095639412800;105676986773 -44 22519095639412744;12185913254565 \
    -51 22519095639412737;92567022174047 -51 22519095639412736;-2603534644159 -50 225190956394\
    08768;45926878613 -44 22519095639408712;-31274807628809 -51 22519095639408705;119787905922\
    363 -51 22519095639408704;-1080997280543 -50 22519095515681280;-59047944283641 -51 2251909\
    5515677696;266000669369 -50 22519095515677248;2615573683759 -49 22519095515677192;-5095333\
    305455 -48 22519095515677185;13278259548749 -50 22519095515677184;375201463335 -46 2251909\
    5515676800;-22785989755127 -51 22519095515676744;-7403626759679 -50 22519095515676737;-400\
    52169530577 -51 22519095515676736;-126505853761201 -51 22519095505199104;-6087703533437 -5\
    1 22519095505195520;15193954179557 -51 22519095505195072;-23503853788023 -49 2251909550519\
    5016;-384587488275 -50 22519095505195009;36341270744463 -50 22519095505195008;-39199151381\
    115 -51 22519095505191936;-6581987737587 -51 22519095505191432;-12185470264891 -50 2251909\
    5505191425;51944933995615 -51 22519095505191424;21364079316643 -51 22519095505191040;19981\
    2838245 -51 22519095505190984;6716790244677 -51 22519095505190977;-18380759885331 -51 2251\
    9095505190976;-119435550899 -47 22519095503101952;-4792404341295 -50 22519095503097920;-23\
    662295027911 -51 22519095503097857;-3842231806441 -51 22519095503097856;10366420173297 -5\
    1 22519095503093888;14217694080983 -51 22519095503093825;12673108038543 -51 22519095503093\
    824;-18392643769439 -51 22519095501001216;710904845095 -51 22519095500997632;-761071473535\
    1 -50 22519095500997121;-3314528508927 -49 22519095500997120;-6023319160331 -50 2251906149\
    3587968;7963671364681 -50 22519061493583873;-9843824690731 -49 22519061493583872;442157636\
    13035 -51 22519061493579848;-39630013619155 -51 22519061493579841;12248562265191 -49 22519\
    061493579785;-14371847035673 -51 22519061493579778;37613264636809 -49 22519061493579777;-2\
    6529187609693 -51 22519061489393664;-40532643164225 -51 22519061489390080;-4790280109807 -\
    49 22519061489389632;25531066829539 -51 22519061489389569;71242665901765 -51 2251906148938\
    9568;-26047206707955 -51 22519061489386496;31624975896361 -50 22519061489386048;1983162843\
    78189 -51 22519061489385985;42215761005377 -51 22519061489385984;21439577165875 -51 225190\
    61489385600;59021651316125 -51 22519061489385537;-32778909879363 -51 22519061489385536;-57\
    43642403447 -51 22519061489385481;43309305621861 -51 22519061489385474;33366315383925 -50 \
    22519061489385473;-7782765069261 -51 22519061487296512;23338167462213 -51 2251906148729242\
    4;-11287310521267 -49 22519061487292417;94090949315811 -51 22519061487292416;2366913590033\
    3 -50 22519061487288840;17162191885685 -50 22519061487288392;-5257201074847 -51 2251906148\
    7288385;14525547433993 -51 22519061487288336;-2163350679395 -51 22519061487288329;29029689\
    5644505 -51 22519061487288328;14621107082911 -51 22519061487288322;5160849771551 -46 22519\
    061487288321;-39581788691621 -50 22519061155946496;-216534733117985 -51 22519061155942912;\
    -22078422357391 -51 22519061155942464;-69978312349719 -51 22519061155942408;-1065549535409\
    5 -50 22519061155942401;-36723934673423 -51 22519061155942400;-25660413691659 -51 22519061\
    155939328;-65124408049697 -51 22519061155938880;2178984022055 -48 22519061155938824;-15940\
    636154783 -51 22519061155938817;7072213621425 -47 22519061155938816;-119437672283419 -51 2\
    2519061155938432;-143117056282025 -50 22519061155938376;-686616804727 -51 2251906115593836\
    9;-119831705316979 -51 22519061155938368;-92583579907821 -51 22519061155938320;85428292065\
    485 -51 22519061155938313;156420213179013 -51 22519061155938312;-11921980879123 -49 225190\
    61155938306;-301666993616641 -51 22519061155938305;-54574819979625 -51 22519061151752192;2\
    7289470512191 -51 22519061151748608;-1250805618115 -51 22519061151748160;-24149461495983 -\
    51 22519061151748104;32731585082707 -51 22519061151748097;-14188830552941 -49 225190611517\
    48096;902214441451 -49 22519061151745024;-29674594396989 -51 22519061151744576;-1644421690\
    8907 -50 22519061151744520;-2116262106309 -48 22519061151744513;7988253098099 -49 22519061\
    151744512;45206777685091 -51 22519061151744128;12149949002391 -50 22519061151744072;-30197\
    871030855 -51 22519061151744065;83074079687167 -50 22519061151744064;-56074889177177 -51 2\
    2519061151744016;1035144632859 -48 22519061151744009;-33704168898517 -51 22519061151744008\
    \x3b2584449125797 -50 22519061151744002;108634178093835 -50 22519061151744001;-32430313008\
    21 -51 22519061145460736;2180604843483 -50 22519061145456648;45896152856589 -51 2251906114\
    5456641;-31502829677577 -51 22519061145456640;82647848639 -44 22519061145453064;1671735285\
    7471 -50 22519061145452616;8084228925995 -51 22519061145452609;3769926338941 -49 225190611\
    45452560;-22363450865113 -50 22519061145452552;21221504561745 -51 22519061145452546;733339\
    2060793 -48 22519061145452545;785049855419 -47 22519061143363584;4767157978911 -48 2251906\
    1143359552;25279720640017 -51 22519061143359489;-10508463844305 -49 22519061143359488;2704\
    04843971 -50 22519061143355520;211111945423 -45 22519061143355457;20463820275623 -51 22519\
    061143355456;3640363850515 -49 22519061143355394;1537060696877 -46 22519061143355393;16095\
    625138505 -51 22519061141266432;27120102376155 -51 22519061141262848;7442484814097 -51 225\
    19061141262400;10196648381121 -49 22519061141262337;142744306081637 -51 22519061141262336;\
    5915211698819 -51 22519061141259264;865464773583 -46 22519061141258753;-7209067981841 -51 \
    22519061141258752;581803329197 -50 22519061141258305;2111349629441 -50 22519061141258242;7\
    0392201448855 -51 22519061141258241;12677049851593 -52 22518546229625344;9818935524379 -5\
    0 22518545961197568;360915105439 -49 22518545961193984;-642323238403 -51 22518545961193480\
    \x3b-6416240918863 -49 22518545961193473;37828779455853 -51 22518545961193472;-30840829078\
    431 -51 22518545961190400;18993650796407 -51 22518545961189896;-14125551785787 -51 2251854\
    5961189889;-39278812143407 -50 22518545961189888;-2889436677203 -49 22518545959096832;-835\
    7778359183 -50 22518545959093248;18306031090307 -51 22518545959092744;19073027434943 -50 2\
    2518545959092737;41344176274571 -51 22518545959092736;9326918352425 -51 22518545952808960"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "\
    1638149793001 -49 22518545952805376;11594510680467 -51 22518545952804872;20437217386883 -5\
    1 22518545952804865;15764214432227 -49 22518545952804864;10552933543069 -50 22518545952801\
    792;11011507509059 -51 22518545952801288;-213245375417 -49 22518545952801281;9066385915603\
    9 -51 22518545952801280;33530606784187 -51 22518545826979840;-5236967896859 -51 2251854582\
    6976256;16613892033673 -51 22518545826975808;-7251535361329 -51 22518545826975745;44591425\
    995749 -52 22518545826975744;13649635393159 -51 22518545826972672;-1587146092951 -50 22518\
    545826972224;-1594750462667 -47 22518545826972161;44214408403189 -52 22518545826972160;-12\
    982667414021 -52 22518545826971712;-26604017233687 -50 22518545824882688;-88671083810669 -\
    51 22518545824879104;-104294728320933 -51 22518545824878656;-32053250565939 -51 2251854582\
    4878600;-15724854345419 -51 22518545824878593;11021666875683 -49 22518545824878592;-584611\
    57784561 -50 22518545824875520;1445301432365 -49 22518545824875072;2059742655653 -48 22518\
    545824875016;-99773780100751 -50 22518545824875009;-233026370051643 -52 22518545824875008;\
    -15245056504243 -50 22518545822781952;-79915606703283 -51 22518545822778368;887958077371 -\
    49 22518545822777920;-52906908160217 -51 22518545822777864;-13902626098763 -51 22518545822\
    777857;43531028418225 -51 22518545822777856;10877900992219 -52 22518545822777352;357077592\
    8441 -51 22518545820684800;-52605869862001 -51 22518545820681216;-7833854136291 -50 225185\
    45820680768;-7552123100589 -50 22518545820680705;101283681912029 -52 22518545820680704;-33\
    457680497493 -52 22518545820680256;-30378662920193 -50 22518545818591232;-4767913926433 -5\
    0 22518545818587648;3057492410043 -49 22518545818587200;3552810959211 -50 2251854581858714\
    4;9461799774857 -50 22518545818587137;-34844532621403 -51 22518545818587136;-2935802317318\
    1 -51 22518545818584064;-23145775153755 -51 22518545818583616;-7637784211629 -49 225185458\
    18583560;-513840235597 -50 22518545818583553;-29205809255877 -51 22518545818583552;-844020\
    7753333 -50 22518545816494080;10861832275889 -51 22518545816490496;-1560672955867 -48 2251\
    8545816489992;5614182165393 -49 22518545816489985;40274652349739 -52 22518545816489984;-11\
    977550176715 -51 22518545816486912;-8577900391 -46 22518545816486408;-1669769008211 -48 22\
    518545816486401;17311474336579 -49 22518545816486400;-201120947179 -45 22518545816485896;-\
    1353749119747 -47 22518545814396928;6737985224769 -49 22518545814393344;24772768756905 -5\
    1 22518545814392896;214975343071 -49 22518545814392833;111748842990869 -52 225185458143928\
    32;22437239170443 -50 22518545814389760"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0482.rows.drop 29226).take 507) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0482Slice057.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0482Slice058.rows).drop 42).take 507 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 42 507
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice043.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice044.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice045.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice046.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice047.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice048.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice049.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice050.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice051.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice052.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice053.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice054.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice055.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice056.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice057.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0482Slice058.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice059.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice060.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0483.rows.drop 10359).take 18) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0483Slice020.rows).drop 119).take 18 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.one 119 18 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice020.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice021.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 525
    (certificateNumeral% "224821578641091210972131591737646589823635948485615179407427706046870\
    2301184626855514682124401478362256608483565823123180423089468451734846040696067413470685\
    9388945635271274120745258950839435325709710307982186261157817698016074478739285942306976\
    868160663852496775660027929320935130683265020778475781886050858")
    ((EN.Certificate.ReplayResidualRows.Merge01Part0482.rows.drop 29226).take 507)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0483.rows.drop 10359).take 18) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0241Slice059
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0241Slice060



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "729889873267 -50 22518545814389312;-7\
    821956214375 -51 22518545814389249;104636171863449 -51 22518545814389248;-1068477412269 -5\
    2 22518545814388800;-6244793751823 -50 22518545759867392;-2309222921303 -49 22518545759863\
    808;-3978007494011 -51 22518545759863304;-3151376186781 -50 22518545759863297;-33670126068\
    159 -52 22518545759863296;-10273617144049 -49 22518545751482368;-11560822211 -49 225185457\
    51478784;518039569881 -51 22518545751478280;2243130458101 -48 22518545751478273;-743207864\
    2267 -52 22518545751478272;-5397669130383 -50 22518545751475200;-10944711219001 -51 225185\
    45751474696;934531736277 -48 22518545751474689;-7123893490789 -49 22518545751474688;-92302\
    10388489 -49 22518545747288064;-10265496884955 -50 22518545747284480;6101689777711 -49 225\
    18545747284032;-3195214153695 -51 22518545747283976;12041394085185 -51 22518545747283969;-\
    29586724188867 -50 22518545747283968;-696881861999 -49 22518545747280896;6507542057155 -5\
    0 22518545747280448;-2750504227877 -49 22518545747280392;-11645809768101 -51 2251854574728\
    0385;-22321966070207 -51 22518545747280384;-9178683641223 -52 22518545747279936;2924931627\
    353 -48 22518545745187328;-12349060795407 -51 22518545745183744;3720237168073 -49 22518545\
    745183240;11526790243123 -51 22518545745183233;-6193594412181 -51 22518545745183232;286616\
    9150855 -50 22518544082141704;-588489893737 -52 22518544082141696;-3080340153299 -51 22518\
    544082141256;-5978922331575 -50 22518544082141200;8587669378891 -49 22518544082141192;4031\
    885327837 -48 22518543813713920;23276142592393 -50 22518543813710336;-2137248798291 -49 22\
    518543813709832;-19546349891 -47 22518543813709825;202263947602559 -52 22518543813709824;-\
    28483601263783 -51 22518543813706752;-716310696141 -47 22518543813706248;11901015784791 -5\
    0 22518543813706241;-157473978691215 -51 22518543813706240;-16920188675 -49 22518543813705\
    800;-892873385255 -48 22518543813705744;21050709528053 -49 22518543813705737;1699896084004\
    9 -51 22518543813705736;52085945118195 -51 22518543813705730;27407993601043 -49 2251854381\
    3705729;77649140754517 -51 22518543811613184;-2249311473311 -51 22518543811609600;58752102\
    740501 -51 22518543811609096;106950206303857 -51 22518543811609089;362998449629089 -51 225\
    18543811609088;-11103527090887 -51 22518543811608592;8303213846289 -48 22518543811608585;-\
    6878085610769 -49 22518543811608584;-668505601329 -51 22518543811608578;72945304448805 -5\
    1 22518543811608577;11132805479183 -49 22518543805325312;5778900393207 -47 225185438053217\
    28;17063338241035 -49 22518543805321224;23835220556103 -50 22518543805321217;4558796686972\
    3 -49 22518543805321216;-17804798337679 -51 22518543805318144;-6444005664205 -50 225185438\
    05317640;80926125557811 -51 22518543805317633;46738427458669 -48 22518543805317632;-419514\
    75521 -43 22518543805317136;56161018708273 -51 22518543805317129;105941992386773 -51 22518\
    543805317128;17254815718617 -50 22518543805317122;123673566981889 -51 22518543805317121;16\
    655114244707 -51 22518543679496192;13179570429513 -49 22518543679492608;3184481669881 -48 \
    22518543679492160;25349233894865 -51 22518543679492104;37819414250407 -51 2251854367949209\
    7;-206954691215 -51 22518543679492096;-3522700824497 -50 22518543679489024;-3613161292154\
    5 -51 22518543679488576;-15375732813839 -51 22518543679488520;-12896832293925 -51 22518543\
    679488513;12961458081767 -50 22518543679488512;-2318613716641 -51 22518543679488128;-24490\
    281591627 -51 22518543679488072;86861535136495 -51 22518543679488065;-55962987013997 -52 2\
    2518543679488064;-18546499137047 -51 22518543679488016;22006947479729 -50 2251854367948800\
    8;-17807725763279 -50 22518543679488002;81275200588913 -51 22518543679488001;-142543169119\
    79 -50 22518543677399040;136936077932869 -51 22518543677395456;-19621978087205 -49 2251854\
    3677395008;39876003531033 -51 22518543677394952;130990548586785 -51 22518543677394945;4623\
    60953199509 -51 22518543677394944;-71003204506977 -51 22518543677391872;35178654904483 -5\
    0 22518543677391424;28415384416703 -50 22518543677391368;-121491472921301 -51 225185436773\
    91361;241417368679491 -51 22518543677391360;-68224267318977 -51 22518543677390976;-5997079\
    698017 -48 22518543677390920;88718764495421 -51 22518543677390913;65560514489179 -50 22518\
    543677390912;-15325407117687 -49 22518543677390864;24742498624761 -49 22518543677390857;-1\
    2672943036263 -49 22518543677390856;-13150012562917 -50 22518543677390850;315451968452719 \
    -51 22518543677390849;-4344201344545 -48 22518543675298304;-32422731274715 -51 22518543675\
    294720;5000352266609 -48 22518543675294272;-544508311437 -43 22518543675294216;-2181739987\
    5653 -51 22518543675294209;194587215414141 -51 22518543675294208;-6224944677331 -51 225185\
    43675293768;-12199068688169 -51 22518543675293712;70835109455079 -51 22518543675293705;211\
    567983962585 -51 22518543675293704;-38384971894483 -51 22518543675293698;-144991574351043 \
    -50 22518543675293697;11693218428055 -49 22518543673201152;-10772102820831 -49 22518543673\
    197568;3992884280879 -48 22518543673197120;19307086450593 -50 22518543673197064;3527939575\
    4445 -50 22518543673197057;-54282690339815 -51 22518543673197056;16054672050369 -50 225185\
    43673196672;5253195731751 -51 22518543673196616;25499793434395 -50 22518543673196609;19988\
    919948999 -52 22518543673196608;-14895166157981 -51 22518543673196560;-80942838544155 -51 \
    22518543673196552;-67449338450579 -51 22518543673196546;124563703463265 -51 22518543673196\
    545;29300821264001 -50 22518543671107584;10470960954897 -47 22518543671104000;114886305409\
    21 -49 22518543671103552;28732621723979 -50 22518543671103496;221917606623713 -51 22518543\
    671103489;320519054597803 -51 22518543671103488;-27503159080803 -51 22518543671100416;5241\
    4744382939 -51 22518543671099968;-2849143454349 -51 22518543671099912;9345283776227 -48 22\
    518543671099905;522420932776677 -51 22518543671099904;-46783402483835 -51 2251854367109952\
    0;-1340232118891 -51 22518543671099464;31441573421109 -51 22518543671099457;1179924021508\
    7 -51 22518543671099456;11549491434565 -51 22518543671099408;34031226848723 -51 2251854367\
    1099401;186479135567091 -51 22518543671099400;21587183422819 -50 22518543671099394;1014672\
    86160683 -50 22518543671099393;-7298388804013 -50 22518543669010432;2677761600563 -51 2251\
    8543669006848;102846530863105 -51 22518543669006344;-7551989419731 -51 22518543669006337;1\
    03632987509455 -52 22518543669006336;-11274692215217 -51 22518543669003264;11718746762753 \
    -50 22518543669002760;-10582396494955 -49 22518543669002753;91583775926197 -50 22518543669\
    002752;-3036593365991 -48 22518543669002312;4100871811915 -51 22518543669002256;3164051267\
    1909 -51 22518543669002249;-213177760794501 -52 22518543669002248;6068992853121 -51 225185\
    43669002242;29422869559443 -51 22518543669002241;30801298243755 -51 22518543666913280;2699\
    4802970015 -51 22518543666909696;-4749711152653 -49 22518543666909248;-473853973667 -51 22\
    518543666909192;55695558507051 -51 22518543666909185;146712396930419 -51 22518543666909184\
    \x3b7591453613473 -50 22518543666906112;28586180917503 -51 22518543666905664;-474932803242\
    3 -48 22518543666905608;5395359638149 -51 22518543666905601;216547009849027 -51 2251854366\
    6905600;-6899528782863 -49 22518543666905216;5747117254651 -51 22518543666905160;758684373\
    5191 -51 22518543666905153;159179335360623 -51 22518543666905152;5478914815757 -51 2251854\
    3666905104;72011607623111 -50 22518543666905096;2947506612221 -49 22518543666905090;116391\
    188716683 -51 22518543666905089;-7467144838551 -50 22518477443047424;25957502949259 -51 22\
    518477443043392;140019032961 -47 22518477443043329;-19128486721353 -51 22518477443043328;1\
    0706573082813 -51 22518477443039808;-17017176370301 -51 22518477443039360;-12484923709735 \
    -50 22518477443039304;39748462947441 -50 22518477443039296;19563604939069 -51 225184774409\
    50272;22574009450353 -50 22518477440946688;14577294682341 -51 22518477440946240;9242363286\
    215 -51 22518477440946177;177113157324867 -52 22518477440946176;29208213718977 -51 2251847\
    7440943104;6669181468959 -51 22518477440942656;27919150734995 -51 22518477440942593;954660\
    49758825 -51 22518477440942592;17556836054997 -51 22518477306732544;4052242277143 -48 2251\
    8477306728960;19534914314305 -51 22518477306728512;-4317001425449 -49 22518477306728456;-1\
    4296177549 -50 22518477306728449;50517024316591 -51 22518477306728448;-2962164467547 -51 2\
    2518477306725376;43586155955233 -51 22518477306724928;20858939153859 -50 22518477306724865\
    \x3b-9712227112847 -48 22518477306724864;11031134264661 -51 22518477306724480;120363153194\
    79 -51 22518477306724424;-6938345762147 -51 22518477306724416;17014819953827 -50 225184773\
    02538240;7781799645845 -49 22518477302534208;22044671340777 -51 22518477302534145;47304429\
    852453 -51 22518477302534144;-50322723435683 -51 22518477302530624;-35215419898721 -51 225\
    18477302530176;-2286741109847 -50 22518477302530120;-3065027782763 -47 22518477302530112;-\
    66303296021541 -51 22518477174611968;-16452788611377 -51 22518477174608384;-3935641114317 \
    -50 22518477174607936;-29671979262603 -51 22518477174607880;-7205804024763 -48 22518477174\
    607872;-13172210878637 -51 22518477174604352;-11653168824145 -51 22518477174603904;-548669\
    6340005 -51 22518477174603848;-15400517634177 -51 22518477174603840;-4012546428267 -52 225\
    18477174603784;-7131164012143 -51 22518477172514816;-28307380221371 -51 22518477172511232;\
    1984088383897 -51 22518477172510784;-3873031253139 -48 22518477172510728;16642390103259 -5\
    1 22518477172510721;23904208512825 -52 22518477172510720;-34451580976923 -51 2251847717250\
    7648;10928822282693 -50 22518477172507200;-7031541782139 -50 22518477172507137;19709891171\
    687 -51 22518477172507136;-5569281929669 -50 22518477172506752;-4937076314347 -51 22518477\
    172506696;-34374419473191 -50 22518477172506688;-10302597744665 -49 22518477168320512;7842\
    6691619 -48 22518477168316928;-6286294369769 -49 22518477168316480;-57341236495271 -51 225\
    18477168316424;1095179396225 -48 22518477168316417;18780278421179 -51 22518477168316416;-6\
    339590497545 -49 22518477168313344;-297633503889 -43 22518477168312896;-2381517525075 -49 \
    22518477168312833;22846273731611 -51 22518477168312832;-2625372619991 -47 2251847716831244\
    8;-3166146607575 -49 22518477168312392;69483844846573 -51 22518477168312384;5300211422216\
    3 -52 22518477168312328;-2637268042233 -48 22518477166223360;-9071541270521 -50 2251847716\
    6219328;-12948832013319 -49 22518477166219265;-107793567572847 -52 22518477166219264;-3382\
    647623075 -48 22518477166215744;-2409285865593 -48 22518477166215296;-1135673830481 -48 22\
    518477166215240;50187660671583 -51 22518477166215232;7765780715463 -51 22518477164126208;-\
    6424004190249 -51 22518477164122624;19577496812245 -50 22518477164122176;-7441337138607 -5\
    1 22518477164122120;120655783944517 -52 22518477164122112;-2881532331077 -49 2251847716411\
    8592;3860882824993 -48 22518477164118144;-6732099388501 -51 22518477164118088;619306156199\
    81 -50 22518477164118080;4281042519683 -52 22518477164118024;-40886740873063 -51 225184770\
    40394240;-81279866196951 -50 22518477040390656;-12358600789807 -50 22518477040390208;-8840\
    195151253 -50 22518477040390152;10587126286663 -51 22518477040390145;-22336151808495 -50 2\
    2518477040390144;3133096746141 -51 22518477040387072;5834164241795 -50 22518477040386624;1\
    0489454907233 -51 22518477040386561;6397700371307 -51 22518477040386560;-70144680850489 -5\
    1 22518477040386176;-54374738447295 -51 22518477040386120;-130445510686327 -51 22518477040\
    386112;825981128871 -48 22518477038297088;-25830694776447 -50 22518477038293504;2806849297\
    77 -51 22518477038293056;2687811746757 -51 22518477038293000;24126681641417 -51 2251847703\
    8292993;30608174198571 -51 22518477038292992;-18472974610901 -50 22518477038289920;-310841\
    21708379 -51 22518477038289472;-6983137177107 -51 22518477038289409;-31448541325559 -52 22\
    518477038289408;1063943634345 -50 22518477038289024;-51294645012969 -51 22518477038288968;\
    70476629117379 -51 22518477038288960;-987795069 -36 22518477034102784;5071870001835 -50 22\
    518477034099200;3719770124009 -50 22518477034098752;507097854035 -48 22518477034098696;-90\
    23545985023 -49 22518477034098689;68288704927327 -52 22518477034098688;-3389434555045 -51 \
    22518477034095616;10661424684293 -50 22518477034095168;-3873268850137 -51 2251847703409510\
    5;74714855150579 -52 22518477034095104;-339766478107 -47 22518477034094720;-9941653828899 \
    -51 22518477034094664;2149771023481 -49 22518477034094656;-51503969171881 -51 225184770320\
    05632;33466798812299 -51 22518477032002048;-20536871973085 -50 22518477032001600;-96803052\
    68471 -51 22518477032001544;-13493119958247 -50 22518477032001537;25557027211641 -51 22518\
    477032001536;-816227512241 -50 22518477031998464;-11144073159163 -51 22518477031998016;255\
    41358825047 -51 22518477031997953;-54293556607989 -52 22518477031997952;-4186440063791 -4\
    8 22518477031997568;-17198411861865 -50 22518477031997512;2619862239761 -48 22518477031997\
    504;10774626736701 -52 22518477031997441;-3864699515613 -50 22518477029908480;171277323365\
    87 -51 22518477029904896;-25167273837563 -51 22518477029904448;19052523098973 -50 22518477\
    029904392;6550731637471 -51 22518477029904385;-15710576754307 -51 22518477029904384;328743\
    1177259 -49 22518477029901312;-25525141640805 -51 22518477029900864;1045354108541 -50 2251\
    8477029900801;-23366196674739 -51 22518477029900800;-55493856368653 -51 22518477029900416;\
    16056484910451 -51 22518477029900360;6317423854449 -51 22518477029900352;-40880151436173 -\
    52 22518477029900296;-12773722876711 -49 22518477027811328;8910554186433 -50 2251847702780\
    7296;19037013739011 -51 22518477027807233;-121635592555261 -52 22518477027807232;166951181\
    14273 -51 22518477027803712;12537562483849 -51 22518477027803264;4325752756223 -49 2251847\
    7027803208;-7806210246511 -51 22518477027803200;-4954708480867 -50 22518477025714176;-1626\
    0873895639 -51 22518477025710592;-6257897635753 -51 22518477025710144;17651257441707 -51 2\
    2518477025710088;3046455604133 -51 22518477025710081;21265051251071 -50 22518477025710080;\
    4503911377269 -50 22518477025707008;-2506879583125 -48 22518477025706560;7540183318035 -5\
    0 22518477025706497;26765009113439 -52 22518477025706496;2200300096383 -51 225184770257061\
    12;5494539923189 -51 22518477025706056;548446419695 -45 22518477025706048;32107311258883 -\
    51 22518473215185408;22163069614751 -51 22518473215181824;-684583070925 -49 22518473215181\
    376;-5983046700889 -51 22518473215181320;-218938842641005 -51 22518473215181312;-375816942\
    2345 -51 22518473215180872;11310467352259 -50 22518473215180816;-27987782676485 -51 225184\
    73215180808;18962995835269 -50 22518472946753536;12420427769143 -51 22518472946749952;-970\
    2705112405 -51 22518472946749504;17215902490527 -50 22518472946749448;67517697132087 -49 2\
    2518472946749440;-4095242977803 -51 22518472946746368;1433661565735 -49 22518472946745920;\
    93657283254663 -51 22518472946745864;-185003029924975 -51 22518472946745856;-846705239036\
    9 -49 22518472946745472;-70204474513527 -50 22518472946745416;-70935733832895 -51 22518472\
    946745408;-6936064047215 -48 22518472946745360;18235009776895 -49 22518472946745352;-54737\
    73762167 -50 22518472944648704;-9057210831327 -51 22518472944648193;8535091746629 -52 2251\
    8472938360832;-485475212577 -52 22518472938357248;30614554053133 -52 22518472938356737;615\
    06990672167 -51 22518472879644672;34338314347829 -51 22518472879641088;-93000155562879 -5\
    1 22518472879640640;57798772958529 -51 22518472879640584;80952553139159 -50 22518472879640\
    576;1425190520235 -46 22518472879637504;-19961744148191 -51 22518472879637056;545519499034\
    95 -51 22518472879637000;14208304027383 -49 22518472879636992;-7166626723407 -50 225184728\
    79636608;-2341604954719 -48 22518472879636552;-329330531653019 -51 22518472879636544;50447\
    30925767 -48 22518472879636496;-56277643351357 -51 22518472879636488;-26330790411185 -51 2\
    2518472877547520;13753057745111 -49 22518472877543936;34825447169529 -50 22518472877543488\
    \x3b-45541055826491 -51 22518472877543432;-119747312976053 -51 22518472877543424;371134086\
    34191 -51 22518472877540352;56760244797467 -51 22518472877539904;-96096818377949 -51 22518\
    472877539848;255112679561051 -52 22518472877539840;-721577875299 -45 22518472877539456;-22\
    29009725233 -46 22518472877539400;-277150170880607 -51 22518472877539392;-9839098833045 -5\
    1 22518472877539344;3406738066087 -50 22518472877539336;30676430617753 -51 225184728775393\
    29;36793173751295 -51 22518472873349632;1916582344153 -47 22518472873346048;-1602479719223\
    1 -49 22518472873345600;2956919092825 -48 22518472873345544;73750672259831 -50 22518472873\
    345536;1673935547589 -48 22518472873345096;-59472320433881 -50 22518472873345040;-90731568\
    579363 -51 22518472873345032;-84238369646355 -51 22518472871256064;3717525216453 -51 22518\
    472871252480;31277484222515 -51 22518472871252032;50706495202393 -51 22518472871251976;-23\
    6899461181799 -52 22518472871251968;53323585365431 -51 22518472871248896;-29965382289337 -\
    51 22518472871248448;-66819714163395 -51 22518472871248392;84392450655147 -51 225184728712\
    48384;-66624062337875 -51 22518472871248000;-39934768659459 -51 22518472871247944;-1639986\
    27730951 -51 22518472871247936;281493127877 -47 22518472871247888;-94722362800367 -51 2251\
    8472871247880;31486520433615 -51 22518472869158912;43274505765707 -51 22518472869155328;-8\
    0918535173257 -51 22518472869154880;99914636985645 -51 22518472869154824"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "17480091789303 -4\
    9 22518472869154816;-1621165659131 -50 22518472869151744;-16767587129015 -51 2251847286915\
    1296;23123893162233 -51 22518472869151240;34170443554639 -49 22518472869151232;34017516504\
    099 -51 22518472869150848;30949745086611 -51 22518472869150792;337135700438881 -51 2251847\
    2869150784;5990052262221 -47 22518472869150736;126180358838605 -51 22518472869150728;95828\
    48170503 -50 22518472745423360;4972251436843 -49 22518472745419776;8524905236251 -51 22518\
    472745419328;30590780321433 -51 22518472745419272;-62631435932485 -50 22518472745419264;36\
    5424366277 -47 22518472745418824;-35726166089189 -51 22518472745418768;-70524070557751 -5\
    1 22518472745418760;4963741599491 -51 22518472737038336;42737220532143 -51 225184727370347\
    52;-73456501261645 -51 22518472737034304;22543186453723 -51 22518472737034248;326234602554\
    5 -52 22518472737034240;12608436510985 -49 22518472737031168;-25496747145651 -51 225184727\
    37030720;-13120765252663 -48 22518472737030664;-196144068479705 -52 22518472737030656;8302\
    77249175 -51 22518472737030272;-16670037701713 -49 22518472737030216;-2954862030311 -50 22\
    518472737030208;36806941763425 -51 22518472737030160;94583480719477 -50 22518472737030152;\
    32230404135097 -52 22518472737030145;46572469949159 -51 22518472734941184;1565566935877 -4\
    7 22518472734937600;-77816758850379 -51 22518472734937152;-369034103995 -46 22518472734937\
    096;203714361567815 -51 22518472734937088;-1148366203387 -46 22518472734934016;10639270813\
    431 -51 22518472734933568;-1400835803519 -48 22518472734933512;70992009304433 -52 22518472\
    734933504;57121368142239 -51 22518472734933120;86050037007089 -51 22518472734933064;875455\
    52748037 -51 22518472734933056;39909459153903 -51 22518472734933008;-12953547258483 -51 22\
    518472734933000;-7532928212001 -51 22518472730743296;11343358215633 -51 22518472730739712;\
    18937233470427 -51 22518472730739264;-2949276299389 -50 22518472730739208"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0482.rows.drop 29733).take 497) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0482Slice058.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0482Slice059.rows).drop 37).take 497 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.two 37 497 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice043.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice044.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice045.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice046.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice047.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice048.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice049.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice050.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice051.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice052.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice053.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice054.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice055.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice056.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice057.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice058.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0482Slice059.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice060.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0483.rows.drop 10377).take 60) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0483Slice020.rows).drop 137).take 60 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.one 137 60 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice020.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice021.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 557
    (certificateNumeral% "344222794376122854910683800318108942436938288823515535214940537254267\
    0163057378549687830983406228279809393172795212158916910932846959060666420292313539427604\
    1406389455296528819519267616178533641757994052854149950365764760335354095278909522911233\
    7081781768413175228076730472627691328589015977428110147648")
    ((EN.Certificate.ReplayResidualRows.Merge01Part0482.rows.drop 29733).take 497)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0483.rows.drop 10377).take 60) = rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0241Slice060
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0241Slice061



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-129873703681473 -52 2251847273073920\
    0;1371925999699 -50 22518472730738760;3655500308677 -49 22518472730738704;1739009563123 -4\
    5 22518472730738696;4230764924993 -49 22518443081207808;-15807115275833 -51 22518442680651\
    776;-134028900711 -47 22518442678554624;-708113305679 -52 22518442678551040;2824488897253\
    1 -50 22518442672263168;2663279921325 -50 22518442672259073;-590878722869 -51 225184426680\
    68864;-19013774276865 -51 22518442668064832;21764467348363 -50 22518442665971712;459532054\
    59471 -51 22518442665968128;-11624734764307 -52 22518408585154560;12677049851593 -52 22518\
    408583057408;24578372489923 -52 22518408515948544;-1191261220355 -52 22518408320913408;108\
    77900992219 -52 22518408320909824;309784747591 -48 22518408314621952;-23220173955757 -51 2\
    2518408314618368;-4593788522475 -52 22518408312524800;-19889142862787 -52 2251840830833049\
    6;-34922164880135 -52 22518408308326464;3297508828361 -52 22518408306233344;-106847741226\
    9 -52 22518408306229760;19375430626163 -51 22518400066523200;-4000871874707 -49 2251840006\
    6519616;11042798019165 -49 22518400066519168;7514963532007 -50 22518400066519112;596199883\
    6327 -50 22518400066519104;-8551137841129 -51 22518400062329344;-40407044581121 -51 225184\
    00062328896;10711547673011 -51 22518400062325760;9112581164745 -51 22518400062325312;11178\
    280569711 -51 22518400062325256;-5462659501461 -49 22518400062325248;8383916610931 -51 225\
    18400062324864;5191909184779 -50 22518400062324808;14675161623629 -49 22518400062324800;-7\
    35780172855 -48 22518399995220480;921510459875 -49 22518399995220032;-14024292332129 -51 2\
    2518399995219968;-2336275264469 -51 22518399995216896;-1393035273787 -51 22518399995216448\
    \x3b-1007184464297 -48 22518399995216392;-57786406803593 -51 22518399995216384;50315653551\
    85 -49 22518399995216000;243165612997 -50 22518399995215944;-11639884940123 -49 2251839999\
    5215936;2102377107319 -51 22518399993122880;-588489893737 -52 22518399993122816;3978812265\
    477 -51 22518399993119296;14023533203157 -51 22518399993118848;514938964091 -51 2251839999\
    3118792;188482957455 -50 22518399993118784;17224630303857 -51 22518399928111616;6730596721\
    433 -49 22518399928111168;3142665342285 -48 22518399928111104;7936709355543 -49 2251839992\
    8108032;4111944991489 -50 22518399928107584;3169470826853 -50 22518399928107528;8010282851\
    7391 -51 22518399928107520;-33169523666083 -51 22518399928107136;-8677308065275 -50 225183\
    99928107080;-55204425081887 -50 22518399928107072;-11725635782491 -51 22518399926014016;-1\
    4027535014211 -52 22518399926013952;-27290120509203 -51 22518399926010432;798882485405 -4\
    9 22518399926009984;-4196051601921 -51 22518399926009928;13658778403103 -50 22518399926009\
    920;-4823309301107 -48 22518399730979328;5679901272691 -51 22518399730978880;-373401931403\
    3 -51 22518399730978816;-10598595025259 -51 22518399730975744;27091742949473 -51 225183997\
    30975296;-25115767590909 -51 22518399730975240;88121385027529 -51 22518399730975232;316665\
    7762051 -48 22518399730974848;933465276677 -51 22518399730974792;-39977668676111 -51 22518\
    399730974784;-21358838860779 -51 22518399726785024;-4869092128339 -51 22518399726784576;24\
    32739254381 -51 22518399726784512;-9004541333395 -51 22518399726781440;-1216301696259 -47 \
    22518399726780992;14809200669437 -50 22518399726780936;-169750856144737 -52 22518399726780\
    928;-36355295000191 -51 22518399726780544;-2390101107147 -51 22518399726780488;-8225944507\
    599 -47 22518399726780480;22167304027153 -51 22518399724687872;17866170196335 -51 22518399\
    724687424;54892503839 -47 22518399724687360;-7433732272965 -50 22518399724684288;206141913\
    5069 -51 22518399724683840;-10535175089751 -51 22518399724683784;-75006575818705 -52 22518\
    399724683776;970760472109 -47 22518399724683392;23252389642173 -51 22518399724683336;-2942\
    297708429 -51 22518399724683328;590483630085 -44 22518399722590720;3937102146081 -51 22518\
    399722590272;-9332888839953 -51 22518399722590208;56740895828391 -51 22518399722587136;-15\
    133255740969 -51 22518399722586688;-309233106187 -49 22518399722586632;2691098760689 -47 2\
    2518399722586624;-9616714831229 -51 22518399722586240;-6298357497975 -49 22518399722586184\
    \x3b61965918583 -47 22518399722586176;3389964134465 -49 22518399718395968;747787477135 -5\
    2 22518399718395904;-7720838623955 -50 22518399718392384;28743949822717 -51 22518399718391\
    936;-1869627336725 -51 22518399718391880;-14884347857727 -52 22518399718391872;60935185206\
    27 -51 22518399716299264;-6904952343211 -50 22518399716298816;3444088948567 -51 2251839971\
    6298752;5936157096693 -51 22518399716295680;11244343374151 -50 22518399716295232;109457201\
    32953 -50 22518399716295176;-6226498182769 -49 22518399716295168;2258846817131 -50 2251839\
    9716294784;144270741459 -49 22518399716294728;13188780256807 -51 22518399716294720;6061695\
    02777 -48 22518270944875008;-6695923836753 -48 22518270944871424;96053480630309 -51 225182\
    70944870976;-191762671720989 -51 22518270944870920;-114987597215 -47 22518270944870913;-15\
    4432973254747 -51 22518270944870912;5749867119623 -48 22518270944870472;2146832935829 -51 \
    22518270944870416;-4738539292933 -47 22518270944870409;18806510956761 -49 2251827094487040\
    8;-48599963515575 -51 22518270944870402;-72964841773241 -51 22518270944870401;-35391451398\
    671 -51 22518270944870400;2920585601013 -51 22518270942777856;10423679850103 -49 225182709\
    42774272;32680905850681 -50 22518270942773824;28926318254783 -51 22518270942773761;8043079\
    1786773 -51 22518270942773760;254566432295 -51 22518270942773376;6551519595913 -50 2251827\
    0942773313;-19914215159993 -51 22518270942773312;-3364012577369 -49 22518270942773257;-149\
    38739493421 -51 22518270942773250;-47171715693457 -51 22518270942773249;-15992647725507 -5\
    0 22518270942773248;3743596031259 -49 22518270938587136;-264489098847 -46 2251827093858355\
    2;12756133758115 -51 22518270938583048;-1297259135213 -46 22518270938583041;-2688294907593\
    9 -49 22518270938583040;-5452734067885 -49 22518270938579968;-8058708076259 -50 2251827093\
    8579464;-39835697575197 -50 22518270938579457;-22527284696495 -50 22518270938579456;843901\
    916023 -48 22518270938579016;-79616466648239 -51 22518270938578960;-85969414501519 -51 225\
    18270938578953;-38882041497029 -51 22518270938578952;-7601906120569 -50 22518270938578946;\
    7012431927203 -50 22518270938578945;-86662194751629 -51 22518270938578944;206750474317495 \
    -52 22518270936489984;-9873015858395 -51 22518270936486400;10298395078663 -49 225182709364\
    85952;-14826517033969 -51 22518270936485889;53902489897879 -51 22518270936485888;200609012\
    415647 -52 22518270936482816;3798906250325 -49 22518270936482368;3610830321021 -49 2251827\
    0936482305;85640694034321 -51 22518270936482304;127500816122889 -51 22518270936481920;1983\
    5121041043 -51 22518270936481857;54478907325607 -51 22518270936481856;-8464692018051 -50 2\
    2518270936481801;111024711183171 -50 22518270936481794;15265463491495 -50 2251827093648179\
    3;97588932626755 -50 22518270936481792;-11244073818689 -50 22518270869381120;-402350531942\
    7 -49 22518270869377536;7307573622161 -51 22518270869377088;7213719410651 -50 225182708693\
    77025;33473420764089 -51 22518270869377024;-20820196279983 -50 22518270869373952;-36930532\
    419699 -51 22518270869373504;25139668248645 -51 22518270869373441;-3564050230449 -48 22518\
    270869373440;-15416637833077 -50 22518270869373056;4168427278661 -50 22518270869372993;318\
    6114330253 -48 22518270869372992;7943673633951 -51 22518270869372937;-4999990006029 -51 22\
    518270869372930;61273582859 -49 22518270869372929;-2789977957917 -51 22518270869372928;613\
    4774957929 -51 22518270867280384;14767642687053 -50 22518270867276800;7423340268149 -51 22\
    518270867276289;6029447728609 -50 22518270867276288;-2957567335013 -50 22518270867275785;3\
    1778434265855 -51 22518270867275778;-4294585499541 -50 22518270867275777;731175979121 -46 \
    22518270867275776;-250601263824819 -51 22518268797391360;113950783950119 -51 2251826879738\
    7776;63704329503853 -51 22518268797387328;-141028767178091 -50 22518268797387272;-32812662\
    951877 -50 22518268797387265;-62262215913453742181611 -77 22518268797387264;2833695892646\
    7 -51 22518268797386824;-143933590333203 -51 22518268797386768;160393899293129 -51 2251826\
    8797386761;-2047668903760704193871 -76 22518268797386760;-32760579450949 -51 2251826879738\
    6754;-13466651106257965167339 -77 22518268797386753;-9130462839488027843049988107 -96 2251\
    8268797386752;-61839745343881 -49 22518268795294208;66561033643867 -50 22518268795290624;2\
    1839192624919 -48 22518268795290176;50020589738195 -50 22518268795290113;-5717145372979954\
    8415 -72 22518268795290112;32535641274709 -49 22518268795289728;16019672059075 -49 2251826\
    8795289665;-6224037918495125123773 -77 22518268795289664;-5439849149145 -50 22518268795289\
    609;-28838421613177 -51 22518268795289602;3076443996649876072831 -76 22518268795289601;-16\
    2458196417249536571203520357 -102 22518268795289600;205219056935171 -51 22518268791103488;\
    -147835258857113 -51 22518268791099904;179415208296203 -51 22518268791099400;-874796991433\
    41 -51 22518268791099393;11920976118338407629101 -77 22518268791099392;191523652681273 -5\
    1 22518268791096320;-312191255083907 -51 22518268791095816;-29335258280969 -49 22518268791\
    095809;-22818958735666691827491 -77 22518268791095808;167548842742481 -51 2251826879109536\
    8;-502806633349 -51 22518268791095312;-102946928843015 -51 22518268791095305;-160911528901\
    60060345881 -76 22518268791095304;1637994620145 -48 22518268791095298;33148287899192779601\
    501 -77 22518268791095297;136051095732812469980522995425 -103 22518268791095296;3401146753\
    46337 -52 22518268789006336;-192095623904541 -51 22518268789002752;4659849545857 -47 22518\
    268789002304;14756075541857 -49 22518268789002241;-2551938352341882781445 -77 225182687890\
    02240;480022780081201 -52 22518268788999168;-57125170095987 -50 22518268788998720;-3883849\
    364817 -46 22518268788998657;72709525323326873556195 -77 22518268788998656;24925257266238\
    1 -51 22518268788998272;112351523404255 -51 22518268788998209;5763446380861701339171 -76 2\
    2518268788998208;-3114341333031 -50 22518268788998153;661321290215783 -52 2251826878899814\
    6;29282794086981510227357 -76 22518268788998145;3240714478040381482795507038651 -104 22518\
    268788998144;-29983174212667 -51 22518133707251712;-684805100443 -47 22518133707248128;-36\
    137187223 -50 22518133707247624;-1955108000907 -49 22518133707247617;-9462990822181 -48 22\
    518133707247616;-5876309429011 -50 22518133707244544;1736660161049 -48 22518133707244040;5\
    21184368773 -51 22518133707244033;-2577994488997 -46 22518133707244032;-773501046597 -51 2\
    2518133707243592;-4892157756531 -51 22518133707243536;-5751230456805 -51 22518133707243529\
    \x3b10336456280597 -49 22518133707243528;-599366039687 -45 22518133707243522;-770471941240\
    35 -51 22518133707243521;-3416805486217 -50 22518133707243520;16545968746603 -49 225181337\
    05154560;27293219088229 -51 22518133705150976;5129772548379 -50 22518133705150528;16208449\
    59331 -47 22518133705150472;-387692874739 -51 22518133705150465;179309048668245 -52 225181\
    33705150464;67018783872161 -51 22518133705147392;2361339085195 -47 22518133705146944;-4881\
    909090171 -50 22518133705146888;13833624498977 -51 22518133705146881;3875715606757 -49 225\
    18133705146880;39800613649657 -51 22518133705146496;11100571404603 -51 22518133705146440;-\
    9897936085109 -50 22518133705146433;10233992651567 -50 22518133705146432;43379138327765 -5\
    1 22518133705146384;1399867800131 -50 22518133705146377;43696917200873 -51 225181337051463\
    76;99173078479993 -52 22518133705146370;19160392115711 -50 22518133705146369;173391086190\
    9 -45 22518133705146368;-4430967518749 -49 22518133638045696;-5910265793681 -49 2251813363\
    8042112;-7236632950053 -51 22518133638041664;12490937830077 -51 22518133638041608;-9651372\
    940477 -50 22518133638041601;30517662975919 -51 22518133638041600;-2884223748083 -51 22518\
    133638038528;-17346528092843 -50 22518133638038080;7486575569079 -50 22518133638038024;-64\
    35611499029 -51 22518133638038017;-14802182333929 -51 22518133638038016;-7928552862373 -5\
    0 22518133638037632;-9133616564861 -50 22518133638037576;14032035915459 -51 22518133638037\
    569;-6182822432571 -48 22518133638037568;-9042738713751 -50 22518133638037520;154022412195\
    1 -48 22518133638037513;-64437149671805 -51 22518133638037512;429630310659 -51 22518133638\
    037506;-298374639167 -49 22518133638037505;-70670776365075 -51 22518133638037504;294385288\
    79399 -52 22518133635948544;-8979639211509 -51 22518133635944960;-16443829612229 -51 22518\
    133635944456;758161000687 -50 22518133635944449;-6372977679171 -50 22518133635944448;34461\
    314398911 -52 22518133635941376;3530102381527 -51 22518133635940872;5283748150457 -50 2251\
    8133635940865;10173366199839 -51 22518133635940864;-2783437282699 -50 22518133635940424;18\
    588405555011 -50 22518133635940368;13820321533543 -51 22518133635940361;3723726568189 -48 \
    22518133635940360;4277386981181 -49 22518133635940354;16695115873871 -51 22518133635940353\
    \x3b184079739601089 -52 22518133635940352;-1236609988937 -49 22518133505925120;-8165356851\
    29 -49 22518133505921536;-12909384259585 -49 22518133505921088;5637739338717 -51 225181335\
    05921032;-9193114280021 -51 22518133505921025;168701663271513 -52 22518133505921024;119765\
    944283 -43 22518133505917952;10116035381639 -50 22518133505917504;-33795233283377 -50 2251\
    8133505917448;-1029031285807 -51 22518133505917441;-28104543906923 -51 22518133505917440;-\
    3100858773521 -50 22518133505917056;-205082609717 -49 22518133505917000;2563489885553 -51 \
    22518133505916993;138376230260549 -52 22518133505916992;-18639300552727 -51 22518133505916\
    944;-8889468818249 -50 22518133505916937;3339223234927 -50 22518133505916936;640587882889\
    3 -51 22518133505916930;69659454737723 -51 22518133505916929;-31032907914821 -50 225181335\
    05916928;11436572928667 -50 22518133503827968;17054595126963 -49 22518133503824384;2357380\
    8674213 -51 22518133503823936;-12655960549009 -51 22518133503823880;28269109128053 -51 225\
    18133503823873;-25546423806427 -51 22518133503823872;4199998740497 -47 22518133503820800;1\
    2060013351121 -50 22518133503820352;433900299939 -46 22518133503820296;426402540377 -48 22\
    518133503820289;-332982027233 -43 22518133503820288;-1171297675371 -49 22518133503819904;9\
    503595655107 -49 22518133503819848;-931666009411 -51 22518133503819841;-101668670136777 -5\
    2 22518133503819840;-1432189031401 -50 22518133503819792;-8718037365973 -51 22518133503819\
    785;-1987878737581 -46 22518133503819784;-16995687777953 -51 22518133503819778;-3283896078\
    6359 -51 22518133503819777;-37542292786381 -50 22518133503819776;20283408287211 -51 225181\
    33501730816;1311464213345 -51 22518133501727232;-5229811556047 -50 22518133501726784;42384\
    37489957 -50 22518133501726728;-1516715971107 -49 22518133501726721;-124252345216855 -52 2\
    2518133501726720;-12616510453707 -51 22518133501723648;-459976842411 -50 22518133501723200\
    \x3b-24168879869203 -50 22518133501723144;-10173509989405 -51 22518133501723137;3078428925\
    3317 -51 22518133501723136;12492160043065 -51 22518133501722752;-118149828789 -44 22518133\
    501722696;986733998181 -49 22518133501722689;55714906857509 -51 22518133501722688;44103761\
    01379 -49 22518133501722640;-344162047069 -48 22518133501722633;15197417129965 -51 2251813\
    3501722632;-22577763353807 -51 22518133501722626;-35637660901007 -51 22518133501722625;-25\
    375893794051 -50 22518133501722624;-8937857891789 -50 22518133499633664;-5530597008255 -5\
    1 22518133499630080;-1638681690129 -48 22518133499629576;-16957834340191 -50 2251813349962\
    9569;-122114598025247 -51 22518133499629568;9618759360841 -51 22518133499626496;-209029410\
    7091 -50 22518133499625992;-4296092357823 -48 22518133499625985;-103492305319639 -51 22518\
    133499625984;-3303947590189 -50 22518133499625544;-3057489581577 -51 22518133499625488;396\
    4260963943 -49 22518133499625481;50912346967403 -52 22518133499625480;-12608038091423 -51 \
    22518133499625474;-6386244471957 -51 22518133499625473;-110253901396555 -51 22518133499625\
    472;47155751347607 -52 22518133497536512;14657438233211 -50 22518133497532928;-78632390841\
    977 -51 22518133497532480;-10421635360337 -50 22518133497532424;1398999608319 -48 22518133\
    497532417;50896090761273 -52 22518133497532416;138886051895525 -52 22518133497529344;76913\
    36306785 -51 22518133497528896;26200447068371 -51 22518133497528840;18338772681195 -50 225\
    18133497528833;-716380420845 -48 22518133497528832;26627974214751 -51 22518133497528448;-4\
    265591036811 -50 22518133497528392;-5491639356957 -50 22518133497528385;-12098606246331 -5\
    2 22518133497528384;74297737429949 -52 22518133497528336;19112768990831 -51 22518133497528\
    329;-883769812343 -48 22518133497528328;21991648598809 -50 22518133497528322;2292545117058\
    7 -51 22518133497528321;445760531070745 -52 22518133497528320;-5321625239323 -48 225181334\
    36719104;-1149634260541 -51 22518133436715520;11384774317447 -51 22518133436715072;-109589\
    58693661 -51 22518133436715016;-16208947321423 -51 22518133436715009;-50424642053739 -52 2\
    2518133436715008;17393864268445 -50 22518133436711936;15412290051455 -51 22518133436711488\
    \x3b11402377719861 -50 22518133436711432;-5154723396845 -50 22518133436711425;513288596826\
    57 -51 22518133436711424;-18853042112979 -51 22518133436711040;-874084457643 -47 225181334\
    36710984;-1906794393005 -49 22518133436710977;-27972555819335 -50 22518133436710976;-96706\
    22199817 -51 22518133436710928;4978178450329 -49 22518133436710921"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "1630867899991 -51 22518\
    133436710920;8475836687131 -51 22518133436710914;10002155568817 -51 22518133436710913;-328\
    9431971581 -48 22518133436710912;-2457459319261 -50 22518133434621952;571429754351 -49 225\
    18133434618368;3340389750953 -48 22518133434617864;-438334785555 -49 22518133434617857;822\
    898584469 -48 22518133434617856;31269987468325 -51 22518133434614784;-3535567040897 -48 22\
    518133434614280;-9072809075871 -51 22518133434614273;1057096408321 -47 22518133434614272;8\
    877313774899 -51 22518133434613832;259782822981 -48 22518133434613776;-3981393575117 -50 2\
    2518133434613769;20583627773091 -51 22518133434613768;-10539659971399 -51 2251813343461376\
    2;-14022840720919 -51 22518133434613761;-39156890912103 -51 22518133434613760;-35209437553\
    1 -48 22518133430427648;8443274632963 -51 22518133430424064;57470905987409 -51 22518133430\
    423616;13951070686631 -50 22518133430423560;30408056317577 -51 22518133430423553;112708144\
    261455 -52 22518133430423552;18804337995085 -51 22518133430420480;2333587604953 -50 225181\
    33430420032;22063560917105 -51 22518133430419976;4146288566123 -51 22518133430419969;-2746\
    14001878009 -52 22518133430419968;1368291923923 -50 22518133430419584;2111104480061 -51 22\
    518133430419528;1688611018575 -51 22518133430419521;75293132477999 -52 22518133430419520;-\
    5186141376205 -51 22518133430419472;-1524517510699 -48 22518133430419465;-7590452830941 -5\
    1 22518133430419464;254229129575 -47 22518133430419458;-12315356323213 -50 225181334304194\
    57;26660821583095 -50 22518133430419456;19272109624945 -51 22518133428330496;1233917112523\
    1 -51 22518133428326912;-2336372767885 -49 22518133428326408;-12276227608773 -51 225181334\
    28326401;7188022460225 -51 22518133428326400;29441838119037 -52 22518133428323328;-1623918\
    71975 -50 22518133428322824;-195035902639 -49 22518133428322817;-47327758871849 -52 225181\
    33428322816;-1568681543153 -50 22518133428322376;69739114410391 -52 22518133428322320;-194\
    5185130425 -49 22518133428322313;-2248562330349 -48 22518133428322312;30346246240335 -52 2\
    2518133428322306"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0482.rows.drop 30230).take 435) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0482Slice059.rows).drop 22).take 435 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.one 22 435 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice043.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice044.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice045.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice046.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice047.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice048.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice049.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice050.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice051.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice052.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice053.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice054.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice055.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice056.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice057.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice058.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice059.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice060.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0483.rows.drop 10437).take 196) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0483Slice020.rows).drop 197).take 196 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.one 197 196 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice020.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice021.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 631
    (certificateNumeral% "881208679370678898529145376420370541575031252773504038946502879580021\
    9337353160301603610470191531884521579179060257738379574771630357209100852735713870998255\
    1953279733732160001144015884502318902780952037424973544838277480573411606923223715712291\
    701988013402453890646542416800986042497557252670602213676290")
    ((EN.Certificate.ReplayResidualRows.Merge01Part0482.rows.drop 30230).take 435)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0483.rows.drop 10437).take 196) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0241Slice061
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0241Slice062



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-68697752795 -51 22518133428322305;45\
    974270055151 -51 22518133428322304;-8418161843889 -48 22518131559768064;-163533296849733 -\
    50 22518131559764480;-109248443889997 -49 22518131559763976;1930279913707 -49 225181315597\
    63969;-39428941826719150318665 -77 22518131559763968;-35744499988723 -49 22518131559760896\
    \x3b-343915857363867 -51 22518131559760392;15566330181567 -51 22518131559760385;-774078351\
    2679502023103 -75 22518131559760384;-84396770537645 -50 22518131559759944;-24669152147197 \
    -50 22518131559759888;24474091676159 -51 22518131559759881;-20330941091553928736155 -76 22\
    518131559759880;-3101718092529 -48 22518131559759874;-4161984693209938058919 -76 225181315\
    59759873;436696206847348674821128111305 -102 22518131559759872;186169652273643 -52 2251813\
    1557670912;-282073541998143 -51 22518131557667328;-13640770525583 -47 22518131557666880;-6\
    1079003907251 -50 22518131557666824;-22871195211985 -51 22518131557666817;6980035332349388\
    463943 -77 22518131557666816;101084485627049 -50 22518131557663744;120522743110057 -50 225\
    18131557663296;-225785911383537 -51 22518131557663240;41722934608771 -51 22518131557663233\
    \x3b24611029013992345015693 -77 22518131557663232;394889132343083 -52 22518131557662848;-1\
    14713737695737 -51 22518131557662792;-11922566158307 -51 22518131557662785;304258124040110\
    95315149 -77 22518131557662784;18166301871163 -50 22518131557662736;108342435677103 -51 22\
    518131557662729;28216296708153473395891 -77 22518131557662728;523013097025757 -52 22518131\
    557662722;16551290516563499401341 -77 22518131557662721;11209918173472071110217425950503 -\
    103 22518131557662720;33044154911587 -50 22518131490562048;5518199449287 -50 2251813149055\
    8464;-118205762578775 -51 22518131490558016;-44043063627591 -49 22518131490557960;-1673349\
    4804345 -51 22518131490557953;-9204493958100019361091 -77 22518131490557952;-8034156460422\
    1 -50 22518131490554880;-62022412214325 -51 22518131490554432;-254459077119159 -51 2251813\
    1490554376;-268620470063369 -51 22518131490554369;-2318610914435251613383 -73 225181314905\
    54368;-40286895565769 -49 22518131490553984;-296472385944059 -50 22518131490553928;-236045\
    136178635 -50 22518131490553921;-112780340902216418417099 -77 22518131490553920;-205769205\
    194581 -51 22518131490553872;-166965708476279 -51 22518131490553865;-307272592208395347388\
    51 -75 22518131490553864;-12419732898509 -49 22518131490553858;-65663014555526553243351 -7\
    6 22518131490553857;-5129337212389538521969845711735 -102 22518131490553856;25294831126417\
    3 -52 22518131488464896;11288092528703 -49 22518131488461312;-789167996925 -47 22518131488\
    460808;-12225044624801 -48 22518131488460801;4062430868535061381359 -76 22518131488460800;\
    324768792343079 -52 22518131488457728;-56823788183837 -51 22518131488457224;6974267548677 \
    -50 22518131488457217;-669085912188014083581 -76 22518131488457216;-20567619085555 -49 225\
    18131488456776;305224256753359 -51 22518131488456720;43179757530581 -49 22518131488456713;\
    14568972004126542610881 -76 22518131488456712;938856226160111 -52 22518131488456706;954914\
    943925019714091 -71 22518131488456705;910584930911318300137095527841 -101 2251813148845670\
    4;-21593844873635 -50 22518131358441472;-274618858504473 -51 22518131358437888;-1138581417\
    32549 -50 22518131358437440;-411742885649745 -51 22518131358437384;-20552224280221 -49 225\
    18131358437377;-156000777387637653521899 -78 22518131358437376;-117501992165889 -51 225181\
    31358434304;-543929748952149 -51 22518131358433856;-12445431703681 -50 22518131358433800;1\
    2033172336733 -50 22518131358433793;-3313971870719676666371 -72 22518131358433792;14882130\
    6263 -48 22518131358433408;-29040175269165 -48 22518131358433352;-68717000464857 -50 22518\
    131358433345;30848511663361956802289 -78 22518131358433344;-151244471004981 -51 2251813135\
    8433296;3838195545727 -47 22518131358433289;-65751178058688566335465 -77 22518131358433288\
    \x3b-22768313432171 -50 22518131358433282;-538979349590407041193 -77 22518131358433281;-48\
    04282488944706061497048782391 -104 22518131358433280;75320065796973 -51 22518131356344320;\
    -347344470364283 -51 22518131356340736;-248993083616187 -51 22518131356340288;-91554173310\
    683 -49 22518131356340232;-82044869224551 -51 22518131356340225;-43194211608982043036521 -\
    77 22518131356340224;12677720493189 -48 22518131356337152;32081425335611 -50 2251813135633\
    6704;-331023571947275 -51 22518131356336648;-205320616420077 -51 22518131356336641;-675238\
    33503460346760215 -77 22518131356336640;116906869994245 -51 22518131356336256;-10501940428\
    4625 -49 22518131356336200;-66965154580921 -51 22518131356336193;-16105210120150278650071 \
    -76 22518131356336192;-44156335830633 -51 22518131356336144;-17396694053385 -48 2251813135\
    6336137;-98629530809701121617733 -77 22518131356336136;-10439109813341 -48 225181313563361\
    30;-109649018519973696943693 -78 22518131356336129;-8362532537461730862059904107757 -104 2\
    2518131356336128;93238012204787 -51 22518131354247168;-17734289569931 -50 2251813135424358\
    4;31219677448101 -49 22518131354243136;-58766913593715 -49 22518131354243080;-122498921030\
    283 -51 22518131354243073;-3883094127194054430915 -78 22518131354243072;-66398167682723 -5\
    1 22518131354240000;-58855379862143 -50 22518131354239552;-75560797161033 -51 225181313542\
    39496;-44562451069539 -50 22518131354239489;-128539885982779103975421 -78 2251813135423948\
    8;-4353075727241 -48 22518131354239104;-640574201540155 -51 22518131354239048;-14601625444\
    3455 -50 22518131354239041;-187352692915551827862723 -78 22518131354239040;-5796700211145 \
    -51 22518131354238992;-29722012761753 -50 22518131354238985;-41958615852507787674737 -77 2\
    2518131354238984;375591441953277 -51 22518131354238978;61492214892648953654177 -77 2251813\
    1354238977;4014347845261395530359401938007 -104 22518131354238976;-5234711969089 -51 22518\
    131352150016;-102389771209413 -51 22518131352146432;-33819832552579 -48 22518131352145928;\
    -36325929209033 -51 22518131352145921;-5092919436528656108293 -74 22518131352145920;-83449\
    511004293 -51 22518131352142848;-48993709249815 -49 22518131352142344;9553306933973 -50 22\
    518131352142337;-241487347514850732030755 -78 22518131352142336;-221285373453901 -51 22518\
    131352141896;-43901920452091 -50 22518131352141840;10214995775377 -50 22518131352141833;-6\
    8245546214151583807365 -78 22518131352141832;5795300981309 -48 22518131352141826;-21627613\
    54660707628859 -76 22518131352141825;-917177938457183063193180585483 -101 2251813135214182\
    4;557993928237011 -52 22518131350052864;-9395268929309 -48 22518131350049280;-117469244910\
    61 -49 22518131350048832;-274778207171245 -51 22518131350048776;-1709873892679 -49 2251813\
    1350048769;5321944967685220741551 -76 22518131350048768;88260489578343 -50 225181313500456\
    96;-177083278034191 -51 22518131350045248;-48236769103283 -50 22518131350045192;3465888328\
    4637 -51 22518131350045185;-71467020576484367556847 -78 22518131350045184;105381446000311 \
    -51 22518131350044800;-65234471212527 -49 22518131350044744;-27838764312905 -49 2251813135\
    0044737;-123579146268706253414161 -78 22518131350044736;244844614331673 -52 22518131350044\
    688;-1044271670769 -48 22518131350044681;-2511884619879855269975 -77 22518131350044680;732\
    10563130605 -50 22518131350044674;31686463503082142158903 -78 22518131350044673;5991426341\
    2202219307232800799715 -106 22518131350044672;14849608329317 -49 22518125050200576;7657963\
    725059 -52 22518124915986432;-5582538664649 -49 22518124915982848;30676430617753 -51 22518\
    124915982400;-5473773762167 -50 22518124913885696;-9057210831327 -51 22518124913885248;803\
    5402674501 -52 22518124911792128;-3013330592013 -48 22518124911788544;8535091746629 -52 22\
    518124907597824;-485475212577 -52 22518124907594240;30614554053133 -52 22518124907593792;4\
    3485920419621 -51 22518124844683264;28121921881403 -52 22518124844679680;-27999496534539 -\
    52 22518124840488960;-92326380625399 -52 22518124840485376;32230404135097 -52 225181248404\
    84928;-33368067349831 -52 22518124838388224;4230764924993 -49 22518064985673728;-158071152\
    75833 -51 22518064851456000;53037856719181 -51 22518064849358848;-134028900711 -47 2251806\
    4717238272;-708113305679 -52 22518064717234688;-590878722869 -51 22518064713043968;-190137\
    74276865 -51 22518064713040384;3451921225881 -51 22518064710946816;2663279921325 -50 22518\
    064710942784;21764467348363 -50 22518064708849664;45953205459471 -51 22518064708846080;262\
    25300741791 -52 18014533811437633;-85868921809101 -52 18014533811437577;-88162305027897 -5\
    1 18014533811437570;-68794973031725 -52 18014533811437569;-19765063681197 -52 180145338030\
    49984;98226130022753 -52 18014533803049480;-754523193239 -52 18014533803049473;51495009273\
    317 -52 18014533803049472;-532888462607 -52 18014533803049032;3394587863601 -48 1801453380\
    3048976;-19444108491635 -52 18014533803048969;150815746140919 -52 18014533803048968;-12104\
    711324769 -52 18014533803048962;-40407832752419 -52 18014533803048961;-4577135642645 -52 1\
    8014533800952384;-9938947367205 -51 18014533800951936;-9968978381979 -52 18014533800951873\
    \x3b10750970876417 -52 18014533800951872;-10628265697615 -50 18014533800951810;10014454564\
    879 -51 18014533800951809;-23446164181521 -50 18014465156973184;-53505940409629 -50 180144\
    65156973121;-419789151215951 -52 18014465156973120;-6320383694897 -50 18014465156972736;-2\
    9069276968995 -50 18014465156972680;-13806479292735 -51 18014465156972673;-127095801802072\
    9 -52 18014465156972672;-248578864749 -48 18014465156972624;-37963908737041 -51 1801446515\
    6972617;-43872341381273 -50 18014465156972616;49607498380487 -51 18014465156972610;-379131\
    981733993 -50 18014465156972609;-125570344879799 -51 18014465156972608;-108923247701297 -5\
    2 18014465156972546;-93058560018275 -52 18014465156972545;9615167094087 -51 18014465154876\
    032;-17769904737627 -49 18014465154875976;-17473828072937 -51 18014465154875969;-236463472\
    6315 -46 18014465154875968;44289243466487 -51 18014465154875584;17048844787611 -51 1801446\
    5154875528;8920713625359 -50 18014465154875521;-48102812613591 -49 18014465154875520;-1043\
    4548980347 -51 18014465154875472;-8666091383557 -49 18014465154875465;66133931222639 -51 1\
    8014465154875464;-16855794283657 -51 18014465154875458;19982169655553 -49 1801446515487545\
    7;-78877947062107 -52 18014465154875456;1855475255373 -51 18014465154875408;1998064150701 \
    -48 18014465154875400;20407254233419 -49 18014465152779776;5373528967 -38 1801446515277932\
    8;30169892845227 -49 18014465152779265;8883534046657 -51 18014465152779264;7375073059265 -\
    51 18014465152778880;6324792001633 -48 18014465152778817;-87884463724131 -52 1801446515277\
    8816;58535778527 -43 18014465152778761;46219461032303 -51 18014465152778754;44610724233797\
    9 -52 18014465152778753;-40764675443451 -51 18014465152778752;10687855194303 -50 180144651\
    52778432;11265889537411 -49 18014465152778369;-41305748933367 -49 18014465152778368;-19606\
    16655651 -48 18014465152778313;-3723052233829 -50 18014465152778306;92953132543217 -52 180\
    14465152778305;-43413837589961 -49 18014465152778304;28551649059223 -50 18014465152778242;\
    99391205029877 -52 18014465152778241;266475578526095 -52 18014465150682624;12949333022543 \
    -48 18014465150682176;161365430435901 -51 18014465150682120;197542077589 -46 1801446515068\
    2113;168172719125479 -51 18014465150682112;46474896470593 -50 18014465150681728;1133427645\
    7927 -49 18014465150681672;25212308170015 -50 18014465150681665;148851655992577 -51 180144\
    65150681664;165079716763943 -51 18014465150681616;3249298693929 -48 18014465150681609;1299\
    71753923467 -52 18014465150681608;81390470509361 -52 18014465150681602;3730100623259 -47 1\
    8014465150681601;215635924420093 -50 18014465150681600;86179376336191 -51 1801446515068128\
    0;3338066253637 -49 18014465150681224;29167753735587 -51 18014465150681217;17541663458767\
    1 -52 18014465150681216;26477797766243 -51 18014465150681168;2652471342669 -51 18014465150\
    681161;46200138235975 -51 18014465150681160;153983354598629 -52 18014465150681154;-4479592\
    5231019 -50 18014465150681153;219349216804509 -50 18014465150681152;-19852709908009 -51 18\
    014465150681104;1547485886349 -51 18014465150681096;8470752848599 -51 18014465083573760;17\
    216066767659 -51 18014465083573312;7458605649305 -51 18014465083573256;5200546881253 -50 1\
    8014465083573249;-204898738805569 -52 18014465083573248;10461650313869 -50 180144650835728\
    64;5663880821757 -50 18014465083572808;-5004977277277 -51 18014465083572801;4958498465308\
    7 -52 18014465083572800;21084591458539 -51 18014465083572752;-15214814669887 -51 180144650\
    83572745;-1276166545283 -52 18014465083572744;-4560015119757 -51 18014465083572738;-306600\
    30908071 -51 18014465083572737;-137460939061135 -51 18014465083572736;4071750364949 -51 18\
    014465083572416;6312440434825 -49 18014465083572360;-951343069645 -50 18014465083572353;56\
    794961253739 -52 18014465083572352;3276990743819 -50 18014465083572304;-3747216085253 -51 \
    18014465083572297;90262079269683 -52 18014465083572296;408449136725 -48 18014465083572290;\
    -3741946216473 -51 18014465083572289;56534699886631 -51 18014465083572288;66900072546499 -\
    52 18014465083572240;-68972843121157 -52 18014465083572232;-144021159387 -51 1801446508357\
    2226;-59253256387207 -52 18014465083572225;1055850266755 -48 18014465081475712;50461419694\
    35 -51 18014465081475649;-7547962004253 -52 18014465081475648;18664488035563 -51 180144650\
    81475264;-2992220548873 -51 18014465081475201;-3629922063881 -49 18014465081475200;-188665\
    5950557 -50 18014465081475145;39159630314153 -51 18014465081475138;6383220872979 -50 18014\
    465081475137;154793938440741 -52 18014465081475136;5533070743793 -51 18014465081475074;149\
    32228534613 -51 18014465081475073;35601701598641 -50 18014463009488976;60841571219783 -50 \
    18014463009488969;337205093252649 -51 18014463009488968;21731737447373 -49 180144630094889\
    62;-539024995683651 -51 18014463009488961;193437506394299 -51 18014463009488906;7654966322\
    4147 -49 18014463009488905;73734326975351 -51 18014463009488899;-168385097554727 -50 18014\
    463009488898;455530290761859 -50 18014463009488897;9959724241353 -50 18014463005296128;163\
    888284762217 -51 18014463005295680;75507951522549 -51 18014463005295617;15393385513923 -4\
    8 18014463005295616;42510415977987 -51 18014463005295232;142236775759897 -51 1801446300529\
    5169;309533772091067 -51 18014463005295168;-79062300571655 -51 18014463005295113;122384071\
    065427 -51 18014463005295106;34162369693175 -47 18014463005295105;-822786973963 -49 180144\
    63005295104;27272453918393 -51 18014463005294784;37996070964643 -50 18014463005294721;-127\
    70508091 -51 18014463005294720;3560638137939 -48 18014463005294665;6629544619319 -48 18014\
    463005294658;740246600631527 -51 18014463005294657;2560726135253 -50 18014463005294656;119\
    987798139399 -50 18014463005294602;-211989319877239 -51 18014463005294601;17324158971753 -\
    51 18014463005294595;-159841249925695 -51 18014463005294594;-660829754256501 -51 180144630\
    05294593;485984307362755 -52 18014463003197968;-4458055218859 -49 18014463003197961;383656\
    36023761 -50 18014463003197960;32802972023743 -50 18014463003197576;149790492213241 -52 18\
    014463003197520;39767157526897 -51 18014463003197513;96623363295415 -49 18014463003197512;\
    228241812823715 -52 18014463003197506;-132651555414115 -51 18014463003197505;1746293197905\
    01 -51 18014463003197464;359201060043097 -52 18014463003197457;201201022772063 -51 1801446\
    3003197456;17572014974703 -48 18014463003197450;-102127782354723 -51 18014463003197449;122\
    0067618049375 -52 18014463003197448;244942871233745 -52 18014463003197443;19306114829471 -\
    51 18014463003197442;3515417981378941 -52 18014463003197441;-13622319447221 -51 1801443092\
    9355776;-2038412544009 -48 18014430929355272;36709720904669 -51 18014430929355264;10359496\
    3907 -51 18014430929354824;13306602079031 -51 18014430929354768;9465388041043 -50 18014430\
    929354760;-24363561237153 -51 18014430862246912;13426250452697 -50 18014430862246408;-1517\
    15632956603 -52 18014430862246400;-100318577888777 -52 18014430862245960;-159136931558315 \
    -52 18014430862245904;-82946007738997 -52 18014430862245896;-14174259828689 -51 1801443072\
    8029184;58834412487793 -52 18014430728028736;34787019361201 -52 18014430728028680;19064114\
    746749 -51 18014430728028672;161988303328459 -52 18014430728028288;79402570117195 -52 1801\
    4430728028232;-153548237411033 -52 18014430728028224;92604291800479 -52 18014430728028176;\
    3358525476157 -49 18014430728028168;23415989459343 -51 18014430725932032;29239415669597 -5\
    2 18014430725931584;21595717010295 -51 18014430725931528;-640642497847 -49 180144307259315\
    20;94670177870733 -52 18014430725931136;-5859973127421 -52 18014430725931080;3596231192159\
    1 -50 18014430725931072;-8094911352985 -51 18014430725931024;-171764127551461 -52 18014430\
    725931016;86743022315 -46 18014430723834880;-33387617802603 -51 18014430723834376;-6253740\
    461537 -48 18014430723834368;-17938672005453 -51 18014430723833928;83997348543799 -51 1801\
    4430723833872;-266042864268589 -52 18014430723833864;5665081491317 -51 18014430721737728;-\
    88378419685399 -52 18014430721737280;8198479547541 -51 18014430721737224;43514956310161 -5\
    1 18014430721737216;-28156275023873 -51 18014430721736832;684409945677 -48 180144307217367\
    76;-97544484824163 -52 18014430721736768;16819172118815 -50 18014430721736720;231228282703\
    43 -51 18014430721736712;-22007612082167 -51 13510813916594368;-226130013739759 -52 135108\
    13916594305;-422787400637039 -52 13510813916594304;-72488873837589 -51 13510813916594249;7\
    757325109701 -52 13510813916594242;-50638536186697 -52 13510813916594241;-25045655267739 -\
    49 13510813916594240;-8558287478801 -51 13510813916594186;-104223279145093 -52 13510813916\
    594185;15904646758867 -49 13510813916594179;-54772744830785 -51 13510813916594178;-7952239\
    4517917 -51 13510813916594177;170999233182151 -51 13510813914497104;-31691373683617 -52 13\
    510813914497097;194806344780005 -52 13510813914497096;187804891503275 -52 1351081391449704\
    8;-38228457318117 -52 13510813914497041;11120112101465 -50 13510813914497040;4018417047649\
    5 -52 13510813914497034;998837986073 -49 13510813914497033;479024609116863 -52 13510813914\
    497032;87212294465061 -51 13510813914497027;-105678089009841 -52 13510813914497026;1934313\
    08815269 -52 13510813914497025"
theorem prefixPageLength : rows.length = 463 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0482.rows.drop 30665).take 332) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0482Slice059.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0482Slice060.rows).drop 457).take 332 := by
  have h := PrefixCheckMain.two 457 332 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice043.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice044.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice045.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice046.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice047.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice048.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice049.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice050.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice051.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice052.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice053.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice054.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice055.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice056.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice057.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice058.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice059.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0482Slice060.prefixPageLength (by decide)
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0483.rows.drop 10633).take 167) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0483Slice020.rows ++
        EN.Certificate.ReplayResidualRows.Merge01Part0483Slice021.rows).drop 393).take 167 := by
  have h := PrefixCheckMain.two 393 167 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice020.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge01Part0483Slice021.prefixPageLength (by decide)
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 499
    (certificateNumeral% "112910081305594116705453677222252345815044531257697628915842230070652\
    0438586579366213030946538862831712808326415249217436811621364175562370523479441233692146\
    62406372121740643104583273195957037157487082471424")
    ((EN.Certificate.ReplayResidualRows.Merge01Part0482.rows.drop 30665).take 332)
      ((EN.Certificate.ReplayResidualRows.Merge01Part0483.rows.drop 10633).take 167) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0241Slice062
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0242Slice000



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice000.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice000.windowLength

theorem checked : ReplayPlan000325.merge 512 0
    [] (EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.take 512) = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0242Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0242Slice001



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice001.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice001.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 512).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.rows).drop 0).take 512 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 512).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0242Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0242Slice002



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice002.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice002.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 1024).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.rows).drop 0).take 512 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 1024).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0242Slice002
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0242Slice003



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice003.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice003.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 1536).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.rows).drop 0).take 512 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 1536).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0242Slice003
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0242Slice004



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice004.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice004.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 2048).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.rows).drop 0).take 512 := by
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
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 2048).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0242Slice004
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0242Slice005



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice005.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice005.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 2560).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.rows).drop 0).take 512 := by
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
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 2560).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0242Slice005
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0242Slice006



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice006.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice006.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 3072).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 3072).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0242Slice006
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0242Slice007



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice007.rows -- repeated
    -- ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block337UpperMerge08Part0000Slice007.windowLength

-- Residual merge page-window format v1

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 3584).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice041.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice042.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice043.rows)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice044.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 3584).take 512) = rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge02Part0242Slice007
end
end

/- ENReplay.Coefficients.Merge04Part0059Slice034 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0059Slice034



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "10982641029837 -49 22519061155938312;\
    -19251425178163 -49 22519061155938305;-2412680721903 -47 22519061151748608;1198449795625 -\
    47 22519061151748104;3828995606821 -51 22519061151748097;-9194279854531 -50 22519061151744\
    520;12647169263347 -51 22519061151744513;23535264632355 -51 22519061151744512;176883883339\
    31 -48 22519061151744064;1103082258269 -47 22519061151744008;-1184992157327 -50 2251906115\
    1744001;-6880929512719 -49 22519061145456648;1758563353097 -48 22519061145456641;142138526\
    04535 -51 22519061145453064;27851951185 -43 22519061145452616;34608863438479 -51 225190611\
    45452609;-6502088034897 -51 22519061145452552;-1472950112887 -48 22519061145452545;7291346\
    525395 -50 22519061143359552;-7842801413055 -51 22519061143359489;9455537868529 -50 225190\
    61143355457;7562517524087 -50 22519061143355456;14941926633163 -50 22519061143355393;56249\
    138482269 -50 22519061141262848;11710507730377 -50 22519061141262337;2296478342245 -49 225\
    19061141258753;27400629276125 -52 22519061141258752;34299159653661 -51 22519061141258304;-\
    3418429950683 -52 22518546229625352;38996835994029 -51 22518546229624904;7447353091569 -5\
    1 22518546229624848;11159121581607 -51 22518546229624841;54655352650017 -52 22518546229624\
    840;12060479525775 -51 22518545961193984;196610691649 -46 22518545961193480;-3214625335305\
    9 -52 22518545961189896;-171671027679163 -52 22518545961189448;-58012875015683 -51 2251854\
    5961189392;-9499460961215 -51 22518545961189385;10862284914213 -49 22518545961189384;65344\
    683699903 -51 22518545961189377;328132946659 -47 22518545959096832;666459488685 -52 225185\
    45959092744;-3283820619829 -49 22518545959092737;-19422817651735 -52 22518545959092296;853\
    4929688119 -51 22518545959092240;-543385117729 -49 22518545959092233;86752225661363 -52 22\
    518545959092232;-29738520186233 -51 22518545959092225;54649142841233 -51 22518545952805376\
    \x3b15219155572253 -52 22518545952804872;132393147904759 -52 22518545952804865;57150059097\
    047 -52 22518545952801281;2347375465371 -51 22518545952800840;3307311343777 -50 2251854595\
    2800784;17321732367587 -52 22518545952800777;33081913557285 -52 22518545952800776;-2332747\
    676791 -51 22518545952800769;15531644270233 -50 22518545826976256;-68017476975589 -52 2251\
    8545826975808;32651728215231 -52 22518545826975752;-632744919887 -47 22518545826972224;896\
    27839205307 -52 22518545826972168;36705707122349 -52 22518545826971776;266152854231955 -5\
    2 22518545826971720;242536583679 -49 22518545826971713;187950380449943 -52 225185458269717\
    12;1712069051915 -50 22518545826971664;10552829536339 -50 22518545826971657;8708385675151 \
    -49 22518545826971656;46063028179073 -50 22518545826971649;6834207932723 -49 2251854582487\
    9104;-275527349871797 -52 22518545824878656;-19367451639467 -51 22518545824878600;10866650\
    90213 -50 22518545824878593;24588831690299 -52 22518545824875072;11002903239183 -51 225185\
    45824875016;-87877646305065 -51 22518545824875009;-49638776784647 -52 22518545824874624;34\
    85321593977 -51 22518545824874568;-4576019597335 -52 22518545824874561;29460228312317 -51 \
    22518545824874560;-15726611952991 -50 22518545824874512;2042006893347 -52 2251854582487450\
    5;-101522651857635 -52 22518545824874504;-24708457800293 -50 22518545824874497;21134075447\
    673 -51 22518545822781952;-1251035539401 -51 22518545822777920;-205660879539813 -51 225185\
    45822777864;-3205910020321 -51 22518545822777857;58879142932587 -52 22518545822777416;8888\
    2734071 -47 22518545822777360;-3642848854653 -50 22518545822777353;2763728852291 -50 22518\
    545822777352;-49019228702247 -50 22518545822777345;-830597027643 -47 22518545820684800;-21\
    87727987405 -49 22518545820680768;130818389550991 -52 22518545820680712;-7429280259117 -5\
    2 22518545820680320;49854000046689 -51 22518545820680264;-2427644843029 -52 22518545820680\
    257;13069191221137 -52 22518545820680256;3140765719053 -52 22518545820680208;-232611264056\
    7 -51 22518545820680201;3243804680977 -51 22518545820680200;1553399218503 -51 225185458206\
    80193;14742887282955 -51 22518545818587648;-7810423431083 -52 22518545818587200;-213310528\
    69897 -51 22518545818587144;2601779283099 -51 22518545818587137;-3247674005125 -48 2251854\
    5818583616;8375650044959 -48 22518545818583560;12634049935851 -50 22518545818583553;-25603\
    41272779 -48 22518545818583168;22682592630247 -52 22518545818583112;1841880304177 -52 2251\
    8545818583105;-28706558884269 -51 22518545818583104;-501561713391 -48 22518545818583056;-5\
    37515051699 -50 22518545818583049;-2784367234477 -52 22518545818583048;-560222362825 -49 2\
    2518545818583041;45115774838349 -52 22518545816490496;-65200220374767 -51 2251854581648999\
    2;6464996237511 -49 22518545816489985;6273628940999 -49 22518545816486408;32224748423857 -\
    50 22518545816486401;-72238716055205 -52 22518545816485960;1495013704289 -52 2251854581648\
    5904;-9510088629545 -51 22518545816485897;-682761813077 -50 22518545816485896;213382385540\
    1 -51 22518545816485889;8079019609635 -50 22518545814393344;587717828087373 -52 2251854581\
    4392896;24307322354301 -52 22518545814392840;-7834274859917 -51 22518545814389312;58022620\
    4399 -52 22518545814388864;33114118688989 -52 22518545814388808;-11766133473709 -52 225185\
    45814388801;3990547921775 -51 22518545814388800;8802628451 -49 22518545814388752;196516398\
    6697 -50 22518545814388745;3359877004775 -50 22518545814388744;20667731990245 -51 22518545\
    814388737;-39920212311833 -50 22518545759867392;1241103433551 -52 22518545759863304;-26331\
    777981531 -51 22518545759862856;1001004391161 -51 22518545759862800;-3739163013053 -52 225\
    18545759862793;75238189219601 -52 22518545759862792;-5556343583489 -49 22518545759862785;-\
    31183697135601 -51 22518545751478784;1070940957497 -50 22518545751478280;-31921485691947 -\
    51 22518545751478273;-3045849146835 -50 22518545751474696;532785317669 -50 225185457514746\
    89;9057533282957 -50 22518545751474248;4329628423339 -51 22518545751474192;-4709410653499 \
    -52 22518545751474185;1847787802973 -50 22518545751474184;-4375335191881 -50 2251854575147\
    4177;-7174790651857 -50 22518545747284480;-17156476932097 -52 22518545747284032;-135123163\
    28849 -51 22518545747283976;15442348749447 -51 22518545747283969;-20755826329059 -51 22518\
    545747280448;-3072898894597 -51 22518545747280392;9285738142611 -51 22518545747280385;-203\
    7191663743 -49 22518545747280000;-16079040528435 -50 22518545747279944;7244742369893 -52 2\
    2518545747279937;-1898889293237 -52 22518545747279936;-1594459785099 -51 22518545747279888\
    \x3b5838616302711 -51 22518545747279881;1126936903919 -49 22518545747279880;2754812586915\
    3 -51 22518545747279873;165025716927985 -51 22518545745187328;-6799711385141 -50 225185457\
    45183240;10399521295311 -49 22518545745183233;-8807164204295 -51 22518544082141704;6216327\
    7126281 -52 22518544082141256;-5370258109447 -52 22518544082141200;-11933756021575 -52 225\
    18544082141193;29876185424705 -52 22518544082141192;19358806898849 -51 22518543813709832;1\
    6473135191785 -51 22518543813709824;-629134242683 -49 22518543813706248;-34357343356595 -5\
    1 22518543813706240;-97128243872651 -52 22518543813705800;-63088729527953 -52 225185438137\
    05744;8110952130661 -52 22518543813705737;124232836879293 -51 22518543813705736;8371647854\
    379 -50 22518543813705729;4645280246093 -52 22518543811609096;3624445457393 -50 2251854381\
    1609088;7248354108873 -52 22518543811608648;3165584213367 -52 22518543811608592;2110333581\
    119 -50 22518543811608585;98995978209607 -52 22518543811608584;-17285182231103 -51 2251854\
    3811608577;-645890164003 -50 22518543805321224;15687796486779 -50 22518543805321216;554865\
    73470887 -52 22518543805317632;3390156105411 -50 22518543805317192;-3804148066043 -52 2251\
    8543805317136;146303715813 -47 22518543805317129;-36329097853183 -52 22518543805317128;260\
    4381548353 -48 22518543805317121;-63462789845831 -52 22518543679492160;53161579473473 -52 \
    22518543679492104;1103082258269 -47 22518543679492096;-6506553660887 -50 22518543679488576\
    \x3b85990524641583 -52 22518543679488520;-1184992157327 -50 22518543679488512;-39388205015\
    261 -52 22518543679488128;1798030445171 -47 22518543679488072;213826962411 -51 22518543679\
    488065;71604542081599 -52 22518543679488064;18853660487493 -51 22518543679488016;161255186\
    4153 -51 22518543679488009;-9658454966981 -52 22518543679488008;61095959470057 -49 2251854\
    3679488001;-5977264395837 -51 22518543677395008;1837418512269 -50 22518543677394952;430194\
    37505941 -51 22518543677394944;1659337182601 -50 22518543677391424;-14208493526025 -52 225\
    18543677391368;-35756630079161 -50 22518543677391360;-28792124295321 -52 22518543677390976\
    \x3b-32525966731775 -51 22518543677390920;3027381157255 -51 22518543677390913;226029642831\
    07 -49 22518543677390912;-37255432255543 -52 22518543677390864;-1332468391349 -51 22518543\
    677390857;-65974234993257 -51 22518543677390856;-103066379561989 -51 22518543677390849;-28\
    693058435711 -51 22518543675294272;-70615400950487 -51 22518543675294216;3717782325965 -4\
    9 22518543675294208;-43831442454469 -52 22518543675293768;-42040437495 -50 225185436752937\
    12;602742547277 -51 22518543675293705;-89863977915431 -52 22518543675293704;-1838306087172\
    3 -48 22518543675293697;3962040093965 -49 22518543673197120;47415232206721 -52 22518543673\
    197064;-15785348151077 -51 22518543673197056;-4099810474905 -51 22518543673196672;-1703040\
    1545459 -52 22518543673196616;12728992405919 -52 22518543673196609;5238020066087 -51 22518\
    543673196608;1242131179957 -52 22518543673196560;1834436561605 -50 22518543673196553;15488\
    395146953 -52 22518543673196552;-10263008609031 -50 22518543673196545;-2767142443021 -50 2\
    2518543671103552;-1616279239883 -50 22518543671103496;15376179788477 -51 22518543671103488\
    \x3b46108264920739 -51 22518543671099904;19617769104059 -51 22518543671099520;-21618001640\
    81 -50 22518543671099464;-293299778373 -51 22518543671099457;13906841900757 -52 2251854367\
    1099456;165273965471 -48 22518543671099408;4314135060811 -52 22518543671099401;21980398000\
    05 -52 22518543671099400;58310493797845 -51 22518543671099393;-23103883892031 -50 22518543\
    669006344;47704917479919 -52 22518543669006336;82474902416069 -50 22518543669002752;-16057\
    32641917 -48 22518543669002312;-3335485116997 -52 22518543669002256;1363418731301 -52 2251\
    8543669002249;44386115788283 -52 22518543669002248;6943710282155 -49 22518543669002241;177\
    926122339517 -52 22518543666909248;-36603659741243 -52 22518543666909192;-12274950339369 -\
    51 22518543666909184;1360066892735 -48 22518543666905600;-9907060922701 -51 22518543666905\
    216;-4632102155409 -50 22518543666905160;1488241905579 -48 22518543666905153;-205983305990\
    67 -52 22518543666905152;9882123067085 -52 22518543666905104;-3542849255651 -52 2251854366\
    6905097;-2258618168745 -51 22518543666905096;5199770243397 -50 22518543666905089;300497473\
    25481 -52 22518477443043392;511689597051 -48 22518477443043329;-1372192401053 -51 22518477\
    443039808;-32623898993251 -52 22518477443039360;-382431533655599 -52 22518477443039304;-68\
    933228345603 -52 22518477443039297;-16239045260417 -49 22518477443039296;41733023108205 -5\
    1 22518477443039241;-605429662911253 -52 22518477443039234;60873777883361 -50 225184774430\
    39233;-2485201756991 -52 22518477440946688;4654344908459 -51 22518477440946177;-1378004232\
    051 -52 22518477440943104;21921352280929 -50 22518477440942600;101038669471721 -52 2251847\
    7440942593;11660482748181 -50 22518477440942592;-11026018799611 -51 22518477440942152;-793\
    2262460483 -50 22518477440942145;-19893450356859 -49 22518477440942144;-860234555921 -49 2\
    2518477440942096;4297566570803 -50 22518477440942089;299782364331143 -51 22518477440942088\
    \x3b18307369386795 -50 22518477440942082;192709206277035 -50 22518477440942081;17315228166\
    693 -52 22518477306728960;466242974717 -48 22518477306728512;35639848001171 -51 2251847730\
    6728449;5646769153215 -50 22518477306725376;-3279833743795 -51 22518477306724928;-15762992\
    8101907 -52 22518477306724872;25579921102813 -50 22518477306724865;2429333843479 -46 22518\
    477306724864;-46583255558361 -51 22518477306724424;-239601136641 -49 22518477306724417;303\
    03208308443 -50 22518477306724416;-11530655387697 -51 22518477306724368;117630655486921 -5\
    2 22518477306724361;-27420098949709 -48 22518477306724360;150518796399193 -52 225184773067\
    24354;-104651829157503 -52 22518477306724353;8926214130029 -50 22518477302534208;174854703\
    81651 -50 22518477302530624;10408830671923 -51 22518477302530120;5776407961193 -51 2251847\
    7302530113;-3025421921037 -51 22518477302530112;-9682596362727 -50 22518477302530057;17534\
    39519379 -51 22518477302530050;4460413810787 -47 22518477302530049;2666336028463 -51 22518\
    477174608384;47951884760765 -51 22518477174607936;-33435865789913 -51 22518477174607880;23\
    53235665485 -50 22518477174607873;778516286215 -47 22518477174604800;-9570143781221 -51 22\
    518477174604296;-10927795859503 -52 22518477174604289;21810612963839 -48 22518477174604288\
    \x3b3804704248185 -52 22518477174603904;70242039672741 -52 22518477174603848;932552413507 \
    -45 22518477174603841;-16440540128597 -52 22518477174603840;-6642290170733 -49 22518477174\
    603792;1972166164305 -49 22518477174603785;-192453578904949 -52 22518477174603784;13834431\
    465569 -51 22518477174603778;369426995273385 -52 22518477174603777;5179111864695 -52 22518\
    477172511232;-20763071318481 -52 22518477172510784;-8265577991061 -52 22518477172510728;21\
    11547836535 -50 22518477172510721;-86798023960011 -52 22518477172507648;-2898940898541 -5\
    0 22518477172507200;12434112252609 -51 22518477172507144;-303706631927425 -52 225184771725\
    07137;527861913222995 -52 22518477172507136;-15001418585673 -52 22518477172506752;66078577\
    57983 -51 22518477172506696;-33681821182527 -52 22518477172506689;-28136646145255 -52 2251\
    8477172506688;-53597260623231 -52 22518477172506640;-9472906684709 -52 22518477172506633;6\
    63451081247479 -52 22518477172506632;-247199336974745 -52 22518477172506626;-1056446219576\
    95 -52 22518477172506625;1196576315841 -51 22518477168316928;9630214386597 -51 22518477168\
    316480;-162988546587173 -52 22518477168316424;809894070885 -49 22518477168316417;-92877087\
    3797 -51 22518477168313344;-69024318204105 -51 22518477168312896;-14317329343667 -52 22518\
    477168312840;51338563375 -48 22518477168312833;-412788375684895 -52 22518477168312832;1864\
    48305723 -46 22518477168312448;-21672288713897 -50 22518477168312392;-84288187191063 -52 2\
    2518477168312385;6833080778741 -50 22518477168312384;-11698954194823 -52 22518477168312336\
    \x3b-41293201695657 -51 22518477168312329;-186484949750235 -51 22518477168312328;-40339311\
    31529 -48 22518477168312322;-106234546419553 -50 22518477168312321;-438102421067 -49 22518\
    477166219328;-1359754388547 -51 22518477166219265;34608863438479 -51 22518477166215744;-41\
    17912938749 -51 22518477166215296;9252510857469 -49 22518477166215240;461084521793 -49 225\
    18477166215233;-4597887278407 -52 22518477166215232;5343168661163 -50 22518477166215177;-2\
    31545864917 -47 22518477166215170;-5126920204633 -49 22518477166215169;7615447989995 -52 2\
    2518477164122624;7258855588587 -50 22518477164122176;265341226971 -43 22518477164122120;13\
    388019858863 -52 22518477164122113;18419674261945 -52 22518477164119040;10872413938679 -5\
    1 22518477164118536;-18005767087223 -51 22518477164118529;44165856764467 -52 2251847716411\
    8528;2568459240033 -51 22518477164118144;2498157171237 -48 22518477164118088;1521327760088\
    5 -52 22518477164118081;11211781265113 -52 22518477164118080;17120124307743 -52 2251847716\
    4118032;-6275904931409 -52 22518477164118025;-42278870899913 -52 22518477164118024;2822026\
    065997 -50 22518477164118018;14612697045143 -51 22518477164118017;-216534537925233 -52 225\
    18477040390656;-6878107114657 -51 22518477040390208;533890359695 -48 22518477040390152;-41\
    89575072387 -51 22518477040390145;-10789988703601 -52 22518477040387072;14206893500325 -5\
    1 22518477040386624;-13402848902671 -52 22518477040386568;-2705213462583 -49 2251847704038\
    6561;83383714731301 -51 22518477040386560;-13332500572279 -52 22518477040386176;-731183527\
    88475 -52 22518477040386120;350501309631 -51 22518477040386113;46601287486983 -51 22518477\
    040386112;-8951332777347 -52 22518477040386064;15199259667113 -52 22518477040386057;-10352\
    5799055789 -51 22518477040386056;75765988119901 -52 22518477040386050;-120276019527299 -5\
    2 22518477040386049;-125992810120051 -52 22518477038293504;3828995606821 -51 2251847703829\
    3056;25857634525477 -51 22518477038292993;-19008012192173 -51 22518477038289920;1264716926\
    3347 -51 22518477038289472;49266074514199 -52 22518477038289416;-24901103621229 -52 225184\
    77038289409;369479766916307 -52 22518477038289408;-5795267816233 -49 22518477038288968;137\
    77634505863 -51 22518477038288961;-13788920053597 -50 22518477038288960;-13277965821513 -5\
    0 22518477038288912;90196419101495 -52 22518477038288905;151749710317787 -50 2251847703828\
    8904;-18183751912055 -52 22518477038288898;1313612323185 -50 22518477038288897;-1314406025\
    3035 -50 22518477034099200;1198449795625 -47 22518477034098752;43424582729453 -51 22518477\
    034098689;919291445165 -49 22518477034095616;-9194279854531 -50 22518477034095168;-1230885\
    9175369 -52 22518477034095112;10913373259561 -52 22518477034095105;-107423359923641 -52 22\
    518477034095104;-8906812186891 -51 22518477034094664;-14207804529247 -51 22518477034094657\
    \x3b4007557048937 -49 22518477034094656;3226084887797 -50 22518477034094608;7605760227597 \
    -51 22518477034094601;-292980107733 -42 22518477034094600"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-16794403042677 -51 225184770340\
    94594;49732176077025 -52 22518477034094593;-64222510321415 -51 22518477032002048;-21509217\
    5697 -46 22518477032001600;-13652172466507 -51 22518477032001544;-2605930784897 -48 225184\
    77032001537;709254307145 -48 22518477031998464;27851951185 -43 22518477031998016;-13326485\
    59755 -51 22518477031997960;-48574428249013 -52 22518477031997953;-21690513689027 -51 2251\
    8477031997952;-1219251671533 -51 22518477031997568;-1988001772685 -50 22518477031997512;76\
    41968932305 -52 22518477031997505;13999987379173 -52 22518477031997504;-13944494751851 -5\
    1 22518477031997456;697766119819 -52 22518477031997449;-6776552549573 -49 2251847703199744\
    8;10030960312829 -51 22518477031997442;-12219575900101 -51 22518477031997441;248824838435 \
    -48 22518477029904896;-3074935383767 -51 22518477029904448;8934039444283 -51 2251847702990\
    4392;-9534716966749 -51 22518477029904385;6606534317203 -52 22518477029901312;945553786852\
    9 -50 22518477029900864;39320492555227 -52 22518477029900808;-6205050106045 -49 2251847702\
    9900801;19027320720627 -51 22518477029900800;-1101954925021 -52 22518477029900416;-1011132\
    5873283 -52 22518477029900360;-806470652171 -52 22518477029900353;8271778092535 -51 225184\
    77029900352;4387138164433 -51 22518477029900304;-2370733999919 -49 22518477029900297;-1479\
    800157293 -49 22518477029900296;-33798205099205 -52 22518477029900290;25178643698641 -50 2\
    2518477029900289;-3225144042283 -48 22518477027807296;-22233047140073 -52 2251847702780723\
    3;14213852604535 -51 22518477027803712;-1117669321529 -50 22518477027803264;-2448864450000\
    1 -51 22518477027803208;3640116328925 -52 22518477027803201;-6090730155239 -51 22518477027\
    803200;317728906793 -52 22518477027803145;-2752267658273 -52 22518477027803138;17523453696\
    623 -52 22518477027803137;483236693269851 -52 22518477025710592;11710507730377 -50 2251847\
    7025710144"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0118.rows.drop 3688).take 193) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0118Slice007.rows).drop 104).take 193 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 104 193
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice007.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice009.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 15455).take 434) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119Slice030.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0119Slice031.rows).drop 95).take 434 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.two 95 434
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice030.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0119Slice031.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice033.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 627
    (certificateNumeral% "659798139555682064927234386799586028138834132994242360552941086018772\
    5302934823781888567391209567502005672068774089993903831830108261545203870920468168063404\
    1601842356598437864581078405087892383996691989855853090086193671529879954267335546022940\
    52334042641082669288495645699918266343514357246678404241036624")
    ((EN.Certificate.ReplayResidualRows.Merge03Part0118.rows.drop 3688).take 193)
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 15455).take 434) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge04Part0059Slice034
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0059Slice035



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-289896826865 -49 22518477025710081;-\
    5457894336513 -51 22518477025707008;2296478342245 -49 22518477025706560;7728648658981 -51 \
    22518477025706504;31524884592545 -52 22518477025706497;-5185862592315 -52 2251847702570649\
    6;2696564686571 -51 22518477025705993;20667731990245 -51 22518477025705992;-2668036361253 \
    -50 22518477025705986;-1622591096597 -51 22518477025705985;35131571219917 -50 225184732151\
    81320;-14786801809959 -51 22518473215181313;-56239972673521 -51 22518473215181312;57904848\
    764067 -50 22518473215180872;248269151304275 -51 22518473215180816;2978625386933 -46 22518\
    473215180809;26929144510437 -48 22518473215180808;-27432782574929 -51 22518473215180802;91\
    443486879249 -49 22518473215180801;-6914045120865 -50 22518472946753536;-1096898316019 -4\
    9 22518472946749952;-252580187296591 -52 22518472946749504;-110025032157381 -51 2251847294\
    6749441;132050146211741 -52 22518472946749440;-19878538694579 -52 22518472946746368;-28776\
    345574115 -52 22518472946745864;22416296911095 -52 22518472946745857;-16386995798501 -49 2\
    2518472946745856;-79837590393447 -50 22518472946745472;-67820912051925 -50 225184729467454\
    16;56003429096005 -52 22518472946745409;-29787716911321 -48 22518472946745408;-11158920597\
    7599 -51 22518472946745360;-200917569790227 -52 22518472946745353;-76912765164607 -50 2251\
    8472946745352;-24903155478071 -48 22518472946745346;978319380442585 -52 22518472946745345;\
    25759716820249 -52 22518472944652800;-1965023981087 -50 22518472944649216;86104582651301 -\
    52 22518472944648712;24051762374635 -51 22518472944648705;4358017021335 -52 22518472944648\
    704;-5677658114577 -51 22518472944648264;2329529004691 -48 22518472944648208;-587807561949\
    41 -52 22518472944648201;49967928510269 -48 22518472944648200;-12436582071649 -50 22518472\
    944648194;-218428401438297 -51 22518472944648193;-5091714138665 -52 22518472938364928;-168\
    353741189 -49 22518472938361344;18472745611991 -51 22518472938360896;22978803213675 -51 22\
    518472938360833;-9529815844873 -52 22518472938360832;-10243028185587 -52 22518472938357760\
    \x3b3261834085749 -51 22518472938357256;-17147404226227 -50 22518472938357249;24939849394\
    7 -51 22518472938357248;17158353739277 -50 22518472938356864;9647835658053 -51 22518472938\
    356808;-10365133054553 -52 22518472938356801;210794419636585 -51 22518472938356800;-243681\
    9513805 -51 22518472938356745;-1483185923869 -47 22518472938356744;10724879263203 -49 2251\
    8472938356738;158379877240875 -52 22518472938356737;5707994675339 -52 22518472879641088;32\
    629841659221 -49 22518472879640640;6963243440041 -49 22518472879640577;35315401437895 -51 \
    22518472879640576;-5701776464635 -52 22518472879637504;4928490759639 -50 22518472879637000\
    \x3b2965930154169 -49 22518472879636993;327263488047783 -51 22518472879636992;210411846442\
    567 -51 22518472879636608;8206054911783 -47 22518472879636552;-26344956851385 -51 22518472\
    879636545;74903418706869 -49 22518472879636544;-759231416577 -48 22518472879636496;-289842\
    661974355 -52 22518472879636489;-66432556279729 -49 22518472879636488;238219050919947 -52 \
    22518472879636482;-443968972246077 -52 22518472879636481;-5965223407435 -51 22518472877547\
    520;6216925874255 -50 22518472877543936;-3225173873093 -48 22518472877543488;995435716903\
    5 -51 22518472877543425;-46445763760739 -51 22518472877543424;-14676155245529 -51 22518472\
    877540352;12220672843447 -50 22518472877539848;-241124392315297 -52 22518472877539841;2767\
    04215485347 -50 22518472877539840;-29762631009581 -51 22518472877539456;13309768446703 -5\
    1 22518472877539400;6130954221705 -50 22518472877539393;-228212911908695 -51 2251847287753\
    9392;40684164775527 -51 22518472877539344;-29861754971471 -52 22518472877539337;-120269582\
    055123 -51 22518472877539336;-22566950873155 -51 22518472877539330;-90812105478275 -50 225\
    18472877539329;-19949045265031 -51 22518472873349632;13773740064113 -51 22518472873346048;\
    15476264272051 -52 22518472873345544;781841359005 -47 22518472873345537;-268475985948981 -\
    51 22518472873345536;-1808648434829 -48 22518472873345096;-6448719391873 -51 2251847287334\
    5040;-53873982700981 -52 22518472873345033;-92096573440133 -51 22518472873345032;736169204\
    94775 -52 22518472873345026;209719947078913 -52 22518472873345025;-37012963436583 -52 2251\
    8472871256064;-3742288857199 -50 22518472871252480;-151292626922879 -52 22518472871252032;\
    -16383990291609 -52 22518472871251969;-61845844595381 -52 22518472871251968;-1514692687964\
    5 -52 22518472871248896;-4198413440387 -51 22518472871248392;1621882479489 -50 22518472871\
    248385;621416915489 -51 22518472871248384;23921269443505 -51 22518472871248000;10121414182\
    089 -51 22518472871247944;45623511369679 -52 22518472871247937;-183279450346669 -51 225184\
    72871247936;77257413795525 -51 22518472871247881;72311711786599 -51 22518472871247880;6592\
    257537347 -49 22518472871247874;-664148561294939 -52 22518472871247873;302558099239 -48 22\
    518472869155328;9119497651413 -49 22518472869154880;14390499340525 -50 22518472869154817;8\
    2020945163867 -51 22518472869154816;51832994277987 -52 22518472869151744;18698061413091 -5\
    2 22518472869151240;-25339983871873 -51 22518472869151233;82701125716461 -52 2251847286915\
    1232;33411409766561 -51 22518472869150848;40876456838969 -51 22518472869150792;-2689397555\
    1531 -51 22518472869150785;11853026981557 -47 22518472869150784;63357819487013 -52 2251847\
    2869150729;15921970910261 -49 22518472869150728;1787303138003 -49 22518472869150722;529648\
    074087731 -52 22518472869150721;9065111153573 -51 22518472745423360;-15603419549499 -52 22\
    518472745419776;18812742267179 -49 22518472745419272;8946941287205 -50 22518472745419265;1\
    80152307499581 -52 22518472745419264;29900906472719 -50 22518472745418824;21541397419449 -\
    48 22518472745418768;89707057649785 -52 22518472745418761;-206074550101169 -50 22518472745\
    418760;61804684861071 -52 22518472745418754;278051664727621 -52 22518472745418753;-1659485\
    6918081 -52 22518472737038336;-178784391163073 -52 22518472737034752;-115617235014975 -52 \
    22518472737034304;-26167894838929 -52 22518472737034241;204759352663837 -52 22518472737034\
    240;-2225526488887 -49 22518472737031168;-25951060771 -45 22518472737030664;-1023557526864\
    45 -52 22518472737030657;30768836163659 -52 22518472737030656;34914612263069 -51 225184727\
    37030272;540042907633 -48 22518472737030216;3605889702777 -51 22518472737030209;8312970926\
    2869 -49 22518472737030208;-39332775898043 -52 22518472737030153;-46466971620071 -51 22518\
    472737030152;-89965243069635 -51 22518472737030146;-111607730600329 -50 22518472737030145;\
    -8676393874447 -50 22518472734941184;-13190404413603 -51 22518472734937600;11745937253581\
    3 -52 22518472734937152;-60761917062595 -52 22518472734937089;-110532612783283 -52 2251847\
    2734937088;-235322202837 -46 22518472734934016;40428020055641 -52 22518472734933512;257718\
    66986021 -52 22518472734933505;-18002526850289 -51 22518472734933504;27122529404085 -51 22\
    518472734933120;39503941632845 -51 22518472734933064;-19737070812197 -52 22518472734933057\
    \x3b-21231737305753 -50 22518472734933056;-11677981002187 -52 22518472734933001;1076124214\
    97293 -51 22518472734933000;-4200423432421 -49 22518472734932994;111680576942705 -52 22518\
    472734932993;11613771427341 -49 22518472730743296;-2715853745133 -50 22518472730739712;106\
    726105529 -47 22518472730739208;-4477273838735 -51 22518472730739201;1648394417583 -50 225\
    18472730739200;-111319742755 -50 22518472730738697;5199770243397 -50 22518472730738696;-12\
    75207836075 -51 22518472730738690;21145845682901 -52 22518472730738689;304332502480169 -5\
    1 22518470725865984;-23583137763713 -47 22518470725862400;89663399349145 -49 2251847072586\
    1952;-349331302675815 -50 22518470725861896;-64060510681375 -50 22518470725861889;20077744\
    39962409 -51 22518470725861888;-85130826597197 -49 22518470725861448;137512206343307 -51 2\
    2518470725861392;-177822617350445 -51 22518470725861385;-1419802013090941 -51 225184707258\
    61384;29547665462759 -51 22518470725861378;-212258957053795 -49 22518470725861377;-2855252\
    12132315 -51 22518470723772416;-438159913524707 -50 22518470723768384;-58415060156119 -50 \
    22518470723768321;-419740769251763 -51 22518470723768320;132694402794279 -51 2251847072376\
    4800;-8804221128349 -49 22518470723764352;-106406311017069 -51 22518470723764296;127878200\
    146641 -51 22518470723764289;629503820597545 -51 22518470723764288;-240698970274655 -51 22\
    518470723764233;-12566621059563 -48 22518470723764226;-636908930612405 -51 225184707237642\
    25;28793861773975 -49 22518470721671176;-2442290353839 -46 22518470721668096;-109875413556\
    5 -43 22518470721667592;107711286402287 -51 22518470721667585;821538411539741 -51 22518470\
    721667584;-144790745585271 -51 22518470721667144;-14252284169549 -51 22518470721667137;610\
    69500323101 -51 22518470721667088;-108271070879701 -50 22518470721667081;36815946446099 -4\
    7 22518470721667080;-52358799034933 -51 22518470721667074;-625308233445525 -51 22518470721\
    667073;-33010138561 -45 22518443083304961;-2350346615889 -49 22518443083300936;96253204229\
    1 -50 22518443083300873;-15227036838021 -52 22518443083300866;284386059601545 -52 22518443\
    083300865;79963010612081 -52 22518443081207809;4746474790469 -48 22518443081204225;1344984\
    490227 -51 22518443081203721;36245067504321 -52 22518443081203714;16696278834255 -52 22518\
    443081203713;2783069885719 -50 22518442680652288;15584572267491 -52 22518442680651784;-499\
    7454410797 -51 22518442680651777;-9783250287575 -52 22518442680648704;8090115361699 -51 22\
    518442680648200;-3763002152735 -50 22518442680648193;88437167936827 -52 22518442680648192;\
    -2669484306981 -52 22518442680647752;-23077151847823 -52 22518442680647696;3287275630781 -\
    51 22518442680647689;-66750626744709 -51 22518442680647688;-4255377741907 -52 225184426806\
    47682;-55016232372601 -51 22518442680647681;-20214769673949 -50 22518442678555136;21336037\
    2227 -49 22518442678554632;32480395942151 -52 22518442678554625;6995217434483 -51 22518442\
    678551552;7164918063585 -52 22518442678551048;-39547683994385 -52 22518442678551041;-19542\
    853131153 -50 22518442678551040;-4453510517419 -50 22518442678550600;14798022272055 -52 22\
    518442678550544;2140977896269 -51 22518442678550537;460904441487 -44 22518442678550536;-84\
    5356140957 -48 22518442678550530;344452930241 -49 22518442678550529;85841448385755 -52 225\
    18442672263176;-16463365405111 -50 22518442672263169;1150537784939 -48 22518442672259585;4\
    02688543659 -52 22518442672259144;-55422754781487 -52 22518442672259088;-4594582477649 -5\
    1 22518442672259081;-1996783918725 -47 22518442672259080;-1898349351223 -49 22518442672259\
    074;-54963207945447 -52 22518442672259073;7441249848159 -51 22518442668068928;399813771142\
    3 -49 22518442668068865;-14002896873409 -52 22518442668065344;-3545271520791 -52 225184426\
    68064896;-50069870925523 -52 22518442668064840;11974532933899 -52 22518442668064833;-14578\
    433057581 -52 22518442668064832;796461160845 -52 22518442668064777;-9473761644711 -52 2251\
    8442668064770;24717555797385 -50 22518442668064769;156148698601347 -52 22518442665972224;4\
    991705186189 -52 22518442665971720;118745222343881 -52 22518442665971713;-3950663867961 -5\
    0 22518442665968640;-6471543992549 -51 22518442665968136;119287383668457 -52 2251844266596\
    8129;-18834524002689 -50 22518442665968128;-9804093968341 -50 22518442665967688;-194267770\
    61029 -51 22518442665967632;153426805149 -46 22518442665967625;-4632664232975 -51 22518442\
    665967624;-5142154305403 -51 22518442665967618;83869573 -37 22518442665967617;-16031823957\
    377 -51 22518408585155072;48357980919579 -51 22518408585154568;-3869694009485 -49 22518408\
    585151488;1087207625595 -48 22518408585150984;-3517320289661 -51 22518408585150977;5122226\
    735239 -47 22518408585150976;12997240781813 -51 22518408585150480;10255985263257 -51 22518\
    408585150473;77532271006507 -52 22518408585150472;281205329195913 -52 22518408585150465;10\
    446756203095 -51 22518408583057472;12518184692843 -51 22518408583053888;-1623374984167 -4\
    9 22518408583053440;-392333385409 -48 22518408583053377;36912737224631 -51 225184085830533\
    76;18500146682065 -51 22518408515948608;22768153010513 -51 22518408515948552;-580104504134\
    21 -51 22518408515945024;-646416232269 -48 22518408515944576;4464033466839 -51 22518408515\
    944520;17938694887231 -51 22518408515944513;123114423784775 -52 22518408515944512;-3334676\
    4522441 -51 22518408515944464;-14308083322511 -51 22518408515944457;-29539446640601 -50 22\
    518408515944456;-35368251808863 -51 22518408515944449;-2475462619053 -51 22518408513851400\
    \x3b448370323009 -49 22518408513847368;-1985956907157 -50 22518408513847312;4877709992483 \
    -51 22518408513847305;19547670285265 -50 22518408513847304;19750865271691 -51 225184085138\
    47297;-62104681984677 -50 22518408320913920;-14977981308235 -51 22518408320913416;13438729\
    997153 -51 22518408320910336;27611146998619 -51 22518408320909832;-14641790177067 -51 2251\
    8408320909825;-14105338587521 -52 22518408320909824;-22314289439087 -51 22518408320909384;\
    -30601397744179 -51 22518408320909328;-1971760944051 -50 22518408320909321;-3915170879146\
    5 -52 22518408320909320;-13377278381519 -48 22518408320909313;-47572373159521 -51 22518408\
    314622464;10404120799983 -51 22518408314622016;59361281317383 -51 22518408314621960;-14341\
    439054521 -51 22518408314618880;119642913325247 -51 22518408314618432;37405883598629 -51 2\
    2518408314618376;-2324706709159 -50 22518408314618369;110715815177411 -51 2251840831461836\
    8;-6327771945513 -51 22518408314617984;6817046864285 -51 22518408314617921;7810737317267 -\
    51 22518408314617920;-1597819285847 -51 22518408314617872;7114113339681 -51 22518408314617\
    865;23853938014063 -52 22518408314617864;-13197099842127 -51 22518408314617857;-2296537363\
    805 -51 22518408312525312;595352806321 -49 22518408312524808;-10955303068923 -51 225184083\
    12521728;-26622830665 -49 22518408312521224;7132745688867 -51 22518408312521217;-297897104\
    86471 -52 22518408312521216;-2428469595809 -51 22518408312520776;-4061584124265 -50 225184\
    08312520720;9295101121871 -49 22518408312520713;7346890718665 -51 22518408312520712;113140\
    46860231 -50 22518408312520705;-72257491130549 -51 22518408308330560;-15355732991391 -50 2\
    2518408308330504;-6449420846425 -49 22518408308326976;34945505853 -50 22518408308326528;-2\
    2385639713375 -50 22518408308326472;1760616958587 -51 22518408308326465;61803907250445 -5\
    2 22518408308326464;-8840486030685 -51 22518408308326416;-666595292631 -46 225184083083264\
    09;-6240388481369 -51 22518408308326408;45451971657169 -51 22518408308326401;7802158308949\
    1 -50 22518408306233856;23709414930819 -51 22518408306233352;-714912605157 -49 22518408306\
    230272;-7387777484105 -50 22518408306229768;385519715297 -50 22518408306229761;11498927501\
    963 -51 22518408306229760;-2182763871169 -49 22518408306229264;-1416286325159 -50 22518408\
    306229257;-1383677845423 -49 22518408306229256;34688578552721 -52 22518408306229249;-45434\
    277520813 -51 22518400066523144;20193485384557 -50 22518400066523137;66775152304829 -50 22\
    518400066523136;-72721122596173 -51 22518400066519112;-12900122412409 -49 2251840006651910\
    5;-153948018754707 -51 22518400066519056;688157705 -40 22518400066519049;-4974088567429 -4\
    6 22518400066519048;69805651412177 -50 22518400066519042;-35362019632913 -51 2251840006651\
    9041;168047786229 -45 22518400062328840;1379245171149 -49 22518400062328833;-1989345035685\
    9 -49 22518400062328832;65321158765183 -51 22518400062325256;-9678234914809 -50 2251840006\
    2325249;75012880894277 -51 22518400062324752;3517464657751 -51 22518400062324745;394848397\
    442989 -51 22518400062324744;91150403862951 -51 22518400062324738;17394928086959 -50 22518\
    400062324737;2432154550193 -51 22518399995220480;30487104623881 -51 22518399995220032;6953\
    641899379 -51 22518399995219976;-4170706186753 -49 22518399995219969;-13788920053597 -50 2\
    2518399995219968;-18284611230559 -51 22518399995216896;5931445708623 -49 22518399995216448\
    \x3b-690525948525 -50 22518399995216392;-13324549535085 -50 22518399995216385;357929907783\
    955 -51 22518399995216384;30082494727065 -51 22518399995216000;-8241812368211 -50 22518399\
    995215937;-31394853753487 -51 22518399995215936;17100738997729 -51 22518399995215888;-2261\
    20210013 -50 22518399995215881;-100897100715247 -51 22518399995215880;-24490181578035 -50 \
    22518399995215874;128233729265779 -49 22518399995215873;-844871627857 -47 2251839999312288\
    0;10289412038091 -49 22518399993119296;-6116653163979 -51 22518399993118848;1022843615911\
    1 -51 22518399993118785;8229232886667 -49 22518399993118784;3621099573733 -50 225183999281\
    11616;-11104427585577 -51 22518399928111168;-10227968745777 -50 22518399928111112;-1511672\
    22568057 -51 22518399928111105;71350841993075 -50 22518399928111104;34876529572333 -51 225\
    18399928108032;11185536534137 -49 22518399928107584;-81983675876755 -51 22518399928107528;\
    1352660995921 -48 22518399928107521;155733112031479 -52 22518399928107520;-3986384046583 -\
    51 22518399928107136;-1186356295239 -47 22518399928107080;6212609254319 -50 22518399928107\
    073;-194333411839521 -52 22518399928107072;-83042545450285 -50 22518399928107024;125583823\
    24871 -47 22518399928107017;456156158338489 -51 22518399928107016;-555200704231 -43 225183\
    99928107010;-715440225385401 -51 22518399928107009;101194976211 -47 22518399926014016;-101\
    61711292565 -50 22518399926013960;48521787434827 -51 22518399926013953;2036057591483 -51 2\
    2518399926013952;-38473939724597 -50 22518399926010432"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-13156295930529 -49 225183999260099\
    84;4382846202165 -51 22518399926009928;15985792219925 -51 22518399926009921;7551144467739\
    5 -51 22518399926009920;41048889005627 -51 22518399926009872;-17637969138467 -50 225183999\
    26009865;869934477541 -50 22518399926009864;84172971025675 -51 22518399926009858;-16454222\
    9191031 -51 22518399926009857;-1750317322837 -51 22518399923916864;-3492370946943 -49 2251\
    8399923916808;51810072248141 -51 22518399923916801;-19325739377921 -51 22518399923913280;8\
    547826734933 -50 22518399923912832;-47165411061795 -51 22518399923912776;5023240799589 -4\
    8 22518399923912769;95882347986035 -51 22518399923912768;-69477106758163 -51 2251839992391\
    2720;4312007489017 -48 22518399923912713;78412262867653 -51 22518399923912712;954856671152\
    41 -51 22518399923912706;21297198835645 -48 22518399923912705;-69355090025373 -51 22518399\
    730979328;-19791392685787 -50 22518399730978880;-3459862626111 -48 22518399730978824;82959\
    335771201 -51 22518399730978817;-33305750510645 -49 22518399730978816;1137997204581 -47 22\
    518399730975744;-8867023068067 -49 22518399730975296;-10536270995961 -51 22518399730975240\
    \x3b35193281556601 -51 22518399730975233;59234126668841 -52 22518399730975232;-82932570972\
    31 -51 22518399730974848;-9357153350661 -50 22518399730974792;8035361042485 -51 2251839973\
    0974785;84608621065 -49 22518399730974784;-31914580492221 -51 22518399730974736;2174951139\
    9781 -51 22518399730974729;-187735353841069 -51 22518399730974728;22709317841825 -49 22518\
    399730974722;206683477919159 -51 22518399730974721;13939516939009 -51 22518399726785024;13\
    873954842173 -50 22518399726784576;8330935764865 -51 22518399726784520;22596459000295 -51 \
    22518399726784513;30303208308443 -50 22518399726784512;16889026725 -49 22518399726781440;-\
    6236943172417 -50 22518399726780992;-28705417821169 -51 22518399726780936;-28930019711653 \
    -51 22518399726780929;163738036984531 -52 22518399726780928;20175342653575 -51 22518399726\
    780544;-6859977451341 -51 22518399726780481"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0118.rows.drop 3881).take 292) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0118Slice007.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0118Slice008.rows).drop 297).take 292 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.two 297 292 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice007.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0118Slice008.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice009.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 15889).take 337) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119Slice031.rows).drop 17).take 337 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 17 337
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice031.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice032.rows)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice033.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 629
    (certificateNumeral% "707715363077058988312728520286943429847627086919098114751686401490698\
    0951890086370319769883082669114359033167123506174588919526035650399685608214209508042374\
    2826350353743330742943557128868193354520546966350566164098784522343041310779606422519727\
    37844432981910512290218068576147506170470203001279905890900309")
    ((EN.Certificate.ReplayResidualRows.Merge03Part0118.rows.drop 3881).take 292)
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 15889).take 337) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge04Part0059Slice035
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0059Slice036



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "92002712511573 -52 22518399726780480;\
    -8080270717603 -49 22518399726780432;-9719258690557 -51 22518399726780425;-10112261157540\
    3 -51 22518399726780424;579996354421 -49 22518399726780418;-98192280499051 -51 22518399726\
    780417;-37966900746929 -51 22518399724687872;7286772125937 -50 22518399724687424;182675598\
    7053 -49 22518399724687368;33539602158827 -51 22518399724687361;4007557048937 -49 22518399\
    724687360;1910437958797 -49 22518399724684288;31388683691901 -51 22518399724683840;1787007\
    3287431 -51 22518399724683784;739078372211 -46 22518399724683777;-247581152865723 -52 2251\
    8399724683776;-968526658983 -51 22518399724683392;138884932465 -48 22518399724683329;-9306\
    4329377721 -52 22518399724683328;-8739949639911 -50 22518399724683280;-4245167448989 -51 2\
    2518399724683273;34193987470273 -50 22518399724683272;21603198614133 -51 22518399724683266\
    \x3b-115606555166871 -51 22518399724683265;-5655101217345 -51 22518399722590720;-238593645\
    17073 -51 22518399722590272;-3029761939835 -48 22518399722590216;-5603492387945 -48 225183\
    99722590209;170703547074081 -51 22518399722590208;-23446709327109 -51 22518399722587136;13\
    554610387127 -51 22518399722586688;11535574088009 -51 22518399722586632;13129361203291 -5\
    0 22518399722586625;-11275250630747 -50 22518399722586624;3220384303299 -50 22518399722586\
    240;-7845222070501 -49 22518399722586184;-10230113162523 -51 22518399722586177;-1483291734\
    36981 -52 22518399722586176;-1139460323285 -48 22518399722586128;20011309077587 -50 225183\
    99722586121;95171081137629 -50 22518399722586120;-57333303785953 -51 22518399722586114;-56\
    839987909615 -50 22518399722586113;-21824534887761 -50 22518399718395968;21322576334997 -5\
    1 22518399718395912;-20201689276497 -51 22518399718395905;-77745001731441 -51 225183997183\
    95904;3527381234563 -50 22518399718392384;-13736721089867 -51 22518399718391936;2669477553\
    27 -49 22518399718391880;-29069991015665 -51 22518399718391873;77801706534217 -51 22518399\
    718391872;-14118596464031 -51 22518399718391824;170905411213 -45 22518399718391817;-109198\
    620364151 -51 22518399718391816;-26814662297275 -51 22518399718391810;81595402504013 -51 2\
    2518399718391809;555603720563 -44 22518399716299264;-21033169694269 -51 22518399716298816;\
    6786185549295 -50 22518399716298760;5611663943421 -49 22518399716298753;-3025421921037 -5\
    1 22518399716298752;4384719111707 -50 22518399716295680;11078457682419 -51 225183997162952\
    32;-1486966418359 -50 22518399716295176;14009152935907 -51 22518399716295169;-148227024246\
    651 -52 22518399716295168;24178192957329 -51 22518399716294784;-4171855004173 -51 22518399\
    716294721;22956116795003 -52 22518399716294720;-14979088653785 -50 22518399716294672;-2661\
    279045281 -50 22518399716294665;27173040619351 -51 22518399716294664;8270907750163 -51 225\
    18399716294658;37298135206593 -49 22518399716294657;3362652654655 -50 22518395905773576;-1\
    050327673119 -49 22518395905769992;36860486132089 -51 22518395905769544;24172226104561 -5\
    1 22518395905769488;60105771316189 -52 22518395905769480;-95052914593417 -51 2251839570444\
    7040;-6729023952847 -50 22518395704446984;16761808111487 -51 22518395704446977;99719082322\
    417 -50 22518395704446976;-31375573027529 -51 22518395704443456;-24516771579 -51 225183957\
    04443400;-40391244665805 -51 22518395704443393;-181001025065305 -51 22518395704443008;-751\
    5778170621 -50 22518395704442952;-20261051519787 -51 22518395704442945;-434853984949135 -5\
    1 22518395704442944;3627557753593 -51 22518395704442896;6833428850671 -52 2251839570444288\
    8;12042807442311 -50 22518395704442882;-309764931477975 -51 22518395704442881;-32744886685\
    627 -51 22518395700252680;-24974258399923 -51 22518395700252673;-74241812748691 -51 225183\
    95700252672;-35566474765993 -51 22518395700249096;-13555117379753 -51 22518395700249089;61\
    1435930496251 -51 22518395700249088;-109431468852951 -51 22518395700248648;-8835673958496\
    5 -51 22518395700248592;-59889345278721 -51 22518395700248585;-28630661740413 -48 22518395\
    700248584;-66619743471863 -50 22518395700248578;1133635728182197 -52 22518395700248577;-14\
    413593039103 -49 22518395698155584;16315619693151 -51 22518395698155528;11957139256399 -5\
    0 22518395698155521;-1483185923869 -47 22518395698155520;-131967198201 -50 225183956981520\
    00;19022970125963 -51 22518395698151944;-5254385075515 -49 22518395698151937;-231923725200\
    41 -49 22518395698151552;63050871850289 -51 22518395698151496;-36870800600079 -50 22518395\
    698151489;202350142240743 -51 22518395698151488;-841154776487 -49 22518395698151440;969844\
    6807301 -50 22518395698151432;10281410867471 -48 22518395698151426;136077760931829 -51 225\
    18395698151425;218689733737777 -52 22518395637338120;35086367924993 -50 22518395637338113;\
    60110935578789 -48 22518395637338112;11947060711003 -52 22518395637334536;28341262613257 -\
    50 22518395637334529;6589237498739 -52 22518395637334088;-32949073574671 -52 2251839563733\
    4032;-27588813378949 -50 22518395637334025;1006006128777467 -51 22518395637334024;15250553\
    0989723 -51 22518395637334018;96540911951885 -51 22518395637334017;62917221872345 -51 2251\
    8395631046720;725783003531 -45 22518395631046664;7564745952111 -51 22518395631046657;-2303\
    88608823755 -51 22518395631046656;-32850800993185 -52 22518395631043136;62791380266391 -5\
    2 22518395631043080;96544971931831 -51 22518395631043073;396094211583625 -51 2251839563104\
    3072;-62233786447193 -51 22518395631042688;-15584264472891 -51 22518395631042632;815199596\
    11279 -51 22518395631042625;610057627749819 -52 22518395631042624;-5262332913685 -50 22518\
    395631042576;-46553665534911 -50 22518395631042569;370918644292209 -52 22518395631042568;-\
    6845256632311 -50 22518395631042562;-487765421813647 -51 22518395631042561;-1121407336842\
    7 -51 22518395628949512;31830626317443 -50 22518395628949505;-3853994410835 -50 2251839562\
    8945928;-26644794306641 -50 22518395628945921;236417876763277 -52 22518395628945920;-14971\
    470236885 -51 22518395628945424;-51178850851739 -51 22518395628945417;-115786149306869 -5\
    1 22518395628945416;-14163301207253 -51 22518395628945410;262058103134681 -50 225183956289\
    45409;-107344447500733 -51 22518395436011528;11656550997209 -51 22518395436011521;-2634048\
    01860233 -51 22518395436011520;-5713009668241 -48 22518395436007944;9387412081221 -49 2251\
    8395436007937;-196031990313 -51 22518395436007496;-9907284079279 -48 22518395436007440;319\
    6948786153 -50 22518395436007433;-942157154245279 -52 22518395436007432;1299812894579 -51 \
    22518395436007426;19667310607607 -49 22518395436007425;-14804244435311 -49 225183954297201\
    28;-35905841003949 -51 22518395429720072;22535708771471 -49 22518395429720065;121613639486\
    047 -51 22518395429720064;-56024561417303 -50 22518395429716544;-7942528451021 -49 2251839\
    5429716488;13457455993953 -50 22518395429716481;-521506844548695 -51 22518395429716480;-61\
    578907562913 -50 22518395429716096;207611348525 -45 22518395429716040;-78728298676015 -51 \
    22518395429716033;-91071079288845 -50 22518395429716032;20223344771133 -51 225183954297159\
    84;-7937555939993 -50 22518395429715977;-88615497589733 -51 22518395429715976;438506437964\
    13 -51 22518395429715970;-140624982218407 -51 22518395429715969;17598403228777 -49 2251839\
    5427622920;-45399762496795 -51 22518395427622913;-99433912200861 -51 22518395427622912;-56\
    61991399641 -52 22518395427619336;-43640927924897 -50 22518395427619329;-214343879440173 -\
    51 22518395427619328;-65732180488601 -52 22518395427618888;-35553297336885 -50 22518395427\
    618832;-1022674093751 -46 22518395427618825;187566089229839 -50 22518395427618824;-1107479\
    4398235 -50 22518395427618818;-104739836962883 -49 22518395427618817;-1039816120295 -47 22\
    518395421331464;-4315046326241 -51 22518395421331457;10713207813555 -49 22518395421331456;\
    -6778666454725 -49 22518395421327880;-59831207094855 -51 22518395421327873;37439591528327 \
    -49 22518395421327872;2156586261849 -51 22518395421327432;16001622185751 -50 2251839542132\
    7376;-15457898648413 -50 22518395421327369;-21830039620059 -49 22518395421327368;835805302\
    361 -50 22518395421327362;5917489927273 -49 22518395421327361;5452104974255 -50 2251827094\
    4875008;1086665090213 -50 22518270944870976;-87877646305065 -51 22518270944870920;-3205910\
    020321 -51 22518270944870913;176106504010597 -52 22518270944870408;-44573519123917 -51 225\
    18270944870401;328132946659 -47 22518270942777856;-3283820619829 -49 22518270942773824;283\
    72700677667 -51 22518270942773312;6092672091319 -49 22518270942773249;55154772798549 -52 2\
    2518270938583552;2601779283099 -51 22518270938583048;6464996237511 -49 22518270938583041;1\
    2634049935851 -50 22518270938579464;32224748423857 -50 22518270938579457;-87492256605099 -\
    52 22518270938578952;13567281592169 -51 22518270938578945;54649142841233 -51 2251827093648\
    6400;132393147904759 -52 22518270936485952;57150059097047 -52 22518270936482368;-360348416\
    1769 -51 22518270936481856;-37139539246769 -52 22518270936481793;-19492586414195 -50 22518\
    270869377536;-31921485691947 -51 22518270869377088;15442348749447 -51 22518270869377025;53\
    2785317669 -50 22518270869373504;9285738142611 -51 22518270869373441;-9529599074789 -51 22\
    518270869372992;3317321293359 -49 22518270869372929;59009377232195 -51 22518270867280384;1\
    0399521295311 -49 22518270867276289;-38469296531511 -51 22518268797387264;113083836196999 \
    -51 22518268797386760;-2773913184761 -46 22518268797386753;3624445457393 -50 2251826879529\
    0112;30422914598089 -51 22518268795289664;82646088414785 -52 22518268795289601;26350225599\
    161 -52 22518268791099392;29192099572875 -49 22518268791095808;6886952918021 -51 225182687\
    91095304;2818231333519 -49 22518268791095297;15687796486779 -50 22518268789002240;55486573\
    470887 -52 22518268788998656;-22696390137319 -51 22518268788998208;-15034414846193 -52 225\
    18268788998145;-1954728612885 -50 22518133707248128;13194624167537 -50 22518133707247624;1\
    6483354047567 -51 22518133707244544;47858183878673 -50 22518133707244040;679570879027 -47 \
    22518133707244033;267458147773099 -52 22518133707244032;63630368260503 -51 225181337072435\
    36;-13867521395759 -51 22518133707243529;5298125217917 -49 22518133707243528;2812053291959\
    13 -52 22518133707243521;-10245228360629 -51 22518133705150976;-1889926742539 -49 22518133\
    705150528;22694346839475 -51 22518133705147392;97532410016269 -51 22518133705146944;117800\
    24203619 -51 22518133705146881;34726086912525 -51 22518133705146880;45060955118851 -51 225\
    18133705146496;26131773218613 -51 22518133705146433;97503166603497 -51 22518133705146432;6\
    520909505925 -49 22518133638042112;10886685123 -51 22518133638041664;4177582210831 -51 225\
    18133638041608;-62326394575889 -51 22518133638038528;-130150754977085 -51 2251813363803808\
    0;55163215801353 -51 22518133638038024;-35385854511585 -51 22518133638038017;-513234151277\
    67 -50 22518133638038016;-29135529660133 -49 22518133638037632;-44307226927671 -51 2251813\
    3638037569;-364993020581287 -52 22518133638037568;-54774235080075 -51 22518133638037520;-3\
    1104196760219 -51 22518133638037513;-471496057103437 -52 22518133638037512;15780382507533\
    7 -52 22518133638037505;287563387529 -45 22518133635944960;2151801974047 -49 2251813363594\
    4456;11475453140299 -50 22518133635941376;8285657351801 -51 22518133635940872;657287257273\
    7 -49 22518133635940865;94160461627359 -51 22518133635940864;15106081334067 -49 2251813363\
    5940368;24633112865887 -51 22518133635940361;233173074084269 -52 22518133635940360;9652609\
    881973 -52 22518133635940353;17828325695195 -50 22518133505921536;-68834684558313 -51 2251\
    8133505921088;126718403165 -49 22518133505921032;-6628321913469 -50 22518133505917952;9055\
    381783029 -51 22518133505917504;-38666877834365 -51 22518133505917448;-7925877944439 -51 2\
    2518133505917441;50883215400545 -51 22518133505917440;29300383016591 -51 22518133505917056\
    \x3b-12309635298785 -50 22518133505916993;206815051788269 -52 22518133505916992;1904658154\
    915 -49 22518133505916944;-1072780313435 -48 22518133505916937;17871449042679 -50 22518133\
    505916936;-176927619189683 -51 22518133505916929;29266622861825 -51 22518133503824384;-803\
    9416316725 -49 22518133503823936;26661283990585 -51 22518133503820800;43931372811081 -50 2\
    2518133503820352;-10745981533309 -50 22518133503820289;-12012519659529 -50 225181335038202\
    88;32761017263207 -51 22518133503819904;-15088406606069 -50 22518133503819841;164950919428\
    961 -52 22518133503819840;6092672091319 -49 22518133503819784;7718571763365 -49 2251813350\
    3819777;-4334364166433 -49 22518133501727232;-15252962958839 -50 22518133501726784;-154003\
    22602493 -51 22518133501726728;-44922928384249 -51 22518133501723648;29587191605129 -51 22\
    518133501723200;-8586620181113 -49 22518133501723144;1614054275045 -48 22518133501723137;-\
    237087861035943 -52 22518133501723136;-53653002012501 -51 22518133501722752;-316039277843 \
    -50 22518133501722689;-162793257741795 -52 22518133501722688;-18872578068065 -51 225181335\
    01722640;-2511126048651 -51 22518133501722633;-46166185729751 -52 22518133501722632;504469\
    77040715 -52 22518133501722625;9526947303977 -51 22518133499630080;20054878012547 -51 2251\
    8133499629576;-1319022368913 -51 22518133499626496;40681354705 -45 22518133499625992;53279\
    23381841 -50 22518133499625985;16768178507053 -52 22518133499625984;-648316733709 -50 2251\
    8133499625488;10185765939625 -51 22518133499625481;-92310353473817 -52 22518133499625480;7\
    447750290967 -48 22518133499625473;755629104893 -47 22518133497532928;4460951632959 -47 22\
    518133497532480;1593537868307 -51 22518133497529344;7408693781641 -49 22518133497528896;-1\
    182833606289 -51 22518133497528833;53741226044647 -52 22518133497528832;21786159810077 -5\
    1 22518133497528448;-18887443450497 -51 22518133497528385;104469257867401 -52 225181334975\
    28384;-37139539246769 -52 22518133497528328;-5947909873113 -52 22518133497528321;-14876099\
    55355 -47 22518133436715520;25389586108643 -51 22518133436715072;55181382121045 -51 225181\
    33436715016;-28051804793441 -51 22518133436711936;108643424091949 -51 22518133436711488;14\
    673536365071 -51 22518133436711432;-27079610679377 -51 22518133436711425;14330352031781 -5\
    2 22518133436711424;5641673420359 -48 22518133436711040;9195869348009 -51 2251813343671097\
    7;78217201627673 -52 22518133436710976;5147176550025 -49 22518133436710928;-4125596249539 \
    -51 22518133436710921;51375190168821 -51 22518133436710920;-13197099842127 -51 22518133436\
    710913;-6438465482649 -50 22518133434618368;-11469510515557 -50 22518133434617864;-3928073\
    52379 -51 22518133434614784;22800303464511 -50 22518133434614280;439878781989 -49 22518133\
    434614273;5195860275759 -48 22518133434614272;-32814190486049 -51 22518133434613776;-26363\
    60909299 -49 22518133434613769;-6313906947435 -47 22518133434613768;-77075012022835 -52 22\
    518133434613761;-83848650486835 -51 22518133430424064;-26967538123705 -51 2251813343042361\
    6;-2841885172457 -48 22518133430423560;-5532981433079 -51 22518133430420480;-219752890379\
    9 -47 22518133430420032;-2125771240159 -51 22518133430419976;5512240640511 -50 22518133430\
    419969;40584359327025 -52 22518133430419968;23920593690201 -51 22518133430419584;-25436263\
    82273 -51 22518133430419521;-23174617743511 -52 22518133430419520;4774389686859 -51 225181\
    33430419472;2419199596615 -49 22518133430419465;2402369209763 -47 22518133430419464;256454\
    9544775 -47 22518133430419457;112591147089331 -51 22518133428326912;-3025859772071 -51 225\
    18133428326408;1630065823519 -50 22518133428323328;63046730615107 -51 22518133428322824;-4\
    505786158525 -51 22518133428322817;142522490920469 -52 22518133428322816;10753146622721 -5\
    1 22518133428322320;-6618852605533 -51 22518133428322313;77705433294163 -52 22518133428322\
    312;34688578552721 -52 22518133428322305;84343419563861 -50 22518131559764480;637941636203\
    1 -50 22518131559763969;259026434260467 -51 22518131559763968;343499794949691 -51 22518131\
    559760896;63494018415981 -51 22518131559760392;65711712933243 -50 22518131559760385;552029\
    9629343 -49 22518131559760384;-85506812933603 -51 22518131559759881;121877646996491 -51 22\
    518131559759874;-72974288193321 -50 22518131559759873;115890458660283 -50 2251813155766732\
    8;-5439581798501 -48 22518131557666817;-56239972673521 -51 22518131557666816;6613400911879\
    7 -48 22518131557663744;126510372185279 -51 22518131557663296;154125360875833 -51 22518131\
    557663233;265720466291093 -51 22518131557663232;50843834875459 -51 22518131557662785;-1961\
    07278190101 -51 22518131557662722;395738132274093 -51 22518131557662721;-596166399310843 -\
    51 22518131490558464;-31685710378583 -50 22518131490557953;492456667375061 -51 22518131490\
    557952;-727889066025 -47 22518131490554880;-116969193432159 -51 22518131490554432;-1419084\
    8129367 -51 22518131490554376;247904103318929 -50 22518131490554369;-1526849971333371 -50 \
    22518131490554368;-102784420402883 -51 22518131490553921;75258658250381 -52 22518131490553\
    920;9371220437995 -49 22518131490553865;-2773913184761 -46 22518131490553864;-158029792210\
    307 -51 22518131490553858;73365575596201 -51 22518131490553857;-10431427856053 -51 2251813\
    1488461312;-114947858003239 -51 22518131488460801;-31457149098633 -50 22518131488457728;-1\
    2076826915985 -51 22518131488457224;-58887182038255 -51 22518131488457217;287399104767757 \
    -50 22518131488457216;-17985428597587 -50 22518131488456713;22681530410175 -50 22518131488\
    456712;-163478018518853 -51 22518131488456706;-366302520574119 -52 22518131488456705;22263\
    951757961 -47 22518131358437888;154652803771111 -51 22518131358437377"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-134660445982633 -5\
    0 22518131358437376;241231751804707 -51 22518131358434304;30701219951509 -49 2251813135843\
    3856;10222158670071 -51 22518131358433800;74333236966411 -49 22518131358433793;19619568138\
    0793 -50 22518131358433792;11255402657467 -48 22518131358433345;286843337868355 -52 225181\
    31358433344;34142762462011 -51 22518131358433289;-108007747689037 -52 22518131358433288;11\
    0987503639737 -50 22518131358433282;752066803129641 -51 22518131358433281;6271595102523 -4\
    5 22518131356340736;-16563268947561 -50 22518131356340225;35315401437895 -51 2251813135634\
    0224;320865549419271 -51 22518131356337152;13952158235075 -47 22518131356336704;5253881605\
    3815 -49 22518131356336641;437716958130245 -50 22518131356336640;-195001306573561 -51 2251\
    8131356336193;563542421572953 -52 22518131356336192;82646088414785 -52 22518131356336136;1\
    377801216135 -47 22518131356336130;-84120767118385 -48 22518131356336129;-499590412107331 \
    -51 22518131354243584;-67869127659561 -50 22518131354243073;32324308200237 -50 22518131354\
    243072;73361666672283 -50 22518131354240000;64364388304621 -51 22518131354239552;-80538956\
    024139 -51 22518131354239496;247796088164187 -51 22518131354239489;-397178084502677 -50 22\
    518131354239488;75586940633131 -50 22518131354239041;206932612801931 -52 22518131354239040\
    \x3b-24175217758569 -50 22518131354238985;-21664483281113 -50 22518131354238984;-107861739\
    092835 -51 22518131354238978;-692320981609939 -52 22518131354238977;226749733621201 -51 22\
    518131352146432;-9677411779887 -49 22518131352145921;-44058080803969 -50 22518131352145920\
    \x3b38576534789107 -51 22518131352142848;82573333384933 -50 22518131352142344;209018727384\
    17 -50 22518131352142337;110390839113353 -49 22518131352142336;-22097136744451 -51 2251813\
    1352141833;42762230938685 -51 22518131352141832;-18541451919049 -49 22518131352141826;4170\
    4953148207 -49 22518131352141825;115374756244939 -50 22518131350049280;89746258136085 -51 \
    22518131350048769;82020945163867 -51 22518131350048768;4729127225305 -48 22518131350045696"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0118.rows.drop 4173).take 327) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0118Slice008.rows).drop 77).take 327 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.one 77 327 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice008.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice009.rows
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 16226).take 262) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119Slice031.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0119Slice032.rows).drop 354).take 262 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.two 354 262 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice031.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0119Slice032.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice033.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 589
    (certificateNumeral% "377271548781435194064748981821757854686013181080297742231018433254643\
    3793376340419090667875291002791367704926470997593284330266274651028988548162940689596523\
    2399006602981843948727350559237295284744428642634672183678278344522836822829099248152236\
    033")
    ((EN.Certificate.ReplayResidualRows.Merge03Part0118.rows.drop 4173).take 327)
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 16226).take 262) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge04Part0059Slice036
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0059Slice037



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "183768990225761 -51 22518131350045248\
    \x3b-13717670355135 -50 22518131350045185;367494439783929 -50 22518131350045184;1106075921\
    22127 -51 22518131350044737;-280181254859933 -52 22518131350044736;-15034414846193 -52 225\
    18131350044680;5699744935679 -51 22518131350044674;126344843848831 -50 22518131350044673;-\
    21352542601255 -51 22518125050204672;-672946499273 -50 22518125050201088;3619769787811 -4\
    8 22518125050200640;-39854899917637 -51 22518125050200584;6649827740529 -48 22518125050200\
    577;14059811893139 -51 22518125050200576;-20469246825809 -50 22518125050200192;-4254562524\
    689 -48 22518125050200129;-406243197605087 -52 22518125050200128;3187069126861 -47 2251812\
    5050200073;17441464568281 -51 22518125050200066;-71860659134409 -49 22518125050200065;-239\
    1697500819 -51 22518125046010368;10363778506907 -51 22518125046009920;2530936704001 -49 22\
    518125046009864;-17941610507201 -51 22518125046009857;1526776126841 -51 22518125046006784;\
    -28480896544023 -51 22518125046006336;13774081869439 -49 22518125046006280;4983003273615 -\
    51 22518125046006273;-21736287794155 -52 22518125046006272;251249752655 -50 22518125046005\
    888;16795879627311 -51 22518125046005825;190299668205259 -52 22518125046005824;15217271863\
    2947 -51 22518125046005776;-44050197243269 -51 22518125046005769;-24014752354853 -51 22518\
    125046005768;-2337969267825 -51 22518125046005762;170693904071803 -51 22518125046005761;33\
    239852535 -48 22518124915990528;28822494526789 -51 22518124915986944;-46880018602217 -50 2\
    2518124915986496;7034802202795 -51 22518124915986440;13781902721667 -50 22518124915986433;\
    76463252690775 -51 22518124915986432;3547779967185 -51 22518124915983360;8438166356319 -4\
    8 22518124915982912;59021058795537 -51 22518124915982856;9948249528425 -49 225181249159828\
    49;-4711675905277 -50 22518124915982848;25250677972115 -51 22518124915982464;802957974448\
    1 -49 22518124915982408;-30165962513455 -51 22518124915982401;215371716400635 -51 22518124\
    915982400;68367974853917 -51 22518124915982352;-19862275136635 -49 22518124915982345;-1685\
    10528257987 -50 22518124915982344;115588813741 -43 22518124915982338;-55450222337097 -50 2\
    2518124915982337;27750914364515 -51 22518124913889792;2543339254347 -49 22518124913886208;\
    42786977193819 -51 22518124913885760;-3036848979363 -51 22518124913885697;-17290922000069 \
    -52 22518124913885696;-5278891479573 -49 22518124913885312;-7627465980009 -50 225181249138\
    85249;-74776167960169 -50 22518124913885248;2245379264483 -50 22518124911796224;-280559090\
    5265 -49 22518124911792640;75330196735863 -51 22518124911792192;-3091787962411 -51 2251812\
    4911792136;-110107958139 -45 22518124911792129;26116892431969 -47 22518124911792128;655661\
    9436619 -51 22518124911789056;41318794382899 -50 22518124911788608;2556852600403 -51 22518\
    124911788552;-731371598209 -46 22518124911788545;-19840895267145 -49 22518124911788544;106\
    338486806919 -51 22518124911788160;-4849664948577 -51 22518124911788104;274822412207 -51 2\
    2518124911788097;-2933202042855 -49 22518124911788096;-40924965853059 -51 2251812491178804\
    8;-4824872698117 -47 22518124911788041;80346012039195 -48 22518124911788040;-2448612196982\
    7 -51 22518124911788034;-79379710352427 -51 22518124911788033;4307337011341 -50 2251812490\
    7601920;-8876619614105 -50 22518124907598336;-4386970921371 -50 22518124907597888;25238537\
    904443 -51 22518124907597832;82381548752647 -52 22518124907597824;-5729122626947 -51 22518\
    124907594752;-22710572799879 -50 22518124907594304;-17292190545957 -51 22518124907594241;3\
    2862903958219 -52 22518124907594240;-20427707062991 -50 22518124907593856;15302302151153 -\
    51 22518124907593800;9773817244913 -51 22518124907593793;1031017287121 -49 225181249075937\
    92;1660317369081 -48 22518124844687360;-7161487839389 -49 22518124844683776;-3828970505855\
    1 -51 22518124844683328;-11004530040835 -51 22518124844683272;189977636509 -50 22518124844\
    683265;77876598182197 -51 22518124844683264;14851858459 -50 22518124844680192;-48240900380\
    59 -51 22518124844679744;9572669436713 -49 22518124844679688;-5071342970493 -50 2251812484\
    4679681;-226426212672255 -52 22518124844679680;-17436731566573 -50 22518124844679296;-4183\
    531369247 -51 22518124844679240;-16021305759599 -50 22518124844679233;-285589484286383 -5\
    2 22518124844679232;34265186147755 -51 22518124844679184;-45302751328329 -51 2251812484467\
    9177;3095313539883 -51 22518124844679176;8741351956347 -50 22518124844679170;-100140359823\
    325 -51 22518124844679169;30572943254699 -51 22518124840493056;-73817586988081 -51 2251812\
    4840489472;17521706467211 -48 22518124840489024;6218012023615 -51 22518124840488968;-37715\
    42865539 -51 22518124840488961;-344815698829233 -52 22518124840488960;10434450883251 -51 2\
    2518124840485888;-1629805662991 -48 22518124840485440;33259599165589 -51 22518124840485384\
    \x3b-33677838541791 -51 22518124840485377;43663062324299 -50 22518124840485376;68224340810\
    547 -51 22518124840484992;12930582479995 -51 22518124840484936;-7094804484861 -49 22518124\
    840484929;293742123462405 -52 22518124840484928;2668556785587 -50 22518124840484880;-58671\
    97095417 -50 22518124840484873;-6746361334997 -47 22518124840484872;-1167318214459 -49 225\
    18124840484866;24326103518389 -51 22518124840484865;56545894211087 -51 22518124838392320;1\
    743322167819 -47 22518124838388736;-33664144141497 -51 22518124838388288;-7045447189363 -5\
    1 22518124838388232;-13259249481335 -49 22518124838388225;-497205480435 -45 22518124838388\
    224;2436048838513 -51 22518124838387840;866320502463 -49 22518124838387777;4103852940263 -\
    52 22518124838387776;-2129355294111 -49 22518124838387721;13877136451385 -51 2251812483838\
    7714;-499640186503 -46 22518124838387713;208843249227911 -50 22518122902721024;-8949075071\
    1813 -51 22518122902717440;84534046205139 -51 22518122902716992;-704806598143399 -51 22518\
    122902716936;146940731965187 -50 22518122902716929;5592361479521185 -51 22518122902716928;\
    -29671823476323 -51 22518122902716544;32031613312985 -48 22518122902716481;-4921033521037\
    5 -49 22518122902716480;140161090664681 -51 22518122902716425;211692457202277 -49 22518122\
    902716418;3126258449885679 -51 22518122902716417;1196684778396209 -51 22518122902716416;85\
    2646704713233 -52 22518122898530304;-16226514817451 -51 22518122898526720;98249518077465 -\
    51 22518122898526272;10016227156269 -51 22518122898526216;17772305710439 -50 2251812289852\
    6209;629074598250119 -51 22518122898526208;16470692651071 -47 22518122898523136;-574756493\
    69653 -49 22518122898522688;4573212329045 -48 22518122898522632;43580751608303 -51 2251812\
    2898522625;-284830744134355 -51 22518122898522624;136135915166207 -51 22518122898522240;-9\
    059596344161 -49 22518122898522184;-58955587842815 -50 22518122898522177;7329877269329 -4\
    8 22518122898522176;620737062744635 -52 22518122898522128;-9977634788475 -49 2251812289852\
    2121;-3811531372315 -49 22518122898522120;91280196407073 -49 22518122898522114;24765120049\
    4761 -50 22518122898522113;1106468460885845 -50 22518122898522112;194720220030343 -51 2251\
    8122768506880;-85157328140031 -49 22518122768503296;-4266446693309 -50 22518122768502848;-\
    19414307950491 -51 22518122768502792;-254194063428925 -49 22518122768502785;12316364093238\
    03 -51 22518122768502784;-19123894052705 -51 22518122768499712;30609062710581 -51 22518122\
    768499264;-40320528242409 -48 22518122768499208;28613644429393 -51 22518122768499201;-1660\
    000847075905 -51 22518122768499200;80625593255007 -50 22518122768498816;-194745564473021 -\
    51 22518122768498760;-27905063632817 -50 22518122768498753;-243017485929513 -51 2251812276\
    8498752;283538849583211 -51 22518122768498704;150359162055697 -51 22518122768498697;-55036\
    4628485579 -51 22518122768498696;203917222781859 -51 22518122768498690;-206846904585305 -5\
    0 22518122768498689;-1050220031133759 -51 22518122768498688;-73766020938409 -51 2251812276\
    6406144;41999866083999 -50 22518122766402560;282254100230553 -51 22518122766402112;-293700\
    684484487 -51 22518122766402056;-5707870310835 -47 22518122766402049;-45399799894225 -50 2\
    2518122766402048;135368553196413 -51 22518122766401664;-31808826886091 -50 225181227664016\
    01;70396084639641 -51 22518122766401600;994490595377 -48 22518122766401545;11332344186769\
    7 -51 22518122766401538;-27480449490563 -47 22518122766401537;321246477059855 -51 22518122\
    766401536;-212003085825931 -50 22518122764312576;-42795263696157 -51 22518122764308992;-36\
    767972072561 -50 22518122764308544;69204219679807 -51 22518122764308488;-48319041906267 -4\
    7 22518122764308481;-1157361197295113 -50 22518122764308480;147879245171517 -51 2251812276\
    4305408;11154069801163 -47 22518122764304960;-515431858331923 -51 22518122764304904;-39474\
    801849481 -50 22518122764304897;288447577262447 -49 22518122764304896;110008864482581 -51 \
    22518122764304512;-114366117969361 -51 22518122764304456;-172265585701439 -51 225181227643\
    04449;-251985851260057 -50 22518122764304448;-1096209062223 -47 22518122764304400;13734741\
    3543381 -51 22518122764304393;-673938267947077 -50 22518122764304392;140369574684191 -51 2\
    2518122764304386;-344176589067933 -50 22518122764304385;-102603693614749 -47 2251812276430\
    4384;256365254407289 -51 22518122760118272;-77366485915633 -51 22518122760114688;302816336\
    785563 -51 22518122760114240;-288939179195379 -51 22518122760114184;-295175031166659 -51 2\
    2518122760114177;1044052553239113 -51 22518122760114176;33360317120855 -49 225181227601111\
    04;419914797321 -42 22518122760110656;-95961153076621 -51 22518122760110600;-2377777508760\
    1 -51 22518122760110593;-147440088980025 -51 22518122760110592;516676037478579 -52 2251812\
    2760110208;-67514927772427 -51 22518122760110152;-347329066827 -45 22518122760110145;10706\
    6777386671 -49 22518122760110144;318836350816593 -52 22518122760110096;5254560718589 -49 2\
    2518122760110089;-42621274380973 -48 22518122760110088;115063226395159 -51 225181227601100\
    82;-131975715034545 -50 22518122760110081;1843835558387669 -52 22518122760110080;774269177\
    07229 -52 22518064985673792;28982407688985 -51 22518064985670208;1940025909627 -51 2251806\
    4985669760;-8050614156093 -51 22518064985669697;16559281674935 -51 22518064985669696;84899\
    16678659 -51 22518064851456064;33121304814485 -51 22518064851452480;10974769528167 -50 225\
    18064851452032;141464183517 -46 22518064851451976;845199603395 -49 22518064851451969;80193\
    824162527 -51 22518064851451968;228540328693063 -52 22518064851451912;-69909392137531 -51 \
    22518064851451905;7665880140145 -49 22518064849358912;6379307722859 -51 22518064849355328;\
    -15430792406757 -49 22518064849354880;-7320056063901 -50 22518064849354817;-22068799785290\
    5 -52 22518064849354816;905387060673 -47 22518064849354753;5433012072027 -51 2251806484726\
    1760;-2355835789033 -50 22518064847258176;-685910059229 -50 22518064847257728;611457345960\
    3 -51 22518064847257672;2420900608145 -52 22518064847257664;-29849120661409 -52 2251806484\
    7257608;-23139245521761 -51 22518064717238784;17800887564557 -50 22518064717238336;2436015\
    1072967 -51 22518064717235200;38102630270461 -51 22518064717234752;-1507192106341 -48 2251\
    8064717234689;790045566483 -45 22518064717234688;819222885385 -47 22518064717234304;-27283\
    508296995 -51 22518064717234241;-97415122248251 -51 22518064717234240;7718571763365 -49 22\
    518064717234177;2250637061933 -48 22518064713044480;1071526841463 -47 22518064713044032;12\
    120802006693 -51 22518064713040896;19770715213035 -50 22518064713040448;-16153264984249 -5\
    1 22518064713040392;259977015385 -49 22518064713040385;-7235836491191 -49 2251806471304038\
    4;13082891003353 -51 22518064713040000;-14455634433823 -51 22518064713039944;-45095304726\
    3 -51 22518064713039937;-113021136639435 -52 22518064713039936;-136509262881983 -52 225180\
    64713039880;2872928866071 -47 22518064713039873;-32854528458253 -51 22518064710946880;3840\
    2351199723 -50 22518064710943296;505615944855 -45 22518064710942848;-1360759900519 -51 225\
    18064710942785;143056598727549 -51 22518064710942784;73599608015637 -52 22518064710942721;\
    37224922216395 -50 22518064708850176;79823890630201 -52 22518064708849728;387992487875 -4\
    6 22518064708846592;19836119668567 -52 22518064708846144;-5560227504001 -51 22518064708846\
    081;14372815688349 -52 22518064708846080;6173793625069 -51 22518064708845696;-118810058709\
    59 -50 22518064708845633;-1484575643559 -50 22518064708845632;-5947909873113 -52 225180647\
    08845569;-11982681958887 -50 22518060690706496;-60653985205613 -51 22518060690706433;23641\
    7876763277 -52 22518060690706432;5919124736931 -47 22518060690702912;-84585800809519 -51 2\
    2518060690702849;33701496929403 -51 22518060690702464;-117483372816747 -51 225180606907024\
    01;492819187034891 -51 22518060690702400;-127494835574721 -50 22518060690702338;-781726305\
    64819 -49 22518060690702337;105145630455717 -51 22518060556488768;231620114611601 -51 2251\
    8060556488712;29958303716809 -49 22518060556488705;396094211583625 -51 22518060556488704;3\
    1675771747669 -49 22518060556485184;12803932467165 -51 22518060556485128;43613925235757 -5\
    1 22518060556485121;27926576035701 -52 22518060556485120;-1375892974835 -46 22518060556484\
    736;-114634044543445 -51 22518060556484680;-310789348801555 -51 22518060556484673;-1485996\
    82787067 -49 22518060556484672;105465052882439 -49 22518060556484624;556442429220645 -50 2\
    2518060556484616;208354195392967 -51 22518060556484610;240305125753325 -51 225180605564846\
    09;127907187345739 -51 22518060554391616;-50796207719079 -51 22518060554391553;61143593049\
    6251 -51 22518060554391552;4925951870369 -51 22518060554388032;-3949909562101 -49 22518060\
    554387969;-27300945948151 -50 22518060554387968;-81900200196781 -50 22518060554387584;-203\
    27793922749 -51 22518060554387521;2207306417067473 -52 22518060554387520;-58805995520031 -\
    50 22518060554387458;-182673959435209 -49 22518060554387457;-41776704112207 -51 2251806055\
    2294464;-104079618717265 -50 22518060552294408;17147185698267 -51 22518060552290880;-53168\
    356966451 -51 22518060552290824;22681530410175 -50 22518060552290816;9106096301357 -51 225\
    18060552290432;20136670183933 -51 22518060552290376;-5461700074433 -47 22518060552290368;-\
    333039059799643 -51 22518060552290320;-2007490569079739 -52 22518060552290312;-25327529898\
    187 -50 22518060422271040;-8267029911791 -51 22518060422270977;-214343879440173 -51 225180\
    60422270976;-58071056755725 -50 22518060422267456;22062456078503 -49 22518060422267393;502\
    696592376775 -52 22518060422267392;-9124032861751 -51 22518060422267008;-2595023500575 -4\
    8 22518060422266945;-185906989194933 -50 22518060422266944;-22967766453691 -49 22518060422\
    266882;406237527515907 -51 22518060422266881;76191309454431 -51 22518060418076736;79330922\
    5811 -46 22518060418076680;42527383737841 -51 22518060418076673;-521506844548695 -51 22518\
    060418076672;30028303025285 -51 22518060418073152;-50978131217653 -50 22518060418073096;-3\
    2487521125337 -50 22518060418073089;278683168843259 -52 22518060418073088;83380741677493 -\
    51 22518060418072704;-28442165138667 -50 22518060418072648;-43329029414823 -51 22518060418\
    072641;-439058282239097 -51 22518060418072640;-10104089427099 -47 22518060418072592;115059\
    5509659683 -52 22518060418072584;-47097580869679 -51 22518060418072578;105872550638627 -5\
    0 22518060418072577;-117673383273533 -51 22518060413882432;-25328606662223 -51 22518060413\
    882369;37439591528327 -49 22518060413882368;-90820465567171 -51 22518060413878848;-1860145\
    657415 -50 22518060413878785;-234788474585295 -52 22518060413878784;-738673576523 -46 2251\
    8060413878400;21925888297287 -51 22518060413878337;-38087353704109 -49 22518060413878336;-\
    21571161780051 -50 22518060413878274;-242083010139689 -51 22518060413878273;-3565265451740\
    3 -52 22518030351204416;55207684955975 -52 22518030351204353;-8827711594565 -50 1801453381\
    1437641;13492691862973 -51 18014533811437634;-70686980058431 -51 18014533811437633;-909030\
    6198417 -50 18014533811437578;-149152118167027 -50 18014533811437577;-82978142100181 -51 1\
    8014533803049992;-614245647763 -48 18014533803049985;-118798554714821 -50 1801453380304954\
    4;-9725077251903 -49 18014533803049488;20735134658167 -48 18014533803049481;-2607634139674\
    5 -48 18014533803049480;20987066597939 -51 18014533803049474;-22367921912607 -50 180145338\
    03049473;-1260658871483 -50 18014533803049040;-10415212965457 -51 18014533803049032;250845\
    0449595 -46 18014533803048977;26602765818899 -51 18014533803048970;44152062636921 -49 1801\
    4533803048969;3172935506003 -49 18014533800952448;36541963197189 -51 18014533800952385;191\
    506123897753 -50 18014533800952384;-4984184925187 -50 18014533800951937;-8839213844719 -5\
    1 18014533800951874;28923296535959 -50 18014533800951873;-2455506308709 -51 18014465156973\
    184;-28576964353877 -50 18014465156973121;5178392736511 -50 18014465156973120;-21547023174\
    15 -50 18014465156972680;-5574465878247 -51 18014465156972673;-755737301529 -47 1801446515\
    6972624;-128122871794305 -52 18014465156972616;-1413597747143 -49 18014465156972610;-30513\
    2366652517 -51 18014465156972609;47493110739431 -51 18014465156972553;-27594514236675 -48 \
    18014465156972546;347480919631 -49 18014465156972545;19677319940301 -51 18014465154876032;\
    -53365313474781 -50 18014465154875976;-20198350692841 -51 18014465154875968;-3150094640015\
    9 -51 18014465154875528;-37894595909295 -51 18014465154875472;-10922189816919 -47 18014465\
    154875464;6271330698367 -52 18014465154875457;-8982491647877 -49 18014465154875408;5357181\
    088661 -47 18014465154875401;36640606859771 -52 18014465154875400"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "18427607472273 -51 18014\
    465154875394;-420135877622081 -52 18014465154875393;613147383289 -51 18014465152779328;-10\
    97183119613 -48 18014465152779265;661486445601 -47 18014465152778880;36841784058629 -50 18\
    014465152778817;34194127114953 -51 18014465152778816;773119541369 -51 18014465152778754;11\
    4290661240363 -52 18014465152778753;16864270127439 -51 18014465152778369;22872671216449 -5\
    1 18014465152778306;68171961418115 -51 18014465152778305;-228412571275 -49 180144651527782\
    49;71450775450731 -51 18014465152778242;-35542177875581 -52 18014465152778241;198665514129\
    81 -51 18014465150682176;10438548533727 -51 18014465150682120;3671068514591 -51 1801446515\
    0681728;49761867868829 -51 18014465150681672;5686053388801 -49 18014465150681664;-10059704\
    71685 -50 18014465150681616;667294969120621 -52 18014465150681608;9848774986915 -51 180144\
    65150681601;18197533352213 -51 18014465150681224;701803115171 -49 18014465150681168;540032\
    9634703 -49 18014465150681160;-1307360962875 -47 18014465150681104;-41407818440965 -51 180\
    14465150681097;-171769274827 -48 18014465150681096;4428913704747 -50 18014465150681090;226\
    363042855799 -52 18014465150681089;-90316299709549 -51 18014465083573312;-16450688767039 -\
    51 18014465083573256;752381362827 -50 18014465083573249;-21976426808645 -50 18014465083572\
    864;-180234961055709 -51 18014465083572808;6333855242065 -48 18014465083572801;-6470369740\
    6573 -49 18014465083572800;-8355410962451 -50 18014465083572752;-303277189228567 -52 18014\
    465083572744;1364544127793 -50 18014465083572738;10271826327735 -49 18014465083572737;-142\
    7156436051 -48 18014465083572360;15609405987843 -51 18014465083572353;5798115007443 -50 18\
    014465083572304;-15268676406653 -50 18014465083572296;203736324939 -46 18014465083572290;9\
    4513143317263 -51 18014465083572289;44174470446883 -51 18014465083572240;4237540077957 -5\
    0 18014465083572233;-41103053681849 -52 18014465083572232;-38116184092305 -51 180144650835\
    72226;779319715199 -47 18014465083572225;-12936793343255 -51 18014465081475712;47234696629\
    259 -51 18014465081475649"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0118.rows.drop 4500).take 286) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0118Slice008.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0118Slice009.rows).drop 404).take 286 := by
  have h := PrefixCheckMain.two 404 286 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice008.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0118Slice009.prefixPageLength (by decide)
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 16488).take 341) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119Slice032.rows).drop 104).take 341 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.one 104 341 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice032.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice033.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 627
    (certificateNumeral% "365812759433423519253348709652103565071017592880856267251229197071873\
    5256621018901032355372552173411340032215956692747670575759266586860042043646910029928138\
    4137298731342100404917171417394152088694563670288418605286683374161442442517632048911688\
    30937971614862232932907144014072671777413720456651339005952")
    ((EN.Certificate.ReplayResidualRows.Merge03Part0118.rows.drop 4500).take 286)
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 16488).take 341) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge04Part0059Slice037
end

section
namespace EN.Certificate.ReplayResidualRows.Merge04Part0059Slice038



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "40155985023301 -48 18014465081475648;\
    -1327628996869 -50 18014465081475201;1962531057495 -48 18014465081475138;31058129505423 -5\
    1 18014465081475137;-477609952801 -48 18014463009488968;-57916670561927 -50 18014463009488\
    961;108682448086401 -51 18014463009488905;-180295684747455 -50 18014463009488898;139920630\
    687619 -52 18014463009488897;-85688046164509 -51 18014463005295616;40969642430183 -49 1801\
    4463005295168;-29501120966449 -51 18014463005295105;1199796990297 -46 18014463005295104;52\
    967771807153 -51 18014463005294720;-43479914215895 -52 18014463005294657;-819444410813361 \
    -52 18014463005294656;-62078523859365 -51 18014463005294601;46669898709431 -50 18014463005\
    294594;32205927523681 -52 18014463005294593;84712647363535 -52 18014463003197960;138429809\
    07749 -52 18014463003197512;23683347253493 -49 18014463003197456;-25409056882449 -51 18014\
    463003197449;-46897839547333 -51 18014463003197448;-18308122167869 -51 18014463003197442;1\
    1104911409641 -48 18014463003197441;3698007611753 -52 18014430929355784;5235092384957 -51 \
    18014430929355336;1693533607815 -47 18014430929355280;-3658234450815 -51 18014430929355273\
    \x3b-8739119646351 -52 18014430929355272;402833907401039 -52 18014430929354832;15727748838\
    707 -51 18014430929354825;42310647636473 -49 18014430929354824;57858862227321 -51 18014430\
    929354776;14874124743695 -51 18014430929354769;86954549918465 -51 18014430929354768;304018\
    92439845 -51 18014430929354762;179067717577077 -52 18014430929354761;89790736610343 -50 18\
    014430929354760;224642833321 -50 18014430862246920;20691718186643 -51 18014430862246472;-2\
    7192443338493 -51 18014430862246416;-263821062641 -47 18014430862246409;146637029006169 -5\
    2 18014430862246408;-221112656223275 -52 18014430862246401;2269795153593 -49 1801443086224\
    5968;-26072766277283 -50 18014430862245961;-1151204941190733 -52 18014430862245960;-182719\
    54753651 -49 18014430862245912;-88339879700221 -51 18014430862245905;-1104677835541883 -5\
    2 18014430862245904;-15453180230221 -50 18014430862245898;12934996588989 -51 1801443086224\
    5897;-367252591863595 -51 18014430862245896;-317274892492993 -51 18014430862245890;2601100\
    51635853 -52 18014430862245889;6132507740947 -50 18014430860149768;-4055881771349 -49 1801\
    4430860149320;-1162568673457 -51 18014430860149264;17097687634699 -51 18014430860149257;26\
    483172353563 -50 18014430860149256;44403602775703 -52 18014430860149249;74648155802873 -5\
    1 18014430860148816;-1211807128533 -47 18014430860148809;-139506421057939 -51 180144308601\
    48808;21944846338851 -49 18014430860148760;52281189991257 -51 18014430860148753;4048928206\
    09661 -52 18014430860148752;73307049200775 -52 18014430860148746;128508352962255 -51 18014\
    430860148745;619570444685373 -52 18014430860148744;6846095214413 -49 18014430860148738;-14\
    600379693261 -51 18014430860148737;-55777158215631 -51 18014430728029248;10350414283503 -5\
    1 18014430728029192;-5153202903427 -48 18014430728028800;5957110663421 -48 180144307280287\
    44;-599282787237 -47 18014430728028737;-12152048925015 -46 18014430728028736;4462830658697\
    1 -51 18014430728028688;5984658447631 -50 18014430728028681;194243161423579 -51 1801443072\
    8028680;-13498431550229 -51 18014430728028673;34733765125247 -51 18014430728028352;4959604\
    2933513 -51 18014430728028296;-43304890505417 -51 18014430728028289;-252451703424095 -52 1\
    8014430728028288;5024373059727 -49 18014430728028240;-14361194830333 -49 18014430728028233\
    \x3b203837922870517 -50 18014430728028232;-24631613116357 -51 18014430728028226;1823607451\
    50977 -52 18014430728028225;-53777049989951 -50 18014430728028224;51093765827 -42 18014430\
    728028184;-12767096794923 -50 18014430728028177;44942878286157 -51 18014430728028176;-2715\
    575678365 -50 18014430728028170;63289904596969 -52 18014430728028169;-8144008191561 -51 18\
    014430728028168;47890065540341 -51 18014430728028162;-636931779002237 -52 1801443072802816\
    1;2519104398801 -50 18014430725932096;9686369116195 -50 18014430725932040;-9351202885973 -\
    50 18014430725931648;17039946825381 -49 18014430725931592;6064089466711 -51 18014430725931\
    585;-82658107116027 -51 18014430725931584;-41722253615199 -51 18014430725931536;6828562949\
    87 -50 18014430725931529;-238813555512175 -52 18014430725931528;64417985832979 -51 1801443\
    0725931521;-9202379845359 -50 18014430725931200;1737526005271 -47 18014430725931144;240085\
    20530343 -51 18014430725931137;-36245774662179 -49 18014430725931136;38637226420877 -51 18\
    014430725931088;-70972153602595 -51 18014430725931081;296337361491343 -52 1801443072593108\
    0;11946691584861 -50 18014430725931074;276740259728569 -52 18014430725931073;-641429637689\
    57 -52 18014430725931072;4003076564237 -50 18014430725931032;6576511195803 -51 18014430725\
    931025;-82745987628099 -51 18014430725931024;2919917904149 -51 18014430725931018;-12780117\
    9093981 -52 18014430725931017;-371653429043649 -52 18014430725931016;82091486978935 -50 18\
    014430725931010;-36715180578375 -51 18014430725931009;-36390323230201 -50 1801443072383488\
    8;-83278368347431 -49 18014430723834440;18409330998657 -51 18014430723834384;-36131492236\
    7 -47 18014430723834377;-477124731046973 -51 18014430723834376;5426889314557 -51 180144307\
    23834369;-60184732858849 -51 18014430723833936;-1407026939351 -49 18014430723833929;-74189\
    2486845177 -52 18014430723833928;16270738937911 -51 18014430723833880;801643370797 -49 180\
    14430723833873;81462507347519 -50 18014430723833872;9528709625583 -51 18014430723833866;-5\
    0584848736443 -50 18014430723833865;-250992016221681 -52 18014430723833864;-1447800793175\
    3 -50 18014430723833858;207798735071377 -52 18014430723833857;34426618995361 -51 180144307\
    21737792;43554468561541 -51 18014430721737736;-4303932005355 -50 18014430721737344;5457656\
    9848631 -50 18014430721737288;4369992366005 -50 18014430721737281;1014707164017463 -52 180\
    14430721737280;1201825115441 -51 18014430721737232;1880164047903 -49 18014430721737225;148\
    433973950225 -51 18014430721737224;794124129677 -48 18014430721737217;7286588679587 -49 18\
    014430721736896;2063777238469 -49 18014430721736840;-20677975498489 -51 18014430721736833;\
    -39588649835103 -51 18014430721736832;14112943144075 -49 18014430721736784;839468724535 -4\
    9 18014430721736777;162265034487637 -52 18014430721736776;47926221069437 -52 1801443072173\
    6770;-296156443523 -51 18014430721736769;216228850978739 -52 18014430721736768;40120801274\
    085 -52 18014430721736728;-260224777631 -49 18014430721736721;30492423233395 -51 180144307\
    21736720;32128757598377 -52 18014430721736714;-2040483117933 -51 18014430721736713;8913106\
    2719669 -51 18014430721736712;5346953193419 -51 18014430721736706;62767114352899 -52 18014\
    430721736705;-4121945099787 -47 18014426567279169;-42402579419613 -51 18014426567279168;68\
    930249417 -49 18014426567278728;-96555311431629 -51 18014426567278721;3906849816819 -51 18\
    014426567278720;-104471585158007 -51 18014426567278672;-201444708693869 -51 18014426567278\
    665;-258905019346065 -49 18014426567278664;-171879175198073 -51 18014426567278658;-3009999\
    57223589 -51 18014426567278657;-1466017348753667 -52 18014426567278656;-23758894413609 -5\
    1 18014426567278602;5188497709557 -49 18014426567278601;-21180140711977 -51 18014426567278\
    595;-655792369013893 -49 18014426567278594;-1787609133418125 -52 18014426567278593;1984407\
    05863219 -52 18014426565182472;277063363873485 -52 18014426565182465;378063808727 -45 1801\
    4426565182024;98884925322341 -51 18014426565182017;-31566469309401 -52 18014426565182016;-\
    12017578397487 -50 18014426565181968;13993808198287 -50 18014426565181961;130062510739927 \
    -49 18014426565181960;196710731612163 -50 18014426565181954;333611976927863 -51 1801442656\
    5181953;83512324084407 -52 18014426565181576;117837945775195 -52 18014426565181569;3208762\
    8953499 -51 18014426565181568;57392778360625 -50 18014426565181520;15176020150485 -51 1801\
    4426565181513;28346558017171 -51 18014426565181512;250981779815507 -51 18014426565181506;2\
    8310435252459 -49 18014426565181505;-38402786943801 -48 18014426565181504;202328394789939 \
    -51 18014426565181464;125186740863753 -52 18014426565181457;-36545291983023 -49 1801442656\
    5181456;565711863561289 -52 18014426565181450;-120909017328693 -50 18014426565181449;84371\
    3192239127 -50 18014426565181448;871197193755385 -52 18014426565181443;746213579957379 -5\
    1 18014426565181442;1758238626421583 -52 18014426565181441;-105349007214613 -51 1801442643\
    0964744;16474459728763 -49 18014426430964737;-223240506204781 -50 18014426430964736;-13019\
    5191008123 -51 18014426430964296;90320769094621 -51 18014426430964289;-390354736657857 -5\
    2 18014426430964288;-16258656180483 -51 18014426430964240;70259355918399 -50 1801442643096\
    4233;-52387069902793 -48 18014426430964232;206164510958753 -51 18014426430964226;157419981\
    92687 -50 18014426430964225;214907979921717 -51 18014426430964224;-9898074321723 -50 18014\
    426430963848;73021245373199 -51 18014426430963841;-199094230740111 -51 18014426430963840;-\
    18861437420331 -51 18014426430963792;-41247783678799 -51 18014426430963785;-14192763985378\
    7 -50 18014426430963784;41640142746151 -49 18014426430963778;113884916380463 -51 180144264\
    30963777;861143631007907 -52 18014426430963776;-41447482563947 -51 18014426430963736;-1414\
    8897440193 -51 18014426430963729;19474559952765 -48 18014426430963728;-6991598978823 -50 1\
    8014426430963722;305850638181873 -51 18014426430963721;-3837699919300879 -52 1801442643096\
    3720;92263379567409 -51 18014426430963715;561856500762211 -51 18014426430963714;-481270957\
    300757 -52 18014426430963713;62420307609263 -51 18014426426769985;13591219055363 -48 18014\
    426426769984;8293397854393 -48 18014426426769544;35596584790909 -50 18014426426769537;1484\
    89817338215 -50 18014426426769536;17402985251425 -50 18014426426769488;-4979757137359 -50 \
    18014426426769481;549861690418403 -52 18014426426769480;10928620749703 -50 180144264267694\
    74;144406309143059 -51 18014426426769473;-17075459787107 -48 18014426426769472;79329085399\
    497 -52 18014426426769418;-81097402663001 -51 18014426426769417;83907143467293 -52 1801442\
    6426769411;94201185087867 -51 18014426426769410;1457448984082593 -52 18014426426769409;913\
    58317930689 -52 18014413543965192;2505314258143 -51 18014413543965185;48280436650383 -51 1\
    8014413543964744;47962242606357 -50 18014413543964688;-27699322346015 -50 1801441354396468\
    1;-268293494552121 -52 18014413543964680;-2191800800675 -51 18014413543964674;959900937339\
    31 -52 18014413543964673;-28514200622161 -49 18014413541867648;72007997177075 -52 18014413\
    541867585;6837928677543 -49 18014413541867584;-16768848515705 -51 18014413541867522;-28950\
    469833121 -51 18014413541867521;-5685360906861 -51 13510813916594369;55568569685829 -51 13\
    510813916594313;-18377655233493 -51 13510813916594306;-355155240926323 -51 135108139165943\
    05;27176408206501 -51 13510813916594250;-672335576551241 -51 13510813916594249;15569021762\
    557 -51 13510813916594243;-46582446729263 -50 13510813916594242;-225706370233135 -49 13510\
    813916594241;9134407563525 -51 13510813916594194;8452108411437 -50 13510813916594187;86731\
    635436297 -51 13510813916594186;-914210034219 -50 13510813916594185;3782015361257 -50 1351\
    0813914497168;60183699266425 -52 13510813914497112;80916142452799 -50 13510813914497105;22\
    5771437543 -44 13510813914497104;118066130532359 -52 13510813914497098;416154475311413 -5\
    1 13510813914497097;684256019431247 -51 13510813914497096;6121844533553 -48 13510813914497\
    049;-5542152978749 -51 13510813914497042;23942045057225 -51 13510813914497041;401806695663\
    99 -51 13510813914497035;38528764767983 -50 13510813914497034;754129072213377 -52 13510813\
    914497033;-181843960450821 -52 13510805326659657;-2566246596367 -49 13510805326659650;4147\
    2241518023 -51 13510805326659649;-5111299684831 -46 13510805326659594;-2181275380097 -49 1\
    3510805326659593;-2527339575451 -46 13510805326659587;636187159419459 -52 1351080532665958\
    6;-53747349481349 -50 13510805326659585;300585860127637 -52 13510805324562512;-17942697393\
    37 -50 13510805324562505;-14852525347359 -51 13510805324562504;-5555108602533 -51 13510805\
    324562498;23742334936961 -52 13510805324562497;105521960798523 -50 13510805324562456;30138\
    100380525 -51 13510805324562449;-333571853387815 -52 13510805324562448;20321362899211 -51 \
    13510805324562442;-215404715402911 -52 13510805324562441;55273622367729 -52 13510805324562\
    440;49871188554237 -51 13510805324562435;-72896412219039 -52 13510805324562434;92297719390\
    021 -50 13510805324562433"
theorem prefixPageLength : rows.length = 326 := by decide +kernel

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0118.rows.drop 4786).take 193) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0118Slice009.rows).drop 178).take 193 := by
  have h := PrefixCheckMain.one 178 193 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0118Slice009.prefixPageLength (by decide)
  exact PrefixCheckMain.finish h


private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 16829).take 161) =
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119Slice032.rows ++
        EN.Certificate.ReplayResidualRows.Merge03Part0119Slice033.rows).drop 445).take 161 := by
  have h := PrefixCheckMain.two 445 161 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge03Part0119Slice032.prefixPageLength
      EN.Certificate.ReplayResidualRows.Merge03Part0119Slice033.prefixPageLength (by decide)
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 354
    (certificateNumeral% "354091995211177987168841620586200913187341641229086054697104000124426\
    7820696036211677644994333764772561992613283453777401004322639046196863968279375817228254\
    21839823298693845575794773")
    ((EN.Certificate.ReplayResidualRows.Merge03Part0118.rows.drop 4786).take 193)
      ((EN.Certificate.ReplayResidualRows.Merge03Part0119.rows.drop 16829).take 161) = rows
      := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge04Part0059Slice038
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0240



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge01Part0480.source ++
    EN.Certificate.ReplayResidualRows.Merge01Part0481.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (88, 506,
    (certificateNumeral% "292042822384521851209505901358754119822484207232583735503567156751116\
    3122078638375741912914609797012504059185908258574343255572544432233155126640479199713588\
    0584734531299973150157419170586590838215654362150918924614699004252526936249582128958120\
    634728733678991200375557143674921278378981753125401637393093973")
    ), (451, 403,
    (certificateNumeral% "328649616430607788822551888810325013645871614785575587648025073806967\
    7264180890552795593518578036913456605872960372061023328951055451762608761399694309743199\
    9629379591928093115197134535703535502976338095689799572134905743697503166282827879176794\
    1257311470314637980012245503374615254767977")
    ), (389, 295,
    (certificateNumeral% "702911799805585668471426781198161185378917207469998657998359700315568\
    9688293401384645134454028425112654267170982149411321791500212738376256069245327995612366\
    2187983549242528194899559724917550645603170953614586892490440177081585193078880183763505\
    23926058861044202240940970720526963907846205743031447231504405")
    ), (436, 192,
    (certificateNumeral% "344898047525766929737792446206707164009947616571139622381902822611313\
    7945725893461524564907473048321570309703255386800831259814641921386428262577999744178022\
    6796823340177127099883942747537006226331593757139006711622159490988328595186251677444950\
    07532349954681098304952422347657256")
    ), (331, 222,
    (certificateNumeral% "181407852621187440942650037387602312804539321397500916150253497853702\
    0095974630060135693317332650258615332343623399769575541918693967841668120269733199504028\
    5238339707278572168686723039102200393897190938867740506167961125331148913920942148003772\
    90316319833038969628924490989319319352757987505077657551241216")
    ), (253, 451,
    (certificateNumeral% "297283778973200562623506288762951194820142225007866327655455500959867\
    9952568800005370075292181870766074159606235128550282170518711109536455345906394677212636\
    1880513029680400303367993422565006287100776977176534556033217522809927744585651926641092\
    069572178302100208449109097379035485257307361437786623857562981")
    ), (321, 362,
    (certificateNumeral% "140864453782433632058941252337819194079773448104356995031705023976960\
    2950822038796123913971394354858472751260981012430904266143046740617087485939387856242053\
    7819282419042377790305008482691294530783781107457959701468537319689840929128614723526093\
    877614740028136367339052817045")
    ), (128, 477,
    (certificateNumeral% "105054717554290356910137805898383617003644287727201141463859055794581\
    9763855451850233765581505178563830387276473296960831728978509218415355848235487214097053\
    7336106168679131866752607864628132038154366151756643835877949994884191957618113870951047\
    8863963344358067951038163415121327259052414227626241986099762517")
    ), (304, 242,
    (certificateNumeral% "102418366986847353469487134195545687310428344726168793572229750585933\
    2777447630297459113104169445919195026083231691472386917116405540855892710403158165557102\
    3600775830336416286921475645690669058152305427695702159284914448260988937322234255193099\
    7683148141280972390243598600372182260036258367075662971884886")
    ), (194, 432,
    (certificateNumeral% "108388384614775358412708699847916861409502428556802131116530444893809\
    7102040307968394490954396960090666612060029391246733140734093537383891084277436407071108\
    7966409770248586966859785274430506947312320805145275767284876609584739876732384202533946\
    4108921004091778099390187527396024096119523788951276558602294614")
    ), (80, 478,
    (certificateNumeral% "202150793268321475930856704226888355402565201054420013756020975175570\
    5847738324365524885556768301624972859537816677746626005274058222701610849551888255054173\
    910875469346775769972810777303832467694677430539997033708954578503883173")
    ), (264, 333,
    (certificateNumeral% "352488834276835816022838883629336520787811081981143096191184948535550\
    4747047782139338054791975431558443522187876781736108796668560505620232842860659624096989\
    0152403155122039005428223353387068315440538030323878474896793649847841982475039044951384\
    7504271304240573614614910471951571395609176047552920173237589")
    ), (134, 330,
    (certificateNumeral% "734401802199370595234163424285634333518807687952755906779332228659493\
    81409144346171369811462955507185615368"))]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice020.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice021.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice022.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice023.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice024.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice025.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice026.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice027.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice028.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice029.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice030.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice031.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice032.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice033.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice034.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice035.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice036.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice037.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice038.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice039.rows

theorem rowsMatch : ReplayPlan000325.slices schedule
    EN.Certificate.ReplayResidualRows.Merge01Part0480.rows
    EN.Certificate.ReplayResidualRows.Merge01Part0481.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.Merge01Part0480.rows.drop 3373 = [] :=
    List.drop_eq_nil_of_le (le_of_eq (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0480Slice006.prefixPageLength))
  have rightEnd : EN.Certificate.ReplayResidualRows.Merge01Part0481.rows.drop 18547 = [] :=
    List.drop_eq_nil_of_le (le_of_eq (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0481Slice036.prefixPageLength))
  simp only [schedule, ReplayPlan000325.slices, List.drop_drop, List.drop_zero, List.take_zero,
    Nat.reduceAdd, EN.Certificate.ReplayResidualRows.Merge02Part0240Slice000.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice001.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice002.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice003.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice004.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice005.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice006.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice007.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice008.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice009.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice010.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice011.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice012.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice013.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice014.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice015.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice016.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice017.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice018.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice019.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice020.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice021.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice022.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice023.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice024.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice025.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice026.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice027.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice028.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice029.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice030.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice031.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice032.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice033.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice034.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice035.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice036.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice037.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice038.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0240Slice039.checked, leftEnd, rightEnd,
    List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Merge01Part0480.checked.append
    EN.Certificate.ReplayResidualRows.Merge01Part0481.checked).trans
    (ReplayPlan000325.sliceCoefficients _
      EN.Certificate.ReplayResidualRows.Merge01Part0480.rows
      EN.Certificate.ReplayResidualRows.Merge01Part0481.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Merge01Part0480.keysMatch.append
    EN.Certificate.ReplayResidualRows.Merge01Part0481.keysMatch).trans
    (ReplayPlan000325.sliceKeys _ EN.Certificate.ReplayResidualRows.Merge01Part0480.rows
      EN.Certificate.ReplayResidualRows.Merge01Part0481.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge02Part0240
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0241



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge01Part0482.source ++
    EN.Certificate.ReplayResidualRows.Merge01Part0483.source
/-- Consecutive entries of schedule, part 0. -/
noncomputable def scheduleChunk0 : List (ℕ × ℕ × ℕ) := [
  (378, 467,
    (certificateNumeral% "119823921276945146408997909215627093831186738323226554201377069679507\
    6631956852796305495880987934247636149620788424590013886867700532003266375024259577129062\
    4931207869032070048439253117634721872442644458911782642983192919674077507206590583165318\
    7059227164371530381624089688338355741607499436238917710319539541")
    ), (502, 418,
    (certificateNumeral% "119493296895029011376298544888548704380115840873659454846635911402050\
    0641082043838168250282273438007212094975120632639887261675208450708549458324081436813875\
    8180113681881834067021103574680172604180757862547769307462705776424399168478622659386126\
    7595910602423718242642045691977147926951626179911476195223052394")
    ), (508, 404,
    (certificateNumeral% "299615522477052651225786567397977364876176626658619722371026329142787\
    7929700768928411060848759524379980252025213595889252954258051737432361814058656663163531\
    3738497681293365514161335557832094613696849091956494091547418648277247534713989511025117\
    023068727594272848227111437071777002745685447620851262636599976")
    ), (508, 301,
    (certificateNumeral% "118084991702433209213079852638352241390609193968864499540870455311044\
    0413631763503920181727469035893822591751229021736913767834673386356816953166974135736002\
    0423563403216658251229048153531669515695980327898276917028731941494961395365360536928596\
    7855717293494879921266936214622565496005736860738524302652517024")
    ), (511, 141,
    (certificateNumeral% "512513143096224091818271570464345021743444231323656178958998275961445\
    4459007206354159314322915651909244037104415289305180201135073172267673084676790589455755\
    1869847797458811641345831710787033887476902533045788571639416964324621686823019836425706\
    93713630767786")
    ), (508, 260,
    (certificateNumeral% "972800662821011209333418294289087648534044370060948264802353153713868\
    1082310154442970860717291741069981538551670495766865651112669359905005216776963608118589\
    2857756013369972221091561413811673538600030722669042177729135272402905011011251295770230\
    539130483480719792353771699686326421756174825760513886741594112")
    ), (509, 150,
    (certificateNumeral% "644386788254919237203486753007295275248501005359785464132918523310079\
    07510030035177954114426133026562720006364375594")
    ), (512, 0, 0), (512, 69,
    (certificateNumeral% "771947261582099741426164003040671429310450079723418922901532334520014\
    07270912")
    ), (510, 198,
    (certificateNumeral% "119844746380176121047049138492964592252490338564291044058889791679411\
    3346782595726919461230511985347245587622739469673179256706985006193840943817547624687015\
    2448187732039993921322807249360315629951561883871664129294187829073365206199783463912253\
    5242037180946275415235412480366985125441433495851313636365565952")
    ), (511, 23, 3002253185559210), (376, 494,
    (certificateNumeral% "119758431005720361496354917739178412652579554299002458339490823086697\
    2688877338428556224378842381744373774384436013760459219084614539695316563861603537989277\
    8046891220379757968543980988206874343950701934112875844884051507737783179366669340502709\
    3077728608206330098302636784937882781023258150939945909639708672")
    ), (466, 465,
    (certificateNumeral% "119846198191696380239872500219354363804209381224877248717359891934082\
    7372697094845962951100967710211483239095284560325731873681886557029037851882847935555481\
    7353504754334690630292033655367315133186301679288878066071670824439952778100766957653515\
    6490579686244780816675195063652389289817475982836835441686784680")
    ), (508, 419,
    (certificateNumeral% "266108995117158238004852753921680314863892791968988552994293344982946\
    0502424305024508516363914977788287373384536477899066706541522061531499280565372833915779\
    3218598843887602504609733913009990111487747860282113906147519532674097382305719243282709\
    350638800594044252674323248859808924501602378410")
    ), (510, 197,
    (certificateNumeral% "140267719773995193886445988873940333342793457512025140327868900778567\
    4074901789167048113187692248702244881072289240868515608983066325350188834375340828608453\
    41751887492649655834667610465961307527467009159288848384")
    ), (508, 411,
    (certificateNumeral% "119758343520134145941948705643559276055977152583806475566618636804944\
    7814179481604296601722128417688313023257871248438692849992958471918875672168388053372203\
    8579774416595038255035979903699610393340784608984556233031608934634761761290971441736429\
    5179013723681160380898396642162709792162526060709843586406449152")
    ), (511, 325,
    (certificateNumeral% "902361401381190072883680949796679942837473000411121798683785808879765\
    6393328245795106819023566061082303743011125587148094645965682420981648443636796128160153\
    0953634250749501470997261815477578637095982265869136214155129079181330207636851141530063\
    532291782210299687003367688908451079888406360187787235381742248")
    ), (511, 245,
    (certificateNumeral% "119758429666000872753887661963810987572980397291688900248566192817584\
    5117911881324729737828657698137471796148460034818102692807521879287981666630470966252225\
    6607921631731287964241702762564642740326610596144284709775346001058175343900849997110643\
    5832307673299796521355922810739416092859119476892114873995659938")
    ), (511, 40, 51580834970224177984219306), (512, 0, 0), (511, 22,
    (certificateNumeral% "422091210289931607836074176931598918636912809622184392855346377442494\
    3306114093766736863327124901734966091086440025401730280333497955050331367207572492330676\
    6022866511857713152")
    ), (511, 56,
    (certificateNumeral% "369304640059439594061042880774111672205669963729462106548364550604658\
    1153970221100386060625821457383189653780504548407466555952479684654459078963207703878086\
    1707593361622925884396595777196480958007524109241758118135481663397892400644689699742201\
    4832058152294345235439548366848")
    ), (506, 429,
    (certificateNumeral% "119758409554531859639205932499188022640347638240131580069282359087912\
    9102447091080489803993135938178853198090707603032872694823376245489508064114834640928415\
    7954559664929126368157918643803824538236626267195036762976296646963616395108551726427035\
    6066808822096710378354074504458564575018805956253239425489698816")
    ), (491, 302,
    (certificateNumeral% "119846208969545722129286119120337499437021900068603503499396136950455\
    2650171795780278783761245137586222296093804418688446798295422235732886739461199857982491\
    3540433540323614697397497899565092226265359181460645393333608429141776026810240633350190\
    9259032365535052622365332597064842921313781204472098851480316426")
    ), (511, 164,
    (certificateNumeral% "662407599052434321794288081565950093275561560614852106176569535880486\
    2410346760411275540953132915754961653172862911779632885496884932723583175566516629009783\
    5359554788847313961037735795389586840152050973938429665135978487025601489576")
    ), (512, 0, 0), (512, 188,
    (certificateNumeral% "602456311191054293896841607426730031097288864705647386219320302294464\
    1119724530042396912538562768112161788506126627235048589110846110840532002133172931308727\
    1248744349218039049323078024892100827169228478871679458665824256")
    ), (512, 0, 0), (512, 59,
    (certificateNumeral% "130072856263144074547676490087929189190419765215608025842279151148697\
    112958701115121516025497848917253759005917978166650789955740659154587484160")
    ), (495, 65,
    (certificateNumeral% "152899907732252511293117446479466623056259792214246444458955977420702\
    8961380260813357945345996375071916032")
    ), (460, 243,
    (certificateNumeral% "119495075620244736931597603091621937896129787364618728052920168518990\
    7113981255773875529346244481762438489215848464247947947673782361205561262963680286225506\
    2101749760004350777874042583271442621248496496412647131699122185521275769455440852654554\
    5082032645224596749952061240872457701364388892393109927568430421")
    ), (507, 133,
    (certificateNumeral% "872904162067521246359496720329862752456106798867791036601174873061568\
    4041707224419300796016208743537376674519534218394843407708360905001648047623154346")
    ), (413, 242,
    (certificateNumeral% "146196300896721910965191416428291666494269836707018263840525437102089\
    0129496245119419777014694734807169116684610107775865237588130363651567587634668214321930\
    2601965259334358505421333307907743098115730355537814328525037355727186411052861886598325\
    316526803980021773207420243279872")
    ), (485, 88,
    (certificateNumeral% "347399431624064604984088764101564852503990892298367938406978044263797\
    847419726752275981680640")
    ), (495, 46,
    (certificateNumeral% "160160358977210032095537091769277188127678425377595477568697983188559\
    2523693260785125748236122328972369789021784646956429367119601824132908959084829483378873\
    8637684907489320760175908666476765737901624014528247729191295907311003660703424938628376\
    1280539951104")
    ), (474, 133,
    (certificateNumeral% "119846208990167063562658675731384755363923885319541085718734535627016\
    4401012285966376889620056817185741300261836271112402784940043377280043799405565036867773\
    2989573906025632385780412327302974853193653395291824142086222771515148173084936887557442\
    2724513074220367334350713438457854291651183198226265108098580480")
    ), (511, 314,
    (certificateNumeral% "119846208989512640830764304669941375127137194881268378934645513086480\
    5046608932995360686146593203975222728239719957521826571098495990537902690410263022693710\
    0599255576856298208416068125235369745080931193968410138597008726204962326709885136746243\
    5454374635436076074986042096803023531700419843378045855543765674")
    ), (477, 399,
    (certificateNumeral% "664937037670002755536092907000794445135869166205661561055866438719548\
    4320644249321821406311278794080402527585847113283803778259115812739727459005370810887319\
    4473623763426766730998002618159527884557550997106489532032919363566734443204572870878026\
    35268084746141610112986416703605838447291453319842")
    ), (508, 228,
    (certificateNumeral% "973746162015171632186134766582099955669960754165102727891721331628679\
    9181347281653716450788376079382165595897730354171022175773729568159670795721940663965520\
    7133383186793205539446353231158743532567836809271089253835725119151431311099984816100249\
    346613150005092191489884357296129735621791333792417302681657877")
    ), (509, 188,
    (certificateNumeral% "299615521639936302443717110833673672870953339641471267623806205397965\
    4696189891803926176388045843451015444885791977973107658893139638341144991802599483885672\
    9044196253201795322307944459569389259127595390003190420209344707939078232168935986313923\
    436466720367287439159153595390230836881089102158785135854127778")
    ), (510, 101,
    (certificateNumeral% "678297656142246429244853782860982174135108670665324048771308455956416\
    3711744357177241552035708784548506572743301477663240903148950541346093828692523337219404\
    0700286674665361837974860766579036554193671357962560845469217415024418516239018")
    ), (497, 15,
    (certificateNumeral% "228588502653514062118627230556120630195836912783319035141551278425403\
    1850466837709991928204636196000813390554395481436593260581682573002772056876644480579373\
    3355542769544965590753378607945989407266430391978196674689839618774922059271597209603483\
    2780209727481389886669510008525300071080761290359859838976")
    ), (460, 312,
    (certificateNumeral% "119846208990815946174417694637225886980950379413174088206452316672667\
    8032178588878339355241638042031596481297585028278470901721121605575967227644310448110154\
    4741226863383393957238853059011367761923211816563239966782476875334495517587526499182790\
    9841025123294638255459082440131946170070712420979738818023260160")
    ), (512, 71,
    (certificateNumeral% "494046241891146757426868410365998490751932832141231540277726624355919\
    5457268362")
    ), (502, 69,
    (certificateNumeral% "640838986084470159119764795213731555617540820127230800157751379458648\
    4516583074444293592733120663513925098143744")
    ), (512, 0, 0), (512, 0, 0), (512, 0, 0), (461, 234,
    (certificateNumeral% "299396064119625019190718370280503486271037601997885200340902057551104\
    4701366437783432838743893876585173063141615681472413555500541601210385409911606803539762\
    5679879692714149606637568214128230135243164806253334382008338185089754367309769844060531\
    270654989707329818655165380895511903669351182594285325816692736")
    ), (507, 364,
    (certificateNumeral% "119495075615013825739240605605095161568006400174220408456502415392821\
    1955645142404002989531224586559077875235578817497646476340841507284993896089726072064314\
    3491373103262632340752513772879933068973948213224203530508081308418863450959400522723773\
    6839260060132978476202958099278865904349361566633343271770783914")
    ), (509, 187,
    (certificateNumeral% "130072856263166342889597392594026583808319570829042841495971904150640\
    232377924027058857249590758784524023223030595996770817065138094045701647010")
    ), (512, 0, 0), (512, 0, 0), (512, 0, 0)
]

/-- Consecutive entries of schedule, part 1. -/
noncomputable def scheduleChunk1 : List (ℕ × ℕ × ℕ) := [
  (426, 406,
    (certificateNumeral% "114217445360736597754570282223793084840870453597259327721304212988315\
    9507486694783878570471541068956911101854680723249147029106568096827313825668686524876077\
    3739651270278567078835692499002802228249850096327442007609715725533433823555705949810652\
    8589473499137061426930269405775614310933538479002674337532608512")
    ), (461, 134,
    (certificateNumeral% "628629549635460340419406063462702814937525557288921963084222666670426\
    3112322808207408784093840244708722048223026933327371757625058373710398227013578088452644\
    06984412013177002")
    ), (512, 0, 0), (512, 0, 0), (491, 140,
    (certificateNumeral% "114227046078430908926584570085193304961133881515458455184828739348004\
    8616503390925434059725041460682339830374135853225179877844725726777872135628585374589292\
    8606225024029980427615301285865305696593937380487726175339790126472743339961118212632043\
    0691526788254310964811041116790365164908755774524734019096018944")
    ), (507, 18,
    (certificateNumeral% "224821578641091210972131591737646589823635948485615179407427706046870\
    2301184626855514682124401478362256608483565823123180423089468451734846040696067413470685\
    9388945635271274120745258950839435325709710307982186261157817698016074478739285942306976\
    868160663852496775660027929320935130683265020778475781886050858")
    ), (497, 60,
    (certificateNumeral% "344222794376122854910683800318108942436938288823515535214940537254267\
    0163057378549687830983406228279809393172795212158916910932846959060666420292313539427604\
    1406389455296528819519267616178533641757994052854149950365764760335354095278909522911233\
    7081781768413175228076730472627691328589015977428110147648")
    ), (435, 196,
    (certificateNumeral% "881208679370678898529145376420370541575031252773504038946502879580021\
    9337353160301603610470191531884521579179060257738379574771630357209100852735713870998255\
    1953279733732160001144015884502318902780952037424973544838277480573411606923223715712291\
    701988013402453890646542416800986042497557252670602213676290")
    ), (332, 167,
    (certificateNumeral% "112910081305594116705453677222252345815044531257697628915842230070652\
    0438586579366213030946538862831712808326415249217436811621364175562370523479441233692146\
    62406372121740643104583273195957037157487082471424"))
]

/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) :=
  scheduleChunk0 ++ scheduleChunk1
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice020.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice021.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice022.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice023.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice024.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice025.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice026.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice027.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice028.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice029.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice030.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice031.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice032.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice033.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice034.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice035.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice036.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice037.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice038.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice039.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice040.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice041.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice042.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice043.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice044.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice045.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice046.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice047.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice048.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice049.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice050.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice051.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice052.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice053.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice054.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice055.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice056.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice057.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice058.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice059.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice060.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice061.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice062.rows

theorem rowsMatch : ReplayPlan000325.slices schedule
    EN.Certificate.ReplayResidualRows.Merge01Part0482.rows
    EN.Certificate.ReplayResidualRows.Merge01Part0483.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.Merge01Part0482.rows.drop 30997 = [] :=
    List.drop_eq_nil_of_le (le_of_eq (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice043.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice044.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice045.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice046.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice047.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice048.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice049.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice050.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice051.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice052.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice053.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice054.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice055.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice056.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice057.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice058.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice059.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0482Slice060.prefixPageLength))
  have rightEnd : EN.Certificate.ReplayResidualRows.Merge01Part0483.rows.drop 10800 = [] :=
    List.drop_eq_nil_of_le (le_of_eq (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0483Slice021.prefixPageLength))
  simp only [schedule, scheduleChunk0, scheduleChunk1, List.cons_append, List.nil_append,
    ReplayPlan000325.slices, List.drop_drop, List.take_zero, Nat.reduceAdd,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice000.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice001.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice002.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice003.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice004.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice005.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice006.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice007.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice008.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice009.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice010.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice011.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice012.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice013.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice014.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice015.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice016.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice017.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice018.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice019.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice020.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice021.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice022.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice023.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice024.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice025.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice026.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice027.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice028.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice029.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice030.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice031.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice032.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice033.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice034.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice035.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice036.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice037.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice038.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice039.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice040.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice041.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice042.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice043.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice044.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice045.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice046.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice047.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice048.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice049.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice050.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice051.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice052.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice053.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice054.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice055.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice056.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice057.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice058.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice059.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice060.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice061.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0241Slice062.checked, leftEnd, rightEnd,
    List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Merge01Part0482.checked.append
    EN.Certificate.ReplayResidualRows.Merge01Part0483.checked).trans
    (ReplayPlan000325.sliceCoefficients _
      EN.Certificate.ReplayResidualRows.Merge01Part0482.rows
      EN.Certificate.ReplayResidualRows.Merge01Part0483.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Merge01Part0482.keysMatch.append
    EN.Certificate.ReplayResidualRows.Merge01Part0483.keysMatch).trans
    (ReplayPlan000325.sliceKeys _ EN.Certificate.ReplayResidualRows.Merge01Part0482.rows
      EN.Certificate.ReplayResidualRows.Merge01Part0483.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge02Part0241
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0242



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge01Part0484.source ++
    EN.Certificate.ReplayResidualRows.Merge01Part0485.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (8, 504,
    (certificateNumeral% "140445347632375596300589807190418722648203417562433943946124554238019\
    1171602748940800271609472662558876244236858084154223492362733637486888900269743645598102\
    6078737658179081766443033152078578102395028788053945891938347101161691672075243110643903\
    173647722303026947852211554106111236163316978658678348788880725")
    ), (134, 442,
    (certificateNumeral% "655134917088161340122818630030025426043133299030807213050879752261912\
    1738760851036110010845221142694201168602899895995774194593346612856139348837698271246169\
    4149059469055390644567410584999263497276732951847688951668705952402202753574185863321263\
    39908718103193050024828123360521702097725469458018085969925713")
    ), (114, 444,
    (certificateNumeral% "142895244808841751531311808535210619474667344806993280338910001070951\
    7214468124634457661826791035576757404279459179996360826358871081279323666451716582559460\
    4768927737666604418813177028760001492860675626207478285869285652218326714670326866560959\
    587243803073296607920748440294538569116881526223940751052596569")
    ), (68, 473,
    (certificateNumeral% "164945160891900639797472453899175663890449537781727326496672863344098\
    4753178884882918783350407958229299781540793706410482952103166599618994769012780535847107\
    4439954665203014000598338487824511806292958306869441345260169174147218751180959812109896\
    98874769415712807528113713577098607295068053070944954505123157")
    ), (156, 384,
    (certificateNumeral% "126104167303520017515325753598823092633470395027453504399187105719077\
    3410524362586836884065345561307775235167073227950268306881411796241860143117086087336939\
    2435250491698028890146575175920154273626636880430622516979736304724338147752389291289784\
    22823916184308850385950780329574472927827025"))]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice020.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice021.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice022.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice023.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice024.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice025.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice026.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice027.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice028.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice029.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice030.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice031.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice032.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice033.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice034.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice035.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice036.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice037.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice038.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice039.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice040.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice041.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice042.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice043.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice044.rows

theorem rowsMatch : ReplayPlan000325.slices schedule
    EN.Certificate.ReplayResidualRows.Merge01Part0484.rows
    EN.Certificate.ReplayResidualRows.Merge01Part0485.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.Merge01Part0484.rows.drop 480 = [] :=
    List.drop_eq_nil_of_le (by decide +kernel)
  have rightEnd : EN.Certificate.ReplayResidualRows.Merge01Part0485.rows.drop 22727 = [] :=
    List.drop_eq_nil_of_le (le_of_eq (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice014.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice015.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice016.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice017.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice018.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice019.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice020.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice021.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice022.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice023.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice024.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice025.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice043.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge01Part0485Slice044.prefixPageLength))
  simp only [schedule, ReplayPlan000325.slices, List.drop_drop, List.drop_zero, List.take_zero,
    Nat.reduceAdd, EN.Certificate.ReplayResidualRows.Merge02Part0242Slice000.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice001.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice002.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice003.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice004.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice005.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice006.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice007.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice008.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice009.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice010.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice011.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice012.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice013.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice014.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice015.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice016.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice017.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice018.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice019.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice020.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice021.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice022.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice023.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice024.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice025.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice026.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice027.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice028.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice029.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice030.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice031.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice032.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice033.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice034.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice035.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice036.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice037.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice038.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice039.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice040.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice041.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice042.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice043.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0242Slice044.checked, leftEnd, rightEnd,
    List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Merge01Part0484.checked.append
    EN.Certificate.ReplayResidualRows.Merge01Part0485.checked).trans
    (ReplayPlan000325.sliceCoefficients _
      EN.Certificate.ReplayResidualRows.Merge01Part0484.rows
      EN.Certificate.ReplayResidualRows.Merge01Part0485.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Merge01Part0484.keysMatch.append
    EN.Certificate.ReplayResidualRows.Merge01Part0485.keysMatch).trans
    (ReplayPlan000325.sliceKeys _ EN.Certificate.ReplayResidualRows.Merge01Part0484.rows
      EN.Certificate.ReplayResidualRows.Merge01Part0485.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge02Part0242
end

section
namespace EN.Certificate.ReplayResidualRows.Merge02Part0243



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge01Part0486.source ++
    EN.Certificate.ReplayResidualRows.Merge01Part0487.source
/-- Consecutive entries of schedule, part 0. -/
noncomputable def scheduleChunk0 : List (ℕ × ℕ × ℕ) := [
  (3, 509,
    (certificateNumeral% "936298507740789535275679786869283715426029676532451339965781672696524\
    3531536508496495233193875392501100005931243301737378061967125750865754835803679139277311\
    3420777825450773581407406042315674020548480704210940504603203480386699417434329745073347\
    5193559117243148886969999725239262915189087684147550126167381")
    ), (504, 469,
    (certificateNumeral% "119846208990821060515277495811054057762929890996165612152006575135946\
    0221179249330313056880229084756869121997333629281611211846187120978411688250358679792195\
    6550048393103159231015599190108950028681980541132642861818156683963318960810872982776042\
    9872386857762755120339467208449230486562345061008791039457099776")
    ), (505, 511,
    (certificateNumeral% "119846208990821060515287012719268315574531798344243308594637098958203\
    5427204920328794119444167242528648049155286836010453211752209017461720834947044489231118\
    8588373964487196834318784889717873366713319188086059426630941767111158575620182495863612\
    4644091587241863806105481608956760801318426712428603611556719274")
    ), (507, 510,
    (certificateNumeral% "119846208990821060515287012719268315574531798596153771515620054105155\
    1172036673087551389848816050240140800759151301953647652278000789212637502081857289095510\
    6137301902752487743314190816211292853492381126443270264511572765096355706137434153368994\
    7505932169119827572224921998556759872708946770307377654974294698")
    ), (511, 511,
    (certificateNumeral% "119846208990821060515277495811054057762929890996165612152035214039864\
    4970791293518152393628613991974260893868427014868377954184673773538466343753777474112621\
    8864873430085793485859646872078519900310882210836706434037613092404196820511782324010216\
    0806343002801689839300748233553536978237672736765822444445018794")
    ), (510, 456,
    (certificateNumeral% "119846208990494062038972447687484274727165812570675207353403315696469\
    9046897987035070671966183335284698250725741254614371816549350215989992648944130565602210\
    3506970977392604721678277301554810542231951451461668338112558872975698517739849357097789\
    2281181971168872301899953675981149387208639810079353770913475242")
    ), (510, 480,
    (certificateNumeral% "119846208990821060515287012719268246329911013582234757773123417520972\
    7223325704898091058449046270731240669138633216466004286391007208308670085457555594424926\
    1725883009323834113136840192619974279831428138010242242594025167561786253179904114433099\
    5296717375350708336169686446541923346780269890873858018601773738")
    ), (507, 356,
    (certificateNumeral% "423940939219769608524741954179920120719950956319159166131768277729664\
    8995484300878631072842379933177899562862083903402781879502448048937038209043111623763987\
    1607072485544023324024680590839946362514157629108411015219723620143359576418986")
    ), (119, 451,
    (certificateNumeral% "119846208990821060515236255875458940579321624729550254909834240423605\
    1432061315384090076674405072822114630675081127934350057280494375724948484427705832681501\
    3701933526607536178097475432947678944927147827193432648314026295701227099208036441352110\
    9459693909463216087968476179483602240037941291248523829275787264")
    ), (175, 510,
    (certificateNumeral% "107593744826346154591368092436402587251834680184265485805041216546562\
    621277590648756053586908820506693153487631741704874")
    ), (231, 512,
    (certificateNumeral% "119846208990821047209684949154469571198713883654772685123642364854378\
    5763652685436943403164497566274241623263945056639969727525251616538570713894725180238090\
    9259801301842212349338944270063914677818732099201221562844004807692122030421505898365554\
    4002269191777552094052867256755176103035801285682426383223313749")
    ), (363, 512,
    (certificateNumeral% "119846208990821050536085465045669257292668233411960941178363751927865\
    7426873228766055110055738356681800501658835373241212768425808547999001762973684275907096\
    0100129764587616994264105771676675060207433888659559935408199748778393933808701942742572\
    5162595466926944035539522042232333717885125506978231261074904746")
    ), (472, 508,
    (certificateNumeral% "119846208990821060515287012719268315574531790535018317559136031965866\
    9481928058915090527997449720512000012408158394500447197002078001741663585418210396049074\
    5599212298749003329601820692632092492246059150049030482132431008562650188044243292217483\
    7348090164646261298686913710738246509938340825903903766927813290")
    ), (504, 458,
    (certificateNumeral% "119846166130476773064594174782191009617292509972423038272001342716390\
    7233770834968310967843008559861803900022315646386955072936359177603394608336385437207161\
    6526666213242234071976536416689616252854991704320336134599069828652615022428586723230783\
    3513669674119876631292876227770687102987828067167996940921776810")
    ), (505, 501,
    (certificateNumeral% "119846208990821060515287012719268315574531798596151849591311880101896\
    2445872972583853824890711490753411746839282285716760879441819671758438312594611435933507\
    2357917798262645993508774287953443917017972218636241445771393919523685522811147608275292\
    3189520916092607986265386098601434511522206598956611334019132074")
    ), (508, 488,
    (certificateNumeral% "119846208990821060515287012719268315574531798596153771515620054105155\
    1172036673087551389848816050240140800759199142622384391931792096110816618982870929827495\
    8517859561657699018420145085218808232155770559078802818053138819561567184664430177328537\
    1279532090290953757478182008341025846157896051163477177482783402")
    ), (489, 512,
    (certificateNumeral% "119846208990821060515287012719268315574531798596153771515620054105155\
    1172036673086307688378066066757552461882024589839542387596442234115181922046517401131297\
    9440235272548716714075480189770041201367455973578135336722952878977092172536670986266959\
    1564292366796916870607202763974080300323632495410428631233243818")
    ), (510, 495,
    (certificateNumeral% "119495097050418259448434837651823218246851170261604534016769891526624\
    9276396173250643401971695476924418698339730133487103402070749380621948754811826832620273\
    0295114211188215821608025158212643503361205441905734576753909376396016642387765989755001\
    1871167010887284138826593089929496240217046795966649352218913450")
    ), (505, 379,
    (certificateNumeral% "119846208973381141778531359710552715113973749216995593742075797080603\
    0248677578698778035605442523757915062208148885521558783851934152981902520091664655475293\
    5995546615930209625384616646248540316311653496975504774813801961261309142304911611274968\
    0110212952409609485871857878364288920303059008489888710581192874")
    ), (217, 486,
    (certificateNumeral% "108566737904717010753391676420997668896588055557688082408411668958272\
    9830168036441324087239604728539407889003923235484934061868145215404776308798842349295980\
    4203192506514801842736337156320563658990717692378620691977760998280434002990137647610175\
    0259493910918915678537594855466532134518541756870885573646265002")
    ), (422, 456,
    (certificateNumeral% "119846208990800616483608382949360634182429751353536577357026577981749\
    2589269243358161747556010439366602455278135815821615963524668564569431521384790047047121\
    2290409525849682599189406322025299243107825773533684538728983824085753619406783044821618\
    8641709140403529428132322344201634635104611148933837706079152810")
    ), (170, 505,
    (certificateNumeral% "619590378532409609499188607457267795514406155776491583817757750319335\
    9166479703246203661892082144142960060345669572874327112830953420333044361943191525352042\
    1111782686059180120258126773476073271767209647715663222786873810035757561743243279166243\
    12566293534366979912069044332334238336")
    ), (324, 493,
    (certificateNumeral% "272498730261807078284816754419963025553742678758121136333147783500760\
    6636365091388647367179234644099450145034506953787056154672194290157819815838527753194620\
    2587073513012787218760552774082728247354110905422593774963770866843117736809924324410046\
    2199244142126391047822960935922129010674529864078677")
    ), (300, 441,
    (certificateNumeral% "119846208990821060515248945086411284328124168196201134061273534063246\
    3927565027257894454724401099688258031464923198783442931379302410605712569120146585085037\
    6728907052328945846309015964601417820273365869089695226767589614710886389896202521623349\
    6116912664937018311835545795782842022972739524848323503366427989")
    ), (367, 444,
    (certificateNumeral% "259873551834926548007690717433524857165562417934788210777951030481991\
    1708350869651601147743633165371337699866716482131896410170023128759082630020490884898674\
    4631091474520172729747306886237164192898355205668577838106922385791935253502047757997863\
    546040567524304931379225360119884964860439210")
    ), (470, 356,
    (certificateNumeral% "119846208990821060515287012573482352844662341930929338861967686252241\
    1398652431564953796418786753366865063258320319840073252846733147971859835728075397835032\
    9580358743938036285208299359745074458302510668484358333654640978807724111441984620370431\
    0377418788438535261121035244761984651773052635559343441288626176")
    ), (472, 509,
    (certificateNumeral% "119835064631612805135699495818057332613417770917077074474624367024015\
    3535077932991780602994559866903295255545904161366449810098959852235357814809589385143142\
    1369618178244264256930942823054514463017259810598013752961249382290925395220073277922339\
    4073558263654050034948508972039853570367073091980949425197000362")
    ), (445, 512,
    (certificateNumeral% "119846208990821060515283840416530229637331850455549053253189395758263\
    7690443284985539522243072753825880983469993827772849954642832517340707101129628110431185\
    9124133121131136324384610719227570855407909933452639966850885610954769735841151945499793\
    3497846938781178163327390033681657001525939734308641026305862314")
    ), (458, 501,
    (certificateNumeral% "119802319998270711005820965229258817900371203451130211875918799414969\
    6610678239964181834199474428879160918009665818672227443073992647146788427726055972900012\
    9314891724238600450235630587763075198811917566948605204774773161340346650288397782565102\
    5716376929624946191221977019613180846481205135189131809446865578")
    ), (478, 446,
    (certificateNumeral% "119846198192023378716186668785922118016701051531995903545778425083325\
    2766047395256652617459456898904538678813221816074553127241920770348449680996254434364056\
    1019558691964260904305982885110480970936558483489493006830809861042115525963031954629036\
    2835288236924670181398991895058882245107326957198762803934702250")
    ), (468, 463,
    (certificateNumeral% "119846208989513056630828791069902136871452410889302976320324770473468\
    3003301274453836242812466318650370249947236698453257631489645640450848396347195835124222\
    5959565707279896921171324163975349840771508843540254548219069680691406977022167761130931\
    2454096786985711513216664586822382034805058591650285799296641706")
    ), (504, 424,
    (certificateNumeral% "119846208985588665665464758949719594979298411248548092526509226193993\
    6337627696318016220074588445964376763970388349283924138026246833933406948993452462498415\
    7602920148890886078805306326762067895237245077013970711883406695953352925803558182664790\
    5184920627522568688709487713405297681646707121395775785652628138")
    ), (500, 339,
    (certificateNumeral% "292099532502370996443926136503028498631715837257055315886793964252874\
    4788334431258277770497109726842697388761159862889277162491363330769855770952243209600150\
    6700718389952360205145855967454920417028821262173892263701606121917133482168631463088254\
    693261690191343173705977455302114527981774495721289530296765098")
    ), (295, 482,
    (certificateNumeral% "510300344854570451662509327227520313037987555121036177353393520360918\
    8673054746610911972010652477598357342021306428105740939692528471739703590623110148547473\
    8317188580623010795609240183119509837228714")
    ), (239, 506,
    (certificateNumeral% "108610621540387911490931089923043767765840970448570390105748261505585\
    8727944433829527057930195506418341928087669303188292420747837562301247823934592660652611\
    2669460414236164586091376866391522714530703207993663560747414295621195659045551185465515\
    5007809315715439241173695673096952309387949682754988501254886741")
    ), (491, 512,
    (certificateNumeral% "119846206312049542549618710348205692924527272192641742251785923625060\
    7143263993948673308783175379099052501630096331734055970435321853294821614345714933109472\
    0518758202220922907402084607569394386913975249299318871423372400633049255917452974135281\
    2073987097574560705055906109039908677396322834274879735486655130")
    ), (491, 453,
    (certificateNumeral% "119846208990821060515287012682964191832398423039060748486748916525697\
    0673671959036060567159013658287774749341868531628860993093819230338588032858281540767092\
    0915591705085904302621660918061199980147472409080155084647314767188380764383497537469151\
    5178265429298784617429582804187546827542443863163539823119477418")
    ), (349, 469,
    (certificateNumeral% "378133333204754499026806584956662366637949581881682870988490163890966\
    1416287939891263960107188103668516130880875527109736470986497178084185393174325226429893\
    2876295206095193498647507955930326819131932775289017951557447741621770729658888701967725\
    1329051553376590936534925030632106")
    )
]

/-- Consecutive entries of schedule, part 1. -/
noncomputable def scheduleChunk1 : List (ℕ × ℕ × ℕ) := [
  (279, 504,
    (certificateNumeral% "104653759913314138129175748154597715154392953827245161611914824396844\
    8098875704753832889342428728677297784941379489770483700712790875298142878741436684505775\
    7840974809125936495677589532279906538442161915347316459347001536056734092207893144181569\
    9409570160165847026442691942026830621381610465734659855040730453")
    ), (358, 486,
    (certificateNumeral% "119846208990821060515286994131556959052817198719682124667401954860202\
    7021544805060517746467130342443441868387972778108137291448879472219984861434132967754261\
    9819909969506159049668626227167711915207731311752746904558365867465927672873236485470083\
    0638531479457277721642007257920346594282801314216840046502634072")
    ), (457, 411,
    (certificateNumeral% "220122721305926584633837200888186892967153863610788373204584290972210\
    9634341344566951727860809026331977688712392277283086312956536191402795810375685933410043\
    1084271853066079146900687929804789379660783590946497522753027751052808577685532284530420\
    406605521919879806093994")
    ), (389, 442,
    (certificateNumeral% "119845866108066734298540182093655127622316589063604825627175021739674\
    7398608686783981794405877661396134615334283207421851391950192229901942768972124829685301\
    5704493462521965972415959124371600712839474538459381802007494153768618996743399352777667\
    6533571179442297705647752230477453630343697112035732510103044096")
    ), (408, 486,
    (certificateNumeral% "292593283668996729654688580718421732745009492122612291415834328615577\
    4146413803008047698276682276439157180147999502495736014889651735819623321179661040916570\
    3769477717743629949903415674540980835426956006188219352099042490719859152120832678508148\
    476292183299266472234039538239129643458440432078587475700394")
    ), (336, 345,
    (certificateNumeral% "973750434438564542648919803860888547257077811133195104263184468834685\
    8618633460118169290300889848443682386008747465881737965833579724645658040269305906061693\
    5939089098908896907989939875592469975558963800913936174265081819511230554049170528445856\
    423433798093193512720353505031404799612124311611159265500550485")
    ), (391, 336,
    (certificateNumeral% "212889633017037536245923327246857118056553707563126932193965094071344\
    2717651107981396530380153290979763329670267398542082878035414802248928513025583113748173\
    4204742447935515272768057246399503851830889823136944512632013209323772491512601459329855\
    8739967796499814014780406863806961604026572581522")
    ), (463, 430,
    (certificateNumeral% "871995936837782650511416499336414390646632625987208273747549421692223\
    5156132697237440510195299751790355247090466088276356045611814352241177104232402752321444\
    2298126610214034097012135159936445035081520232026208105047214186982817454513678205753920\
    5864908503355601290880893398689472013425799818379264")
    ), (502, 331,
    (certificateNumeral% "119846208907109450578250796144460108674192943445285311324065804356171\
    3792511163599234401716079301549526854303397588376489345168735336892352894949249859588053\
    2462135248423964152505550816086093874479742420977228214653221221238046132334842663478050\
    3612136789201224409344402385502854025010930310022154369456144384")
    ), (432, 296,
    (certificateNumeral% "112355820928894744233082367499998567332606149317836292762313391876135\
    7188207157459640751187101727384473903677843848196431110123338899272115631545547747961462\
    0027669865399632336270339702750267691658599836934245256675089405994841685107916121367251\
    0498834273152619258860718505958381556154362899509810698423806634")
    ), (397, 376,
    (certificateNumeral% "119846208990494048525470748417339628461151574153376150056403938061722\
    4917369549413147863980918355209371455703976087910984075819954954590694328754344636371264\
    6917294352319790208584568938299890671375391770188079644678442997179347150290303520086573\
    4376696364320334125704783152379930196086027682636799682816928426")
    ), (267, 346,
    (certificateNumeral% "116992695849195455735775709245058175025190387993791381890035335408089\
    8377719836421517255033424304579661582168422243192914760017893482466152727347297610342199\
    2621567669952040499185626698123678929661599565512941787926112726758400569958759278514441\
    3514484952730024269918961133277724554052316543399338039606684330")
    ), (207, 425,
    (certificateNumeral% "434115502353778281063745425245676481024780191972540120220144853328313\
    6482067811979448362675747330014407600656306207244584719714865882738377871953065948503636\
    739692067734928999165922957465998934352274900892562153215125560836996343636011690")
    ), (254, 457,
    (certificateNumeral% "176098177045221748936854082537345541342287787975753394511608275553422\
    4912298269669374717076717635883762250285802808593418373873674589404607340469791993554982\
    2522314974760707461167623108148500787169688817088540767051857971281181667443540095078331\
    1657759648437867315025237")
    ), (415, 404,
    (certificateNumeral% "519750080607999951402991726939505855980661683543627042782108029942290\
    5447880024536470031835549196527335319480404262362161143137436916253042011393763652612017\
    4623934579741036308279379147401078062382025856694067792921610828672031665892458297737508\
    873185822781589993532052153196138606548571477")
    ), (234, 422,
    (certificateNumeral% "119846208988204872959945030105381700706984372711152758117985569650715\
    1324042719178359807687807373079885146913666931063317314721732593124044069464236470794690\
    6571688781754452797227204358790856357061331053857746699358828522013031335895568788596647\
    4178728181986729550489458062510301208016064504435221091995090944")
    ), (378, 417,
    (certificateNumeral% "119843463249994694994905383284409993867817184149366155376141020567718\
    8949767111449916701320672842868607560447429788807333830294422440937162476641309708070052\
    7098675773007151428932564567580006597312772135904703044665417598156380949066173466778452\
    7119045877368539779980453292154690993461738308740816252175734106")
    ), (278, 284,
    (certificateNumeral% "450811333235767676887329949795427504229416384884157032215859805036095\
    0635150718762828022103389714514949093957794560461791894255566941761543281810875600027454\
    1718510501418417109381311964306581976480160762484626708469152078342325457852253618859732\
    301286427285465951910931114")
    ), (281, 344,
    (certificateNumeral% "160160359014500271572718030837530813041317997633411333946826223968315\
    5144996953003687550667212725405138166164618490732562124028927686488760446487739951551389\
    1260504307241771202391070813519962130122046834507097678317960924300566356258597506117978\
    8528961824768")
    ), (400, 174,
    (certificateNumeral% "159106741536843726307756778323280272573274278446355712526275127662896\
    0861761375031906102969204862780608397118349249952897745387244961537199943813524308086622\
    8455197396422206056972838520158694515510082071563372342641384302863666916998272918313234\
    656926538059891271549383490891195588000569161732313846697164800")
    ), (238, 459,
    (certificateNumeral% "646100735717244042149545737371664148774754421014650526052957198923080\
    3019006831358497018839384704744413330810690451276512989474784924183852457398515532441066\
    47100891227086896274621435188017479784074589404640244767238778727574177193")
    ), (105, 510,
    (certificateNumeral% "486589673121679743896753078131737377582855922912961175306847203964039\
    642450783884047396477180313604125483940625412131242466957128700424413180179212752213")
    ), (479, 348,
    (certificateNumeral% "119846208990820980681674631312322679534623513209043686988023975158655\
    0111895150656031094902020536023884828792769645212853599966249681845711974578038070236105\
    1982799345765964207026448558061596636373740731789310965178058308722704893869875302883449\
    8030878031934054351027756323304630880630956090779298175967909205")
    ), (484, 507,
    (certificateNumeral% "119846208990821059684498398404348663291182326741289092615876196106479\
    0375427948689644876919113962221713378272750605978353606973919987892541204800529748629937\
    6881560838601209857429969286714202167691239621306005097904593733761693071786806834686445\
    1294425019962067368084445022495293999809953522311316603665033890")
    ), (483, 426,
    (certificateNumeral% "119844837454571876492878438057452177685791833325260048213816847721266\
    3334750212961651778817720260028811719499371623504481590563236701633087447649655255222248\
    2300265836402246803902498234850124174971687633432406410507207445792524241618475610258734\
    3467301200568061697379613487742042420564580996112652221322799786")
    ), (471, 500,
    (certificateNumeral% "110961482962607842268500797507309320005014328962080166405270994525811\
    3484636168067106439977147118343088090684893842200901242097859671790883811377079626589469\
    4547339142661056029692805716863195948562312088616060107636167619577178231805480171865538\
    2229063325629559850116410672675506954749778212573325994")
    ), (459, 53, 27043212804868893898596335048021), (162, 350,
    (certificateNumeral% "385973630791053984745236616695626359220525662446267724642778948351268\
    22502400")
    ), (199, 450,
    (certificateNumeral% "185785215709196033771237249048073835135934425820593059793913974930201\
    4722888454619532774772888472960372963149952519953624514611870472023002674599178844737092\
    2202497286411403028997147214244130581778940085013396096565366356790253960754250195493754\
    86235744905979784707729372979923052958108466789661152233477461")
    ), (7, 510, 173353), (384, 458,
    (certificateNumeral% "108609939751171201732508245346884831550330139212105068865636538560030\
    8859543505320856552803745738573881148981552470752946725178184332709170018162705541251764\
    5809976497154605468701306609474819930552003330843825258323469890710167247355080563053240\
    7726165536090692996705841773084556495296913607112971933667644757")
    ), (357, 191,
    (certificateNumeral% "348798374735113060204565445657552672708790566247754814467260579787992\
    8535442579664427580676915381898350814679017529764885597076276013119749723658966428926926\
    8672321823097071653798175762136650527546332070257012668335033017872861345017364332997428\
    28524785046132057276716116167808787361570517238326954")
    ), (450, 222,
    (certificateNumeral% "359177849867179333169972817176428364087728571537812002947726476113980\
    6976123678395449843218771018300425171119594198475732320629298539522414237477463715802534\
    254814929617454289827155512455172292065375705279557411737391624844417619074538799104000")
    ), (45, 467,
    (certificateNumeral% "328350051636620660102325334167863448375664493920545388899569111702047\
    6814291434217617855521240409636733885665858901")
    ), (227, 285,
    (certificateNumeral% "128817917433908611489845063031066244809964244323547833288574508381717\
    3047429853474845397922193974192654154538677167392392455026220347662551914302891155693582\
    898993604941141")
    ), (429, 329,
    (certificateNumeral% "119747452729978962955807285277913855325477524087147601954744607940524\
    8557242532055405970320321993906021772049238084936860496354451473116208904124661864783561\
    4789501113178839981510991186056404128022500492508972257754351476290099128494127305978491\
    3366117758423395776247218808073570931823785989616924798220238848")
    ), (264, 254,
    (certificateNumeral% "119453052916149557896396921630317028166487759852514641861332752051402\
    23312960858375364679964115238152865")
    ), (260, 252,
    (certificateNumeral% "174580832421127566400703450497471954784887575788963455439108872965127\
    13580824930959377440492404822171471395648680320378715825368244722096284418813810005")
    ), (331, 181, 0), (0, 512, 0), (444, 68, 29037428643920082215541299834177554044245), (87, 0,
    0)
]

/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) :=
  scheduleChunk0 ++ scheduleChunk1
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice020.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice021.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice022.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice023.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice024.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice025.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice026.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice027.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice028.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice029.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice030.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice031.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice032.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice033.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice034.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice035.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice036.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice037.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice038.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice039.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice040.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice041.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice042.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice043.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice044.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice045.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice046.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice047.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice048.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice049.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice050.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice051.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice052.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice053.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice054.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice055.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice056.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice057.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice058.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice059.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice060.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice061.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice062.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice063.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice064.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice065.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice066.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice067.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice068.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice069.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice070.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice071.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice072.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice073.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice074.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice075.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice076.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice077.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice078.rows ++
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice079.rows

private theorem leftEnd : EN.Certificate.ReplayResidualRows.Merge01Part0486.rows.drop 28889 = [] :=
  List.drop_eq_nil_of_le (le_of_eq (PrefixCheckMain.add (PrefixCheckMain.add
  (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
  (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
  (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
  (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
  (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
  (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
  (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
  (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
  (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
  (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
  (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
  (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
  (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
  (PrefixCheckMain.add (PrefixCheckMain.add
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice000.prefixPageLength
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice001.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice002.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice003.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice004.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice005.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice006.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice007.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice008.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice009.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice010.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice011.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice012.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice013.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice014.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice015.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice016.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice017.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice018.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice019.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice020.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice021.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice022.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice023.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice024.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice025.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice026.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice027.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice028.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice029.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice030.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice031.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice032.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice033.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice034.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice035.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice036.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice037.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice038.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice039.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice040.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice041.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice042.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice043.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice044.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice045.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice046.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice047.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice048.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice049.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice050.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice051.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice052.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice053.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice054.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice055.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0486Slice056.prefixPageLength))

private theorem rightEnd : EN.Certificate.ReplayResidualRows.Merge01Part0487.rows.drop 32973 = [] :=
  List.drop_eq_nil_of_le (le_of_eq (PrefixCheckMain.add (PrefixCheckMain.add
  (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
  (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
  (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
  (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
  (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
  (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
  (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
  (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
  (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
  (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
  (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
  (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
  (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
  (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
  (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
  (PrefixCheckMain.add (PrefixCheckMain.add
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice000.prefixPageLength
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice001.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice002.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice003.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice004.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice005.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice006.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice007.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice008.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice009.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice010.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice011.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice012.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice013.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice014.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice015.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice016.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice017.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice018.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice019.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice020.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice021.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice022.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice023.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice024.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice025.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice026.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice027.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice028.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice029.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice030.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice031.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice032.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice033.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice034.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice035.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice036.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice037.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice038.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice039.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice040.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice041.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice042.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice043.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice044.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice045.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice046.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice047.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice048.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice049.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice050.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice051.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice052.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice053.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice054.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice055.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice056.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice057.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice058.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice059.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice060.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice061.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice062.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice063.prefixPageLength)
  EN.Certificate.ReplayResidualRows.Merge01Part0487Slice064.prefixPageLength))

theorem rowsMatch : ReplayPlan000325.slices schedule
    EN.Certificate.ReplayResidualRows.Merge01Part0486.rows
    EN.Certificate.ReplayResidualRows.Merge01Part0487.rows = rows := by
  simp only [schedule, scheduleChunk0, scheduleChunk1, List.cons_append, List.nil_append,
    ReplayPlan000325.slices, List.drop_drop, List.drop_zero, List.take_zero,
    Nat.reduceAdd, EN.Certificate.ReplayResidualRows.Merge02Part0243Slice000.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice001.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice002.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice003.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice004.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice005.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice006.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice007.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice008.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice009.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice010.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice011.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice012.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice013.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice014.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice015.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice016.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice017.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice018.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice019.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice020.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice021.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice022.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice023.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice024.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice025.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice026.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice027.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice028.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice029.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice030.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice031.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice032.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice033.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice034.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice035.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice036.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice037.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice038.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice039.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice040.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice041.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice042.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice043.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice044.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice045.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice046.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice047.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice048.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice049.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice050.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice051.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice052.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice053.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice054.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice055.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice056.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice057.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice058.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice059.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice060.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice061.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice062.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice063.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice064.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice065.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice066.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice067.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice068.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice069.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice070.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice071.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice072.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice073.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice074.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice075.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice076.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice077.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice078.checked,
    EN.Certificate.ReplayResidualRows.Merge02Part0243Slice079.checked, leftEnd, rightEnd,
    List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Merge01Part0486.checked.append
    EN.Certificate.ReplayResidualRows.Merge01Part0487.checked).trans
    (ReplayPlan000325.sliceCoefficients _
      EN.Certificate.ReplayResidualRows.Merge01Part0486.rows
      EN.Certificate.ReplayResidualRows.Merge01Part0487.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Merge01Part0486.keysMatch.append
    EN.Certificate.ReplayResidualRows.Merge01Part0487.keysMatch).trans
    (ReplayPlan000325.sliceKeys _ EN.Certificate.ReplayResidualRows.Merge01Part0486.rows
      EN.Certificate.ReplayResidualRows.Merge01Part0487.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge02Part0243
end

section
namespace EN.Certificate.ReplayResidualRows.Merge08Part0002



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0004.source ++
    EN.Certificate.ReplayResidualRows.Merge07Part0005.source
/-- Consecutive entries of schedule, part 0. -/
noncomputable def scheduleChunk0 : List (ℕ × ℕ × ℕ) := [
  (512, 0, 0), (512, 4,
    (certificateNumeral% "298445149342376664369122932064584184292046959394718864614092908172017\
    1375677262083257855580547781359725626890583802428789257252021333088459353912422725644642\
    9902872931862434079073610675988121094049828224467237285842271109373260439307192606242129\
    521794696862125370772168741242001505421652169932203160271585280")
    ), (506, 117,
    (certificateNumeral% "746690058278006835085054182375721444422696386758417629208757040828067\
    4827186333411872789534796938574450721355573323768714814346759321526383455198034063038852\
    8479641529956194892365123231037527980746107373825905283309246181559896524127537579855226\
    64072070492742079166957960250326211067424034451669984417055398")
    ), (511, 16,
    (certificateNumeral% "119378424071137460330266886171107977410680747948528742984935352599868\
    8460393698645064846262823555951425640036681944709761093293090852420380031688562223755179\
    5381369896621968469044126922579470092343848188211966692673399774243505404491493386219358\
    7129113863723019739753010627215377924021597581270536979637862400")
    ), (457, 237,
    (certificateNumeral% "705695812972003986550978998125211383336551920937853468366503408554117\
    3230553487215685560262235153629769171581202646950225899328685867314158529411784960999793\
    3197872879068901454523620060111897845064865694009070852649051769631458546696474554228396\
    41307438769237232326201018611790033421382315933210143009290")
    ), (388, 246,
    (certificateNumeral% "364233407365714171788932627948723234672913774122529592491689563326181\
    8851855638211074271198656535326115203155030738663313466044999104074931022399492202351768\
    1701311978492789661847903554454831006543115361817945591033459509766989003483651646685184")
    ), (478, 115,
    (certificateNumeral% "694810783491744983485532460629388537741811009029812302273976316946854\
    8368608584100553524485469019968263563228373843554709291492545540311737287963750399191463\
    7550948993874228095918091547133875120453730508129152481564993533242186853014217795954651\
    600687327290442036407720934291328063563811809667089052991488")
    ), (403, 182,
    (certificateNumeral% "442797833530840716990917952405700140395429139539412907264097211519847\
    9773551493065139534704147740366865332724215395809611560484144625732428214962411074192009\
    721996552574457966516427308408105622978942267847329715744317108163717398717431545856")
    ), (481, 70,
    (certificateNumeral% "866733228105447210808181217572137010636982497204937211512902748545787\
    5509057631240719637425073245971271475365195199390327945943399147067444760749928233158367\
    4693319942725005207870544080949107399886616245257394287272672784662771232703537915559972\
    188669383618273044594688")
    ), (486, 129,
    (certificateNumeral% "180324533294296820491955051905285484995214354275065506722637903737885\
    7508042341172605966852051145128654622196380567124829647828835259518702909228561897457086\
    4698887552071138876450615906318143695847907427524598803274011317423734059469082306939259\
    9970612170800746760910143488")
    ), (490, 254,
    (certificateNumeral% "219172329183340988145337404578323969704852596385796705262312331855648\
    5296635356569853749736176483829181884970408139500436885214441247783212111522223988991497\
    30962108067455176611570849977451329196205915064936612")
    ), (418, 382,
    (certificateNumeral% "119846208795925816307038150575156456948672518071260494040246815135921\
    8327636404348942381529123786332105211099203078676449738343190965163607900045922745017212\
    7060676588034563794022042289915432994704911099971186599827143871516073794753734029677606\
    2261256035228507514114093103495123392318788032476515525100964136")
    ), (450, 186,
    (certificateNumeral% "712187608961958514649540387617919853868915946302923070704178802758912\
    1505257489627736302295781595807811958496375448517884501549603602391834308048869940195419\
    4312737248539822318385596460959624286265534561544480877779571671373582916528731083527491\
    01790886647570217827147252532953269274708761018838282143402")
    ), (450, 138,
    (certificateNumeral% "295856991630831789074596816857504558472060626916773084983208232751026\
    8851106065654706856724097106037035388622449658059672626989002061355493543766985926632453\
    2205193331208189179164213881820735620877373217593795974213869506204339230614926046127531\
    871583872116804263137582271399980461399618865674719287018826368")
    ), (442, 225,
    (certificateNumeral% "102751004174421865586514768127425085945053702668079331154874885871799\
    0143429394495230416251262316255902862234122723362175665699858530784352258672301453302314\
    0414093534569422562004889829549778184292937345111389991994830281370558117572417531269886\
    4836077476416015139282254741966582900971820468489517817810954794")
    ), (341, 462,
    (certificateNumeral% "170141436254788427979333244338915941389741570318790418076925445137487\
    7215525307329919882550791926690630770205502508825457683841666646686964374236838226493996\
    8401168699200302781835496298866239253655279060088076978909587782027380577102745823109352\
    18486295316314972717942143886922239461077787147064666")
    ), (232, 384,
    (certificateNumeral% "499187807031569084768284475959804101509398933466273355723143218529925\
    2928630467884746728919874691475657095988231954674361278586323739171284150168806528877239\
    6927692975931560256915543362827436722458349654351983807774846080529389283280347334823398\
    19894883166979413")
    ), (458, 201,
    (certificateNumeral% "468127818364086915113680758521012571988429782891210889780185145033050\
    8961871098365306052568603677004238909024283232287006642885270816156021574068898880729628\
    9531077501075934357366961832460320928764845622372189110240870749707154130692528711918247\
    0371626022736935984752642133718321162522883962162162362875904")
    ), (401, 363,
    (certificateNumeral% "704969228208409830213169337342744283925619127965194410406846169150665\
    5995173835998306614033520059172461765620870863920747796688745813912792562634723421872946\
    7547215328961676432926542197095515022013547618779721024118042603100894740928958880391611\
    39339205339958694232616729449853972215108538867083728562159616")
    ), (483, 207,
    (certificateNumeral% "468147914380851698793809134456290363181295489205223495153442430310719\
    7894438313871654469212928436003819181744654396694895445142034878085174493759827275232782\
    6929444527977441529854433421698027725550342667187082546761847756562224993023487348660582\
    6005449263223349387306857502605108284196907321937275590628693")
    ), (368, 321,
    (certificateNumeral% "141052561697973065318349362359710180934258462793815499901100893685532\
    3499191042501800997310099743889196686734433376582300997295469665493834556388932097771254\
    0643812723977091002567735551162433738548193696997601217446703664141011337569402422162359\
    53648470992786193543755143792437893929403141412880384")
    ), (330, 304,
    (certificateNumeral% "438317904027674901430853703458280992131957990786505628858408053327426\
    6486687445709912820035892967746374799144089342970818442858425902576805383434795419109620\
    98680934477133671208064208965373665622710685623735637")
    ), (451, 259,
    (certificateNumeral% "299498933393896300660898365825204946802956284042791630642724705094431\
    6917897129811940022849809207144981339259632322541376178000880029316735770431590352446743\
    8850447811632921054683958045873844518052565189559123112363164338424910671470900571561822\
    698433961797770625764282448655597901216490826533164046675345408")
    ), (442, 367,
    (certificateNumeral% "114228364368945883532345286833804189844995164801500697628499891654980\
    3404302082851576801864709023834563157218131034901109421120709219642996642502089389013591\
    5669933202410847285700861106661208828198646411304117575863809178847610589096245529988648\
    5521732934208517151007758009041327346533086668754749668326681242")
    ), (275, 438,
    (certificateNumeral% "119654097361622332474461442630600793626209637773646420444223317080620\
    4986109139680008613642128282768957517636401110629501138209972526088931370391620862486085\
    8268732568520675705628294787535046374212709469471629726273263987620662753421947434870557\
    7251616593872274124703252273181624437874337847679536014765468330")
    ), (276, 476,
    (certificateNumeral% "103797586976701092659052127081455229905774152584373526989959898300385\
    3370902879171374541290985047417554154074542665738540831823376903445886898503533281489648\
    0283598684637602328563896327789982509893393867998579755234217112201038625778643954684272\
    2105248371151096269103552888430288339761190229")
    ), (321, 374,
    (certificateNumeral% "151591068534132194714035562105045347323097661904544717171556905400282\
    7320918169931984157043944773883689523917573459799969123033243435240574115896782710234792\
    3361279506394808369018145890944514094816008414822763840412033977376786983001985130783750\
    042676523282706193768544509434288009900711338655038519479277653")
    ), (443, 192,
    (certificateNumeral% "812109058891953900465169409525756304702815383912111112688236738878749\
    3074741218266294534835426821539564746447660492762197347925026379042450392494951165989468\
    1624025559801490113909954615036140998008087145568948365111699995848320090650745970056371\
    2868691790676162875623474065249196928492901")
    ), (430, 254,
    (certificateNumeral% "119844837454571804995153302778208510220700237836244807617704330694565\
    3522168348763921475340412051787465942587502858670271306161423873017139176456566583753492\
    8618783325241320050035635819525408985735042184200874695898243828407043953654857940174727\
    7810005950072038772972194192307693729379738351832806280998682624")
    ), (349, 410,
    (certificateNumeral% "110776676329965607899532511460896024093538902226346652556687240320453\
    2173624393385446925691981017593850183570178166172923843359689549593359383419782482134615\
    4062708312362666598014850759374231146248589663812103279214269222047539402610872906766879\
    8695844928563572948893306580360818735052374710250227890825888")
    ), (154, 498,
    (certificateNumeral% "164126545058077837518711104557744327993500430731454811570675719078875\
    1462928980268480216381834090148834461749250222698945613255122249733391590881418222618434\
    2043491761038796893415678217949075979280076985707874136372891343109072267298590077365145\
    37071725992429569099972935099251038602042698254549271044248917")
    ), (272, 491,
    (certificateNumeral% "599679074217697232831594932165590056111985691244772042921895859068320\
    6656733154647467553288765392351921978841014643909133717040927653510652984813890559795898\
    6804100811115509130789413263445037684891758474761220102294541629678779867137564172381155\
    16979490973544170809166065949954190227688791417818170986419541")
    ), (304, 477,
    (certificateNumeral% "299066025964365229406126718464757529979155375672172653419713369353536\
    7642999392880522839227061999062055807020009590334287152004428501095850638011075032313380\
    3151715526957021683325402393286604317493633733620509127526338991906678517073155127683659\
    616696411916642368142970949914035962193419891711155834792350344")
    ), (375, 317,
    (certificateNumeral% "116979709122202368402415150850076565565555775458414608117774649283628\
    9622692779083457845202009280055378189649521607615832632989271223993138464627092343511972\
    1744733555277464195557998123128094064076838179057144160846066608708642265715041011310777\
    1976196079746656233608459674049883236605025697820342257079113045")
    ), (354, 366,
    (certificateNumeral% "104919579098565028734527634783881386679499678020511518262188287018298\
    1513028780630865421233429883201986065060917995957634100279631976094334627946001362985156\
    2085370934495935494122011698543207417735098546660152320674309374048700749365240291222160\
    1285781314045433302488598820570010376716487374531042899263836518")
    ), (321, 413,
    (certificateNumeral% "318102708371864682342525209376935957559591237934839691468788103986139\
    7967549747167421260719088620999810576459202594375304248050341702774166704316565745747531\
    0637016810033840430401665714651695654851256093843319393817801366641346922499887104446516\
    99314294123336436940470563056762485286426")
    ), (298, 421,
    (certificateNumeral% "118394850233588883471412935777585434963386413548461978730864018683625\
    6008621548238257186806109124485730867223703570148941117905648653660754119141741777478801\
    8864525952749426827835900466682679855472980379833493291507869215967308224395508168133105\
    5419440622791278973097158939310008065770362284674496769197167957")
    ), (268, 346,
    (certificateNumeral% "186893870653842797855401713270304976270674419441195001947653110320648\
    4228379427989545412525564396534977138221696435272652863392276378328185598184541822271846\
    9446022349620034564307026722605267039712156975561493181719020654127037879872008381227078\
    35076159444583046680878409977879975626658548735649240157104804")
    ), (247, 342,
    (certificateNumeral% "104912108507193055387474986278736195284722471065934723372824134847496\
    5493532069472460394266728226384676487832616841872485105250392972108013043978520593540151\
    3797816335739888146979711226407825592576640327736025713142822883106689339706382914300138\
    2133144697371491534124491230759820504565876197963593056838309205")
    )
]

/-- Consecutive entries of schedule, part 1. -/
noncomputable def scheduleChunk1 : List (ℕ × ℕ × ℕ) := [
  (298, 433,
    (certificateNumeral% "118791833624888546746744154749814415826471716073323573890452678337507\
    7152745856911445473223859195732179494127834246789420609018243756081584021126021205983107\
    1261187612096077633371050781586214739100128832607725280470138412810360424853936171376999\
    0905555240855135612601335502259759374112484238318018171944457573")
    ), (275, 384,
    (certificateNumeral% "102891338943317000336538402725015542815087582981214360179978138875007\
    5065605860171968733518517649421750466359669541794518589526039870391402634857613936648881\
    8459741236797423100968716430853320118680777469966939109248476635247117585580662294348900\
    4755131848294855689656392716445916789274467401210401743349743616")
    ), (253, 448,
    (certificateNumeral% "119845948477623644141974153317935754981136622551413344441034767645824\
    6513028658543988852711383739254909819999387094276426768298681331128213901965137956167350\
    7384471189471513398655614034037916503986990491385521288199430474195087616603859194866487\
    5449037747009313819745918724129676730768285615166141012868504210")
    ), (270, 421,
    (certificateNumeral% "697034140136223105668024940207374855683839771300729140850732611535210\
    5094154914550145200471192569354283983884866416716804772162271035520407059993246809697779\
    2252197105505760495528371208282052432980008637505461017088825928371846811193855959856444\
    80324960602807714408662597933820389931657738439783521539410")
    ), (357, 399,
    (certificateNumeral% "727025461216921738199554922769452697614112650420428079812094205860995\
    1627947844337077911026358805767471432474907379080208429018734438624339283763824353746612\
    1042185636797747912741995998144245219335521065722870100038575624508159539129435669324330\
    91870121207913301534109957771021232471147239353487432489194837")
    ), (375, 349,
    (certificateNumeral% "297384891575565852855678926026148883032302876960207375945859839745548\
    5493042762740428775314848148310852824722923862751408496274656492717641244518229707661315\
    7497240166563738404605210493121956627660857083875580282122773683431864065940236985957994\
    153091940587704334512876409533940284180645385981966641230402837")
    ), (270, 374,
    (certificateNumeral% "283985603996752587575923991694031436158168708817546754890351793508723\
    1868881855316855117330335426456587623744337280863669689649213040980596770453982323429512\
    7749812514758005903523630791003162969696504370601375053633775131026235278435810436793155\
    733519393047407718290594722811109484655196756441889329423530")
    ), (361, 331,
    (certificateNumeral% "223230906608064104271738725466169573535904406323204919408777331700803\
    8515571844294161458550973005372554340979389651798405808197682846992733693591372597197901\
    9135624245534436535884865034293328468037683199034401390242766660601637270510957155486483\
    3730540415577970845522454465403558247188015023633204561")
    ), (439, 191,
    (certificateNumeral% "562328253330905977064521781431176955067719464858342308802117717752074\
    4911071384881185900646174556685018839830303229709062716173496943058658992784354165289388\
    4094868395960909575768067418537589676411239977371083836985428512650480230578498111963471\
    11055380466583073407939530975986533707487382441655672684675072")
    ), (512, 145,
    (certificateNumeral% "219458408941867744306250584096089317435781116448373837729109315037155\
    8691878576491061280242231838711859254857217819086145321385053240477527380643864246672186\
    2059273750194432610819914247218516355085091085689642063389143349801071634811380703919972\
    996189804360546481947122332276357373528171367654785762197632")
    ), (512, 268,
    (certificateNumeral% "119844751739109856863902952272349646755192244041568856219877134944112\
    7785955864258196660267549566640129958656846391400514468288824193264987885374612294397869\
    2756132306503725466582533546267049519146641842218927659704941859721320647332322232309664\
    5661600606263071825480647559605781238673297139006811310320157186")
    ), (512, 247,
    (certificateNumeral% "898901442066728606731764523821220134288134900841380729545949476002106\
    3416153850577700835677502666813101878994097323529826583234358824384710581567833511421778\
    5044627635675171350243582517537176583840069306742769687884769453998397350129186437040600\
    283639258138666272760843272391705942378096837967173500722129578")
    ), (317, 418,
    (certificateNumeral% "105043184767932013368517545197569021160756196690096881862812113895836\
    6733201465188934292900847946214537247869775869181170075518622797628939768112538862197448\
    5952415265024139883345573690277240049202001227409053698689430380482896912043505847796009\
    0557919863117932727693216439459902859713915804895051696971459104")
    ), (347, 426,
    (certificateNumeral% "116993423637847927813714193922774878160535691901549045112649493461063\
    4957420555072889869298169196346406757925444189416352187268647417132545669493666610459389\
    4234425503293534087216876725147137136960300147715724554875835194133563943560056598677360\
    0980152773718773359603318081362695824404390278431626312159946069")
    ), (317, 408,
    (certificateNumeral% "112445371314634977011448012361381019249689102720787893549144677456190\
    1071380638463025622080088872057289114893330698003746265352803427827548472801499163178805\
    6117283892271037745477013184540564324892033816189075822632376447577424507602905926244217\
    1981982458328692264934228623892992109314169995443234988913953112")
    ), (318, 431,
    (certificateNumeral% "169352627730223778705825320295135455004281974015418800125470521957343\
    7557105791184712259250022798056774650889907828702338397164536635051310476530620113652404\
    7198265064385420654612773202242156732042568464551349262067517661933958103006028861887137\
    50710388850122968750235252425015676863401869581942125336472234")
    ), (387, 432,
    (certificateNumeral% "108609937730974577015392613307691593411836959107461986023923354744554\
    0145605273119150581068628345818870421290843800898816462833351577102132176597163124758352\
    4167861539473487203787182794395209577991669779434552646947592031363331130762179464508913\
    0139261567985580690966301734046950012567292945682441078698289514")
    ), (370, 435,
    (certificateNumeral% "973750015052118670614754352711533721009177393549538804662146997948828\
    0866952575223524944174549802763488564299065851626804820336132256341182504552315917163624\
    8374125635395205262819853490126315071196921113399723171578659114730658597126892536564426\
    060328387101480306679714339253119761673004986544480257235921578")
    ), (366, 410,
    (certificateNumeral% "945400841636002556703588352169560404055910313545610348489464922128438\
    8919176851833460921174269839145717313976816473813541807496347896497359614212602707585676\
    9159935921271798720121205758848259422210145481816108695754692303184037401167505341214438\
    490354896689594685207137751613079119363423917295572031427471882")
    ), (391, 378,
    (certificateNumeral% "119829567739930566073197632306597533461241635234854253309567836233038\
    8934639041515282671469324116282826391655729245157658932636089028393323069084209786362006\
    6280460103864708121087563690791091516610954038887157234939649471695824367916403173504120\
    3678200520397491635175720545533894395990205178235262640059995544")
    ), (332, 436,
    (certificateNumeral% "285128614528436138798286297353656347424962746840543555062225909785008\
    5302084585160459013802434013871874564065894533206123621643287198131221853221937293791862\
    1946909490019279050999767583523685052411453501785306425670602704864155382433858413584651\
    800544913579002748419539989844802489551134056357412512503343638")
    ), (427, 314,
    (certificateNumeral% "107807914151274234383988037662219713025958050986546681159097873285702\
    8371616642774372782022633274638274100730502943869503982887025008741320842049904495509585\
    7076021870322879436462254968135033280795797385530065287511955645325700592850337879733361\
    3444824742053691545163213975356598656489710285255946570823663785")
    ), (405, 358,
    (certificateNumeral% "224766557563548064976413936942321107243675225311360849856446943945428\
    8081206205385098253358986739542461483739357867807480705179028461295874661197342871665868\
    9091517853294683649866360744711460761171454709068690866083382922304723863624814916405883\
    292627032913313413261832643887428575680591881447765093251635234")
    ), (411, 350,
    (certificateNumeral% "140995691199429819052718870895629676859038677956603275637080445721723\
    1073312911811242383813811594265917196303761140989384912941782928832678786242402576241147\
    1499964599341038262439504063788219620979226030644248135101129580447391662783615121354881\
    48467407529155570238350670992962609802472781128547608601921058")
    ), (411, 295,
    (certificateNumeral% "108555398471777031457733220956283276571559652650399233957042157563449\
    2660745530191198629219994088753235580146354164963706219633495548358046172613506342580361\
    4104660817191965041527287160145826237341272914875590079863382849916566305786495261132152\
    4063590176312543360607321460041121627773282973259662315583738376")
    ), (395, 332,
    (certificateNumeral% "297745738065684192844404592839668131070686978210278759148367073469151\
    1849174596256447413567430411405663344036051227002079355226172354767630808575572819901962\
    0599515264990259882880985201907494801206527567959525393944050744334100193261182061450910\
    006061643036962625641941825817068233890262266927557994353150310")
    ), (419, 388,
    (certificateNumeral% "119471330983843314438216671817848176273806963525639018553748991286761\
    4831845576976580431339448188909691937328160238594069989202998518327333601764718637410026\
    4325721417010444122524026776189816931314325742188535854287088028699442054356482117462527\
    2071107470064156858509102658949499927799188443170054955183155802")
    ), (420, 400,
    (certificateNumeral% "740086887229352333623059053984182743609895572139388520280033793787718\
    5197959659000048909851300886264318070942714820459382747307430710305392331973837169440370\
    5772771332852614247875391029208974353494130170395219177187782093216049093773775073408461\
    69178086462972322313925959000493358339304060090893225429084288")
    ), (448, 321,
    (certificateNumeral% "119824082157557704336615705825927384866169875645957961892309321441272\
    2706425104929212839535938843246311476274785061191978763443521889665165938513952699398612\
    6376979150188579678800559746560645377765351440653271031501540671079597545303046035369801\
    5677806342659094204535930216701996846583403201855314850585665561")
    ), (433, 355,
    (certificateNumeral% "902375745169298305937571902632369307038348946383523467726522767158064\
    9316861502115170888021351715197954637433245741980229043584262761120878390684488715348827\
    0874182307525630476911093606932133474362616102742388498709423662263650691529822621577731\
    175292277731100737606682532951454330874880091295149594904271142")
    ), (455, 387,
    (certificateNumeral% "107905488513510063266511133648477675892336551471776340909791350712963\
    3195312091254602742679870199626807736890826140644191540805290843641134377513822721540323\
    0153596998639193038964725354647575712302000330188230163764110008692291258605687235740994\
    8807577342998151133112070571734972692651728593524059229674185256")
    ), (71, 49, 14823423878870496165918638278379161063696038)
]

/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) :=
  scheduleChunk0 ++ scheduleChunk1
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice020.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice021.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice022.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice023.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice024.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice025.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice026.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice027.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice028.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice029.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice030.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice031.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice032.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice033.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice034.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice035.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice036.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice037.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice038.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice039.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice040.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice041.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice042.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice043.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice044.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice045.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice046.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice047.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice048.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice049.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice050.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice051.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice052.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice053.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice054.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice055.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice056.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice057.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice058.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice059.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice060.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice061.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice062.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice063.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice064.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice065.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice066.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice067.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice068.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice069.rows ++
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice070.rows

private theorem leftRowsEnd : EN.Certificate.ReplayResidualRows.Merge07Part0004.rows.drop 27051 =
    [] :=
  List.drop_eq_nil_of_le (le_of_eq (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice043.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice044.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice045.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice046.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice047.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice048.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice049.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice050.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice051.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0004Slice052.prefixPageLength))

theorem rowsMatch : ReplayPlan000325.slices schedule
    EN.Certificate.ReplayResidualRows.Merge07Part0004.rows
    EN.Certificate.ReplayResidualRows.Merge07Part0005.rows = rows := by
  have leftEnd := leftRowsEnd
  have rightEnd : EN.Certificate.ReplayResidualRows.Merge07Part0005.rows.drop 22297 = [] :=
    List.drop_eq_nil_of_le (le_of_eq (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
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
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice026.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice027.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice028.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice029.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice030.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice031.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice032.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice033.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice034.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice035.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice036.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice037.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice038.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice039.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice040.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice041.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice042.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge07Part0005Slice043.prefixPageLength))
  simp only [schedule, scheduleChunk0, scheduleChunk1, List.cons_append, List.nil_append,
    ReplayPlan000325.slices, List.drop_drop, List.drop_zero, List.take_zero,
    Nat.reduceAdd, EN.Certificate.ReplayResidualRows.Merge08Part0002Slice000.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice001.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice002.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice003.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice004.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice005.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice006.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice007.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice008.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice009.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice010.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice011.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice012.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice013.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice014.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice015.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice016.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice017.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice018.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice019.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice020.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice021.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice022.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice023.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice024.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice025.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice026.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice027.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice028.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice029.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice030.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice031.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice032.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice033.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice034.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice035.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice036.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice037.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice038.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice039.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice040.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice041.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice042.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice043.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice044.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice045.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice046.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice047.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice048.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice049.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice050.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice051.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice052.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice053.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice054.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice055.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice056.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice057.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice058.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice059.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice060.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice061.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice062.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice063.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice064.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice065.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice066.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice067.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice068.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice069.checked,
    EN.Certificate.ReplayResidualRows.Merge08Part0002Slice070.checked, leftEnd, rightEnd,
    List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Merge07Part0004.checked.append
    EN.Certificate.ReplayResidualRows.Merge07Part0005.checked).trans
    (ReplayPlan000325.sliceCoefficients _
      EN.Certificate.ReplayResidualRows.Merge07Part0004.rows
      EN.Certificate.ReplayResidualRows.Merge07Part0005.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Merge07Part0004.keysMatch.append
    EN.Certificate.ReplayResidualRows.Merge07Part0005.keysMatch).trans
    (ReplayPlan000325.sliceKeys _ EN.Certificate.ReplayResidualRows.Merge07Part0004.rows
      EN.Certificate.ReplayResidualRows.Merge07Part0005.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge08Part0002
end
end
