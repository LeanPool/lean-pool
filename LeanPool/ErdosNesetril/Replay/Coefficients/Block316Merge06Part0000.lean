/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Certificate.Numeral
public import LeanPool.ErdosNesetril.Replay.PrefixCheck000325
public import LeanPool.ErdosNesetril.Replay.ReplayPlan000325
meta import LeanPool.ErdosNesetril.Replay.ReplayLiteral
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Replay.Coefficients.Block316Merge05Part0000
public import LeanPool.ErdosNesetril.Replay.Coefficients.Block316Merge05Part0003

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

/- ENReplay.Coefficients.Block316Merge06Part0000Slice000 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice000



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block316Merge03Part0007Slice000.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block316Merge03Part0007Slice000.prefixPageLength

theorem checked : ReplayPlan000325.merge 512 0
    [] (EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.rows.take 512) = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice001



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block316Merge03Part0007Slice001.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block316Merge03Part0007Slice001.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.rows.drop 512).take 512) =
      (EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice001.rows.drop 0).take 512 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.one 0 512
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice001.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice002.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice014.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.rows.drop 512).take 512) =
      rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice002



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice002.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice002.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.rows.drop 1024).take 512) =
      (EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice002.rows.drop 0).take 512 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.one 0 512 (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice002.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice014.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.rows.drop 1024).take 512) =
      rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice002
end

section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice003



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice003.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice003.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.rows.drop 1536).take 512) =
      (EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice003.rows.drop 0).take 512 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.one 0 512
    (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice003.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice014.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.rows.drop 1536).take 512) =
      rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice003
end

section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice004



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice004.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice004.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.rows.drop 2048).take 512) =
      (EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice004.rows.drop 0).take 512 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.one 0 512 (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice004.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice014.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.rows.drop 2048).take 512) =
      rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice004
end

section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice005



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice005.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice005.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.rows.drop 2560).take 512) =
      (EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice005.rows.drop 0).take 512 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.one 0 512 (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice005.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice014.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.rows.drop 2560).take 512) =
      rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice005
end

section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice006



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice006.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice006.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.rows.drop 3072).take 512) =
      (EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice006.rows.drop 0).take 512 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.one 0 512
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice006.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice014.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.rows.drop 3072).take 512) =
      rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice006
end

section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice007



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice007.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice007.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.rows.drop 3584).take 512) =
      (EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice007.rows.drop 0).take 512 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.one 0 512 (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice007.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice014.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.rows.drop 3584).take 512) =
      rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice007
end

section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice008



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "1597105608401 -50 43119620;-265429501\
    01401 -52 43119618;-29513774385623 -52 43119616;-6761459519469 -51 43119087;1701536896243\
    1 -52 43118927;-13118657270523 -50 43118925;-41566702280189 -52 43118735;-1237711451443 -5\
    2 43118733;-1174079517235 -48 43118730;66095122631581 -52 43118725;15056480816297 -50 4311\
    8724;-22500421112069 -51 43118671;-19298663599571 -52 43118666;-11193813067153 -51 4311866\
    0;-26558749555675 -52 43118659;-19496831557957 -52 43118658;3085192231119 -51 43113807;-30\
    444889242543 -52 43113805;-14403329524633 -51 43113802;15837359324313 -52 43113679;4849351\
    136895 -50 43113674;970668605745 -48 43113615;26811419623411 -52 43113613;61696359976493 -\
    52 43113610;1092084997939 -52 43113606;-3560445092629 -52 43113605;-4579892440073 -50 4311\
    3604;776812269219 -47 43113551;2467338202425 -51 43113546;-58718736956065 -52 43113542;-86\
    94664605305 -52 43113540;45747172939 -44 43113538;13940308386985 -52 43113487;-16306733216\
    067 -52 43113485;-37845056404283 -52 43113482;-15387513258145 -52 43113478;-1815632145524\
    3 -49 43113477;-7071662643075 -51 43113476;-66824152552631 -52 43113474;16321445811825 -5\
    2 43113473;-1447178537227 -51 43113472;-61926884428059 -52 43111855;-19959697293879 -52 43\
    111759;-3838117659727 -50 43111757;34742549131793 -52 43111754;-2275685920457 -51 43111631\
    \x3b5451916582117 -52 43111626;57246235323527 -52 43111599;135599049310911 -52 43111597;36\
    233995266395 -51 43111594;182475419605901 -52 43111590;7075438871489 -51 43111589;51310006\
    777225 -51 43111567;-3801421063727 -47 43111565;3246320088673 -49 43111562;-6196640009825\
    5 -52 43111558;98997245307939 -52 43111557;9496175250807 -52 43111556;-13376992800249 -51 \
    43111503;-29578820438355 -50 43111501;-11505491242917 -51 43111498;-90114749270001 -52 431\
    11494;243439321064809 -52 43111493;76174356499097 -52 43111492;-11220473093607 -52 4311149\
    0;348109247051 -47 43111439;-249293888781597 -52 43111437;19112024823625 -52 43111434;-365\
    13563669413 -49 43111430;34306777148569 -52 43111429;1026600109533 -48 43111428;-605530009\
    73515 -50 43111426;1691904408407 -51 43111424;1724715619877 -51 43056461;3931664036309 -5\
    2 43056458;16816119271723 -52 43056141;3080967082591 -50 43056138;599098016917 -51 4305613\
    3;-32515143668877 -52 43056129;-19622037990811 -52 43056128;2807162080291 -51 42991023;-37\
    08972788121 -52 42991021;-404442299245 -49 42990799;11317568793717 -52 42990797;5156124897\
    313 -52 42990765;-15650018382501 -52 42990758;138469015787 -50 42990757;18798835165043 -5\
    2 42990639;5299125443497 -51 42990637;-1927199077949 -50 42990633;1087808122555 -51 429906\
    31;377868797533 -50 42990630;11488629403729 -50 42990629;-10316873826193 -51 42990628;7850\
    884657939 -51 42990626;-27771963734399 -51 42990625;5255919844769 -50 42990605;19945563024\
    5 -47 42990597;2304946610061 -50 42990593;5606794068779 -51 42989999;2489521070783 -50 429\
    89997;-3403705757935 -50 42989775;-7340920816291 -50 42989773;12943092893591 -50 42989741;\
    4188535637769 -51 42989734;-4889698283685 -51 42989733;-5891798006773 -51 42989615;-164263\
    3348143 -50 42989613;-922776071717 -47 42989609;1754120458075 -50 42989607;-6805338895031 \
    -50 42989606;-1818663919199 -51 42989605;-1525115410093 -51 42989604;19727080169003 -50 42\
    989602;-13003077001133 -51 42989601;-796583726739 -52 42974703;7883260587917 -52 42974639;\
    -7723851108207 -52 42974447;-10713166571671 -52 42974445;15768464541 -45 42974415;-6375715\
    6583 -48 42974413;16697957581 -42 42974383;-9131178133333 -50 42974381;12460034555699 -51 \
    42974375;681917273761 -51 42974374;1980814984939 -50 42974373;53692681331943 -52 42974287;\
    9806152199311 -50 42974285;745455770189 -52 42974280;-834322777361 -52 42974279;9965530527\
    177 -51 42974278;6176886807567 -50 42974277;3646135069409 -50 42974275;14765776501963 -51 \
    42974274;2236620383031 -52 42974255;8856438746903 -50 42974253;50562133022303 -52 42974247\
    \x3b6109993386417 -51 42974246;2686483928359 -50 42974245;11530350376989 -51 42974242;-612\
    6238362507 -51 42974241;-2457592214999 -50 42974223;5172713036697 -49 42974221;13241443457\
    097 -51 42974213;6321402427087 -50 42974210;21890631218931 -51 42974209;2802982043703 -51 \
    42973679;-186231221485 -47 42973615;-12486579583653 -51 42973423;-6583745191039 -51 429734\
    21;-8240517005157 -50 42973391;3734953395613 -51 42973389;1432732261297 -50 42973359;24624\
    93753627 -50 42973357;-14451321765289 -51 42973351;5171249833251 -51 42973350;54643159015\
    9 -46 42973349;-1335948312099 -49 42973263;16712754564007 -50 42973261;-62665166980229 -5\
    1 42973256;15711084148955 -50 42973255;-284438785735 -46 42973254;33078719686665 -51 42973\
    253;-50179181756909 -51 42973251;-8963477428901 -51 42973250;552792016515 -47 42973231;248\
    17361984325 -50 42973229;-20581115687053 -51 42973223;15563289703351 -51 42973222;-2268806\
    2598553 -51 42973221;-1365025107853 -48 42973218;-3452041638277 -48 42973217;842691194621 \
    -51 42962415;2577230787281 -51 42962351;-1723845488121 -49 42962223;-74600785305 -51 42962\
    221;2359259960983 -52 42962217;9746972661811 -51 42962159;-18792767360035 -52 42962157;646\
    8246737439 -51 42962153;-2455829440997 -51 42962152;7250186450981 -51 42962151;-2313585724\
    69 -50 42962127;-182018944083 -49 42962121;5394444451193 -50 42962119;10695980827677 -52 4\
    2962095;-7404258314507 -52 42962093;-4474218837051 -51 42962089;3923368007325 -51 42962087\
    \x3b-7628379261453 -52 42962086;1386671563951 -51 42961967;3422415974807 -52 42961961;4158\
    54030297 -48 42961959;1581013779521 -50 42961957;-38107924977915 -52 42961935;-67372841708\
    61 -52 42961933;-844884733863 -51 42961929;67541427281 -51 42961927;6129880582733 -52 4296\
    1926;406416296367 -52 42961925;301435058233 -49 42961921;-15459580835929 -52 42961920;-515\
    3401075807 -50 42960303;-536187101007 -49 42960301;19143044745599 -52 42960079;11144202101\
    363 -52 42960077;-20284842183985 -52 42960073;21040095399643 -52 42960071;10901114352145 -\
    51 42960070;9125803698157 -51 42960045;110233199944401 -52 42960038;-16308537745067 -51 42\
    959885;-57585951278901 -52 42959878;23920839975713 -52 42959877;-16991129587869 -51 429598\
    72;12712433151667 -52 41942380;-244245951229 -52 41942379;-5115421759215 -50 41942155;-130\
    83020958939 -51 41942154;-504982646635 -48 41942153;-14049654667599 -52 41942149;-12431589\
    18935 -52 41942148;4976226481385 -52 41942063;7280220381835 -50 41942059;-27991029898179 -\
    51 41942057;-10705250186149 -52 41942055;-2359274873803 -52 41942054;14454913486009 -52 41\
    942052;-5019678752795 -52 41942050;326073822507 -52 41942049;-1046934824729 -50 41942027;3\
    779524099227 -52 41942020;-13720528756313 -52 41942017;2225989438167 -50 41941356;62632116\
    371 -46 41941355;485803949467 -50 41941131;-2258522954529 -51 41941130;170107035295 -45 41\
    941129;-2981347360371 -51 41941125;8138417413643 -52 41941124;3418438631221 -52 41941039;2\
    269958851321 -52 41941035;-1410150856599 -51 41941033;-889348071837 -48 41941031;657306649\
    9 -51 41941030;-8937271795611 -51 41941028;-615017706605 -48 41941026;235260242183 -49 419\
    41025;-4212385403459 -52 41680271;1307078713715 -51 41680268;4042699836785 -51 41680236;24\
    25725312859 -50 41680235;31716464491709 -51 41680172;31457276079003 -52 41680171;922590362\
    6881 -52 41680170;-15591937233975 -52 41680169;-12623314081663 -52 41680079;-2718287045503\
    1 -52 41680076;23455552832851 -52 41680075;-4944010716877 -52 41680073;-18379623878347 -5\
    2 41680071;947030216963 -51 41680070;64624186887651 -52 41680012;-12032823654627 -52 41680\
    011;-46239251284739 -52 41680010;-1567623611659 -47 41680009;-90107056702401 -52 41680006;\
    -26196860122455 -51 41680005;-2863290130329 -50 41680004;-1276734958159 -51 41679980;-5414\
    178237245 -51 41679979;9920157095651 -52 41679977;-251493178029 -47 41679974;1807525125690\
    7 -52 41679972;338781966925 -49 41679971;18933435449571 -52 41679919;5340666070641 -52 416\
    79916;-107444875153 -51 41679915;-15579608175979 -52 41679913;-338156626649 -46 41679911;3\
    031521211015 -51 41679910;-12745337540233 -52 41679908;4094130264731 -50 41679907;-1424587\
    5385615 -52 41679906;490234711563 -48 41679905;-12048205377223 -51 41679884;1128668779241 \
    -50 41679883;3092568427617 -52 41679881;-1451344201793 -49 41679878;-8841573966203 -51 416\
    79876;-656529561921 -48 41679875;-9549834836667 -51 41679873;7242253064289 -52 41679247;-1\
    189898048023 -50 41679244;-45760560629329 -52 41679212;-2182415039441 -51 41679211;1823841\
    6012787 -51 41679148;54962973320545 -52 41679147;-16846999569469 -52 41679146;-51807999567\
    611 -52 41679145;-28885102376945 -52 41679055;11112258066221 -51 41679052;821494775883 -5\
    0 41679051;-11490904007333 -52 41679049;-18274104927347 -52 41679047;5407091614811 -51 416\
    79046;-41067497861359 -52 41678988;-7317004229253 -51 41678987;-7303317050433 -50 41678986\
    \x3b-73570750008037 -52 41678985;3018755399311 -48 41678982;5827438421197 -50 41678981;-12\
    274409349115 -51 41678980;-20283470663655 -52 41678956;8492017175577 -52 41678955;-2804320\
    698037 -48 41678953;7163936201231 -52 41678950;12146189279267 -51 41678948;-2270654096007\
    9 -52 41678947;-22194674107769 -52 41678895;-21183621225415 -52 41678892;-6060254242173 -5\
    1 41678891;-20466233179893 -51 41678889;-45769961789837 -52 41678887;13976944322439 -52 41\
    678886;28071314264407 -52 41678884;13563935417587 -52 41678883;-1157484058563 -49 41678882\
    \x3b711295326325 -52 41678881;-15095551040091 -51 41676143;-5507145458599 -51 41676140;-44\
    0753072087 -52 41676139;76522617736541 -52 41675919;-1651158229023 -49 41675916;2673988119\
    9 -47 41675915;21890320777819 -52 41675914;2977410509067 -50 41675913;5532420987497 -51 41\
    675909;20082421481 -46 41675908;53899039811 -47 41675887;5333316760581 -50 41675884;-13234\
    63344115 -49 41675883;5707382832021 -52 41675881;3333879724013 -50 41675876;1354156756890\
    9 -52 41675875;1089521376379 -52 41675823;22364915116081 -52 41675820;374569060661 -46 416\
    75819;3283654446919 -52 41675817;-35449461172705 -52 41675815;23813297400725 -52 41675814;\
    3305492436231 -50 41675812;-8464255505973 -50 41675811;3878750155251 -50 41675809;54946829\
    035 -47 41675791;322277887339 -47 41675787;2557293481519 -51 41675780;-24512212563489 -52 \
    41675779;3862870151173 -51 41675777;55778938261249 -52 41675119;4926013793313 -52 41675116\
    \x3b-2467573926339 -52 41675115;33281911984073 -50 41674895;-38781008950183 -52 41674892;7\
    3577017521519 -52 41674891;-10521663253077 -50 41674890;-6914632026595 -52 41674889;764311\
    287937 -50 41674885;536257445209 -46 41674884;-11386129619437 -52 41674863;26341585097763 \
    -52 41674860;-36626512224171 -52 41674859;-4632229711115 -48 41674857;31661772373165 -52 4\
    1674852;4814310438581 -52 41674851;10410044992795 -51 41674799;15329361182695 -52 41674796\
    \x3b-121744685719 -48 41674795;29811660619377 -52 41674793;-6746874505791 -49 41674791;547\
    28096061413 -52 41674790;10500425908629 -51 41674788;12028619638969 -52 41674787;-15279072\
    934075 -52 41674785;4372000537491 -52 41672044;9947147202665 -52 41672043;48634657142089 -\
    52 41671820;36900717542589 -52 41671819;-6345829407585 -52 41671818;956938282281 -50 41671\
    817;9225903626881 -52 41671813;-15591937233975 -52 41671812;-22845917330407 -52 41671727;-\
    41867785455695 -52 41671724;11833121033325 -51 41671723;-7335621969073 -51 41671721;-62832\
    30647039 -50 41671719;4614138245765 -51 41671718;-4944010716877 -52 41671716;-183796238783\
    47 -52 41671714;947030216963 -51 41671713;-17356636199521 -52 41671692;-11647715157 -52 41\
    671691;3092568427617 -52 41671684;-1451344201793 -49 41671681;-17403249913757 -51 41671020\
    \x3b-4186642763313 -51 41671019;2560203283777 -51 41670796;687166362981 -47 41670795;-1317\
    7179626585 -52 41670794;-94098266209443 -52 41670793;-16846999569469 -52 41670789;-5180799\
    9567611 -52 41670788;-43454762662167 -52 41670703;-50555762980185 -52 41670700;-7117388762\
    915 -51 41670699;-26339303712097 -51 41670697;-7630186776743 -50 41670695;1385946368085 -5\
    2 41670694;-11490904007333 -52 41670692;-18274104927347 -52 41670690;5407091614811 -51 416\
    70689;-4039924489259 -52 41549295;-1165397893855 -49 41549167;-2249758503897 -50 41549164;\
    1307078713715 -51 41549163;918528464749 -48 41549103;-6823305028995 -52 41549099;-11595393\
    6723 -47 41549007;2842658939307 -52 41549003;14130821030905 -52 41548943;46934712837311 -5\
    2 41548939;-560011561197 -47 41548938;-16561574778857 -51 41548937;-8076640524171 -51 4154\
    8934;-2467697568529 -48 41548933;-4754992477579 -52 41548932;-2156458405045 -50 41548879;8\
    98506899439 -51 41548876;-2290178367435 -50 41548875;-2117709736279 -50 41548873;614836697\
    1841 -52 41548870;10129815935621 -51 41548868;498596202525 -51 41548867;-5353549311745 -5\
    2 41548866;5377742063785 -51 41548847;-12363538379447 -52 41548843;-482331791869 -52 41548\
    841;-805959195697 -52 41548838;-9152019247549 -52 41548836;-5148941999669 -52 41548834;751\
    7681562501 -52 41548833;-2572867744117 -50 41548815;15370261595805 -52 41548811;-731956222\
    1427 -50 41548804;-1851457079383 -50 41548802;6124805300695 -52 41548801;4267386827879 -5\
    2 41548271;4405636373779 -51 41548143;-19858018554483 -52 41548140;-1189898048023 -50 4154\
    8139;25178144169531 -52 41548079;9734746924503 -51 41548075;-14516590190055 -52 41547983;3\
    2284465919613 -52 41547979;-2073109833511 -51 41547919;-42066348677457 -52 41547915;195443\
    93648611 -52 41547914;8047640994535 -52 41547913;53750993008847 -52 41547910;2287341781044\
    5 -52 41547909;-1797982438451 -52 41547908;-19658816825531 -52 41547855;2430197023521 -52 \
    41547852;-17227531104059 -52 41547851;-4819372814113 -49 41547849;3072145333879 -51 415478\
    46;17095960048521 -50 41547844;10304099511537 -52 41547843;-12355941696291 -52 41547842;-6\
    26569620919 -52 41547823;11221240630647 -51 41547819;-4404240245717 -51 41547817;314446295\
    5339 -50 41547814;27290436596213 -52 41547812;3855120226935 -51 41547810;-1170786611139 -5\
    2 41547809;-9321694044533 -52 41547247;90895137149 -48 41547119;-7220307757305 -52 4154705\
    5;-499914066615 -49 41547051;2226716130549 -51 41546895;-11285468610467 -52 41546891;14880\
    712841947 -52 41546890;-10704644329683 -52 41546889;4808473406029 -51 41546885;-3301735530\
    911 -50 41546884;3533575792549 -50 41546831;-919197223363 -50 41546828;491461168387 -51 41\
    546827;-3014929426513 -50 41546825;-3037283145629 -52 41546820;2980595254757 -52 41546819;\
    -36590908566653 -52 41546818;668630187957 -50 41546767;650619290321 -52 41546763;105670435\
    67889 -52 41546756;-459519735977 -52 41546754;1055974965357 -51 41546223;-12592024001895 -\
    52 41546095;-7300586686101 -52 41546031;-491305504095 -52 41546027"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.rows.drop 4096).take 292) =
      (EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice008.rows.drop 0).take 292 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.one 0 292 (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice008.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice014.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 562
    (certificateNumeral% "974593856788012050061278237508407069581163725021068112509520004666229\
    2266400135852811408185965781780148259386459910729380536633145154593545034038410418536247\
    0030041415764956424533089563831054878344690221124454317477102398541118576551985175307802\
    221572425040661566596059799691437956968830293")
    (EN.Certificate.ReplayResidualRows.Block316Merge05Part0000.rows.take 270)
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.rows.drop 4096).take 292) =
      rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice008
end

section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice009



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-28327778689641 -52 41545871;-5032154\
    640553 -52 41545867;-34004545603235 -52 41545866;-2924115211361 -50 41545865;-482458294233\
    7 -52 41545861;-9264598056045 -52 41545860;-5563344257231 -50 41545807;814026986441 -49 41\
    545804;-12246483183073 -52 41545803;2539626215783 -52 41545801;6737403889387 -50 41545796;\
    -11376637125097 -51 41545795;44184858782299 -52 41545794;-15095551040091 -51 41540975;-550\
    7145458599 -51 41540972;-440753072087 -52 41540971;14728603057127 -50 41540911;-1040698327\
    2849 -52 41540908;4926554138437 -51 41540907;-6475776792885 -50 41540815;4309549386475 -5\
    1 41540812;9449253960827 -52 41540811;17608205508033 -52 41540751;-4498716039253 -51 41540\
    748;-2802282559335 -52 41540747;21890320777819 -52 41540746;2977410509067 -50 41540745;132\
    4956136777 -48 41540742;5532420987497 -51 41540741;20082421481 -46 41540740;53899039811 -4\
    7 41540687;-1323463344115 -49 41540684;5333316760581 -50 41540683;5707382832021 -52 415406\
    81;-35449461172705 -52 41540678;3333879724013 -50 41540676;13541567568909 -52 41540674;269\
    92628547919 -52 41540655;14523165921477 -52 41540652;13745816343131 -52 41540651;-17915643\
    741513 -52 41540649;23813297400725 -52 41540646;3305492436231 -50 41540644;-8464255505973 \
    -50 41540642;3878750155251 -50 41540641;54946829035 -47 41540623;2282590694199 -52 4154062\
    0;8030301700649 -52 41540619;2557293481519 -51 41540612;-24512212563489 -52 41540610;38628\
    70151173 -51 41540609;55778938261249 -52 41539951;4926013793313 -52 41539948;-246757392633\
    9 -52 41539947;20697373116265 -52 41539887;-28403692936145 -51 41539884;5414189760165 -52 \
    41539883;18722113059491 -52 41539791;3187800257369 -51 41539788;-4052274855623 -50 4153978\
    7;112430274820027 -52 41539727;34081413880677 -51 41539724;18026376922107 -52 41539723;-10\
    521663253077 -50 41539722;-6914632026595 -52 41539721;1651450151787 -50 41539718;764311287\
    937 -50 41539717;536257445209 -46 41539716;-11386129619437 -52 41539663;-36626512224171 -5\
    2 41539660;26341585097763 -52 41539659;-4632229711115 -48 41539657;-6746874505791 -49 4153\
    9654;31661772373165 -52 41539652;4814310438581 -52 41539650;2097976926099 -52 41539631;356\
    5296112747 -50 41539628;8953760667957 -52 41539627;23205860012229 -52 41539625;54728096061\
    413 -52 41539622;10500425908629 -51 41539620;12028619638969 -52 41539618;-15279072934075 -\
    52 41539617;-5110797747381 -52 41483628;-4039924489259 -52 41483627;101329249735 -51 41483\
    563;-3417963717973 -50 41483403;-1048247499757 -50 41483402;6394418399169 -51 41483401;-11\
    39095519153 -52 41483397;2727504562401 -51 41483396;-563685473891 -49 41483311;-7616538586\
    801 -51 41483307;3376131449 -51 41483305;5058153098257 -50 41483300;-11302074020723 -52 41\
    483298;-8063805047145 -52 41483297;3104503043225 -52 41483275;-7815576854075 -52 41483268;\
    1825323861365 -49 41483265;1569019683269 -52 41482604;4267386827879 -52 41482603;405634090\
    0305 -51 41482539;-2045370646499 -49 41482379;7765859078675 -50 41482378;9293825310889 -5\
    2 41482377;-6399030595085 -52 41482373;15444626836711 -51 41482372;-5080763754631 -51 4148\
    2287;-16602877265935 -52 41482283;-11609867993481 -52 41482281;12718020188067 -51 41482276\
    \x3b967498427661 -50 41482274;2587649815947 -50 41482273;90895137149 -48 41475436;-9321694\
    044533 -52 41475435;-499914066615 -49 41475372;-7220307757305 -52 41475371;-1128546861046\
    7 -52 41475212;2226716130549 -51 41475211;14880712841947 -52 41475210;-10704644329683 -52 \
    41475209;4808473406029 -51 41475205;-3301735530911 -50 41475204;-919197223363 -50 41475119\
    \x3b491461168387 -51 41475116;3533575792549 -50 41475115;-3014929426513 -50 41475113;-3037\
    283145629 -52 41475108;2980595254757 -52 41475106;-36590908566653 -52 41475105;65061929032\
    1 -52 41475084;668630187957 -50 41475083;10567043567889 -52 41475076;-459519735977 -52 414\
    75073;-12592024001895 -52 41474412;1055974965357 -51 41474411;-491305504095 -52 41474348;-\
    7300586686101 -52 41474347;-5032154640553 -52 41474188;-28327778689641 -52 41474187;-34004\
    545603235 -52 41474186;-2924115211361 -50 41474185;-4824582942337 -52 41474181;-9264598056\
    045 -52 41474180;814026986441 -49 41474095;-12246483183073 -52 41474092;-5563344257231 -5\
    0 41474091;2539626215783 -52 41474089;6737403889387 -50 41474084;-11376637125097 -51 41474\
    082;44184858782299 -52 41474081;183037172801 -51 40893804;-2882996348441 -51 40893803;4892\
    373786893 -52 40893739;404999560255 -49 40893647;26723345136383 -52 40893643;-638292383964\
    3 -51 40893611;-1415182670419 -48 40893609;-500181694031 -49 40893606;9909980477775 -52 40\
    893605;503880559923 -50 40893579;-2901449979743 -51 40893577;15495054028833 -52 40893574;1\
    7931928121419 -52 40893573;27881504098785 -52 40893572;-4955662336895 -51 40893487;-388716\
    216197 -50 40893483;-2386736236835 -52 40893481;-17486297955937 -52 40893479;238374231971\
    5 -49 40893478;-16860935294695 -52 40893477;3990432458357 -48 40893476;-1092530594993 -49 \
    40893474;-900700162375 -49 40893473;15028607457937 -52 40893451;-3931626335887 -51 4089344\
    5;3029450718167 -52 40893444;5224423832221 -51 40893441;-24863061235571 -52 40892780;20729\
    810387845 -52 40892779;-8871714096735 -52 40892715;-4817336547143 -50 40892623;36119637523\
    23 -50 40892619;-2173219455929 -50 40892587;3034083539167 -50 40892585;6180046453395 -50 4\
    0892582;-262121345609 -49 40892581;33424527887577 -51 40892555;2571785381765 -48 40892553;\
    -24379144935657 -52 40892550;-3644027003871 -52 40892549;-1161230635445 -49 40892548;78099\
    736739 -43 40892463;22675684870931 -52 40892459;5480695532643 -50 40892457;32362036489 -4\
    6 40892455;5271927279619 -52 40892454;-5433567488421 -51 40892453;-246495281707 -48 408924\
    52;1365640389827 -49 40892450;-30591221780091 -52 40892449;-14300929661927 -51 40885612;-4\
    85561122495 -50 40885611;-19152321092599 -52 40885548;-714814196551 -50 40885547;-18735777\
    884563 -52 40885455;-3134943671007 -49 40885452;12962918500733 -52 40885451;1137452176855\
    9 -50 40885420;10280848951965 -52 40885419;11312250101759 -52 40885417;23771009678591 -52 \
    40885414;-1556579427257 -52 40885413;-10711496500593 -50 40885388;-30918333320767 -52 4088\
    5387;3970665841035 -49 40885385;-30875860743473 -52 40885382;-1227732523215 -50 40885381;-\
    2259024099547 -49 40885380;-14276836495311 -50 40885295;16309577795393 -52 40885292;118529\
    02122385 -52 40885291;-174063952423 -51 40885289;8198130378679 -50 40885287;-1159608372090\
    7 -51 40885286;-23176249837965 -51 40885285;-1730654219757 -52 40885284;-41083134508319 -5\
    2 40885282;-16558746629719 -52 40885281;-18031554234283 -52 40885260;-9690764156713 -52 40\
    885259;18145311768347 -52 40885253;3298820541059 -52 40885252;22206659700055 -52 40885249;\
    69151267362919 -52 40884588;-4855522046097 -50 40884587;-26849170673109 -52 40884524;-5431\
    29244173 -50 40884523;6436186771637 -50 40884431;-54456928570653 -52 40884428;-16874946619\
    123 -51 40884427;86083941012601 -52 40884396;1395569417983 -48 40884395;4913814858003 -50 \
    40884393;32798083354665 -52 40884390;-12251781814243 -51 40884389;-76997376391611 -52 4088\
    4364;-3796578524707 -49 40884363;-6317895066455 -50 40884361;-3879701737315 -52 40884358;4\
    970855082057 -51 40884357;-4469655923981 -52 40884356;-10534904939331 -50 40884271;-699536\
    8135291 -52 40884268;6803439116487 -51 40884267;-8204070149139 -52 40884265;-273201047871\
    7 -49 40884263;27224634313437 -52 40884262;144941169893519 -52 40884261;-38826300415845 -5\
    1 40884260;-9500717622553 -49 40884258;36129064247913 -52 40884257;48476622658523 -51 4063\
    1695;1305927044813 -51 40631692;-14549455724921 -52 40631660;-2882996348441 -51 40631659;1\
    7286634248465 -50 40631596;-12004960071743 -52 40631595;20315275467441 -50 40631593;417717\
    1881869 -49 40631503;2493606764261 -48 40631500;-11302618339881 -51 40631499;465149038388\
    7 -49 40631497;80135142090249 -52 40631495;-5734643834277 -52 40631468;-4516212409959 -52 \
    40631467;-2890998275647 -49 40631465;34233557723769 -52 40631462;57956756743493 -52 406314\
    61;16350576259593 -52 40631436;1567243692397 -50 40631435;-70490377707503 -52 40631433;114\
    40327444095 -51 40631430;19013476837715 -51 40631429;148966902367739 -52 40631428;50187763\
    30945 -50 40631404;2468941910855 -50 40631403;-25342432296379 -51 40631401;-1375355267639\
    3 -52 40631398;7386933796203 -50 40631397;8032062107467 -50 40631396;74817981134785 -52 40\
    631395;-11935329325741 -51 40631343;16886845865659 -51 40631340;3620436457139 -52 40631339\
    \x3b-32205513167381 -52 40631337;3222453272085 -52 40631335;32089174874469 -52 40631334;57\
    827213433891 -52 40631333;16669202035927 -51 40631332;56187065234771 -52 40631331;66840398\
    004495 -52 40631330;-29684812238453 -52 40631329;1206118257533 -52 40631308;-2829650472041\
    5 -52 40631307;-1537889497191 -50 40631305;-15967367455077 -51 40631302;-65240686642641 -5\
    2 40631301;14874968798413 -52 40631300;2190616379427 -51 40631299;-163850737261 -51 406312\
    97;116088634864295 -52 40631296;-5325226898227 -50 40630671;16681256702539 -52 40630668;-5\
    7506418007831 -52 40630636;20729810387845 -52 40630635;7694754609967 -49 40630572;-1308140\
    21207613 -52 40630571;-35342837277403 -52 40630479;3615644603319 -50 40630476;-27262887027\
    57 -50 40630475;151188480389279 -52 40630444;-35806700403605 -51 40630443;3267308968021 -4\
    8 40630441;19055935934225 -51 40630438;1121741469967 -47 40630437;120741135813553 -52 4063\
    0412;26144910014873 -51 40630411;153526718757807 -52 40630409;65593797135995 -52 40630406;\
    -65140462526893 -52 40630405;-20306308061241 -51 40630404;13434205498197 -49 40630380;4005\
    534570113 -52 40630379;7141716247185 -50 40630377;-11005291367705 -50 40630374;-2079532660\
    1363 -50 40630373;-531467090685 -47 40630372;-395629535101 -47 40630371;20628659589147 -5\
    1 40630319;48350172934545 -52 40630316;9391189355291 -52 40630315;70202954638743 -52 40630\
    313;-13854635315791 -52 40630311;60155611176361 -52 40630310;-80373371496473 -52 40630309;\
    34649342248889 -52 40630308;-41515565337065 -51 40630307;17828035956195 -52 40630306;-9997\
    496639297 -50 40630305;158142305877021 -52 40627599;1039405539135 -49 40627596;-3195001981\
    3631 -52 40627564;53165646400189 -52 40627503;-5155447603999 -51 40627500;-28681039920563 \
    -52 40627499;4187842091111 -49 40627497;78326325593641 -51 40627436;32100489121839 -49 406\
    27433;19725412183015 -50 40627407;12536704435283 -52 40627404;13381252482877 -51 40627403;\
    10110700260497 -50 40627401;128922923054827 -51 40627399;112277520346573 -52 40627375;1060\
    73460858239 -51 40627372;-328924844621 -48 40627371;29023193909313 -50 40627369;1156796457\
    0595 -49 40627367;195671650330605 -52 40627366;37245242402459 -51 40627365;75241842123411 \
    -52 40627343;-7759703242427 -51 40627340;3288800789889 -51 40627339;24424663093661 -52 406\
    27337;57967581562147 -51 40627335;-13051811540313 -49 40627334;14652441251423 -51 40627333\
    \x3b906923591875 -49 40627332;6522484184315 -49 40627311;24658420369679 -51 40627308;-5586\
    0694505673 -52 40627307;15891509649249 -50 40627305;12485318472069 -51 40627303;1437065867\
    17837 -52 40627302;-10652361069493 -52 40627301;12698422305827 -49 40627300;-1648710048470\
    9 -50 40627299;-74101723172817 -52 40627247;-17206278550241 -52 40627244;-10536107557465 -\
    51 40627243;-6766415665089 -52 40627241;-53767713968565 -51 40627239;27137018649595 -52 40\
    627238;-25166731776863 -51 40627237;-14577756341801 -52 40627236;2302258586621 -51 4062723\
    5;7181422856321 -50 40627233;-44628626964067 -52 40627215;23523806397839 -52 40627212;1823\
    400004493 -48 40627211;915886164213 -49 40627209;-3413708844487 -46 40627207;3227370347357\
    1 -51 40627206;-156375619851907 -52 40627205;3330319620619 -48 40627204;-26911588405095 -5\
    2 40627203;-33305353038153 -52 40627201;-3105444537575 -48 40627200;71130307450741 -52 406\
    26575;12462547464627 -52 40626572;1868175756903 -48 40626540;21758299229449 -50 40626479;-\
    9358782311537 -51 40626476;34100952111317 -52 40626475;28336746631439 -50 40626383;-167757\
    6412733 -51 40626380;-61773699704405 -51 40626379;645689307425 -52 40626351;7221072297351\
    9 -52 40626348;-22534979787841 -50 40626347;-23581653603411 -50 40626345;-2297859983635 -5\
    2 40626342;-92916703135083 -52 40626341;31881499462749 -51 40626319;-80417477527783 -52 40\
    626316;-22362585387585 -52 40626315;-3412528310353 -52 40626313;-28037931380637 -52 406263\
    10;48595021623743 -51 40626309;-55104312979057 -52 40626308;-69567866138853 -52 40626287;7\
    9232202395219 -52 40626284;-36249696983833 -52 40626283;28878502846315 -50 40626281;162426\
    440245895 -52 40626278;37593024868033 -50 40626277;6024679198291 -50 40626276;-51668593426\
    579 -52 40626275;3708380796949 -50 40626223;-87544558290737 -52 40626220;-110358632773427 \
    -52 40626219;-47020641442545 -52 40626217;-82107658786875 -51 40626214;-64800066278701 -5\
    1 40626213;-16141323437277 -50 40626212;-1060777290091 -50 40626211;-10678405609459 -51 40\
    626209;337804165130825 -52 40625551;86711659956079 -51 40625452;65290372192441 -51 4062544\
    9;325088319559421 -51 40625359;173086145672343 -51 40625353;259483859533177 -50 40625351;2\
    40497926934711 -51 40625324;81045124029261 -51 40625321;535750044683837 -51 40625318;15381\
    2625940751 -50 40625317;85858289535 -51 40625292;24428438177 -47 40625289;-63052087695007 \
    -50 40625286;-3495680709927 -49 40625285;106994342057445 -52 40625284;-23195081570909 -50 \
    40625260;9859115071047 -51 40625257;111267013675811 -50 40625254;53467387844003 -51 406252\
    53;-59518205841301 -51 40625252;278483059999121 -52 40625251;789301724501 -50 40625164;137\
    38132572445 -51 40625161;136829012263895 -51 40625158;75143318512701 -51 40625157;-1768784\
    4238823 -50 40625156;3108224895325 -47 40625155;133137242132823 -52 40625152;-143009296619\
    27 -51 40623468;-485561122495 -50 40623467;-19152321092599 -52 40623404;-714814196551 -50 \
    40623403;-18735777884563 -52 40623311;-3134943671007 -49 40623308;12962918500733 -52 40623\
    307;11374521768559 -50 40623276;10280848951965 -52 40623275;11312250101759 -52 40623273;23\
    771009678591 -52 40623270;-1556579427257 -52 40623269;-10711496500593 -50 40623244;-309183\
    33320767 -52 40623243;3970665841035 -49 40623241;-30875860743473 -52 40623238;-12277325232\
    15 -50 40623237;-2259024099547 -49 40623236;-14276836495311 -50 40623151;16309577795393 -5\
    2 40623148;11852902122385 -52 40623147;-174063952423 -51 40623145;8198130378679 -50 406231\
    43;-11596083720907 -51 40623142;-23176249837965 -51 40623141;-1730654219757 -52 40623140;-\
    41083134508319 -52 40623138;-16558746629719 -52 40623137;-18031554234283 -52 40623116;-969\
    0764156713 -52 40623115;18145311768347 -52 40623109;3298820541059 -52 40623108;22206659700\
    055 -52 40623105;69151267362919 -52 40622444;-4855522046097 -50 40622443"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.rows.drop 4388).take 338) =
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice008.rows ++
        EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice009.rows).drop 292).take
        338 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.two 292 338
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice008.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice009.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice014.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 765
    (certificateNumeral% "119846180863310972949165719159930753292249025163985901948353137859036\
    3497687351145138956991335514945559611988546447394065331899468383795231404427014480675785\
    7093063849955161763179817842391932588068325534169081839719576911652725339961024506681871\
    0847521559327361319011985429005127172412518188670160711758905344")
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0000.rows.drop 270).take 427)
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.rows.drop 4388).take 338) =
      rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice009
end

section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice010



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-26849170673109 -52 40622380;-5431292\
    44173 -50 40622379;6436186771637 -50 40622287;-54456928570653 -52 40622284;-1687494661912\
    3 -51 40622283;86083941012601 -52 40622252;1395569417983 -48 40622251;4913814858003 -50 40\
    622249;32798083354665 -52 40622246;-12251781814243 -51 40622245;-76997376391611 -52 406222\
    20;-3796578524707 -49 40622219;-6317895066455 -50 40622217;-3879701737315 -52 40622214;497\
    0855082057 -51 40622213;-4469655923981 -52 40622212;-10534904939331 -50 40622127;-69953681\
    35291 -52 40622124;6803439116487 -51 40622123;-8204070149139 -52 40622121;-2732010478717 -\
    49 40622119;27224634313437 -52 40622118;144941169893519 -52 40622117;-38826300415845 -51 4\
    0622116;-9500717622553 -49 40622114;36129064247913 -52 40622113;2053932280999 -52 40500719\
    \x3b-13814852054265 -52 40500591;-14915530070523 -52 40500588;1305927044813 -51 40500587;6\
    573037205737 -51 40500527;-12349632270849 -51 40500523;-9914912824585 -51 40500521;3598483\
    78069 -51 40500431;-9430873587969 -52 40500427;13327083572395 -51 40500425;-3264469702123 \
    -49 40500399;643023367585 -51 40500395;63702848927041 -52 40500393;969799330691 -47 405003\
    90;-2626950513329 -52 40500389;-4054247910513 -52 40500367;40146863681639 -52 40500363;-38\
    122197268839 -51 40500361;22737603512687 -51 40500358;-7164961058005 -51 40500357;17331747\
    365339 -51 40500356;54945357112237 -52 40500303;-626399028125 -50 40500300;49595316607185 \
    -52 40500299;16738866930021 -51 40500297;28520520088299 -52 40500294;130236497672867 -52 4\
    0500293;-7101910323483 -52 40500292;-40700600587785 -52 40500291;-27426480457767 -52 40500\
    290;-2622930368679 -49 40500271;38948993053245 -52 40500267;-7214251074633 -51 40500265;13\
    019236316749 -52 40500262;117105048226839 -52 40500261;-10956101298705 -52 40500260;608712\
    55045465 -52 40500258;-22479210939453 -52 40500257;-33696440133589 -51 40500239;2991502798\
    7029 -52 40500235;-17626927038293 -51 40500233;-4379601285719 -49 40500230;20124227836335 \
    -51 40500229;30566920488353 -52 40500228;-15262654530717 -50 40500226;-9749677123465 -49 4\
    0500225;-4840700455225 -51 40500224;13327173802899 -52 40499695;-24915876339291 -52 404995\
    67;-8160839193065 -50 40499564;16681256702539 -52 40499563;52426228038177 -52 40499503;-84\
    197564557867 -52 40499499;-16073491088831 -52 40499407;-2722607851761 -50 40499403;5997713\
    8700303 -51 40499375;-33894647381007 -52 40499371;43779181406135 -52 40499369;669584302743\
    5 -51 40499366;10193288640773 -52 40499365;-11354809476369 -52 40499343;40614685280615 -5\
    0 40499339;160236388605561 -52 40499337;22493235517913 -50 40499334;-63222149040243 -51 40\
    499333;-84056437461457 -52 40499332;18654246632507 -50 40499279;-30241396039877 -52 404992\
    76;39615069070299 -52 40499275;-2347065821041 -51 40499273;-59946971121907 -52 40499270;-1\
    29780066719741 -52 40499269;-41122632410727 -51 40499268;-4376604521335 -51 40499267;-1514\
    4671909491 -50 40499266;2417967441929 -50 40499247;35065677418905 -52 40499243;23834934341\
    689 -52 40499241;27441841948371 -51 40499238;-6007980569257 -49 40499237;58305693747139 -5\
    2 40499236;-78834088406907 -52 40499234;-9398764777097 -52 40499233;475340546305 -48 40498\
    671;359870969385 -47 40498543;43146560066647 -52 40498479;9209649904303 -50 40498475;23003\
    69176443 -49 40498473;2074493209901 -50 40498383;-2365133618565 -50 40498377;2911630993281\
    3 -51 40498351;41693558071871 -52 40498347;23186249736137 -52 40498345;20707240990013 -51 \
    40498342;-28112053862963 -51 40498341;4427803985583 -50 40498319;112699405310763 -52 40498\
    315;-59333294381 -44 40498313;11542786533567 -51 40498310;3124137494091 -47 40498309;82715\
    19620179 -50 40498308;-13496678332213 -52 40498255;-6830844201163 -52 40498252;-3043804172\
    211 -50 40498251;6622528681737 -52 40498249;12631408595417 -51 40498246;-106361953908311 -\
    52 40498245;41085614915115 -52 40498244;11008973856381 -51 40498243;55063736028705 -52 404\
    98242;-2101585246765 -50 40498191;41663908743423 -52 40498187;-2840579991951 -50 40498185;\
    3806368791301 -51 40498182;-1430689425711 -46 40498181;-2042250274589 -47 40498180;-118945\
    4072973 -52 40498178;-381367833447 -50 40498176;-15351943777955 -52 40497647;961132959389\
    7 -52 40497519;-6530110873649 -49 40497455;-59114038283025 -52 40497451;-64606958453 -49 4\
    0497327;-2842716816937 -48 40497323;-41050108486719 -52 40497321;4319618895343 -51 4049731\
    7;4632054786735 -48 40497295;-44812520309995 -52 40497291;-15562655265701 -52 40497289;313\
    88887938065 -52 40497285;35032057231653 -52 40497284;4522713271965 -52 40497231;-291695646\
    733 -48 40497228;22797386406005 -51 40497227;3057606309411 -52 40497225;-3968935843337 -4\
    7 40497221;-8020057860669 -49 40497220;-58955042380023 -52 40497219;42419682847857 -52 404\
    97218;27179619415847 -52 40492399;-31950019813631 -52 40492396;1039405539135 -49 40492395;\
    25264965967097 -52 40492335;-28681039920563 -52 40492332;13448622883387 -50 40492331;49306\
    03434945 -50 40492329;19772070931277 -51 40492239;13381252482877 -51 40492236;125367044352\
    83 -52 40492235;-4250467862377 -50 40492233;4543106827691 -52 40492207;-328924844621 -48 4\
    0492204;-11201504733459 -50 40492203;-6462485706963 -48 40492201;-35441494450029 -52 40492\
    198;2345002172609 -50 40492197;-5645222918593 -52 40492175;3288800789889 -51 40492172;5434\
    049611297 -51 40492171;41402758550451 -52 40492169;-26305404372741 -51 40492166;8966049633\
    881 -50 40492165;23861211799 -50 40492164;9109408518603 -51 40492111;-55860694505673 -52 4\
    0492108;17606827329379 -51 40492107;-3071666237273 -50 40492105;-23358522693347 -52 404921\
    02;18190993906077 -52 40492101;44260604099049 -51 40492100;-6967153344281 -51 40492098;-11\
    7982040525097 -52 40492079;-10536107557465 -51 40492076;-17206278550241 -52 40492075;-2654\
    2908309793 -52 40492073;27137018649595 -52 40492070;-55767659451117 -51 40492069;836071711\
    92839 -52 40492068;4577829321071 -51 40492066;7181422856321 -50 40492065;108588700679057 -\
    52 40492047;1823400004493 -48 40492044;18730524129191 -52 40492043;21219378841145 -51 4049\
    2041;-6324507634877 -51 40492038;-74950103619877 -52 40492037;-801328343073 -48 40492036;-\
    49171922134713 -52 40492034;-83048990224455 -52 40492033;-15604942788589 -51 40492032;7113\
    0307450741 -52 40491375;1868175756903 -48 40491372;12462547464627 -52 40491371;21758299229\
    449 -50 40491311;34100952111317 -52 40491308;-9358782311537 -51 40491307;28336746631439 -5\
    0 40491215;-61773699704405 -51 40491212;-1677576412733 -51 40491211;645689307425 -52 40491\
    183;-22534979787841 -50 40491180;72210722973519 -52 40491179;-23581653603411 -50 40491177;\
    -2297859983635 -52 40491174;-92916703135083 -52 40491173;31881499462749 -51 40491151;-2236\
    2585387585 -52 40491148;-80417477527783 -52 40491147;-3412528310353 -52 40491145;-28037931\
    380637 -52 40491142;48595021623743 -51 40491141;-55104312979057 -52 40491140;-695678661388\
    53 -52 40491087;-36249696983833 -52 40491084;79232202395219 -52 40491083;28878502846315 -5\
    0 40491081;162426440245895 -52 40491078;37593024868033 -50 40491077;6024679198291 -50 4049\
    1076;-51668593426579 -52 40491074;3708380796949 -50 40491055;-110358632773427 -52 40491052\
    \x3b-87544558290737 -52 40491051;-47020641442545 -52 40491049;-82107658786875 -51 40491046\
    \x3b-64800066278701 -51 40491045;-16141323437277 -50 40491044;-1060777290091 -50 40491042;\
    -10678405609459 -51 40491041;24887060894309 -51 40490351;-2068013750847 -51 40490287;10399\
    11211853 -46 40490283;-895628164265 -50 40490281;37992198768055 -51 40490191;-214089629814\
    9 -50 40490185;27308390221407 -50 40490159;-33809652173049 -51 40490155;15510573776097 -5\
    1 40490153;6144376018953 -50 40490150;98409547033 -47 40490149;-1653274721963 -49 40490127\
    \x3b47391235035113 -51 40490123;-12655195567169 -51 40490121;-5723129878367 -50 40490118;4\
    324086327545 -47 40490117;6652787512127 -51 40490116;-2264399064617 -49 40490063;-50539189\
    807431 -51 40490059;-23237464795839 -50 40490057;-7231085699409 -51 40490054;2127141233774\
    9 -49 40490053;-38343611553157 -51 40490052;2740958143357 -48 40490050;1439677622751 -47 4\
    0489999;-1648661206305 -48 40489995;-23455541222851 -50 40489993;15852844427037 -51 404899\
    90;20840748878507 -51 40489989;4369505553599 -49 40489988;2672096337837 -49 40489986;-1181\
    3808945107 -50 40489984;1456735415123 -52 40487407;-6457109903601 -50 40487279;-4887491809\
    233 -51 40487276;-9189817643755 -52 40487275;972897687477 -50 40487215;-994614333409 -51 4\
    0487211;-15405665566717 -51 40487119;-4063879546329 -49 40487115;4406689007015 -51 4048711\
    3;-18751442219223 -51 40487110;3211683874739 -51 40487087;2729314562095 -50 40487083;-1101\
    2421747171 -52 40487081;18828877728265 -52 40487078;9116218536917 -52 40487055;32763213669\
    213 -52 40487051;3003702564903 -51 40487046;14994812157013 -50 40487045;-7569688630025 -5\
    2 40486959;-17994128460791 -50 40486955;-1519417838029 -49 40486953;-41278226958455 -52 40\
    486950;16222602505355 -51 40486949;3085486599481 -50 40486948;-25245218897553 -51 40486945\
    \x3b-796583726739 -52 40484335;-7723851108207 -52 40484207;7883260587917 -52 40484143;-107\
    13166571671 -52 40484139;15768464541 -45 40484047;-63757156583 -48 40484041;16697957581 -4\
    2 40484015;12460034555699 -51 40484011;-9131178133333 -50 40484009;681917273761 -51 404840\
    06;1980814984939 -50 40484005;53692681331943 -52 40483919;745455770189 -52 40483916;-83432\
    2777361 -52 40483915;9806152199311 -50 40483913;9965530527177 -51 40483910;6176886807567 -\
    50 40483909;3646135069409 -50 40483907;14765776501963 -51 40483906;-2457592214999 -50 4048\
    3887;5172713036697 -49 40483881;13241443457097 -51 40483877;6321402427087 -50 40483874;223\
    6620383031 -52 40483855;50562133022303 -52 40483851;8856438746903 -50 40483849;61099933864\
    17 -51 40483846;2686483928359 -50 40483845;11530350376989 -51 40483842;21890631218931 -51 \
    40483841;-6126238362507 -51 40483840;2802982043703 -51 40482287;-12486579583653 -51 404821\
    59;-186231221485 -47 40482095;-6583745191039 -51 40482091;-8240517005157 -50 40481999;3734\
    953395613 -51 40481993;1432732261297 -50 40481967;-14451321765289 -51 40481963;24624937536\
    27 -50 40481961;5171249833251 -51 40481958;546431590159 -46 40481957;-1335948312099 -49 40\
    481871;-62665166980229 -51 40481868;15711084148955 -50 40481867;16712754564007 -50 4048186\
    5;-284438785735 -46 40481862;33078719686665 -51 40481861;-50179181756909 -51 40481859;-896\
    3477428901 -51 40481858;552792016515 -47 40481807;-20581115687053 -51 40481803;24817361984\
    325 -50 40481801;15563289703351 -51 40481798;-22688062598553 -51 40481797;-1365025107853 -\
    48 40481794;-3452041638277 -48 40481792;-6761459519469 -51 40471023;-22500421112069 -51 40\
    470895;-26558749555675 -52 40470892;-19496831557957 -52 40470891;17015368962431 -52 404707\
    03;-19298663599571 -52 40470699;-13118657270523 -50 40470697;-41566702280189 -52 40470575;\
    -11193813067153 -51 40470571;-1174079517235 -48 40470569;66095122631581 -52 40470566;-1237\
    711451443 -52 40470565;15056480816297 -50 40470561;848257161191 -49 40435052;90045391705 -\
    46 40435051;-151512662471 -45 40434987;38559174647741 -52 40434985;-32542054915529 -52 404\
    34859;-6799022868309 -52 40434857;1753170175817 -47 40434853;4322314013677 -52 40434735;21\
    717162849447 -51 40434731;646847643647 -49 40434729;54492872469539 -51 40434725;2663440264\
    6739 -52 40434722;1714938357385 -47 40434721;3942450712545 -50 40434699;39156463355675 -5\
    2 40434697;923072614643 -51 40434693;5095031749983 -52 40434692;-7440133123141 -51 4043468\
    9;84615484339941 -52 40434688;4247661045527 -49 40426860;-588158885563 -50 40426859;-22663\
    60082931 -51 40426796;16758361110533 -52 40426795;25848096087 -45 40426793;2460828478927 -\
    52 40426668;25031439018927 -51 40426667;-37940994356345 -52 40426665;-16178634588257 -51 4\
    0426661;56268132045779 -52 40426543;-10525882884137 -50 40426540;25941892040575 -52 404265\
    39;3323073593457 -52 40426537;-5390865346065 -52 40426533;-8133356131017 -51 40426530;6926\
    0242037981 -52 40426529;504675965817 -44 40426508;5985366517045 -50 40426507;-241706676510\
    27 -51 40426505;9625746486207 -51 40426501;-2794393559281 -51 40426500;-3643190075467 -47 \
    40426497;-22912508960545 -51 40426496;133453988521679 -52 40422764;2244721136921 -49 40422\
    699;12965445987689 -51 40422697;-14101623357357 -51 40422571;-118818448829 -45 40422569;37\
    555446128439 -51 40422565;-27619590399791 -50 40422443;627577398963 -51 40422441;293819920\
    45957 -50 40422437;32503798913853 -50 40422433;61303635181 -51 40422411;13797409620557 -5\
    1 40422409;23169340820085 -51 40422405;-2639701267581 -50 40422404;3447706830085 -47 40422\
    401;127405279139779 -52 40422400;-3614968746383 -52 40418668;13327173802899 -52 40418667;7\
    153233427863 -50 40418603;-1104163693093 -51 40418475;3638572074467 -52 40418473;-27799409\
    163043 -52 40418469;-3230664351275 -49 40418351;6758411614751 -52 40418347;-7213279349663 \
    -49 40418345;-12578184174357 -51 40418341;-5729539806513 -51 40418338;-11979635628683 -50 \
    40418337;22461015788973 -51 40418315;23929117977997 -51 40418313;-8118482819683 -49 404183\
    09;-11381472732149 -50 40418305;-52733666422535 -52 40418304;9611329593897 -52 40410476;-1\
    5351943777955 -52 40410475;-59114038283025 -52 40410412;-6530110873649 -49 40410411;-28427\
    16816937 -48 40410284;-64606958453 -49 40410283;-41050108486719 -52 40410281;431961889534\
    3 -51 40410277;-291695646733 -48 40410159;22797386406005 -51 40410156;4522713271965 -52 40\
    410155;3057606309411 -52 40410153;-3968935843337 -47 40410149;-58955042380023 -52 40410146\
    \x3b42419682847857 -52 40410145;-44812520309995 -52 40410124;4632054786735 -48 40410123;-1\
    5562655265701 -52 40410121;31388887938065 -52 40410117;-8020057860669 -49 40410113;3503205\
    7231653 -52 40410112;-8838819640615 -51 40369359;50018928630277 -52 40369351;285067861001\
    7 -49 40369350;-3368956389375 -49 40369286;-6004020402027 -51 40369285;79910769948435 -52 \
    40369284;-1583860558963 -51 40369163;-11235220583489 -51 40369158;6345411410057 -51 403691\
    56;32437415659681 -52 40369153;23699695003731 -51 40369152;-18576825909313 -51 40361167;-4\
    277373052609 -49 40361160;3374521110903 -51 40361159;-2509432120329 -51 40361158;-69507065\
    77721 -51 40361096;-4416662329681 -49 40361094;3651641442735 -51 40361093;-35815250335485 \
    -51 40361092;5419619930373 -49 40360972;-4322508865183 -51 40360971;3363740955655 -48 4036\
    0968;14678515688581 -51 40360966;3161509065739 -48 40360964;16178247775831 -50 40360961;-1\
    826225364951 -50 40360960;7116112899721 -49 40357100;64777874231287 -51 40357096;279119060\
    137 -50 40357063;21823618490195 -52 40357062;15051323123905 -51 40356999;274500585111 -48 \
    40356998;-1967087481477 -51 40356997;90248132206525 -52 40356996"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0000.rows.drop 697).take 321) =
      (EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice001.rows.drop 185).take 321
        := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.one 185 321
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice001.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice002.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice009.rows
  exact PrefixCheck000325.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.rows.drop 4726).take 491) =
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice009.rows ++
        EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice010.rows).drop 118).take
        491 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.two 118 491 (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice009.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice010.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice014.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 812
    (certificateNumeral% "227752241982197251817537523380143895860019822653047403224732522828222\
    8255647005312834003939593337816649265948822625224459514148628774509611870187460652602725\
    1523131637888359265803665901713107762827131741019971673256899194435975553476776291643442\
    612202822395973836603191407963502489235318630917369146026")
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0000.rows.drop 697).take 321)
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.rows.drop 4726).take 491) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice010
end

section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice011



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "7513935041191 -50 40356875;1332579493\
    5849 -51 40356871;-6525032161309 -51 40356870;-4688466198869 -51 40356868;-2040172984727 -\
    47 40356865;61642743801125 -51 40356864;-23362273543 -48 8387948;-3051167607475 -50 838794\
    7;27743922776643 -52 8387723;19856565547739 -52 8387722;-26442184181007 -52 8387721;209406\
    8570867 -49 8387717;-6979440489861 -51 8387716;-20846818111597 -52 8387660;-8174866139123 \
    -52 8387659;7948776204897 -52 8387657;-558078407911 -52 8387656;8581101763927 -51 8387655;\
    -1601134317967 -49 8387652;-74056906463 -48 8387651;21047433529095 -52 8387650;-1265239778\
    885 -50 8387627;-38223519524543 -52 8387625;-817124368205 -48 8387623;-5933133763251 -51 8\
    387622;-2666092653075 -51 8387620;-1499683752657 -52 8387618;-1317877922993 -52 8387617;24\
    2045151843 -52 8387595;-14523876446169 -51 8387588;933429207325 -51 8387586;637517309791 -\
    49 8387585;12392662768099 -52 8386924;8374172255961 -52 8386923;-12535066539315 -52 838669\
    9;25335585693943 -52 8386698;62004043085513 -52 8386697;27290634703375 -51 8386693;7574404\
    4991099 -52 8386692;-38792014893713 -52 8386636;4728911462615 -52 8386635;3845546920569 -4\
    8 8386633;2708291296103 -52 8386632;33648389947443 -52 8386631;39048364555131 -51 8386628;\
    4399501885253 -50 8386627;1728773194605 -52 8386626;-8264727730869 -52 8386603;-2463842551\
    5181 -52 8386601;-979470280929 -52 8386599;-241900027481 -50 8386598;27143104968563 -52 83\
    86596;-6727759337749 -52 8386594;-826432346415 -49 8386593;-2037358406903 -50 8322412;3206\
    488440887 -52 8322411;-15126495127873 -52 8322347;-3802797432455 -49 8322284;-119163811455\
    19 -52 8322283;582362454097 -47 8322187;14781785043847 -51 8322186;16334639932133 -52 8322\
    185;19129842711535 -52 8322183;-13811895902271 -52 8322181;24425737466243 -51 8322180;-376\
    1130466669 -50 8322124;-34475997013465 -52 8322123;46064933203 -47 8322121;12093173975613 \
    -52 8322120;308552753005 -51 8322119;8152661614407 -52 8322116;3785876631857 -52 8322115;-\
    16622517846801 -52 8322114;8946975486993 -50 8322091;-37869158151 -43 8322089;993425438641\
    3 -52 8322087;-2267226786889 -49 8322084;-18929215420003 -52 8322082;2661130599561 -51 832\
    2081;-13191543855251 -51 8322059;25523871390609 -52 8322052;2936467068081 -51 8322050;5358\
    225009815 -52 8322049;-2062537893391 -51 8321388;6281528606821 -51 8321387;220619379189 -5\
    0 8321323;-27102802835803 -51 8321260;-29688195938601 -52 8321259;4878847113057 -51 832116\
    3;93523836398773 -52 8321162;124407121401585 -52 8321161;-688283095617 -48 8321159;2937625\
    0687421 -50 8321157;53477226918751 -51 8321156;3774013697685 -52 8321100;-25685198260163 -\
    52 8321099;100898520819741 -52 8321097;58822370411113 -52 8321096;-2799570412733 -51 83210\
    95;46758523071915 -51 8321092;-7764667568947 -51 8321091;351963054725 -52 8321090;-2009819\
    369143 -51 8321067;-10586206131151 -52 8321065;-13008291301611 -51 8321063;38135879148553 \
    -52 8321060;480435396843 -47 8321058;-16580129713611 -52 8321057;-1173120446951 -52 812583\
    6;3198474211599 -50 8125804;-6722118378285 -52 8125803;-13167952843377 -52 8125740;-135278\
    1953235 -50 8125739;-26032205024755 -52 8125738;9415556412365 -51 8125737;-22770480765995 \
    -52 8125676;-3298990482051 -51 8125675;9412151460209 -52 8125673;-5724949889707 -51 812567\
    1;750062183133 -50 8125644;2836564803289 -50 8125643;11888689633515 -50 8125641;1145113010\
    861 -51 8125639;695825520875 -48 8125638;-38603715979693 -52 8125580;796734586005 -47 8125\
    579;51777945612389 -52 8125578;-4118947358471 -49 8125577;-6251384767611 -52 8125575;14582\
    14742589 -51 8125574;46048444555683 -52 8125573;-4832629107869 -49 8125572;-1738663618448\
    5 -52 8125548;-25484124497993 -52 8125547;-3946557483929 -51 8125545;-558078407911 -52 812\
    5543;-16209278096927 -52 8125542;14626319477479 -51 8125540;-2039811980373 -50 8125539;-23\
    670531378585 -52 8125516;-8066690105907 -50 8125515;8610558584047 -52 8125513;173503324544\
    61 -52 8125511;-9024576644403 -51 8125510;-10872564164045 -52 8125508;15403366842651 -52 8\
    125507;21047433529095 -52 8125506;15694896554599 -52 8125484;-3812009675645 -51 8125483;-3\
    807719271055 -51 8125481;102411361131 -52 8125479;-5177742959041 -52 8125478;-126077634853\
    1 -51 8125476;-6937311882287 -52 8125475;1190309327987 -50 8125474;3321225626647 -51 81254\
    73;-9896375214911 -52 8125452;898099654211 -48 8125451;-11685621815111 -52 8125449;-174126\
    6524021 -51 8125447;4023258313685 -50 8125446;36823021999017 -52 8125444;-20461297054921 -\
    52 8125443;13748412239975 -52 8125442;9376549785057 -51 8125441;-11520150867833 -52 812481\
    2;33503919306825 -52 8124780;6194937727223 -51 8124779;299174316153 -48 8124716;5232464103\
    5173 -52 8124715;-35894717860655 -52 8124714;80943058331325 -52 8124713;-6223799410567 -4\
    9 8124652;-1243646057399 -49 8124651;-1953631309909 -51 8124649;-4479516163837 -50 8124647\
    \x3b2057815240217 -51 8124620;-350786105747 -50 8124619;-18991333945741 -52 8124617;-73503\
    14466821 -52 8124615;-10229355386765 -52 8124614;8043476006907 -50 8124556;-4095827583321\
    5 -52 8124555;-3285956222581 -47 8124554;76529152289873 -52 8124553;-6320867629411 -52 812\
    4551;-43482408069907 -52 8124550;5183861326419 -50 8124549;405185857891 -51 8124548;-15065\
    941145185 -51 8124524;1295447343001 -49 8124523;5747663547825 -52 8124521;2708291296103 -5\
    2 8124519;-136927117551 -45 8124518;-147613113768697 -52 8124516;11407782487421 -52 812451\
    5;-8587567470317 -52 8124492;4807889032699 -51 8124491;-47162590045601 -52 8124489;-724290\
    4648857 -52 8124487;-8331943363537 -50 8124486;6943383300027 -51 8124484;73955067785 -50 8\
    124483;1728773194605 -52 8124482;4881224151019 -51 8124460;2379430925705 -50 8124459;13888\
    718764953 -51 8124457;6944394892565 -50 8124455;9245173311251 -51 8124454;715509771615 -5\
    1 8124452;-25791686401641 -52 8124451;45005933779677 -52 8124450;-5313855701399 -50 812444\
    9;12424131970189 -52 8123756;3336043155225 -50 8123755;28056798354107 -52 8123692;-3745949\
    1763885 -52 8123691;-7109714184647 -52 8123690;1741698684099 -49 8123689;-51958577878405 -\
    52 8123628;-16636101846391 -52 8123627;-3509358168397 -49 8123625;-6928130980513 -52 81236\
    23;24657509821545 -52 8123596;35671081526257 -52 8123595;32945466692737 -52 8123593;364475\
    978105 -47 8123591;2097864578181 -49 8123590;-3465494039811 -51 8123532;-871355310085 -52 \
    8123531;3288020685367 -49 8123530;34491954214089 -52 8123529;34683181563703 -52 8123527;40\
    919316422829 -52 8123526;-7091146479211 -49 8123468;-1921543049305 -51 8123467;-7067615756\
    763 -51 8123465;-32038831319637 -52 8123463;-11567387288453 -51 8123462;-2950066675057 -5\
    2 8123404;-505692686809 -48 8123403;-8583468184483 -52 8123401;-24886341891243 -52 8123399\
    \x3b-17939060303875 -52 8123398;7303917092017 -50 8122732;-28977762593927 -52 8122731;-162\
    69282313375 -50 8122668;-7540052316631 -49 8122667;-5829977816577 -52 8122666;881751275970\
    3 -51 8122665;495416714963 -47 8122604;9613755592575 -51 8122603;-391276170891 -50 8122601\
    \x3b-1866942549551 -51 8122599;-11103734977871 -52 8122572;11468049079009 -51 8122571;-552\
    26536529467 -52 8122569;17215792105911 -52 8122567;51611578557921 -52 8122566;125474760347\
    45 -52 8122508;-11234198462845 -51 8122507;71710627894321 -51 8122506;-44783852301975 -51 \
    8122505;-910907431075 -47 8122503;2794720232579 -48 8122502;-94567154637051 -52 8122444;-8\
    561486407965 -51 8122443;-39682989797987 -52 8122441;-17663992152883 -51 8122439;568169691\
    633 -50 8122438;-26451365869769 -52 8121708;12165487814061 -52 8121707;-57669081830625 -5\
    2 8121484;-24962967717391 -52 8121483;-33204308135395 -52 8121482;-1548532352013 -48 81214\
    81;-11972244840763 -52 8121477;-8379502945081 -52 8121476;-16915925260463 -52 8121452;-444\
    34826129873 -52 8121451;-32730804073919 -52 8121449;-22592419519927 -51 8121444;-236793038\
    87021 -52 8121443;-18433734350385 -52 8121388;1902521801905 -51 8121387;11474706853865 -5\
    1 8121385;8269429545009 -52 8121383;16518276999777 -52 8121382;23130259870657 -51 8121380;\
    12619242211709 -52 8121379;13795444357739 -51 8121377;18186792704437 -52 8121355;277532102\
    61417 -52 8121348;4392555665509 -52 8121347;-591041759827 -52 8121345;-43812683079211 -52 \
    8120684;-775844690723 -51 8120683;-3178034443307 -49 8120460;-13641821348721 -52 8120459;1\
    3297093442199 -52 8120458;-6477410733611 -52 8120457;37235525912333 -52 8120453;-377439249\
    84819 -52 8120452;-389654372419 -50 8120428;-5864277613673 -52 8120427;1849138687129 -52 8\
    120425;5508913771257 -51 8120420;-10453647290249 -52 8120419;285324157481 -47 8120364;-881\
    4471805535 -51 8120363;14153921833357 -50 8120361;20458587604175 -51 8120359;4548591386642\
    9 -52 8120358;-2273627851223 -51 8120356;-1362900088295 -48 8120355;-2993496111733 -49 812\
    0353;-5444376931415 -52 8117612;5482552051615 -52 8117611;-11784954356359 -51 8117388;-728\
    9456090911 -51 8117387;17559588317925 -51 8117386;-19490089491399 -52 8117385;-26032205024\
    755 -52 8117381;9415556412365 -51 8117380;-38723410175321 -52 8117324;-30689875248607 -52 \
    8117323;-8844971590305 -52 8117321;188128926607 -52 8117319;9412151460209 -52 8117316;-572\
    4949889707 -51 8117314;-868170816925 -49 8117292;9959533417613 -52 8117291;33071096683255 \
    -52 8117289;16663101189125 -52 8117287;6493662882245 -51 8117286;11888689633515 -50 811728\
    4;1145113010861 -51 8117282;695825520875 -48 8117281;-2463764992657 -52 8117260;-809775835\
    415 -52 8117259;-11685621815111 -52 8117252;-1741266524021 -51 8117250;4023258313685 -50 8\
    117249;14025142185211 -52 8116588;4015703198485 -52 8116587;1703581781117 -46 8116364;6396\
    2788906703 -52 8116363;-70689501905399 -52 8116362;139479292022139 -52 8116361;-3589471786\
    0655 -52 8116357;80943058331325 -52 8116356;-19361768821747 -51 8116300;-5062301856409 -5\
    2 8116299;-27074408728865 -52 8116297;-10222823649075 -50 8116295;-1953631309909 -51 81162\
    92;-4479516163837 -50 8116290;10414460331173 -51 8116268;47397207567999 -52 8116267;276351\
    73627207 -52 8116265;3719365276723 -49 8116263;7960528114459 -52 8116262;-18991333945741 -\
    52 8116260;-7350314466821 -52 8116258;-10229355386765 -52 8116257;14886832597143 -52 80603\
    00;3468647104085 -50 8060268;3206488440887 -52 8060267;-14892723065063 -52 8060204;-591609\
    9764301 -51 8060203;-3802797432455 -49 8060140;-11916381145519 -52 8060139;402201432669 -5\
    2 8060044;1705356417569 -51 8060043;6607958687527 -50 8060042;248666408061 -50 8060041;191\
    29842711535 -52 8060039;-5237470304257 -50 8060037;43940943108611 -52 8060036;-21027603722\
    05 -50 8060012;-3827722452501 -49 8060011;918573314495 -48 8060009;12093173975613 -52 8060\
    007;3799399121267 -52 8060004;3301099706991 -50 8060003;2466547800701 -51 8059980;-3447599\
    7013465 -52 8059979;-600937040251 -50 8059977;308552753005 -51 8059975;1931098895641 -49 8\
    059972;-551396643737 -51 8059971;-16622517846801 -52 8059970;734910846471 -49 8059948;1255\
    0567643251 -51 8059947;-6240956070319 -50 8059945;9934254386413 -52 8059943;-467724425787\
    7 -51 8059940;-4043875804007 -52 8059939;-2113573704723 -49 8059938;-3228021860125 -51 805\
    9937;-3221103704271 -50 8059916;-2202996148791 -51 8059915;8355601072255 -51 8059908;-1704\
    0426675929 -52 8059907;4435366200891 -52 8059906;119101924419 -47 8059905;-1770626314913 -\
    52 8059276;-1491487054513 -51 8059244;6281528606821 -51 8059243;-4660294877499 -49 8059180\
    \x3b23432988750313 -52 8059179;-27102802835803 -51 8059116;-29688195938601 -52 8059115;-21\
    802458426563 -52 8059020;7419793117751 -50 8059019;25752955275613 -50 8059018;966601008743\
    29 -52 8059017;-688283095617 -48 8059015;48651860921083 -51 8059013;76331868778213 -52 805\
    9012;11262074453883 -52 8058988;166698734875 -49 8058987;20491505345227 -50 8058985;588223\
    70411113 -52 8058983;11518670217689 -49 8058980;5169281181549 -52 8058979;-2438110672649 -\
    51 8058956;-25685198260163 -52 8058955;43098675745561 -52 8058953;-2799570412733 -51 80589\
    51;698398816513 -52 8058948;104845633793 -49 8058947;351963054725 -52 8058946;-12970009169\
    905 -52 8058924;25499312592999 -52 8058923;-1111175902117 -48 8058921;-13008291301611 -51 \
    8058919;5770759432807 -52 8058916;-4382890084375 -50 8058915;3975643642237 -52 8058914;-24\
    43004775623 -52 8058913;3637624083099 -52 8056204;14990879153653 -52 8056172;-790862766380\
    9 -52 8056108;-4845849626465 -52 8056107;7621293981807 -52 8055948;20266574462039 -52 8055\
    947;-6726793318707 -51 8055946;6586569571131 -50 8055945;-11474353716663 -50 8055941;29432\
    077735559 -52 8055940;6609361122359 -51 8055916;-6824494738051 -51 8055915;18133691358357 \
    -52 8055913;3968085797831 -51 8055908;-7367130451623 -52 8055907;-753173543695 -52 8055852\
    \x3b-25060306785969 -52 8055851;7306592996253 -52 8055849;-3211816278217 -51 8055844;83061\
    86527919 -51 8055843;1623187863755 -52 8055841;6325829285711 -52 8055820;17717594584943 -5\
    2 8055819;454179900363 -52 8055812;-14170403916133 -52 8055811;-24224380201645 -52 8055809\
    \x3b4701614314115 -51 8055180;1048665777311 -49 8055148;-16651829536595 -52 8055084;653814\
    8652129 -50 8055083;18868328801467 -52 8054924;2001544047255 -49 8054923;32429814378069 -5\
    2 8054922;-15147571638917 -51 8054921;-1098772852827 -52 8054917;-3079124292429 -49 805491\
    6;-14231526757355 -52 8054892;19594040065139 -52 8054891;1767520029837 -50 8054889;-439739\
    7947733 -52 8054884;-2584517336731 -51 8054883;-3100452377921 -52 8054828;3561880148689 -5\
    0 8054827;19349913634577 -51 8054825;-54333138106395 -52 8054820;-8334279915179 -51 805481\
    9;113095361895 -52 8054817;12424131970189 -52 8052076;3336043155225 -50 8052075;-346549403\
    9811 -51 8052012;-871355310085 -52 8052011;-7091146479211 -49 8051948;-1921543049305 -51 8\
    051947;28056798354107 -52 8051852;-37459491763885 -52 8051851;3288020685367 -49 8051850;34\
    491954214089 -52 8051849;-7067615756763 -51 8051847;-7109714184647 -52 8051845;17416986840\
    99 -49 8051844;-51958577878405 -52 8051788;-16636101846391 -52 8051787;34683181563703 -52 \
    8051785;-32038831319637 -52 8051783;-3509358168397 -49 8051780;-6928130980513 -52 8051778;\
    24657509821545 -52 8051756;35671081526257 -52 8051755;40919316422829 -52 8051753;-11567387\
    288453 -51 8051751;32945466692737 -52 8051748"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0000.rows.drop 1018).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice001.rows ++
        EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice002.rows).drop 506).take
        512 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.two 506 512
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice001.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice002.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice009.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0000.rows.drop 1018).take 512) [] =
      rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice011
end

section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice012



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "364475978105 -47 8051746;209786457818\
    1 -49 8051745;-2950066675057 -52 8051724;-505692686809 -48 8051723;-8583468184483 -52 8051\
    716;-24886341891243 -52 8051714;-17939060303875 -52 8051713;7303917092017 -50 8051052;-289\
    77762593927 -52 8051051;12547476034745 -52 8050988;-11234198462845 -51 8050987;-9456715463\
    7051 -52 8050924;-8561486407965 -51 8050923;-16269282313375 -50 8050828;-7540052316631 -4\
    9 8050827;71710627894321 -51 8050826;-44783852301975 -51 8050825;-39682989797987 -52 80508\
    23;-5829977816577 -52 8050821;8817512759703 -51 8050820;495416714963 -47 8050764;961375559\
    2575 -51 8050763;-910907431075 -47 8050761;-17663992152883 -51 8050759;-391276170891 -50 8\
    050756;-1866942549551 -51 8050754;-11103734977871 -52 8050732;11468049079009 -51 8050731;2\
    794720232579 -48 8050729;568169691633 -50 8050727;-55226536529467 -52 8050724;172157921059\
    11 -52 8050722;51611578557921 -52 8050721;-10348620021147 -52 7994667;18612070154499 -52 7\
    994666;-1173120446951 -52 7994665;5707993387793 -52 7994569;-15552704926855 -52 7994444;-4\
    405941379847 -52 7994443;-3892879377705 -50 7994441;-23036911857633 -51 7994438;3118914933\
    4649 -52 7994436;22942086667403 -51 7994435;-16430699902361 -51 7994434;16286821105869 -5\
    2 7994379;18756183994531 -52 7994377;-6298801197029 -52 7994374;65194384073673 -52 7994372\
    \x3b-1442277655127 -50 7994370;6826480545893 -51 7994369;7960329176287 -52 7994368;-151951\
    20398241 -51 7992619;7086114353515 -52 7992618;-11520150867833 -52 7992617;-1323465365130\
    3 -51 7992521;-41095068063713 -51 7992459;14750584263181 -51 7992458;-15065941145185 -51 7\
    992457;-51852316863271 -52 7992454;-1081386704367 -48 7992453;11407782487421 -52 7992452;-\
    1868646340973 -47 7992396;-124954182817779 -52 7992395;-10217457159295 -49 7992393;-157782\
    25418061 -52 7992390;-211823076278905 -52 7992388;-16922912050537 -51 7992387;-74933673275\
    317 -52 7992386;-1461746616983 -51 7992331;-5749717567283 -51 7992329;11497418617967 -52 7\
    992326;25942006715785 -52 7992324;-25712085425333 -52 7992322;-3660991008569 -50 7992320;-\
    181225429153 -46 7929131;1376501377747 -48 7929130;14886832597143 -52 7929129;-34439743723\
    79 -50 7928908;-23751015788709 -52 7928907;-4003337254877 -52 7928905;2773882167997 -50 79\
    28900;-1503331904261 -49 7928899;8293867004089 -52 7928898;54966645123 -46 7928843;-240373\
    9944851 -51 7928841;-10835919267887 -52 7928836;-4847334415921 -51 7928834;-1546963428407 \
    -52 7928833;-2944576229843 -50 7928832;-14731847786435 -52 7927083;285525419439 -50 792708\
    2;-1770626314913 -52 7927081;3020772038341 -49 7926923;-7316645163983 -52 7926922;11262074\
    453883 -52 7926921;8184050104119 -51 7926917;5169281181549 -52 7926916;9487984703679 -52 7\
    926860;-3468377565907 -49 7926859;-1880980181673 -52 7926857;-669285585805 -52 7926852;-10\
    100640453759 -51 7926851;-30622585059289 -52 7926850;-7192608302721 -52 7926795;4137235540\
    345 -50 7926793;-28929849394239 -52 7926788;-16182559857873 -51 7926786;3534281234497 -50 \
    7926784;6097215554669 -50 7339372;3440281690567 -52 7339371;-4002798915963 -51 7339307;280\
    6176469567 -49 7339244;1173366870997 -49 7339243;-11994509461695 -52 7339211;-200218592864\
    51 -52 7339179;6358973767011 -51 7339177;-562866334089 -50 7339175;-500331369669 -50 73391\
    74;9454823845091 -52 7339173;-31381009621917 -52 7339147;-26110562770957 -52 7339145;25535\
    45162915 -50 7339143;-1977858400419 -49 7339142;-11014090308711 -49 7339141;-363463511524\
    9 -50 7339140;-24592200912551 -52 7339084;1062574083545 -52 7339083;-11775538299631 -52 73\
    39081;-14883003591739 -52 7339080;2772936499935 -51 7339079;19861674175101 -52 7339078;-30\
    875363057305 -51 7339077;15034927106391 -52 7339076;-500694216975 -50 7339075;196698016961\
    49 -52 7339074;-46663774647587 -52 7339051;4993981932393 -51 7339049;616397739187 -52 7339\
    047;118486685201 -45 7339046;16262395859481 -52 7339045;1583590130413 -48 7339044;55839036\
    41495 -52 7339042;-778451713595 -51 7339041;-18927601106213 -52 7339019;-26868374342417 -5\
    2 7339013;-36216993845541 -52 7339012;1780778863897 -51 7339010;-12365245771775 -52 733900\
    9;-9437002067031 -51 7338348;-6249143125685 -52 7338347;-19817546188161 -51 7338283;147608\
    31144055 -50 7338220;10049692290337 -50 7338219;-54168621768959 -52 7338187;2080754913208\
    1 -52 7338155;-59120297973717 -52 7338153;15499364180185 -52 7338151;-125289171043407 -52 \
    7338150;50670889312739 -51 7338149;75659254029483 -52 7338123;-31648790611011 -51 7338121;\
    -7549710969245 -50 7338119;-6271837416969 -52 7338118;-11862929077515 -51 7338117;-6318540\
    0491209 -52 7338116;1175179810871 -48 7338060;-106069487713751 -52 7338059;3369944900175 -\
    51 7338057;17073160849281 -51 7338056;-387362720291 -49 7338055;-45391468837979 -52 733805\
    4;-54968291048045 -51 7338053;65406847217511 -52 7338052;34122826468049 -52 7338051;-10446\
    314321611 -52 7338050;42200045109151 -52 7338027;-2848734378833 -52 7338025;2961140445839 \
    -51 7338023;-11198844124147 -52 7338022;32288907344079 -52 7338021;-9000511656425 -49 7338\
    020;-21077279235229 -52 7338018;3876092572815 -50 7338017;6537873044529 -51 7331180;596882\
    7223431 -50 7331179;-5313561819583 -51 7331116;2305770470841 -51 7331115;60550286857139 -5\
    2 7331052;4075780006073 -51 7331051;-6781276948225 -52 7331020;-22361792103471 -52 7331019\
    \x3b-1069188986067 -52 7330988;-55361179787291 -52 7330987;22527189313519 -51 7330985;-606\
    898463709 -50 7330983;-87324897134211 -52 7330982;33432885460671 -52 7330981;3356906512621\
    5 -52 7330956;52343237400313 -52 7330955;-51183765177135 -52 7330953;1264968169951 -47 733\
    0951;9546343356641 -51 7330950;-118435848798727 -52 7330949;8819983023219 -49 7330948;-337\
    31366867819 -52 7330892;1484556266643 -52 7330891;-9732602589123 -52 7330889;1424335338751\
    7 -51 7330887;-28742374874781 -52 7330886;34934744627965 -52 7330885;-2148543899861 -49 73\
    30884;-43608327766173 -52 7330882;-1845054043481 -50 7330860;3090034015425 -51 7330859;-11\
    978263023337 -51 7330857;56473130599009 -52 7330855;-11268489416795 -51 7330854;2381165560\
    7831 -52 7330853;25782974703685 -52 7330852;14912483779997 -52 7330850;14342644340037 -52 \
    7330849;-1609621494705 -51 7330828;-58836012475 -47 7330827;-66602002536605 -52 7330821;54\
    10941942853 -50 7330820;-5004251071621 -51 7330818;5469778170473 -50 7330817;-662371530049\
    9 -50 7330156;-992232897091 -49 7330155;-8726550343501 -50 7330092;6498173735745 -52 73300\
    91;111152010558207 -52 7330028;10873827291825 -52 7330027;-62099922619943 -52 7329996;7362\
    746286467 -52 7329995;7679391451373 -52 7329964;-1366636865137 -51 7329963;-6579433359532\
    9 -51 7329961;110126452808541 -52 7329959;-1534345982861 -45 7329958;114729504106123 -52 7\
    329957;21021388149785 -51 7329932;3158404105119 -50 7329931;39628020164145 -51 7329929;-11\
    57556263283 -46 7329927;52577501025975 -51 7329926;-38645168234409 -51 7329925;-3720718003\
    9785 -52 7329924;-39396152100731 -51 7329868;-978114437281 -50 7329867;3965352442103 -52 7\
    329865;-30061586767885 -52 7329863;5572054773317 -52 7329862;-122652002842999 -52 7329861;\
    -6959342945005 -51 7329860;-13338886955641 -50 7329858;14578388838107 -50 7329836;14527933\
    06491 -51 7329835;64355929273935 -52 7329833;-19679464710683 -52 7329831;-3916534339859 -5\
    1 7329830;-10704193828569 -48 7329829;119582272237805 -51 7329828;-16453193696001 -51 7329\
    826;98654624632549 -52 7329825;-32730804073919 -52 7327019;-23679303887021 -52 7327017;-33\
    204308135395 -52 7326956;-1548532352013 -48 7326955;-22592419519927 -51 7326953;-119722448\
    40763 -52 7326952;-8379502945081 -52 7326951;4392555665509 -52 7326921;27753210261417 -52 \
    7326919;-50802286678313 -52 7326891;-44434826129873 -52 7326889;-6622370398699 -52 7326887\
    \x3b15874514599813 -52 7326886;-4585149329673 -50 7326859;-16915925260463 -52 7326857;-858\
    349394039 -49 7326855;144517381539 -48 7326854;-26451365869769 -52 7326853;12165487814061 \
    -52 7326852;8269429545009 -52 7326761;24347842726311 -52 7326759;-1363944778889 -50 732675\
    7;1145141995057 -49 7326756;-1398429018581 -52 7326731;12619242211709 -52 7326729;23130259\
    870657 -51 7326727;-591041759827 -52 7326726;-2678046178323 -51 7326725;-12977955234829 -5\
    2 7326724;16518276999777 -52 7326721;13795444357739 -51 7326720;18133691358357 -52 7324971\
    \x3b-7367130451623 -52 7324969;-6726793318707 -51 7324908;6586569571131 -50 7324907;396808\
    5797831 -51 7324905;-11474353716663 -50 7324904;29432077735559 -52 7324903;-1417040391613\
    3 -52 7324873;454179900363 -52 7324871;-4845849626465 -52 7324843;-6824494738051 -51 73248\
    41;20266574462039 -52 7324839;17717594584943 -52 7324838;-7908627663809 -52 7324811;660936\
    1122359 -51 7324809;7621293981807 -52 7324807;6325829285711 -52 7324806;14990879153653 -5\
    2 7324805;3637624083099 -52 7324804;7306592996253 -52 7324683;8306186527919 -51 7324681;-3\
    211816278217 -51 7324679;-24224380201645 -52 7324678;-25060306785969 -52 7324677;-75317354\
    3695 -52 7324676;1623187863755 -52 7324672;144551381795053 -52 7273836;-31921905915601 -5\
    2 7273835;111298435823683 -52 7273771;20315275467441 -50 7273769;52019732710019 -52 727370\
    8;1528285476139 -49 7273707;4651490383887 -49 7273705;80135142090249 -52 7273704;-58736630\
    75895 -51 7273643;34641044029097 -51 7273641;2426983729357 -47 7273639;123575465161735 -5\
    2 7273637;-11374048800027 -50 7273611;1217752685099 -50 7273609;-18285330268319 -51 727360\
    7;-24003063822233 -52 7273605;71039804142015 -52 7273604;18940760349667 -50 7273548;-69411\
    14800469 -49 7273547;-4263831569881 -52 7273545;1877448696509 -50 7273544;2020814372295 -5\
    0 7273543;-20620704480871 -50 7273541;-39377083046305 -51 7273540;72055568678595 -52 72735\
    39;10007842188563 -51 7273538;-2967588380647 -49 7273515;-19377752924131 -52 7273513;-3800\
    4932129079 -52 7273511;30418814585151 -50 7273509;-47315014404351 -52 7273508;326307571530\
    93 -51 7273506;19387947554311 -50 7273505;-12439017292835 -50 7273483;-1537889497191 -50 7\
    273481;-15967367455077 -51 7273479;-8676196785549 -52 7273477;90128315120669 -52 7273476;3\
    1561167129461 -52 7273474;6013576226605 -49 7273473;116088634864295 -52 7273472;-133285460\
    39443 -51 7272812;947309314873 -47 7272811;-2409201034393 -51 7272747;113595294655351 -52 \
    7272684;126043323526215 -52 7272683;274372364601471 -52 7272619;276598564854567 -52 727261\
    7;215196858506873 -51 7272615;99701342328681 -51 7272613;8540080609597 -50 7272587;-144827\
    9702511 -47 7272585;-61661266299639 -50 7272583;-25643498899103 -51 7272581;2371096680493\
    7 -52 7272580;53717148107519 -52 7272524;22489941723751 -50 7272523;1798224464885 -52 7272\
    521;-53561249105123 -51 7272520;38976339243897 -51 7272519;25761525420573 -52 7272517;2493\
    289158699 -48 7272516;-7479211511419 -50 7272515;12237267230901 -50 7272514;4188900395901\
    9 -52 7272491;3099963328215 -47 7272489;7451510049049 -50 7272487;1681027860505 -51 727248\
    5;6684493477679 -51 7272484;13284463074867 -49 7272482;17128554637969 -52 7272481;10715191\
    113207 -48 7265644;5826350448425 -51 7265643;21742217427401 -50 7265580;-3011445872203 -4\
    9 7265579;4187842091111 -49 7265577;78326325593641 -51 7265547;32100489121839 -49 7265545;\
    28012348942741 -51 7265516;12634961450453 -51 7265515;10110700260497 -50 7265513;128922923\
    054827 -51 7265512;3975901787085 -47 7265452;7496717264801 -47 7265451;89809634253591 -50 \
    7265449;11567964570595 -49 7265448;23603299563423 -49 7265447;19442809454571 -52 7265445;8\
    9690710735569 -52 7265420;-41841009782579 -52 7265419;-92707223238281 -52 7265417;57967581\
    562147 -51 7265416;-7813510757861 -52 7265415;-56015313003247 -52 7265413;44545294812545 -\
    51 7265412;1400561362831 -49 7265356;31346956405649 -51 7265355;22246130787655 -52 7265353\
    \x3b-53767713968565 -51 7265352;6853911067009 -51 7265351;-76257884027305 -52 7265349;9685\
    0515710133 -52 7265348;9929115962923 -52 7265346;111774950857023 -52 7265324;537591486527\
    5 -52 7265323;148071875757917 -52 7265321;12485318472069 -51 7265320;78539696339223 -51 72\
    65319;-9456578749507 -50 7265317;21379784804977 -50 7265316;-49902843699195 -52 7265314;-2\
    306683385613 -47 7265313;-132717106933967 -52 7265292;5264529804689 -49 7265291;9158861642\
    13 -49 7265289;-3413708844487 -46 7265288;32273703473571 -51 7265287;-132704172237563 -52 \
    7265285;15191361498045 -49 7265284;21431170638987 -52 7265282;-81306618944081 -52 7265281;\
    -3105444537575 -48 7265280;-1799437271269 -51 7264620;-1490180449297 -48 7264619;918590343\
    51925 -52 7264556;-32389594876739 -52 7264555;189593010490739 -51 7264492;5706119451023 -5\
    0 7264491;88020427111545 -50 7264428;8720941345421 -51 7264427;153506245610057 -51 7264425\
    \x3b340344155708241 -52 7264423;117772815877301 -50 7264421;145017172896379 -52 7264396;14\
    7295456707761 -52 7264395;-22589790500833 -51 7264393;57087785664635 -52 7264391;-63537708\
    519841 -51 7264389;63978296813173 -51 7264388;5400954492759 -47 7264332;116098114476061 -5\
    2 7264331;139123653525015 -52 7264329;20578668979093 -49 7264327;32975365946185 -50 726432\
    5;31833795367511 -50 7264324;-5072369131743 -52 7264322;12942310524573 -51 7264300;6213384\
    4160191 -52 7264299;163271162618227 -52 7264297;110891588348111 -51 7264295;14228465596567\
    3 -52 7264293;55339422564983 -51 7264292;-145355760823 -48 7264290;-35660920711687 -52 726\
    4289;337804165130825 -52 7261548;175272458599287 -52 7261483;120127097094633 -52 7261481;6\
    63473732561041 -52 7261420;-6477410733611 -52 7261419;11162191215225 -47 7261417;107517096\
    4045041 -52 7261416;-37743924984819 -52 7261415;476824288404389 -52 7261355;15622597044484\
    9 -52 7261353;1050087898825649 -52 7261351;153812625940751 -50 7261349;3971042886187 -51 7\
    261323;-194226867003 -50 7261321;-273461060861451 -52 7261319;-71778128758627 -52 7261317;\
    105442652675999 -52 7261316;-23195081570909 -50 7261227;15158851337611 -50 7261225;4880894\
    33853341 -52 7261223;64664710327487 -51 7261221;-65041271425469 -51 7261220;27848305999912\
    1 -52 7261217;16751515081335 -52 7261195;2834931866085 -51 7261193;262803485181 -42 726119\
    1;35925956145667 -50 7261189;-21003912220717 -50 7261188;144949110516829 -52 7261185;10918\
    9273238959 -52 7261184;1767520029837 -50 7259435;-2584517336731 -51 7259433;3242981437806\
    9 -52 7259372;-15147571638917 -51 7259371;-4397397947733 -52 7259369;-1098772852827 -52 72\
    59368"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0000.rows.drop 1530).take 489) =
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice002.rows ++
        EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice003.rows).drop 506).take
        489 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.two 506 489 (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice002.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice003.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice009.rows
  exact PrefixCheck000325.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.rows.drop 5217).take 300) =
      (EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice010.rows.drop 97).take 300
        := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.one 97 300 (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice010.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice014.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 789
    (certificateNumeral% "292586580198622947783005202486050408331202204787382659647999984399415\
    3978453361459611193962139623863797731235027787107714036141694995948026775269232970912368\
    6535799161880921363809565684737784831807358517773708078095220043977280134146874776944651\
    779654971310734880217304802187136957965083053989601524842496")
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0000.rows.drop 1530).take 489)
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.rows.drop 5217).take 300) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice012
end

section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice013



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-3079124292429 -49 7259367;6538148652\
    129 -50 7259307;19594040065139 -52 7259305;2001544047255 -49 7259303;-16651829536595 -52 7\
    259275;-14231526757355 -52 7259273;18868328801467 -52 7259271;1048665777311 -49 7259269;47\
    01614314115 -51 7259268;19349913634577 -51 7259147;-8334279915179 -51 7259145;-54333138106\
    395 -52 7259143;3561880148689 -50 7259141;-3100452377921 -52 7259140;113095361895 -52 7259\
    136;-14277609557883 -52 7077164;712816540703 -51 7077161;3161894731557 -49 7077100;1173366\
    870997 -49 7077099;12135189018043 -51 7077097;3440281690567 -52 7077095;-17058599730235 -5\
    1 7077065;-32313921570377 -51 7077063;-45388818000339 -51 7077033;30993795686095 -52 70770\
    31;-52656487326557 -51 7077030;1033402389447 -47 7077029;-37440502882315 -52 7076972;82253\
    83514723 -50 7076971;27490265071335 -52 7076969;-17811518691667 -51 7076967;1683030608637 \
    -49 7076966;-4994034962611 -47 7076965;-2358093639111 -49 7076964;-171059078875 -50 707696\
    3;-21673738057747 -51 7076937;6608447083415 -52 7076935;43213003994921 -52 7076934;-352926\
    3933019 -48 7076933;70791022138063 -52 7076931;19669801696149 -52 7076930;-41874691658387 \
    -52 7076876;234555821133 -50 7076875;-2668766973031 -52 7076873;4179303889117 -50 7076871;\
    22438680664653 -51 7076870;446099899333 -47 7076869;-2699728313067 -50 7076868;26332718893\
    533 -52 7076867;5287719913061 -50 7076866;-6211763243539 -51 7076865;10404781359107 -50 70\
    76864;-52505050992751 -51 7075116;14760831144055 -50 7075115;-5389294113289 -49 7075113;-5\
    4207378477751 -52 7075052;10049692290337 -50 7075051;-23750523336897 -50 7075049;-62491431\
    25685 -52 7075047;-94927589388813 -51 7075017;-47911450272979 -50 7075015;-25934677685223\
    9 -52 7074988;15499364180185 -52 7074987;-198775485661791 -52 7074985;-56009323508621 -51 \
    7074983;-284010243518847 -51 7074982;-82418280544205 -52 7074981;-14307197970763 -50 70749\
    56;17073160849281 -51 7074955;-27812443638855 -51 7074953;80638867471553 -52 7074951;-6866\
    7634131969 -52 7074950;30096160894271 -51 7074949;-1016572316231 -52 7074948;-889528574848\
    53 -52 7074924;-7549710969245 -50 7074923;19277258393545 -49 7074921;70833575408977 -52 70\
    74919;169071001211043 -52 7074918;-52964940401437 -52 7074917;-132746205141293 -52 7074916\
    \x3b-20729598287887 -51 7074915;47889698111915 -52 7074892;-387362720291 -49 7074891;54173\
    260302953 -52 7074889;-106069487713751 -52 7074887;84672564513961 -52 7074886;-80509401346\
    789 -52 7074885;-15872228093271 -52 7074884;93259271537295 -52 7074883;-10446314321611 -5\
    2 7074882;-91524065377021 -52 7074828;2961140445839 -51 7074827;-4578689317811 -48 7074825\
    \x3b-11154186149535 -51 7074823;-19963463681505 -51 7074822;-98012679702333 -51 7074821;-1\
    38888257345369 -52 7074820;-63231925161607 -52 7074819;49703084533895 -52 7074818;22404083\
    813615 -52 7074816;-6787588115089 -51 7073068;-7211760975919 -51 7073065;5538077736653 -5\
    1 7073004;-48139262735917 -52 7073001;-16309128558135 -51 7072969;-90661218293785 -52 7072\
    967;27976358891743 -52 7072937;-1353271101671 -49 7072935;-44592431144259 -51 7072934;-378\
    688316081 -52 7072933;-34725221051339 -52 7072876;11254165207531 -52 7072875;-965442560470\
    1 -48 7072873;61779048940755 -52 7072871;-12695979664091 -52 7072870;77029503650141 -51 70\
    72869;-66791695912663 -51 7072868;-7115605150247 -50 7072867;-8678139287231 -50 7072780;-8\
    683450595069 -50 7072779;5237647529479 -51 7072777;43760228025023 -52 7072775;-33765564952\
    097 -52 7072774;572427201001 -50 7072773;-31811922180675 -51 7072772;-116349336201173 -52 \
    7072771;-74675520057827 -52 7072769;6393588277617 -49 7072768;29550376221729 -52 7071020;-\
    8142948157565 -51 7071017;-114398262212921 -51 7070956;-148094172862293 -52 7070953;-28464\
    352306723 -52 7070921;-107588295101305 -50 7070919;-38823797582179 -51 7070892;-9638823131\
    8645 -51 7070889;-192319023451985 -52 7070887;-414210182467943 -52 7070886;-37463288267774\
    1 -52 7070885;-95199325434137 -52 7070860;4283423292663 -52 7070857;55240491894257 -51 707\
    0855;-69493355571769 -51 7070854;-328198113181317 -52 7070853;6904933115881 -52 7070852;-8\
    9428856614825 -52 7070828;52983107736329 -52 7070825;-34012957660949 -52 7070823;-13952897\
    9147 -45 7070822;-296832848444549 -52 7070821;43006679353929 -50 7070820;74175506790545 -5\
    2 7070819;-121963257595669 -52 7070732;7846801261239 -52 7070729;-76303818344117 -52 70707\
    27;-150805905558301 -52 7070726;-242437804572365 -52 7070725;-18095285367039 -52 7070724;-\
    205530092080279 -52 7070723;-42389647394717 -52 7070720;-5313561819583 -51 7060780;6055028\
    6857139 -52 7060779;2305770470841 -51 7060716;4075780006073 -51 7060715;6537873044529 -51 \
    7060713;5968827223431 -50 7060711;-6781276948225 -52 7060681;-22361792103471 -52 7060679;2\
    2527189313519 -51 7060652;-606898463709 -50 7060651;-1069188986067 -52 7060649;-5536117978\
    7291 -52 7060647;-87324897134211 -52 7060646;33432885460671 -52 7060645;-51183765177135 -5\
    2 7060588;1264968169951 -47 7060587;33569065126215 -52 7060585;52343237400313 -52 7060583;\
    9546343356641 -51 7060582;-118435848798727 -52 7060581;8819983023219 -49 7060579;-97326025\
    89123 -52 7060556;14243353387517 -51 7060555;-33731366867819 -52 7060553;1484556266643 -5\
    2 7060551;-28742374874781 -52 7060550;34934744627965 -52 7060549;-2148543899861 -49 706054\
    7;-43608327766173 -52 7060546;-1609621494705 -51 7060521;-58836012475 -47 7060519;-6660200\
    2536605 -52 7060517;5410941942853 -50 7060515;-5004251071621 -51 7060514;-11978263023337 -\
    51 7060492;56473130599009 -52 7060491;-1845054043481 -50 7060489;3090034015425 -51 7060487\
    \x3b-11268489416795 -51 7060486;23811655607831 -52 7060485;25782974703685 -52 7060483;1491\
    2483779997 -52 7060482;5469778170473 -50 7060481;14342644340037 -52 7060480;-872655034350\
    1 -50 7058732;111152010558207 -52 7058731;6498173735745 -52 7058668;10873827291825 -52 705\
    8667;-6623715300499 -50 7058665;-992232897091 -49 7058663;-62099922619943 -52 7058633;7362\
    746286467 -52 7058631;-65794333595329 -51 7058604;110126452808541 -52 7058603;767939145137\
    3 -52 7058601;-1366636865137 -51 7058599;-1534345982861 -45 7058598;114729504106123 -52 70\
    58597;39628020164145 -51 7058540;-1157556263283 -46 7058539;21021388149785 -51 7058537;315\
    8404105119 -50 7058535;52577501025975 -51 7058534;-38645168234409 -51 7058533;-37207180039\
    785 -52 7058531;3965352442103 -52 7058508;-30061586767885 -52 7058507;-39396152100731 -51 \
    7058505;-978114437281 -50 7058503;5572054773317 -52 7058502;-122652002842999 -52 7058501;-\
    6959342945005 -51 7058499;-13338886955641 -50 7058498;64355929273935 -52 7058444;-19679464\
    710683 -52 7058443;14578388838107 -50 7058441;1452793306491 -51 7058439;-3916534339859 -5\
    1 7058438;-10704193828569 -48 7058437;119582272237805 -51 7058435;-16453193696001 -51 7058\
    434;98654624632549 -52 7058432;67002950995033 -52 7011628;-7160759114121 -50 7011625;10939\
    846722629 -52 7011564;1528285476139 -49 7011563;6330860620671 -50 7011561;-31921905915601 \
    -52 7011559;11660188731181 -49 7011497;97242601176171 -52 7011495;19951899293511 -52 70114\
    93;-7781404076543 -49 7011436;32593252215513 -52 7011435;-19854202540727 -52 7011433;-6448\
    6721730105 -52 7011431;1104432638587 -52 7011429;-32057284484585 -50 7011428;946905716021 \
    -52 7011427;29932805797343 -51 7011401;-11861415228643 -50 7011399;-44184316807075 -51 701\
    1397;-52986313502589 -52 7011395;10007842188563 -51 7011394;-18588526020267 -52 7011340;-5\
    624365104641 -50 7011339;-51523356622099 -52 7011337;-9497340479083 -51 7011335;6788454000\
    4709 -51 7011333;26247697094469 -50 7011332;-5132215032977 -51 7011331;-8426654694359 -51 \
    7011330;17684697907753 -52 7011329;-9105776757691 -52 7011328;-74627037065699 -52 7009580;\
    113595294655351 -52 7009579;-8298512928719 -52 7009577;10277920835515 -50 7009516;12604332\
    3526215 -52 7009515;-6426071549449 -49 7009513;947309314873 -47 7009511;232176226234149 -5\
    2 7009452;215196858506873 -51 7009451;245231119103115 -52 7009449;64025058450153 -51 70094\
    47;210110177725985 -52 7009445;9365637415057 -50 7009420;-53561249105123 -51 7009419;-2156\
    1221465159 -52 7009417;-27088536530975 -52 7009415;-20153931268375 -52 7009413;-5869802426\
    955 -50 7009412;-101427959341189 -52 7009388;-61661266299639 -50 7009387;-1169223809713 -5\
    2 7009385;-27212438425173 -52 7009383;49765925146089 -52 7009381;-14003960297751 -50 70093\
    80;73249371301395 -52 7009379;12688368246185 -52 7009356;38976339243897 -51 7009355;869640\
    21380493 -52 7009353;22489941723751 -50 7009351;44051492156785 -51 7009349;3168662096835 -\
    49 7009348;-12762322187 -47 7009347;12237267230901 -50 7009346;102753436868051 -52 7009292\
    \x3b7451510049049 -50 7009291;13171930261981 -52 7009289;27777755070533 -51 7009287;825689\
    27398995 -52 7009285;5643277029255 -51 7009284;12515655538971 -51 7009283;41638745418981 -\
    52 7009282;19964227575305 -51 7009280;309208439975 -46 7007532;8070168060599 -52 7007529;1\
    5536699770421 -50 7007468;-3712293957065 -52 7007465;40112970257777 -52 7007401;7528205595\
    477 -52 7007399;-15254949485631 -50 7007397;-29093516756827 -51 7007340;1586628806697 -52 \
    7007339;3936398691471 -48 7007337;8332851499997 -49 7007335;-46058220183815 -51 7007333;19\
    332818945189 -52 7007332;64768205137081 -51 7007331;-5161360866073 -52 7007244;-1864690613\
    8199 -52 7007243;-143176005395 -48 7007241;84085756300893 -52 7007239;-29310208621921 -50 \
    7007237;-5185489586211 -51 7007236;38249729730571 -52 7007235;-2477560351181 -48 7007233;6\
    1897608562599 -52 7007232;-920268222689 -51 7005484;5484383552079 -52 7005481;938016361165\
    29 -52 7005420;-39715238911401 -52 7005417;91810518630391 -52 7005356;62741705426199 -52 7\
    005353;38294985384783 -52 7005351;-13943959786451 -51 7005349;-23337375624927 -51 7005324;\
    -2298373724067 -50 7005321;-6092210689985 -49 7005319;116054781275183 -52 7005317;-8366450\
    3629243 -52 7005316;-140617961619095 -52 7005292;-23360459795903 -50 7005289;-479442659531\
    75 -52 7005287;9408275206695 -51 7005285;-20077870722539 -49 7005284;65361889499949 -51 70\
    05283;34096396048851 -52 7005196;-1869731128187 -48 7005193;102110606822883 -52 7005191;76\
    42264351057 -48 7005189;-36585554363709 -52 7005188;73016788529295 -52 7005187;62368655359\
    659 -52 7005184;4930603434945 -50 6995340;-4250467862377 -50 6995308;1845880914891 -47 699\
    5244;2083398876997 -49 6995243;20006909881961 -51 6995180;12634961450453 -51 6995179;20240\
    185675069 -51 6995177;5826350448425 -51 6995175;17468248758213 -49 6995116;-2114337413662\
    5 -51 6995115;9747221833919 -51 6995113;-8528994088341 -51 6995111;-45667666659911 -52 699\
    5109;-75729127781491 -52 6995052;43990172819161 -52 6995051;8803645693565 -52 6995049;-154\
    53504075131 -52 6995047;-49455996970569 -52 6995045;40965322868643 -51 6995043;24696381429\
    51 -52 6995020;6853911067009 -51 6995019;-1021119576551 -47 6995017;31346956405649 -51 699\
    5015;-137459739375813 -52 6995013;195035443244773 -52 6995011;9929115962923 -52 6995010;21\
    219378841145 -51 6994988;-6324507634877 -51 6994987;20500220709157 -52 6994985;11663423802\
    77 -47 6994983;-51278656005533 -52 6994981;6928065570661 -49 6994979;-28312466547315 -52 6\
    994978;-15604942788589 -51 6994977;72219172211829 -52 6994956;-4992858366369 -51 6994955;7\
    7813894419709 -52 6994953;-8727271215325 -52 6994951;-4491480011229 -51 6994949;3622648448\
    5695 -51 6994947;-45351702230295 -52 6994946;-103566952673699 -52 6994945;-10899886544671 \
    -51 6994944;91859034351925 -52 6993196;189593010490739 -51 6993195;-32389594876739 -52 699\
    3132;5706119451023 -50 6993131;-1799437271269 -51 6993129;-1490180449297 -48 6993127;15350\
    6245610057 -51 6993068;340344155708241 -52 6993067;88020427111545 -50 6993065;872094134542\
    1 -51 6993063;117772815877301 -50 6993061;-22589790500833 -51 6993004;57087785664635 -52 6\
    993003;145017172896379 -52 6993001;147295456707761 -52 6992999;-63537708519841 -51 6992997\
    \x3b63978296813173 -51 6992995;139123653525015 -52 6992972;20578668979093 -49 6992971;5400\
    954492759 -47 6992969;116098114476061 -52 6992967;32975365946185 -50 6992965;3183379536751\
    1 -50 6992963;-5072369131743 -52 6992962;163271162618227 -52 6992908;110891588348111 -51 6\
    992907;12942310524573 -51 6992905;62133844160191 -52 6992903;142284655965673 -52 6992901;5\
    5339422564983 -51 6992899;-145355760823 -48 6992898;-35660920711687 -52 6992896;-895628164\
    265 -50 6991244;-2140896298149 -50 6991212;-2068013750847 -51 6991148;37992198768055 -51 6\
    991147;1039911211853 -46 6991084;24887060894309 -51 6991081;15510573776097 -51 6991020;614\
    4376018953 -50 6991019;27308390221407 -50 6991017;-33809652173049 -51 6991015;98409547033 \
    -47 6991013;-12655195567169 -51 6990956;-5723129878367 -50 6990955;-1653274721963 -49 6990\
    953;47391235035113 -51 6990951;4324086327545 -47 6990949;6652787512127 -51 6990947;-234555\
    41222851 -50 6990892;15852844427037 -51 6990891;1439677622751 -47 6990889;-1648661206305 -\
    48 6990887;20840748878507 -51 6990885;4369505553599 -49 6990883;-11813808945107 -50 699088\
    1;-23237464795839 -50 6990860;-7231085699409 -51 6990859;-2264399064617 -49 6990857;-50539\
    189807431 -51 6990855;21271412337749 -49 6990853;-38343611553157 -51 6990851;267209633783\
    7 -49 6990849;2740958143357 -48 6990848;-5124615943505 -49 6814956;294162502337 -47 681495\
    5;69774124008915 -52 6814952;-2628175172129 -50 6814951;1764885238493 -48 6814919;28506786\
    10017 -49 6814918;-43928930859665 -51 6814855;5823556945597 -50 6814854;-25730356531051 -5\
    1 6814853;50816747009437 -52 6814852;-1643437940519 -50 6814792;9412090088477 -50 6814791;\
    -900356706395 -50 6814790;1668202901991 -47 6814788;19335012411131 -52 6814787;-4914786985\
    237 -49 6814786;-13733085216237 -51 6814731;-4626238310283 -50 6814727;-12470448690149 -5\
    1 6814726;27073401108347 -51 6814724;-4754443402427 -50 6814722;1772752588107 -50 6814721;\
    32276586359583 -51 6814720;-5664959641295 -49 6812908;-69516786985 -45 6812907;20354494047\
    7 -49 6812904;-71532895153 -51 6812903;-1353086203183 -49 6812871;6109936824007 -49 681281\
    1;1564579751481 -50 6812807;73189657084503 -51 6812806;-430216733171 -49 6812805;-36963620\
    96977 -50 6812804;10391114441221 -51 6812748;-41464723962277 -51 6812747;1689562173615 -4\
    9 6812744;-12367065004303 -51 6812743;-23770971985193 -51 6812742;-24243935795739 -51 6812\
    740;30041000007781 -51 6812739"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0000.rows.drop 2019).take 474) =
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice003.rows ++
        EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice004.rows).drop 483).take
        474 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.two 483 474
    (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice003.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice004.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice009.rows
  exact PrefixCheck000325.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.rows.drop 5517).take 449) =
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice010.rows ++
        EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice011.rows).drop 397).take
        449 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.two 397 449 (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice010.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice011.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice014.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 923
    (certificateNumeral% "268306489557182040096354552391558395224000041242615724259069134918400\
    5324930068877825773895384234296457123537152374205574519751966869337334314258822180516553\
    2968649921290921133837506471522676885207912577073160454636127013270958164382568906406074\
    955025540566296121434614571861402937187955273367552")
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0000.rows.drop 2019).take 474)
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.rows.drop 5517).take 449) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice013
end

section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice014



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "7602334872899 -51 6812738;10148795557\
    657 -51 6812683;12270365340701 -51 6812679;187170845191 -47 6812678;4827804148501 -51 6812\
    676;-28229602868587 -51 6812674;1629657996171 -50 6812672;-9949211014885 -50 6806764;-2399\
    17463103 -48 6806763;-3298724811079 -51 6806760;-7962897489437 -51 6806759;20774619828979 \
    -51 6806728;6600726472467 -51 6806727;-2509432120329 -51 6806726;-8001241116067 -51 680666\
    4;-2796641896491 -50 6806663;-3719134696521 -51 6806662;-26518918482433 -51 6806661;-10737\
    702788943 -50 6806660;-5478611333957 -50 6806600;-7193038175377 -50 6806599;2834208629771 \
    -51 6806598;-51175031411 -50 6806596;20034689641059 -51 6806594;27369080750949 -51 6806540\
    \x3b-7102593291799 -51 6806539;6553060429575 -50 6806536;-1181334127201 -51 6806535;153842\
    73263619 -51 6806534;41807882879433 -51 6806532;11824629789841 -51 6806530;24550094587501 \
    -51 6806529;-32252443443469 -51 6806528;-5716726794111 -48 6804747;-13134951156749 -51 680\
    4715;-56366839321 -44 6804712;2106288340363 -51 6804711;-2006005842075 -50 6804680;-257937\
    29329149 -51 6804679;-6218678899877 -51 6804619;-23947875621131 -50 6804616;-1687495740845\
    3 -51 6804615;1740296008843 -50 6804614;19350242479981 -49 6804613;-38231060434177 -50 680\
    4612;1843748117685 -48 6804555;-32065006159033 -51 6804552;-4878232065035 -49 6804551;6184\
    493340857 -49 6804550;-1002159029311 -47 6804548;-7842300754879 -49 6804546;170213905207 -\
    49 6804491;21047785888789 -50 6804488;9649569959915 -50 6804487;-2092397293267 -50 6804486\
    \x3b7436558628237 -50 6804484;-4909637113441 -49 6804482;3055386874617 -47 6804480;7116112\
    899721 -49 6802668;64777874231287 -51 6802664;279119060137 -50 6802631;21823618490195 -52 \
    6802630;15051323123905 -51 6802567;274500585111 -48 6802566;-1967087481477 -51 6802565;902\
    48132206525 -52 6802564;7513935041191 -50 6802443;13325794935849 -51 6802439;-652503216130\
    9 -51 6802438;-4688466198869 -51 6802436;-2040172984727 -47 6802433;61642743801125 -51 680\
    2432;-5912710277541 -51 6749420;5937491069683 -51 6749416;-4433278942567 -50 6749415;-3130\
    8364935679 -51 6749319;18760611404895 -51 6749317;-15715924869111 -49 6749316;101405050667\
    77 -51 6749195;-9133839673895 -50 6749191;-5748300698735 -48 6749188;-16805526092033 -51 6\
    749186;1542940912683 -50 6749185;-7907498621681 -49 6749184;13783480427191 -51 6741228;-45\
    07792211655 -51 6741227;-7153900438269 -50 6741224;-7622542435681 -51 6741223;-50451334380\
    997 -51 6741128;-8077740981263 -48 6741127;-86345204596653 -51 6741125;100495635568453 -5\
    1 6741124;-2378511165113 -49 6741064;2003512858823 -50 6741063;-4407454745143 -50 6741060;\
    1365463022281 -49 6741058;29194768281733 -51 6741004;-353811547975 -51 6741003;34690074304\
    7 -48 6741000;-5563987738381 -51 6740999;-38898459324139 -51 6740996;1546048914149 -47 674\
    0994;10401545447117 -50 6740993;430049910487 -46 6740992;-741387113757 -49 6739211;-253054\
    7224469 -51 6739176;-31933710987 -49 6739175;-88159299143989 -51 6739080;-24969674509199 -\
    51 6739079;-33975866999539 -51 6739077;-44146207609295 -51 6739076;-41489860442049 -51 673\
    8955;-2412491403003 -47 6738952;-50758501208885 -51 6738951;-5574540561321 -47 6738948;-27\
    686739401749 -51 6738946;-33892262701637 -51 6738944;447009142659 -50 4193643;115852131284\
    57 -51 4193387;-18207273417395 -52 4193385;413740624081 -50 4193384;24794770885803 -52 419\
    3380;-26263074321903 -52 4193379;-270025559885 -52 4193323;-12353461857569 -52 4193320;-74\
    2124174419 -52 4193319;-4150614798639 -52 4193318;-32816984641071 -52 4193315;859700075608\
    5 -52 4193314;1269380593757 -49 4193313;104492763555 -48 4193291;-10209195132487 -52 41932\
    83;545311449307 -51 4193281;1444198393719 -52 4192619;-17862409170267 -51 4192363;-5217855\
    4226543 -51 4192361;49316371490875 -51 4192360;52279592102323 -52 4192356;16805247579317 -\
    50 4192355;3616176410471 -50 4192299;-42418854128341 -52 4192296;5741318709315 -50 4192295\
    \x3b4574145903215 -50 4192294;-4085430131365 -51 4192291;833576079155 -47 4192290;-8658842\
    229161 -52 4192289;880168167247 -49 4062571;-13223793622753 -52 4062475;4215806573083 -51 \
    4062411;-48793793445343 -52 4062315;7525749519375 -52 4062313;9283739904151 -51 4062312;-3\
    13571183755 -48 4062310;6900263133585 -49 4062308;17700433923915 -50 4062307;630146807304\
    1 -52 4062283;19097504726873 -52 4062280;-1631566681587 -49 4062278;-24319514107129 -52 40\
    62275;-6950245849655 -51 4062274;931589731453 -51 4062251;-19967914568219 -51 4062248;1566\
    807609499 -52 4062246;-188992715413 -52 4062243;22023710051273 -52 4062242;-3091002290934\
    9 -52 4062241;-5031918027407 -52 4062219;19827187738371 -51 4062211;-7907780527339 -51 406\
    2210;-6599505799869 -52 4062209;2822407457571 -51 4061547;-8637396937371 -52 4061451;13271\
    6671915 -52 4061387;8570897075383 -51 4061291;-103283314240941 -52 4061289;-1275281534125\
    3 -50 4061288;-171951335827245 -52 4061286;16165785351785 -52 4061284;17433994685971 -51 4\
    061283;5247519786337 -52 4061259;27611794685915 -51 4061256;312645898421 -46 4061254;-4356\
    5047333475 -52 4061251;54374987440169 -52 4061250;-15714289938155 -51 4061227;-64038752276\
    441 -52 4061224;-49279461245 -46 4061222;-84829390802839 -52 4061219;-18108233849319 -52 4\
    061218;-1595484465863 -52 4061217;-1208718837001 -52 3997035;-8882018157115 -52 3996939;19\
    933230914727 -52 3996779;-2799011476419 -49 3996777;6712546149247 -52 3996776;616377664091\
    3 -51 3996772;18326069097715 -51 3996771;-2232168800033 -50 3996715;4092941884225 -52 3996\
    712;-6068205129913 -50 3996707;2515514913333 -50 3996706;4873265453427 -51 3996705;1810593\
    302117 -52 3996683;4325959019789 -51 3996675;-16296271854055 -52 3996673;109566229901 -48 \
    3996011;-6048144805667 -52 3995915;33895495778281 -52 3995755;-75464326896735 -52 3995753;\
    -7106050724997 -50 3995752;44010710905979 -51 3995748;-18953881871467 -50 3995747;28127976\
    91677 -50 3995691;4920140859015 -51 3995688;35082155382939 -51 3995683;580752611103 -50 39\
    95682;2568972281189 -50 3995681;-4415805349659 -52 3145067;9881253799125 -52 3144971;-5655\
    118830157 -51 3144907;-2355758150787 -48 3144875;15718415227471 -52 3144872;-8896435676567\
    1 -52 3144870;-4008353161779 -52 3144869;11627849482771 -51 3144811;11454662936531 -52 314\
    4809;954781914315 -49 3144808;4239151233041 -48 3144806;-21118489199261 -50 3144805;212899\
    27618549 -51 3144804;-35990335864253 -51 3144803;9744221030809 -51 3144747;-7585770694297 \
    -51 3144744;7926147792301 -51 3144743;-477134696641 -51 3144742;-45440489474887 -52 314474\
    1;-27452038769279 -50 3144739;-10530425887817 -51 3144738;46104136368489 -52 3144737;-1824\
    326456563 -51 3144715;-8360603896769 -49 3144709;-5991270847765 -51 3144707;8501127235571 \
    -52 3144705;13304816555507 -52 3144043;-3572970981509 -52 3143947;10537615423297 -52 31438\
    83;-33104473147853 -52 3143851;-84711268546199 -52 3143848;-5537304866505 -47 3143846;1574\
    70118698147 -52 3143845;-1756223940925 -46 3143787;-88119678193675 -52 3143785;18713424578\
    107 -50 3143784;148600350344203 -52 3143782;-113838226830069 -52 3143781;45141765735355 -5\
    2 3143780;1685649112663 -48 3143779;-38685105496873 -52 3143723;51913728707517 -52 3143720\
    \x3b-2682643070185 -49 3143719;61449210362881 -52 3143718;-280418091437831 -52 3143717;261\
    201577567605 -52 3143715;13937490231385 -51 3143714;4841881909159 -52 3143713;47891841654\
    9 -49 3013995;-18635922025707 -52 3013899;-59242091295 -51 3013897;712816540703 -51 301389\
    6;28886167257759 -52 3013835;-86750533139529 -52 3013832;-73405549450423 -52 3013803;62688\
    24899263 -49 3013800;-117674792895549 -51 3013798;5393174472587 -52 3013797;-1438767689266\
    37 -52 3013739;17039467691663 -51 3013737;-14133452887597 -51 3013736;7209256984317 -48 30\
    13734;-1849266811379 -51 3013733;9262668412627 -49 3013732;12567608981569 -51 3013731;-350\
    61316946209 -52 3013707;68439698511775 -52 3013704;11892118534391 -52 3013702;465707514719\
    67 -51 3013701;-5231855549103 -51 3013699;36321532593003 -51 3013698;10888910948055 -50 30\
    13675;-90612926621543 -52 3013672;7276885255479 -50 3013670;-1145038853855 -47 3013669;-99\
    750614669137 -52 3013667;7664347249697 -49 3013666;23252751673889 -51 3013665;96213363204\
    3 -50 3013643;3794513951939 -48 3013640;14855532811789 -51 3013638;7199265035521 -50 30136\
    37;123546627199051 -52 3013635;2733954678803 -51 3013634;-17751999594555 -51 3013633;21588\
    014431809 -51 3013632;13901895353447 -52 3012971;-492498072837 -50 3012875;-900222799353 -\
    51 3012811;-99673573482137 -52 3012779;-45578347095619 -51 3012776;-2365254473457 -47 3012\
    774;190481474614335 -52 3012773;-6722993419807 -48 3012715;25786546156837 -51 3012713;-949\
    42110247745 -50 3012712;-129233779859661 -51 3012710;-417818918087597 -52 3012709;27924686\
    25029 -48 3012708;302030855566905 -52 3012707;-18439143357357 -52 3012683;4950066821799 -4\
    8 3012680;26841628144895 -52 3012678;16482196732595 -52 3012677;-47077629216171 -50 301267\
    5;14834000785887 -50 3012674;-4508453075171 -50 3012651;-96713904989215 -52 3012648;140027\
    28438983 -50 3012646;48466193139753 -52 3012645;10197306607585 -51 3012643;-6460203718335 \
    -50 3012642;24695990356251 -52 3012641;-119582388086931 -52 3011851;-38064044606763 -51 30\
    11849;-5389294113289 -49 3011848;-327332358100583 -52 3011784;-100113239439261 -51 3011755\
    \x3b-165800840905557 -51 3011752;-442731315994287 -52 3011750;-183760059169683 -52 3011749\
    \x3b-16078983571487 -52 3011691;58004625400285 -51 3011689;-27812443638855 -51 3011688;613\
    96399219971 -52 3011686;89619502537843 -52 3011685;-6249381820165 -49 3011684;-10165723162\
    31 -52 3011683;-25655276262831 -52 3011659;74696194263927 -51 3011656;43835709657003 -50 3\
    011654;-29239082246407 -52 3011653;-104893780821509 -52 3011651;21726203915435 -52 3011650\
    \x3b-22168832749547 -50 3011595;-137767446493197 -52 3011592;-28728083238863 -52 3011590;-\
    228314266748745 -52 3011589;-68107893576245 -52 3011587;8772168089793 -52 3011586;68997135\
    22355 -52 3011584;5538077736653 -51 2997547;-6787588115089 -51 2997515;-48139262735917 -5\
    2 2997513;-7211760975919 -51 2997512;-90661218293785 -52 2997449;-16309128558135 -51 29974\
    48;-21693797898689 -52 2997419;-1353271101671 -49 2997417;1552192399701 -47 2997416;-44592\
    431144259 -51 2997414;-378688316081 -52 2997413;-53973880306753 -52 2997355;1125416520753\
    1 -52 2997353;11113585750397 -52 2997352;3193769299619 -50 2997350;65524059859161 -52 2997\
    349;-618352437527 -50 2997347;-5729850850217 -49 2997323;61779048940755 -52 2997321;-10049\
    6929368463 -52 2997320;-25471056862567 -52 2997318;88534947441121 -52 2997317;-66791695912\
    663 -51 2997315;-406078294545 -46 2997314;-8683450595069 -50 2997289;180290334691 -51 2997\
    288;-758234559955 -52 2997285;-8808394669265 -50 2997283;-14162161889599 -52 2997282;-1753\
    6568909153 -51 2997259;43760228025023 -52 2997257;5237647529479 -51 2997256;-3376556495209\
    7 -52 2997254;3047943363959 -52 2997253;-49461682471751 -52 2997251;-81115757524113 -52 29\
    97250;-74675520057827 -52 2997249;6393588277617 -49 2997248;-38305514948775 -49 2995371;-1\
    92319023451985 -52 2995369;-374632882677741 -52 2995365;-8206118651551 -49 2995307;-102869\
    34856097 -49 2995305;4283423292663 -52 2995304;-238146143021805 -51 2995301;-938096319924\
    9 -52 2995299;-89428856614825 -52 2995275;-112055785032223 -50 2995273;-86003603407209 -5\
    2 2995272;-139528979147 -45 2995270;-727186028849769 -52 2995269;143562365108993 -52 29952\
    67;74175506790545 -52 2995266;-121963257595669 -52 2995211;-159370811458241 -51 2995205;-1\
    281060513225 -49 2995203;-89083999409645 -50 2995202;-42389647394717 -52 2995200;410246697\
    50535 -52 2948459;-24262127682751 -52 2948363;-17010383002603 -52 2948361;-4406605403657 -\
    51 2948360;-11201045804375 -51 2948267;-19448918249747 -52 2948264;-16235526541561 -51 294\
    8261;22202423893551 -52 2948203;-141507573137 -52 2948201;-72485337206383 -52 2948200;-391\
    0119184085 -52 2948197;-18439556982367 -52 2948196;76763968589037 -52 2948195;-11309435125\
    975 -52 2948139;-63113730920817 -52 2948136;-8075146074437 -50 2948133;-132711531437771 -5\
    2 2948131;27671938928975 -50 2948130;43971054095163 -51 2948129;5846998462097 -51 2948107;\
    -5408182792373 -52 2948104;-80587603582619 -52 2948101;2366456036809 -50 2948099;-72976735\
    91559 -52 2948097;24602395495589 -52 2948096;-267813089029 -51 2947435;-12332352129527 -5\
    1 2947339;58729727133653 -52 2947243;-14254237205663 -51 2947240;15092216073827 -51 294723\
    7;-31057612645973 -51 2947179;-56207357924493 -52 2947177;-185337930475809 -52 2947176;993\
    85432407505 -52 2947173;-132729970488331 -52 2947172;1090752305297 -52 2947171;32328142108\
    115 -52 2947115;8250138782463 -49 2947112;233077910518879 -52 2947109;-96175251978339 -51 \
    2947107;-82484968099957 -52 2947106;25355564014477 -52 2947105;-28696951654853 -52 2944267\
    \x3b-12375740158353 -51 2944265;-8298512928719 -52 2944264;-22211169310209 -51 2944171;494\
    54435700975 -51 2944168;10707493068623 -52 2944165;6044086680191 -49 2944107;615833674199\
    9 -52 2944105;-21561221465159 -52 2944104;21093763812311 -51 2944101;13816535705089 -50 29\
    44100;-5869802426955 -50 2944099;-55083008860837 -52 2944043;-31270992336637 -51 2944040;1\
    01052922944295 -52 2944037;-24079215510043 -50 2944035;24769202248229 -51 2944033;35546103\
    65171 -52 2944011;6709609111007 -50 2944008;79206871677985 -52 2944005;-53350405121445 -5\
    2 2944003;1457790515323 -49 2944001;22799900512641 -52 2944000;25848096087 -45 2932075;-56\
    8658286367 -51 2932011;1153682334961 -50 2931979;-1150025404073 -52 2931977;-1033278535094\
    5 -52 2931976;3294860941213 -52 2931883;-64741934701955 -52 2931881;9646747485337 -51 2931\
    880;-23466177980241 -51 2931877;894848129263 -48 2931819;12071197691561 -52 2931817;-11690\
    590159791 -52 2931816;-87943402074169 -52 2931813;-596144584203 -49 2931811;-7964845529438\
    1 -52 2931755;4603303698209 -52 2931753;9126905468975 -51 2931752;-106726405290629 -52 293\
    1749;10852030308271 -52 2931747;37979396376859 -52 2931746;13848617636495 -50 2931745;2480\
    3177202387 -52 2931723;19323348290463 -52 2931721;10484885215425 -50 2931720;4674475482016\
    9 -51 2931717;-29922044675977 -52 2931715;-70480369832481 -52 2931713;51613431903397 -52 2\
    931712;93801636116529 -52 2927915;-920268222689 -51 2927883;-39715238911401 -52 2927881"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0000.rows.drop 2493).take 511) =
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice004.rows ++
        EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice005.rows).drop 445).take
        511 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.two 445 511 (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice004.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice005.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice009.rows
  exact PrefixCheck000325.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.rows.drop 5966).take 298) =
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice011.rows ++
        EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice012.rows).drop 334).take
        298 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.two 334 298
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice011.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice012.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice014.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 809
    (certificateNumeral% "119846208990821060476305756673668319253118269044653018272115146674775\
    0870961956829262871901185393196042176156563862212015379735142839764089280616076321703733\
    9886664642932562197102097790981913837485103529226282078410839841861911159637474651071384\
    6882230642692803111442801537693254469517012072604572156579971072")
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0000.rows.drop 2493).take 511)
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.rows.drop 5966).take 298) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice014
end

section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice015



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "5484383552079 -52 2927880;91810518630\
    391 -52 2927787;38294985384783 -52 2927785;62741705426199 -52 2927784;-13943959786451 -51 \
    2927781;-23337375624927 -51 2927723;-6092210689985 -49 2927721;-2298373724067 -50 2927720;\
    116054781275183 -52 2927717;-83664503629243 -52 2927715;-140617961619095 -52 2927659;-4794\
    4265953175 -52 2927657;-23360459795903 -50 2927656;9408275206695 -51 2927653;-200778707225\
    39 -49 2927651;65361889499949 -51 2927649;34096396048851 -52 2927627;102110606822883 -52 2\
    927625;-1869731128187 -48 2927624;7642264351057 -48 2927621;-36585554363709 -52 2927619;73\
    016788529295 -52 2927617;62368655359659 -52 2927616;1473490302993 -52 2620779;-15615618109\
    275 -52 2620683;22220708711593 -51 2620680;-944515004555 -48 2620619;38899306855895 -51 26\
    20616;5175847161841 -48 2620615;-2628175172129 -50 2620614;-50738419788859 -52 2620555;280\
    93278465531 -52 2620552;-11908908988851 -50 2620550;-87656900031977 -52 2620549;8416853170\
    8357 -51 2620548;-27466632290037 -52 2620523;18477546936285 -51 2620520;15352192105241 -5\
    2 2620518;-5070431963261 -50 2620516;4330798316345 -49 2620515;47708558247083 -52 2620459;\
    -47621434635401 -52 2620456;47583236029583 -52 2620455;25086730527649 -52 2620454;72240294\
    334299 -52 2620452;-66170631309951 -52 2620451;15275456858895 -52 2620450;-61157828220129 \
    -52 2620449;-8453677911155 -50 2620427;-1429970042371 -48 2620424;-3375631778477 -51 26204\
    22;49191924236539 -52 2620420;4088317159237 -50 2620419;-746163063579 -52 2620417;48403327\
    62809 -48 2620416;3147983562027 -50 2619755;10744177250143 -52 2619659;13493601073001 -52 \
    2619595;-17199922006441 -52 2619531;-17118459571697 -50 2619528;13418131209847 -52 2619526\
    \x3b52265522720117 -51 2619525;139989427964771 -52 2619524;-7873329940155 -49 2619499;-118\
    89522334661 -51 2619496;128953627788297 -52 2619494;-139527514492329 -52 2619492;-10062651\
    128665 -50 2619491;-67448031774183 -52 2619435;24048616040987 -52 2619432;-75391489002813 \
    -51 2619431;-13299652387997 -52 2619430;-353678049506219 -52 2619428;326418345576721 -52 2\
    619427;-33728262455385 -51 2619426;12126461511399 -50 2619425;-5664959641295 -49 2616587;1\
    672950262667 -48 2616584;2520607733813 -48 2616552;-69516786985 -45 2616523;888302006867 -\
    47 2616520;24108597712095 -50 2616519;-71532895153 -51 2616518;6109936824007 -49 2616459;-\
    8479114358799 -51 2616456;36726040641703 -50 2616455;14576458115493 -49 2616454;4341188606\
    8723 -51 2616453;-5589074336219 -50 2616452;10391114441221 -51 2616427;21992614673077 -51 \
    2616424;34977693577279 -51 2616423;-210994346621 -47 2616422;8090548774909 -49 2616420;-49\
    4022642577 -46 2616419;-41464723962277 -51 2616363;-51839315385 -47 2616360;-399518892819\
    9 -47 2616359;-12367065004303 -51 2616358;-416565245351 -44 2616356;16467671233001 -51 261\
    6355;7602334872899 -51 2616353;10148795557657 -51 2616331;17770423579563 -51 2616328;31663\
    30420511 -51 2616327;-826920854257 -51 2616326;2573062705603 -51 2616324;-13592104681695 -\
    51 2616323;-10171038379959 -49 2616321;-1740379285677 -50 2616320;42808317050021 -52 26145\
    36;8537354602185 -51 2614472;40538058601641 -50 2614471;25693043141361 -51 2614408;3498870\
    6410259 -50 2614406;-147141535128785 -51 2614405;258473122385501 -51 2614404;493046339360\
    1 -51 2614376;19030029505853 -51 2614374;4635523481481 -48 2614372;64490080501865 -52 2614\
    371;2118695228691 -50 2614280;21256712981709 -51 2614278;41643597846923 -51 2614276;466657\
    04153595 -51 2614275;59299985522823 -51 2614272;-1321596120457 -51 2612491;-239917463103 -\
    48 2612427;2161586701771 -47 2612424;806551340391 -49 2612423;-7962897489437 -51 2612422;-\
    2357616651219 -48 2612363;-525267269173 -50 2612360;27215164038973 -51 2612358;-1885659995\
    323 -47 2612357;14339844757599 -51 2612356;-13708164375401 -51 2612267;-5266621638457 -51 \
    2612264;6807250482457 -51 2612263;-677911975353 -51 2612262;1601112557371 -49 2612260;-416\
    9470658525 -51 2612258;20034689641059 -51 2612257;-3376563139651 -50 2612235;-690190339304\
    5 -50 2612232;-475576552163 -51 2612230;10009010061215 -51 2612228;8187699484205 -51 26122\
    25;-28599992713567 -51 2612224;-5716726794111 -48 2608395;-2006005842075 -50 2608360;-1313\
    4951156749 -51 2608331;-56366839321 -44 2608328;-25793729329149 -51 2608327;2106288340363 \
    -51 2608326;-6218678899877 -51 2608267;-23947875621131 -50 2608264;1740296008843 -50 26082\
    63;-16874957408453 -51 2608262;19350242479981 -49 2608261;-38231060434177 -50 2608260;1843\
    748117685 -48 2608171;-32065006159033 -51 2608168;6184493340857 -49 2608167;-487823206503\
    5 -49 2608166;-1002159029311 -47 2608164;-7842300754879 -49 2608161;170213905207 -49 26081\
    39;21047785888789 -50 2608136;-2092397293267 -50 2608135;9649569959915 -50 2608134;7436558\
    628237 -50 2608132;-4909637113441 -49 2608129;3055386874617 -47 2608128;12965445987689 -5\
    1 2606443;-118818448829 -45 2606347;37555446128439 -51 2606344;13797409620557 -51 2606283;\
    23169340820085 -51 2606280;-2639701267581 -50 2606279;127405279139779 -52 2606278;22447211\
    36921 -49 2606219;-14101623357357 -51 2606216;61303635181 -51 2606214;133453988521679 -52 \
    2606213;627577398963 -51 2606091;29381992045957 -50 2606088;3447706830085 -47 2606086;-276\
    19590399791 -50 2606084;32503798913853 -50 2606080;-13811283327999 -52 2489611;-1440869582\
    289 -51 2489608;28062962477447 -52 2489544;-4433278942567 -50 2489542;19412370289719 -52 2\
    489480;-46674093464543 -51 2489478;92471830018917 -51 2489477;24675370740835 -51 2489476;-\
    43578258590421 -51 2489419;-12231484627887 -50 2489416;107220125651591 -52 2489414;-279875\
    48724133 -50 2489412;-86215898225087 -52 2489411;4248051886649 -47 2489410;-5981649977947 \
    -52 2489355;7606474656667 -50 2489352;-36922139273433 -52 2489350;24869458503637 -51 24893\
    48;28979572045627 -51 2489347;-140579891407671 -52 2489346;-8154612561765 -50 2489345;-288\
    14288250693 -52 2489344;6667404646023 -52 2487563;5734072835919 -52 2487560;-2030708974545\
    1 -52 2487496;63699712363377 -52 2487435;-10145133853623 -48 2487432;-1087312510467 -47 24\
    87430;-97052378504179 -51 2487429;398372074096041 -52 2487428;11988739888477 -51 2487403;4\
    593837093577 -51 2487400;51488682184969 -52 2487398;18771618048275 -50 2487396;-4450110021\
    8621 -52 2487395;-20547323726623 -48 2487371;-32766489523463 -52 2487368;-89055209963379 -\
    52 2487366;-206703501229259 -51 2487364;-10494127589123 -49 2487363;267162866194963 -52 24\
    87362;-16337576356387 -51 2487307;491057330951 -46 2487304;11881685131183 -50 2487302;-116\
    03643002807 -48 2487300;-26274208102275 -52 2487299;31895620973267 -51 2487298;35677755645\
    197 -51 2487296;13783480427191 -51 2481419;-4507792211655 -51 2481355;-7153900438269 -50 2\
    481352;-7622542435681 -51 2481350;-5788951057551 -48 2481291;-50451334380997 -51 2481288;-\
    17881171279 -41 2481286;-86345204596653 -51 2481285;100495635568453 -51 2481284;2919476828\
    1733 -51 2481224;423932350151 -51 2481222;3698529255375 -48 2481220;-3032967389031 -50 248\
    1195;-2378511165113 -49 2481192;2518240123927 -49 2481190;-4407454745143 -50 2481188;23878\
    925328421 -51 2481186;1365463022281 -49 2481185;-388871949063 -50 2481163;346900743047 -4\
    8 2481160;-5563987738381 -51 2481158;-68486693367139 -51 2481156;10401545447117 -50 248115\
    4;857857297963 -51 2481153;430049910487 -46 2481152;-741387113757 -49 2477323;-25305472244\
    69 -51 2477256;-31933710987 -49 2477254;-88159299143989 -51 2477192;-24969674509199 -51 24\
    77190;-33975866999539 -51 2477189;-44146207609295 -51 2477188;-41489860442049 -51 2477067;\
    -2412491403003 -47 2477064;-50758501208885 -51 2477062;-5574540561321 -47 2477060;-2768673\
    9401749 -51 2477057;-33892262701637 -51 2477056;-781247345269 -49 2424075;707388772145 -4\
    8 2424072;9073617514669 -51 2423944;-61708346657037 -52 2423941;256155955883197 -52 242394\
    0;-45913177942437 -52 2423819;-71803199368835 -52 2423816;-137260967753229 -51 2423812;157\
    59564053133 -49 2423811;-46332851520931 -51 2423809;60278601998955 -51 2423808;-1144342928\
    237 -51 2415979;-18616559453387 -52 2415883;29877451100755 -52 2415755;-2312876359771 -50 \
    2415752;-48168168430965 -51 2415749;15092216073827 -51 2415748;21076951341407 -52 2415659;\
    28080414270837 -51 2415656;31680762313267 -50 2415652;-84807978544369 -52 2415650;15079674\
    889721 -52 2415649;-67158445037329 -52 2415627;-156913727575821 -52 2415624;-1251481151542\
    7 -51 2415620;-156159953456745 -52 2415617;76906279791165 -52 2415616;-3867407079073 -50 2\
    358471;959666527911 -49 2358470;-4714102379149 -50 2358374;-3633701688415 -49 2358372;-266\
    93448924853 -50 2358371;7856511215191 -51 2358283;7223270611453 -51 2358278;1782330949412\
    3 -50 2358275;1751166246213 -51 2358273;-28894311978333 -51 2358272;-401746346849 -50 2354\
    375;45707255395 -48 2354374;50340598793615 -51 2354279;21954286865245 -51 2354278;42989792\
    072471 -51 2354276;-273135792709 -46 2354275;-53178279303443 -51 2354187;-28226139569009 -\
    51 2354183;-4867624799163 -51 2354182;-8107025161001 -51 2354179;-17164267710145 -50 23541\
    77;8751280476819 -50 2354176;3519337784585 -47 523463;22220708711593 -51 523462;-831611158\
    6583 -51 523398;5613150051587 -50 523397;308213235216903 -52 523396;-10827925155219 -51 52\
    3303;15485900527187 -51 523302;11040051125061 -50 523300;9986308939159 -51 523298;80363983\
    937363 -52 523297;-4327687390219 -51 523270;5190855681665 -48 523268;6254938073603 -51 523\
    265;7536442686655 -49 523264;36897201053713 -50 515272;3349663086991 -49 515271;1672950262\
    667 -48 515270;262424198903 -51 515208;46697558600211 -51 515206;45132753001407 -51 515205\
    \x3b-946356119621 -49 515204;-646794661089 -48 515112;-2740896821639 -49 515111;2199261467\
    3077 -51 515110;3285779490447 -51 515108;-3393332193695 -49 515106;-494022642577 -46 51510\
    5;171596897455 -51 515080;4673137384605 -51 515078;-1127370721449 -50 515076;-162791595830\
    9 -47 515073;-421254660231 -47 515072;34988706410259 -50 511111;-66065417925503 -51 511109\
    \x3b258473122385501 -51 511108;22361536323607 -50 511015;4930463393601 -51 511014;45621542\
    454033 -51 511012;53649198775943 -51 511009;7862538853579 -48 510980;50903094610977 -51 51\
    0977;59299985522823 -51 510976;-533321721689 -49 261319;164129420503 -51 261318;1861109212\
    2917 -50 261222;8509959733089 -51 261220;12081188661199 -48 261219;10217725982001 -50 2611\
    59;-5144643344727 -51 261158;-19088116317315 -49 261155;-6061347755671 -50 261154;54457462\
    682735 -51 261153;-9798519923229 -50 261126;15710852905239 -50 261123;351409217929 -48 261\
    121;-10742456383593 -50 261120;-9186963737415 -51 257223;-1261503801193 -51 257222;1917757\
    8372189 -51 257127;228864306003 -45 257126;-109103277013979 -51 257124;103945299740853 -5\
    1 257123;22328195769509 -51 257063;1027323041589 -47 257062;59698362139365 -51 257059;-309\
    1382245125 -48 257057;-363689335965 -47 257031;9016450802619 -51 257030;-68889310814035 -5\
    0 257027;-9270813539127 -51 257025;5633004558535 -49 257024;7644006414525 -52 130246;-2047\
    92933297 -51 130118;-46154676537075 -52 130115;146166245783217 -51 130114;-3316709647383 -\
    51 130054;-2511080256851 -47 130050;-16125412623309 -51 130049;51597142886527 -51 130048;-\
    4809100010683 -52 27023795262853120;-11850360159353 -51 27023795262849088;-16272194156841 \
    -52 27023795262849025;111713449493 -47 27023795262849024;-21224783651895 -52 2702379486022\
    8608;-12428025524225 -52 27023794860199936;2164411347577 -51 27023794860195904;40803298865\
    9 -46 27023794860195848;-17179145039977 -51 27023794860195841;-16538086532079 -50 27023794\
    860195840;1688992007169 -49 27023794858102784;-14513378021613 -51 27023794858098752;200359\
    925963 -49 27023794858098689;55188087176263 -52 27023794858098688;-2415851879521 -50 27023\
    794856005632;17246854660775 -52 27023794856001600;-20151660686419 -52 27023794856001544;26\
    259564590745 -52 27023794856001537;4856662122095 -50 27023794856001536;444474266505 -48 27\
    023794849742848;75125076841 -49 27023794849710144;-6405664993843 -51 27023794849710081;195\
    5601906247 -50 27023794849710080;-384629358339 -50 27023794847645696;480049405733 -52 2702\
    3794847612992;180177726783 -51 27023794847612936;1726351925551 -51 27023794847612929;47375\
    04970133 -50 27023794847612928;36104858168597 -52 27023794726010880;-844989187677 -50 2702\
    3794725982208;27770674424029 -52 27023794725978624;-5806804377081 -51 27023794725978176;98\
    51237675541 -50 27023794725978113;-101268844777007 -52 27023794725978112;-5328418893299 -5\
    2 27023794721816576;23753240978633 -52 27023794721787904;-2572835104893 -51 27023794721784\
    320;-18624408905081 -52 27023794721783872;-11237851287585 -51 27023794721783816;3795868978\
    15 -49 27023794721783809;91272258937051 -52 27023794721783808;1042756083949 -49 2702379471\
    9690752;-2283771310159 -51 27023794719686720;7325089589851 -51 27023794719686657;-57728505\
    03091 -52 27023794719686656;11739567300709 -52 27023794717593600;-1981806988661 -50 270237\
    94717590016;6872422707003 -51 27023794717589568;-5018611070545 -52 27023794717589505;-2765\
    566922547 -52 27023794717589504;20733124497307 -51 27023794713427968;-209896470323 -45 270\
    23794713395712;-6318117785137 -52 27023794713395264;-1285368676811 -51 27023794713395208;-\
    5549741305587 -52 27023794713395201;-19438626366043 -52 27023794713395200;-11497302584079 \
    -52 27023794711330816;13388125728425 -52 27023794711298112;3941508300569 -51 2702379471129\
    8049;3725544255357 -49 27023794711298048;-1572872687247 -52 27023794709233664;119418900532\
    11 -52 27023794709201408;348113903649 -48 27023794709200960;-458447038217 -51 270237947092\
    00897;3299815808813 -51 27023794709200896;-2384531693359 -52 27023794658873344;29599460600\
    3 -47 27023794658869312;9727768124889 -52 27023794658869249;-100356550183 -47 270237946588\
    69248;881094201057 -49 27023794646319104;-3773615855445 -51 27023794646286400;-36232728007\
    49 -52 27023794646286344;421509112247 -51 27023794646286337;-9434055427 -46 27023794646286\
    336;-1569038369315 -50 27023794642124800;1994082157199 -52 27023794642092544;-198938019611\
    9 -51 27023794642092096;3850653365343 -52 27023794642092033;3941003978525 -50 270237946420\
    92032;5322241155107 -52 27023793115369472;5960948036645 -52 27023793115365440;673511707736\
    1 -52 27023793115365377;-6418140680895 -50 27023793115365376;43208631780671 -52 2702379271\
    2744960;6945790924727 -50 27023792712716288;17452894394745 -52 27023792712712256;-91918285\
    0185 -51 27023792712712200;18364612055105 -51 27023792712712193;-107461734440109 -51 27023\
    792712712192;-1612541767917 -50 27023792710619136;19102520481493 -51 27023792710615104;-40\
    1938397621 -49 27023792710615041;-223908020059265 -52 27023792710615040;-9041723598637 -5\
    2 27023792708521984;-6735713211495 -50 27023792708517952;-15911291791757 -52 2702379270851\
    7896;2141535161365 -51 27023792708517889;39530715448031 -50 27023792708517888;198473311233\
    7 -52 27023792702259200;11985873794763 -52 27023792702226496;-24255321687017 -52 270237927\
    02226433;-71590438746901 -52 27023792702226432;-433344846123 -52 27023792700162048;-524634\
    8236935 -51 27023792700129344;241129940741 -50 27023792700129288;-5311996620877 -52 270237\
    92700129281;16458641238049 -50 27023792700129280;702882528133 -47 27023792578527232"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0000.rows.drop 3004).take 465) =
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice005.rows ++
        EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice006.rows).drop 444).take
        465 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.two 444 465 (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice005.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice006.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice009.rows
  exact PrefixCheck000325.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.rows.drop 6264).take 208) =
      (EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice012.rows.drop 120).take 208
        := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.one 120 208
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice012.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice014.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 673
    (certificateNumeral% "351387587043500220217484523856594343803398582621733933845975237405868\
    5030937595936058106824610034596498567014943036510668999127936747680229799072803133133110\
    8142776831519534442147919553899731950233963879425565744576197437811982957343590918907312\
    26114920728321200410755987459945884271456598833898043858397866")
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0000.rows.drop 3004).take 465)
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.rows.drop 6264).take 208) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice015
end

section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice016



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "9609295326673 -51 27023792578498560;2\
    5464882400459 -52 27023792578494976;-2056516592023 -51 27023792578494528;33539301051785 -5\
    2 27023792578494465;-14461250353021 -50 27023792578494464;-16318026247757 -52 270237925743\
    32928;743041187813 -48 27023792574304256;85369413381275 -52 27023792574300672;499450949566\
    5 -51 27023792574300224;-10529201837769 -51 27023792574300168;-16881111719991 -51 27023792\
    574300161;9339123061453 -52 27023792574300160;-6021187237355 -52 27023792572207104;6084940\
    401093 -52 27023792572203072;17484232479315 -52 27023792572203009;67668121755549 -52 27023\
    792572203008;12618846334507 -52 27023792570109952;12271517243139 -52 27023792570106368;802\
    144777769 -51 27023792570105920;-4315340035825 -50 27023792570105857;6764440992697 -51 270\
    23792570105856;-26045137229523 -51 27023792565944320;75521191243303 -52 27023792565912064;\
    11491494613489 -52 27023792565911616;-11737170278879 -51 27023792565911560;-7210925062049 \
    -52 27023792565911553;-2016181325763 -50 27023792565911552;-11634470471085 -52 27023792563\
    847168;-6887519292485 -52 27023792563814464;1474613451345 -52 27023792563814401;5779079359\
    4511 -52 27023792563814400;3815187421703 -52 27023792561750016;5873179405581 -51 270237925\
    61717760;23569968061109 -52 27023792561717312;-11043338617761 -52 27023792561717249;-13814\
    533207677 -52 27023792561717248;817506246311 -51 27023657823928320;-983888746143 -49 27023\
    657823896064;7826073639827 -51 27023657823895616;13028998429263 -52 27023657823895553;3503\
    2938426405 -52 27023657823895552;-146020327941 -45 27023657689710592;973802514923 -50 2702\
    3657689678336;-7581369254609 -51 27023657689677888;-705477480371 -51 27023657689677832;233\
    26811945 -48 27023657689677825;-4284273801255 -50 27023657689677824;-2832452651341 -52 270\
    23657555492864;2824006954639 -51 27023657555460608;-12262892474373 -52 27023657555460160;1\
    8292579046255 -52 27023657555460097;-4462785076461 -49 27023657555460096;-228519417711 -5\
    1 27023657421275136;-17975802150321 -52 27023657421242880;4122783744531 -51 27023657421242\
    432;9563221980725 -51 27023657421242376;-30682181498393 -52 27023657421242369;-34851301858\
    013 -50 27023657421242368;7707860463827 -52 27023657419177984;-112008077 -36 2702365741914\
    5728;-75647699603 -45 27023657419145280;-9716904121803 -52 27023657419145224;-361486393257\
    7 -52 27023657419145217;50269663801731 -52 27023657419145216;17706223478739 -52 2702365741\
    7080832;-21055475219967 -52 27023657417048576;2546864272361 -49 27023657417048128;-3124360\
    444783 -51 27023657417048072;-418013723087 -50 27023657417048065;22757809458157 -51 270236\
    57417048064;-6191552607655 -51 27023657412886528;-291364935617 -49 27023657412854272;-1216\
    5778988211 -52 27023657412853824;-10084783204467 -51 27023657412853768;9479155719481 -52 2\
    7023657412853761;50860525878435 -52 27023657412853760;7152862333735 -51 27023657410789376;\
    -3021624562331 -50 27023657410757120;9210575226189 -52 27023657410756672;2325500355389 -5\
    2 27023657410756609;27202468893509 -51 27023657410756608;-702680088821 -52 270236574086922\
    24;-23849955281351 -52 27023657408659968;-4549710290675 -52 27023657408659520;-19331425337\
    889 -52 27023657408659464;1988065080461 -52 27023657408659457;7612006938401 -49 2702365740\
    8659456;12280197277619 -52 27023657354166272;633891213331 -52 27023657354134016;-298209825\
    7937 -52 27023657354133568;11271210346749 -52 27023657354133505;11086905242511 -50 2702365\
    7354133504;35748605780643 -52 27023657349971968;-16868074929997 -51 27023657349939712;-365\
    2894293539 -50 27023657349939264;21988515042017 -52 27023657349939208;9411630009835 -51 27\
    023657349939201;3306019951909 -51 27023657349939200;-4658630012673 -50 27023657345777664;5\
    087142738739 -51 27023657345745408;3460572641819 -51 27023657345744960;12785160583319 -52 \
    27023657345744897;6548259978561 -52 27023657345744896;-5664477550803 -52 27023657341583360\
    \x3b-629281946125 -51 27023657341551104;6829635107515 -51 27023657341550656;-229582315657 \
    -46 27023657341550600;-9781754472849 -52 27023657341550593;-9210234627599 -50 270236573415\
    50592;1459130546083 -50 27023657339486208;-1459417664909 -51 27023657339453952;-2461010749\
    445 -51 27023657339453504;-377851761231 -52 27023657339453441;58153154387 -49 270236573394\
    53440;-8779535570129 -52 27023657287057408;-9121533627049 -52 27023657287025152;-507320898\
    7009 -51 27023657287024704;-10117714281917 -52 27023657287024641;12276256354821 -51 270236\
    57287024640;-7117982695175 -51 27023657282863104;-1280238261991 -52 27023657282830848;9008\
    109816967 -50 27023657282830400;-15071468815411 -52 27023657282830344;-646141627251 -52 27\
    023657282830337;-61929256396367 -52 27023657282830336;7724564247931 -52 27023657278668800;\
    -16550726271795 -52 27023657278636544;-10775187237641 -52 27023657278636096;-500987453116\
    5 -52 27023657278636033;29432627964897 -52 27023657278636032;1261690186821 -51 27023657274\
    474496;18817856823843 -52 27023657274442240;-6998744611313 -50 27023657274441792;843635223\
    2777 -51 27023657274441736;8430292003181 -51 27023657274441729;20394774927347 -51 27023657\
    274441728;-11120123127033 -52 27023657272377344;-48213444767 -50 27023657272345088;-152240\
    4613631 -52 27023657272344640;-6825669974415 -51 27023657272344577;1366896376825 -49 27023\
    657272344576;-12694700681067 -52 27023657270280192;-7517303646539 -51 27023657270247936;27\
    47772389373 -51 27023657270247488;12562470070191 -51 27023657270247425;-18160434510725 -5\
    1 27023657270247424;365976779619 -52 27023657219948544;-2536527300443 -51 2702365721991628\
    8;-10377062277433 -51 27023657219915840;5496517607673 -50 27023657219915777;-1394470954269\
    5 -50 27023657219915776;-34118553218373 -52 27023657207365632;-5290051684873 -52 270236572\
    07333376;-36677029055 -49 27023657207332928;-4900525575015 -52 27023657207332872;-55500077\
    24627 -51 27023657207332865;27964122763645 -51 27023657207332864;-7613750747093 -52 270236\
    57205268480;-3793464958579 -51 27023657205236224;11614740212867 -52 27023657205235776;8347\
    17862587 -50 27023657205235713;-567107050613 -48 27023657205235712;-9950322250453 -52 2702\
    3657203171328;3069936827651 -50 27023657203139072;-19469959850551 -52 27023657203138624;-6\
    388383672021 -52 27023657203138561;-3235712438583 -52 27023657203138560;-4739047102537 -5\
    0 27023655676444672;-143806848937 -51 27023655676412416;-2912350490069 -51 270236556764119\
    68;-35620008921177 -52 27023655676411905;11401315401397 -49 27023655676411904;-84343726622\
    89 -52 27023655542226944;18703948184649 -51 27023655542194688;-43379461187403 -52 27023655\
    542194240;8517929801013 -50 27023655542194184;16173782819423 -51 27023655542194177;-126007\
    616501019 -52 27023655542194176;-1814049104107 -52 27023655408009216;12682472114265 -51 27\
    023655407976960;-10832980692491 -50 27023655407976512;-85997343465 -45 27023655407976449;3\
    4363934992933 -51 27023655407976448;-6381226398679 -49 27023655273791488;9459547735135 -5\
    1 27023655273759232;-27039070510099 -51 27023655273758784;1352917128049 -47 27023655273758\
    728;-2674649332589 -51 27023655273758721;75257684305729 -52 27023655273758720;90446401818\
    1 -48 27023655271694336;-8311898052465 -52 27023655271662080;-4571768360891 -50 2702365527\
    1661632;-12239681961397 -51 27023655271661576;329475733121 -51 27023655271661569;288790282\
    14309 -50 27023655271661568;2218710746125 -51 27023655269597184;30225000466875 -51 2702365\
    5269564928;-18951778243359 -52 27023655269564480;3738282374643 -52 27023655269564424;-2690\
    7312199 -47 27023655269564417;-61436532271899 -52 27023655269564416;-4226493876581 -50 270\
    23655265402880;20907153396101 -51 27023655265370624;3986654874401 -51 27023655265370176;29\
    797100377191 -52 27023655265370120;18727870143349 -52 27023655265370113;-75688755513675 -5\
    2 27023655265370112;-25407607669865 -52 27023655263305728;-7044806695153 -52 2702365526327\
    3472;11023101555929 -52 27023655263273024;11718106729127 -51 27023655263272961;10251925382\
    1021 -52 27023655263272960;-12423609805213 -52 27023655261208576;-3303465001639 -52 270236\
    55261176320;410592085175 -46 27023655261175872;299556642725 -47 27023655261175816;35188236\
    23681 -51 27023655261175809;19902731476731 -52 27023655261175808;1618943589489 -52 2702365\
    5206682624;-17263357111085 -51 27023655206650368;-39087441691253 -52 27023655206649920;-65\
    15340218683 -52 27023655206649857;9892016936307 -49 27023655206649856;782975756777 -47 270\
    23655202488320;-109889756557675 -52 27023655202456064;-3819473004077 -52 27023655202455616\
    \x3b30282427502391 -51 27023655202455560;49338986616709 -52 27023655202455553;154236567998\
    419 -52 27023655202455552;6667380738535 -51 27023655198294016;-570292248281 -51 2702365519\
    8261760;470761937109 -52 27023655198261312;22903655425449 -52 27023655198261249;2740389160\
    9627 -52 27023655198261248;-10212636791467 -52 27023655194099712;-69208343752423 -52 27023\
    655194067456;-798471881521 -46 27023655194067008;12269435814729 -50 27023655194066952;5215\
    0522459485 -52 27023655194066945;162365731661 -50 27023655194066944;9335066264047 -52 2702\
    3655192002560;-38141335542001 -52 27023655191970304;1476612721685 -52 27023655191969856;28\
    339291816851 -52 27023655191969793;54025265614557 -52 27023655191969792;-1844836424181 -5\
    1 27023655139573760;-9930725653599 -52 27023655139541504;15098769579133 -51 27023655139541\
    056;-16980816657961 -52 27023655139540993;-26391431884595 -50 27023655139540992;-809543003\
    0301 -51 27023655135379456;-423186890339 -51 27023655135347200;47632558687187 -51 27023655\
    135346752;-28118560088491 -51 27023655135346696;-15154279385285 -52 27023655135346689;-506\
    19182834205 -51 27023655135346688;30635933401427 -52 27023655131185152;-43555710413931 -5\
    2 27023655131152896;1808814411795 -50 27023655131152448;-290773273607 -50 2702365513115238\
    5;-9125079472849 -52 27023655131152384;-19604002428439 -52 27023655126990848;-83965145431 \
    -44 27023655126958592;35021573299423 -51 27023655126958144;-22945864498921 -52 27023655126\
    958088;-17912001253727 -52 27023655126958081;-86900118153979 -51 27023655126958080;-309204\
    69785 -47 27023655124893696;-14599012876955 -52 27023655124861440;13610115397773 -52 27023\
    655124860992;-44390378945317 -52 27023655124860929;-8757657696455 -50 27023655124860928;-1\
    88956495437 -52 27023655122796544;22114326317917 -52 27023655122764288;-151914957079 -47 2\
    7023655122763840;1610058201419 -52 27023655122763777;-5052622338417 -51 27023655122763776;\
    -974810438439 -51 27023589104451584;16806700058127 -52 27023589104418880;8786098591051 -5\
    2 27023589104418817;6128832939637 -50 27023589104418816;-1823765445257 -52 270235889702338\
    56;5946991948631 -50 27023588970201152;13148558638691 -52 27023588970201096;3606905144955 \
    -51 27023588970201089;10853171609963 -52 27023588970201088;2239875545013 -52 2702358870179\
    8400;1159906059411 -50 27023588701765696;-16978395131063 -52 27023588701765640;-1503508803\
    193 -49 27023588701765633;-342030260899 -52 27023588701765632;1228577959227 -49 2702358869\
    9701248;-418422945239 -47 27023588699668544;-6351056302691 -52 27023588699668488;-81742989\
    48583 -52 27023588699668481;-3329846502911 -48 27023588699668480;-116789572075 -50 2702358\
    8697604096;7680717527441 -52 27023588697571392;1974330856421 -52 27023588697571336;-672202\
    1708139 -52 27023588697571329;28001675855203 -52 27023588697571328;100213364829 -51 270235\
    88691312640;12982366142305 -52 27023588691279936;-7201118598399 -51 27023588691279873;-725\
    63033960877 -52 27023588691279872;8535733790755 -52 27023588689215488;-10804954394749 -52 \
    27023588689182784;-2259517409997 -51 27023588689182728;-403975914419 -51 27023588689182721\
    \x3b40193794522693 -52 27023588689182720;9829890479273 -51 27023588567580672;-423655298688\
    5 -52 27023588567548416;2388477957101 -49 27023588567547968;6527962094079 -52 270235885675\
    47905;-16249489336933 -51 27023588567547904;6546775778795 -51 27023588563386368;-501761657\
    1391 -52 27023588563354112;10666363695767 -51 27023588563353664;9197088348927 -52 27023588\
    563353608;-3147385184837 -51 27023588563353601;11698284208983 -52 27023588563353600;-80784\
    4534045 -50 27023588554997760;7400608559625 -52 27023588554965504;6507599522891 -52 270235\
    88554965056;-5969108544967 -52 27023588554965000;3289437169879 -50 27023588554964993;16382\
    97413971 -52 27023588554964992;6634100306063 -52 27023588552900608;-4557102323463 -52 2702\
    3588552867904;-834969687237 -51 27023588552867841;47868961971 -43 27023588552867840;-19087\
    75978489 -50 27023588550803456;6730133236723 -52 27023588550771200;-1973382533885 -51 2702\
    3588550770752;-9073991825103 -52 27023588550770689;65913690351 -46 27023588550770688;-1770\
    272099721 -50 27023588500471808;-971110585675 -52 27023588500439104;4006110895899 -51 2702\
    3588500439041;-54048172765 -45 27023588500439040;-23270380348275 -52 27023588487888896;-21\
    46488702945 -52 27023588487856192;-10643110772193 -52 27023588487856136;-4273843610797 -5\
    1 27023588487856129;1607703616389 -50 27023588487856128;2155658605307 -51 2702358848369459\
    2;3376781282909 -51 27023588483662336;-5455846028199 -52 27023588483661888;1500814549903 -\
    52 27023588483661825;2866678243191 -50 27023588483661824;3511944415519 -52 270235869569679\
    36;-392738129579 -51 27023586956935232;1963812137429 -50 27023586956935169;-2668485633157\
    7 -52 27023586956935168;3310008532543 -52 27023586822750208;13557080153219 -52 27023586822\
    717504;26112597558165 -52 27023586822717448;-1800592356489 -49 27023586822717441;251934031\
    04763 -52 27023586822717440;4355944407519 -51 27023586554314752;14334990772267 -52 2702358\
    6554282048;-21199945617629 -52 27023586554281992;-9223052475115 -52 27023586554281985;6911\
    028444301 -49 27023586554281984;4767335497575 -51 27023586552217600;2851211645063 -50 2702\
    3586552184896;27772770733049 -52 27023586552184840;-5669559134491 -52 27023586552184833;-8\
    089591678463 -51 27023586552184832;-10032656123873 -52 27023586550120448;10229097115313 -5\
    2 27023586550087744;-8177964177785 -52 27023586550087688;10963794664181 -52 27023586550087\
    681;-24458508832703 -51 27023586550087680;-1723184815963 -52 27023586543828992;75242233465\
    25 -52 27023586543796288;-2543668533659 -49 27023586543796225;-1720374728389 -49 270235865\
    43796224;-1559104083291 -49 27023586541731840;4301426910847 -52 27023586541699136;68401126\
    18343 -51 27023586541699080;-4013648150921 -52 27023586541699073;-27347922520873 -50 27023\
    586541699072;8916182192397 -52 27023586420097024;54227751582363 -52 27023586420064768;-127\
    56464799051 -52 27023586420064320;-14192537564031 -51 27023586420064257;98274474106091 -5\
    2 27023586420064256;377237909711 -48 27023586415902720;-737857493651 -49 27023586415870464\
    \x3b-209573988371 -48 27023586415870016;2095379860251 -51 27023586415869960;-118751251607 \
    -52 27023586415869953;8024033462253 -51 27023586415869952;2360290473563 -50 27023586407514\
    112;12364362545345 -52 27023586407481856;11208809506805 -52 27023586407481408;-62575617132\
    87 -52 27023586407481352;-5797929909887 -50 27023586407481345;-40870849448983 -52 27023586\
    407481344;1678243083707 -51 27023586405416960;8407163865795 -52 27023586405384256;35452528\
    15675 -51 27023586405384193;3754122596025 -52 27023586405384192;-173091332417 -47 27023586\
    403319808;-347437364611 -48 27023586403287552;7362483521083 -51 27023586403287104;-5772713\
    716703 -50 27023586403287041;-54225261357 -52 27023586403287040;3912005077071 -52 27023245\
    507067904;17902024485699 -52 27023245507035200;5844100680325 -51 27023245507035144;4641512\
    9579 -50 27023245507035137;10695919269825 -51 27023245507035136;-1275576278483 -52 2702324\
    5372850176;-4991477068609 -51 27023245372817472;110980131087 -46 27023245372817416;-334483\
    4968889 -51 27023245372817409;-20693715903971 -52 27023245372817408;-456107366567 -50 2702\
    3245238632448;-16317823605375 -52 27023245238600192;1730643076171 -52 27023245238599744;10\
    299058470831 -52 27023245238599688;-3339374807453 -50 27023245238599681;16771909786217 -5\
    1 27023245238599680;-5669018762431 -50 27023245171523584;12135054496029 -51 27023245171490\
    880;-5041081188609 -52 27023245171490824;8320842102873 -52 27023245171490817;-435846545898\
    15 -51 27023245171490816;20286013763003 -52 27023245167329280;-18201272283729 -52 27023245\
    167296576;-2447172828221 -51 27023245167296520;-8703050922259 -52 27023245167296513;813543\
    02965687 -52 27023245167296512;-1979603463379 -52 27023245163134976;-3787985163919 -52 270\
    23245163102720;999453860285 -52 27023245163102272;-672782719683 -50 27023245163102216;2424\
    3092359547 -52 27023245163102209;-130573769786619 -52 27023245163102208;-2700475097069 -5\
    2 27023245161037824;-8932609729137 -52 27023245161005120;-1744756960681 -51 27023245161005\
    064;-14559353971929 -51 27023245161005057;13848857719685 -52 27023245161005056;78856313122\
    05 -52 27023245104414720;37311587967765 -52 27023245104382016;10703336797313 -52 270232451\
    04381960;-14074994806675 -52 27023245104381953;37350364772767 -51 27023245104381952;-14328\
    120840939 -52 27023245100220416;-405927200161 -51 27023245100187712;-11176687993501 -52 27\
    023245100187656;-1266084750767 -52 27023245100187649;-16145721094119 -51 27023245100187648\
    \x3b17772820337883 -52 27023245096026112;-3393431292423 -49 27023245095993856;306541560943\
    01 -52 27023245095993408;-7236004876953 -52 27023245095993352;-7883207948419 -51 270232450\
    95993345;10830383021121 -49 27023245095993344;2266135830197 -50 27023245093928960;52295862\
    594117 -52 27023245093896256;7640058516545 -51 27023245093896200"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "4356516781809 -51 2702324\
    5093896193;-53747289860725 -52 27023245093896192;151965587167 -51 27023245091831808;-35301\
    244830373 -52 27023245091799104;569923452337 -51 27023245091799048;62575690233 -47 2702324\
    5091799041;-23840972265359 -52 27023245091799040;16525404034451 -52 27023244970196992;1136\
    2978732805 -52 27023244970164736;1737890768787 -50 27023244970164288;55785574953375 -52 27\
    023244970164232;1392382129861 -51 27023244970164225;-24478783235921 -52 27023244970164224;\
    -707244853701 -52 27023244966002688;5576474968177 -52 27023244965970432;-683849486041 -52 \
    27023244965969984;2261946802475 -51 27023244965969928;4193003505519 -51 27023244965969921;\
    -7497496579297 -52 27023244965969920;1367495525259 -51 27023244963905536;1360972152253 -5\
    2 27023244963873280;-6013156904265 -51 27023244963872832;9169803793453 -52 270232449638727\
    76;16106888099311 -52 27023244963872769;6304717832547 -50 27023244963872768;-461584334409 \
    -52 27023244961808384;4662838433913 -52 27023244961776128;1052473664473 -50 27023244961775\
    680;9803431113 -47 27023244961775624;-27940494175803 -52 27023244961775617;-1017325647938\
    1 -51 27023244961775616;-20783323653835 -52 27023244959711232;1167327594717 -49 2702324495\
    9678976;-12529819697493 -52 27023244959678528;7262351349883 -50 27023244959678472;37759943\
    835213 -52 27023244959678465;13001397904117 -52 27023244959678464;-12624724774463 -51 2702\
    3244957614080;13857061176955 -51 27023244957581824;-34798504359281 -52 27023244957581376;-\
    1230067663989 -48 27023244957581320;-41757803244527 -52 27023244957581313;-8744756982303 -\
    50 27023244957581312;-33579205521487 -52 27023244955516928;15305760375943 -51 270232449554\
    84224;7105843813467 -51 27023244955484168;-2647061888915 -51 27023244955484161"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0000.rows.drop 3469).take 358) =
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice006.rows ++
        EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice007.rows).drop 397).take
        358 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.two 397 358
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice006.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice007.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice009.rows
  exact PrefixCheck000325.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.rows.drop 6472).take 183) =
      (EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice012.rows.drop 328).take 183
        := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.one 328 183
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice012.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice014.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 541
    (certificateNumeral% "743551340274770288275255989676210856402635285465634382771460017775043\
    9035895032815278075916145557908310327254989745588584780550138699465872531951187484569401\
    2841122175187556753334588743152458004927647065370365798910483120062267940704080822059079\
    17810338525974785215337975552479644262879743310324743133200448")
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0000.rows.drop 3469).take 358)
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.rows.drop 6472).take 183) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice016
end
end

/- ENReplay.Coefficients.Block316Merge06Part0000Slice017 -/
section
/- ENReplay.Coefficients.Block316Merge06Part0000Slice017 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice017



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "8954879309329 -50 27023244955484160;7\
    879470807187 -50 27023244953419776;107203993795 -48 27023244953387520;-2446405807911 -50 2\
    7023244953387072;-3702061554577 -50 27023244953387016;5776722932937 -51 27023244953387009;\
    48293730224307 -51 27023244953387008;-6584527759857 -52 27023244903088128;3474038819107 -5\
    1 27023244903055424;12079147867617 -51 27023244903055368;-37606743373115 -52 2702324490305\
    5361;64614951391403 -52 27023244903055360;12340942281427 -51 27023244892602368;29356341923\
    51 -51 27023244892569664;-8175454622751 -51 27023244892569608;13060747056465 -51 270232448\
    92569601;-102009662535661 -52 27023244892569600;-12823801401671 -51 27023244890505216;3228\
    094913439 -52 27023244890472512;-8953130937613 -51 27023244890472456;22803124894251 -52 27\
    023244890472449;82205279545237 -52 27023244890472448;33346009727159 -52 27023244886310912;\
    -42393020098587 -52 27023244886278656;-4884196071477 -50 27023244886278208;15003370747517 \
    -51 27023244886278152;-3089543126803 -51 27023244886278145;-8917396371333 -52 270232448862\
    78144;705229033769 -52 27023243359584256;-27175837266725 -52 27023243359551552;-1630460860\
    623 -49 27023243359551496;-6799688838611 -52 27023243359551489;12095288634725 -50 27023243\
    359551488;10487709557525 -52 27023243225366528;17722121433199 -51 27023243225333824;307067\
    3947359 -50 27023243225333768;-1582905813533 -49 27023243225333761;900173924423 -46 270232\
    43225333760;1317257439363 -50 27023243091148800;2464517749953 -51 27023243091116544;240052\
    13582755 -52 27023243091116096;847384031739 -50 27023243091116040;14267314738033 -52 27023\
    243091116033;22357236636575 -51 27023243091116032;-6364784545209 -51 27023243024039936;-11\
    5076786161 -48 27023243024007232;-2194929501019 -51 27023243024007176;-12855110517273 -51 \
    27023243024007169;-24243244307485 -51 27023243024007168;7385005507633 -51 2702324301984563\
    2;31274682836123 -52 27023243019812928;-1528099665311 -51 27023243019812872;8852292410925 \
    -51 27023243019812865;-64315030101613 -51 27023243019812864;-39425752004295 -52 2702324301\
    5651328;-36907145938071 -52 27023243015619072;40641084575629 -52 27023243015618624;1000944\
    531091 -51 27023243015618568;514453845363 -47 27023243015618561;-239310846788613 -52 27023\
    243015618560;6559569135359 -51 27023243013554176;-12463882690341 -52 27023243013521472;-81\
    427855667 -47 27023243013521416;-2943040934255 -48 27023243013521409;26358716446969 -49 27\
    023243013521408;822032624943 -50 27023242956931072;46859337124493 -52 27023242956898368;21\
    999444564185 -51 27023242956898312;-4805762798033 -51 27023242956898305;18989681592333 -5\
    1 27023242956898304;148418934389 -47 27023242952736768;-10043691589847 -51 270232429527040\
    64;3127665045637 -51 27023242952704008;7996021979429 -52 27023242952704001;37160460618577 \
    -52 27023242952704000;6377296780965 -50 27023242948542464;15289493653521 -52 2702324294851\
    0208;-8643520504575 -50 27023242948509760;-10882922565815 -50 27023242948509704;-571671993\
    7145 -50 27023242948509697;151310644068383 -52 27023242948509696;-8181895372311 -51 270232\
    42946445312;57029946550291 -52 27023242946412608;12343456603387 -50 27023242946412552;1092\
    864564251 -48 27023242946412545;-35651951971761 -50 27023242946412544;5839911820695 -51 27\
    023242944348160;-26853322223269 -52 27023242944315456;-14206472230919 -51 2702324294431540\
    0;-2056320377425 -51 27023242944315393;-79338282856525 -52 27023242944315392;-118158437173\
    37 -50 27023242822713344;-64710389156191 -52 27023242822681088;5314575355549 -52 270232428\
    22680640;33596525069219 -51 27023242822680584;684347727383 -47 27023242822680577;546594712\
    61151 -52 27023242822680576;2543428453333 -52 27023242818519040;-2036176328065 -48 2702324\
    2818486784;-1336482133471 -50 27023242818486336;2402957998923 -51 27023242818486280;-22047\
    86366567 -52 27023242818486273;55704372873933 -52 27023242818486272;9265718111499 -50 2702\
    3242816421888;-22535081751327 -51 27023242816389632;2183312426125 -49 27023242816389184;15\
    165146356993 -51 27023242816389128;577343706173 -52 27023242816389121;53295802643365 -52 2\
    7023242816389120;-22452479271509 -52 27023242814324736;27540980208807 -52 2702324281429248\
    0;4889817048281 -52 27023242814292032;-20683768382525 -51 27023242814291976;-314731954957\
    1 -51 27023242814291969;8605042213097 -52 27023242814291968;955133591295 -51 2702324281222\
    7584;13539711963133 -49 27023242812195328;4394270090099 -52 27023242812194880;-20541199464\
    3 -46 27023242812194824;3736605360543 -50 27023242812194817;-155341092674793 -50 270232428\
    12194816;35291447820591 -51 27023242810130432;-22654257312625 -52 27023242810098176;-15746\
    44010065 -47 27023242810097728;202806741399 -50 27023242810097672;-2869199146549 -51 27023\
    242810097665;256570430702141 -51 27023242810097664;6334772682479 -51 27023242808033280;270\
    00807927271 -52 27023242808000576;-13076812846847 -50 27023242808000520;-22770669496435 -5\
    2 27023242808000513;-15537252431729 -51 27023242808000512;17642444695657 -52 2702324280593\
    6128;-19476740132243 -50 27023242805903872;-25566057271827 -51 27023242805903424;357541404\
    81267 -51 27023242805903368;-3060449145933 -52 27023242805903361;103906975890401 -52 27023\
    242805903360;-25832795557955 -52 27023107933896704;-27735598191895 -52 27023107933864448;2\
    1089131358833 -51 27023107933863944;-30415695984441 -52 27023107933863937;-9572673976897 -\
    48 27023107933863936;1059020782735 -50 27023107929702400;-22045841619867 -52 2702310792967\
    3728;-6207993831089 -50 27023107929669696;8076450774521 -52 27023107929669640;-12577436401\
    585 -51 27023107929669633;29462236197355 -50 27023107929669632;1578375612621 -51 270231077\
    95484672;-29245508605981 -52 27023107795456000;-419425949313 -45 27023107795451968;-144542\
    8945899 -52 27023107795451912;-19019662608227 -52 27023107795451905;104870240399527 -52 27\
    023107795451904;-36625021106175 -52 27023107728375808;-33027045856229 -52 2702310772834713\
    6;17236134054481 -52 27023107728343552;40633148198161 -52 27023107728343104;5686904170755 \
    -51 27023107728343048;60274732782139 -52 27023107728343041;362174176095459 -52 27023107728\
    343040;-20108414691471 -52 27023107724181504;6115052798925 -52 27023107724149248;146044233\
    87451 -51 27023107724148744;14223614430553 -51 27023107724148737;-93784428117877 -51 27023\
    107724148736;2331309310843 -49 27023107722084352;2625184515999 -50 27023107722052096;-4457\
    8691681827 -52 27023107722051592;-167431849279 -48 27023107722051585;-118247328173447 -52 \
    27023107722051584;61745858223323 -52 27023107598352384;-11067380207531 -50 270231075983237\
    12;81499188423225 -52 27023107598320128;-45018295631837 -52 27023107598319680;-38856031817\
    87 -49 27023107598319624;-8064442797955 -51 27023107598319617;-15063537970441 -52 27023107\
    598319616;3847040818143 -52 27023107594158080;-19171877912233 -52 27023107594129408;-55158\
    953148487 -52 27023107594125824;290783892891 -46 27023107594125376;121576571190561 -52 270\
    23107594125320;-1304972627323 -51 27023107594125313;-2381414375669 -49 27023107594125312;1\
    2410466356447 -50 27023107589963776;5317398078249 -51 27023107589935104;-19399708534087 -5\
    2 27023107589931520;26303444813671 -52 27023107589931072;33365970779231 -52 27023107589931\
    016;41066463255447 -52 27023107589931009;8089544895767 -48 27023107589931008;-563708727397\
    7 -51 27023107587866624;-13796548148703 -51 27023107587837952;-46344025484717 -52 27023107\
    587834368;1610050792971 -50 27023107587833920;-4172093183545 -50 27023107587833864;4943713\
    647589 -52 27023107587833857;230481054790159 -52 27023107587833856;-55460939986093 -52 270\
    23107585769472;-65097827417353 -52 27023107585737216;4980932845531 -48 27023107585736712;-\
    25052200755897 -52 27023107585736705;-305753167250941 -52 27023107585736704;1481099993821\
    9 -52 27023107583672320;10096498973353 -52 27023107583643648;-1607931575623 -48 2702310758\
    3640064;-41235834763813 -52 27023107583639616;-8427677576551 -51 27023107583639560;3511115\
    606007 -49 27023107583639553;39356994642841 -51 27023107583639552;5550063684461 -52 270231\
    07464134656;12799460561855 -51 27023107464105984;-25764411741607 -52 27023107464102400;-79\
    757495455103 -52 27023107464101952;7738275897919 -52 27023107464101896;-142755128371 -47 2\
    7023107464101889;-154400107256277 -52 27023107464101888;27531751402173 -52 270231074599403\
    52;2487929553389 -52 27023107459911680;-15426069293655 -51 27023107459907648;-818616025002\
    5 -49 27023107459907592;-12727133017399 -52 27023107459907585;62936209158885 -52 270231074\
    59907584;-557496869333 -51 27023107455746048;18524014338545 -51 27023107455717376;-2015291\
    062729 -51 27023107455713344;11222247916647 -51 27023107455713288;-130442123831 -44 270231\
    07455713281;-56602124857011 -52 27023107455713280;24979433608547 -52 27023107453648896;140\
    46754162165 -49 27023107453620224;-6162088714051 -49 27023107453616640;9011992936041 -51 2\
    7023107453616192;33954609607015 -52 27023107453616136;7971670928249 -50 27023107453616129;\
    -87226487217817 -52 27023107453616128;-13160847947755 -51 27023107451551744;10182188540239\
    7 -52 27023107451523072;22413855458381 -52 27023107451519488;-30949953403051 -51 270231074\
    51519040;26904654067437 -50 27023107451518984;-35935441415547 -52 27023107451518977;-12989\
    353172903 -51 27023107451518976;-76879861151701 -52 27023107449454592;-56057952597665 -52 \
    27023107449425920;-2416109580145 -49 27023107449422336;21338438191387 -52 2702310744942188\
    8;94142505788703 -52 27023107449421832;43412290878947 -52 27023107449421825;-1923211435090\
    77 -52 27023107449421824;-5508721231291 -51 27023107447357440;1955856506243 -48 2702310744\
    7325184;-9219400348251 -52 27023107447324680;-22175940147753 -52 27023107447324673;-595236\
    46720491 -52 27023107447324672;17195773499297 -52 27023107445260288;-21193912372125 -52 27\
    023107445231616;7171536024557 -51 27023107445227584;-30869063027111 -52 27023107445227528;\
    -8633741541233 -52 27023107445227521;150056305159879 -52 27023107445227520;40426440489137 \
    -52 27023103638929408;5760322229143 -52 27023103638900736;2060048145469 -50 27023103638896\
    704;69991975542527 -52 27023103638896648;-16287038853747 -51 27023103638896641;82796019051\
    539 -51 27023103638896640;-294362068915 -48 27023103634735104;-5677103127537 -52 270231036\
    34706432;-9044102656385 -50 27023103634702400;6653719376927 -52 27023103634702344;15052387\
    216629 -52 27023103634702337;1933648855325 -46 27023103634702336;4502578059513 -51 2702310\
    3500517376;-7630698502761 -49 27023103500488704;-6731989253123 -51 27023103500484672;46107\
    812727737 -51 27023103500484616;-3864844639643 -50 27023103500484609;518739829895 -44 2702\
    3103500484608;4180469640929 -52 27023103437602816;-9582273366153 -52 27023103437574144;155\
    9279502949 -51 27023103437570112;3045783190415 -49 27023103437570056;-4789978968011 -52 27\
    023103437570049;187556091697475 -52 27023103437570048;-3024352046581 -51 27023103433408512\
    \x3b-79618014866941 -52 27023103433379840;7546951686591 -50 27023103433375808;109338762729\
    221 -52 27023103433375752;-42991920402711 -52 27023103433375745;-181707744578237 -51 27023\
    103433375744;3849860448429 -50 27023103429214208;-34416864928751 -52 27023103429185536;265\
    61239427 -46 27023103429181504;32532332680035 -51 27023103429181448;-12866620515671 -52 27\
    023103429181441;-45332247738407 -52 27023103429181440;-3845249238237 -50 27023103427117056\
    \x3b-58880113389127 -51 27023103427088384;8942875325607 -51 27023103427084352;270573817194\
    97 -51 27023103427084296;29337312662263 -51 27023103427084289;152131716370437 -51 27023103\
    427084288;-10726278992139 -52 27023103370493952;-96304725085875 -52 27023103370465280;1803\
    8562732319 -50 27023103370461248;-71138878944325 -51 27023103370461192;130500302719917 -5\
    2 27023103370461185;27716877938923 -49 27023103370461184;1185020074335 -49 270231033662996\
    48;39662492637523 -52 27023103366270976;18578340909197 -50 27023103366266944;-989039845018\
    95 -52 27023103366266888;1104347721497 -47 27023103366266881;-38832477878257 -51 270231033\
    66266880;105939672894017 -52 27023103362105344;-68768586513325 -51 27023103362076672;11035\
    1097726545 -51 27023103362072640;-76004223267783 -51 27023103362072584;6086201204435 -49 2\
    7023103362072577;104038494850995 -51 27023103362072576;38139043787743 -52 2702310336000819\
    2;-124404975076859 -52 27023103359979520;28773171478239 -51 27023103359975488;-38572778597\
    643 -52 27023103359975432;10833304030829 -52 27023103359975425;32026275525673 -52 27023103\
    359975424;-28416087650457 -52 27023103357911040;5191642244455 -51 27023103357882368;-12397\
    790796307 -51 27023103357878336;1638887318825 -49 27023103357878280;28892171539457 -51 270\
    23103357878273;1205413525733 -50 27023103357878272;-22831910108551 -52 27023103303385088;-\
    35472183637993 -52 27023103303356416;5686553779611 -49 27023103303352384;11810132383025 -4\
    9 27023103303352328;1513961650175 -50 27023103303352321;-226954676199343 -51 2702310330335\
    2320;-8942247305629 -51 27023103299190784;-88006325669463 -52 27023103299162112;1295093559\
    2153 -50 27023103299158080;81783207104315 -52 27023103299158024;47810332622635 -52 2702310\
    3299158017;288672213166645 -52 27023103299158016;-3524967254497 -50 27023103294996480;-779\
    56320984881 -52 27023103294967808;34673155723399 -51 27023103294963776;91439812602795 -52 \
    27023103294963720;30700806827517 -52 27023103294963713;-125546728493211 -52 27023103294963\
    712;-16314457502525 -51 27023103292899328;-1285641449077 -52 27023103292870656;-4316203803\
    4813 -51 27023103292866624;97579007802113 -52 27023103292866568;-6872952720079 -52 2702310\
    3292866561;-189758798314481 -50 27023103292866560;62654503072447 -52 27023103290802176;-24\
    34183869063 -47 27023103290773504;41903444990169 -51 27023103290769472;-30617520318853 -5\
    0 27023103290769416;1558411353811 -46 27023103290769409;8818863104159 -48 2702310329076940\
    8;4776986561829 -50 27023103288705024;-35346474688273 -52 27023103288676352;8678462254513 \
    -50 27023103288672320;1117751333249 -48 27023103288672264;-879185889175 -51 27023103288672\
    257;470605022476285 -52 27023103288672256;2596234957227 -51 27023103169167360;103168096595\
    623 -52 27023103169138688;-22637862194495 -50 27023103169134656;192875907714661 -52 270231\
    03169134600;-18638357419611 -50 27023103169134593;-70130209262699 -51 27023103169134592;55\
    167376843243 -52 27023103164973056;5326265106753 -51 27023103164944384;3208761298267 -50 2\
    7023103164940352;46159139860267 -52 27023103164940296;9339860133731 -50 27023103164940289;\
    -148592500816335 -52 27023103164940288;-41668784967319 -51 27023103160778752;932173308311\
    7 -48 27023103160750080;-109032096000735 -51 27023103160746048;66567274084265 -51 27023103\
    160745992;-25800962638049 -51 27023103160745985;-171217472694497 -52 27023103160745984;308\
    40129188419 -52 27023103158681600;54156612564825 -51 27023103158652928;-11820991535111 -4\
    9 27023103158648896;75275618591079 -52 27023103158648840;-128714594535621 -52 270231031586\
    48833;-115317973621315 -51 27023103158648832;41094579312239 -52 27023103156584448;-4301071\
    8593691 -52 27023103156555776;28393523204013 -50 27023103156551744;-1722841132511 -48 2702\
    3103156551688;-92184808808743 -52 27023103156551681;155488736951095 -52 27023103156551680;\
    -27093984553211 -52 27023103154487296;22063113611889 -51 27023103154458624;-4454178139502\
    3 -51 27023103154454592;2637141789649 -51 27023103154454536;-15413007368307 -49 2702310315\
    4454529;-57190910524359 -52 27023103154454528;-18515290237813 -51 27023103150292992;126663\
    68719683 -51 27023103150264320;-8988791760699 -49 27023103150260288;6040729120175 -49 2702\
    3103150260232;1057559081181 -51 27023103150260225;593282027069 -52 27023103150260224;-3812\
    270146803 -52 27023039214419968;72132910434425 -52 27023039214387208;-15283268438735 -52 2\
    7023039214387201;35547869071067 -52 27023039214387200;14833387259729 -52 27023039210225664\
    \x3b-10210134215413 -51 27023039210192960;1888269562663 -50 27023039210192904;113989186685\
    7 -49 27023039210192897;97807350729353 -52 27023039210192896;2308936950541 -49 27023039008\
    899072;-11072276754385 -51 27023039008866368;32537010839897 -52 27023039008866312;-2287281\
    3423265 -52 27023039008866305;-3771799590913 -50 27023039008866304;-4174404029459 -51 2702\
    3039002607616;1651157545353 -49 27023039002574856;3960392567855 -50 27023039002574849;-710\
    4769654555 -50 27023039002574848;-6556017700943 -52 27023038744657920;-5897001463271 -52 2\
    7023038744629248;-32046531128033 -51 27023038744625216;-34136616476171 -52 270230387446251\
    60;1483201978563 -50 27023038744625153;-22462945063305 -52 27023038744625152;838731352660\
    1 -50 27023038740463616;-295856375085 -51 27023038740434944;-6250260633989 -50 27023038740\
    430912;48039775930097 -52 27023038740430856;3854574458917 -52 27023038740430849;1831866181\
    01069 -52 27023038740430848;23035836037849 -52 27023038734172160;-9517280681705 -51 270230\
    38734143488;20056864441767 -51 27023038734139456;5461255771719 -50 27023038734139400;-6063\
    050428823 -51 27023038734139393;-114471959780705 -51 27023038734139392;28891094146793 -51 \
    27023038732075008;13101779068829 -51 27023038732042304;27284930214927 -52 2702303873204224\
    8;-70453946991259 -52 27023038732042241;95481508887881 -52 27023038732042240;541253534276\
    9 -51 27023038727880704;2871628590717 -49 27023038727848448;19544235030943 -52 27023038727\
    847944;26640689275497 -52 27023038727847937;-57636799139297 -50 27023038727847936;45163433\
    33469 -50 27023038725783552;-3287283685477 -49 27023038725754880"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-34336183295725 -52 27023\
    038725750848;6466656917455 -50 27023038725750792;86663099922993 -52 27023038725750785;6352\
    624264151 -48 27023038725750784;114464554661 -46 27023022168768512;6761427655473 -50 27023\
    022168739840;-6122411287157 -51 27023022168735808;-10369445776269 -51 27023022168735745;-2\
    2119029819077 -52 27023022168735744;10027901001103 -52 27023022034550784;15362932429221 -5\
    1 27023022034522112;22625506833393 -52 27023022034518080;-20971920619 -42 2702302203451801\
    7;96722544394537 -52 27023022034518016;-26907543755769 -52 27023021833224192;1652083079910\
    7 -51 27023021833195520;1297134913789 -52 27023021833191488;10299867965619 -52 27023021833\
    191425;8002196369753 -51 27023021833191424;4361576886573 -51 27023021829029888;60701571656\
    91 -51 27023021829001216;31453107687733 -51 27023021828997184;40974946564183 -52 270230218\
    28997121;39257825611229 -51 27023021828997120;29931678296007 -52 27023021822738432;-476591\
    3257169 -51 27023021822709760;-19958331258877 -51 27023021822705728;-29566731829693 -52 27\
    023021822705665;49046871106921 -52 27023021822705664;7799083524099 -50 27023021631897600;1\
    437682381457 -47 27023021631868928;1966790717901 -49 27023021631865344;-3429555335745 -51 \
    27023021631864896;-21828660133431 -51 27023021631864833;-54566840029507 -51 27023021631864\
    832;16558556852827 -51 27023021627703296;-9900198707373 -51 27023021627674624;-12092283091\
    453 -52 27023021627671040;-13070139387 -43 27023021627670592;11304850141325 -52 2702302162\
    7670529;10760802383115 -49 27023021627670528;38473181026843 -52 27023021621411840;-9843805\
    205007 -51 27023021621383168;-64670836299757 -52 27023021621379584;-50733033621231 -51 270\
    23021621379136;1934071896245 -51 27023021621379073;276996783343937 -52 27023021621379072;-\
    15178509897343 -51 27023021617217536;-9055212431749 -50 27023021617188864;152893439352913 \
    -52 27023021617184832;-15339928664321 -52 27023021617184769"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0000.rows.drop 3827).take 358) =
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice007.rows ++
        EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice008.rows).drop 243).take
        358 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.two 243 358 (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice007.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice008.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice009.rows
  exact PrefixCheck000325.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.rows.drop 6655).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice012.rows ++
        EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice013.rows).drop 511).take
        512 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.two 511 512 (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice012.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice013.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice014.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 870
    (certificateNumeral% "271080710812571141978287850030204347489583429505595089810661337199091\
    7469869837702885519892119705154366239687469197030655565692457946101403340236880329172301\
    2998590984184356865339084993567673129563632990776698116116380203778517409899444242348906\
    158301362732896738648059234691927206145230662494232791022478762")
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0000.rows.drop 3827).take 358)
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.rows.drop 6655).take 512) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice017
end

section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice018



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-132481294768073 -52 2702302161718476\
    8;-14505947661729 -51 27023021615120384;25375536999477 -51 27023021615091712;392112352675\
    1 -52 27023021615088128;-120987826874711 -52 27023021615087680;27039557913507 -52 27023021\
    615087617;82806651933629 -52 27023021615087616;-46105437984563 -52 27023021564788736;18786\
    383661595 -51 27023021564760064;-12293596694165 -51 27023021564756032;-6274702703531 -52 2\
    7023021564755969;-395272441741541 -52 27023021564755968;-6816633171697 -50 270230215605944\
    32;-1207730315041 -49 27023021560565760;-20865203628527 -52 27023021560561728;573565331162\
    7 -51 27023021560561665;-148409848541689 -51 27023021560561664;18526200389717 -52 27023021\
    554302976;7484904803807 -50 27023021554274304;-34659897863273 -52 27023021554270272;163119\
    8011613 -51 27023021554270209;261550207857839 -52 27023021554270208;-117696900076737 -52 2\
    7023021548011520;1072759081351 -48 27023021547982848;1590857953319 -47 27023021547979264;-\
    3245553788869 -49 27023021547978816;45450108305093 -52 27023021547978753;-58051760513241 -\
    50 27023021547978752;-3938099643803 -51 27023021545914368;-4101071953289 -50 2702302154588\
    5696;-8339015840887 -52 27023021545881664;-535675229689 -51 27023021545881601;234289615651\
    39 -49 27023021545881600;-3622517112607 -51 27022970354434048;-1171449123871 -51 270229703\
    54405376;-4742635371801 -51 27022970354401344;6269127989485 -51 27022970354401281;-3357881\
    854579 -48 27022970354401280;6197632642773 -51 27022970352336896;-5152958675427 -49 270229\
    70352304640;-12543678984185 -52 27022970352304129;-5210526390313 -50 27022970352304128;891\
    7129982581 -51 27022970218119168;14473770494989 -50 27022970218086912;-2212593378001 -48 2\
    7022970218086464;-44328330797383 -52 27022970218086408;26644916312157 -52 2702297021808640\
    1;29739854589657 -50 27022970218086400;1648923622347 -50 27022970216022016;29711544546421 \
    -51 27022970215989312;1569977100125 -47 27022970215989249;-63365651476255 -51 270229702159\
    89248;-8353292526925 -50 27022970213924864;297780175689 -50 27022970213892160;256652333318\
    29 -51 27022970213892104;-978535214927 -49 27022970213892097;-9328041562781 -49 2702297021\
    3892096;8394830657695 -51 27022970025181184;13184556469921 -51 27022970025152512;248969472\
    6765 -51 27022970025148480;-10017116737461 -52 27022970025148417;-10897025528259 -51 27022\
    970025148416;-12222305275305 -51 27022970016792576;3222902427075 -51 27022970016763904;681\
    3452562459 -51 27022970016760320;493429867517 -50 27022970016759872;-8357122682995 -52 270\
    22970016759809;10633064816781 -48 27022970016759808;-189021206759 -46 27022970012598272;-5\
    034040910195 -50 27022970012569600;21692526229315 -51 27022970012565568;3707133266899 -52 \
    27022970012565512;-56445978511149 -52 27022970012565505;20493229875061 -51 270229700125655\
    04;31289726725 -43 27022970008403968;-9123214290507 -50 27022970008371712;-1264637457195 -\
    49 27022970008371264;33262051760133 -52 27022970008371201;22649116466737 -51 2702297000837\
    1200;10146903800629 -51 27022970006306816;-16591755780903 -51 27022970006278144;9335608892\
    125 -51 27022970006274112;-5354020096471 -50 27022970006274049;-11354126580257 -49 2702297\
    0006274048;-16465169795283 -50 27022961764499456;-3892152877543 -49 27022961764470784;-830\
    2540118763 -51 27022961764467200;-45521546901505 -52 27022961764466689;32196964613733 -50 \
    27022961764466688;-5504189408833 -51 27022961762402304;-584083108401 -48 27022961762370048\
    \x3b-863372997147 -49 27022961762369537;-24128476309559 -51 27022961762369536;-12881967109\
    063 -51 27022961630281728;16351413093463 -51 27022961630253056;742609573517 -49 2702296163\
    0249472;15376500181241 -51 27022961630248968;-1465647544015 -49 27022961630248961;40098879\
    986477 -50 27022961630248960;-13038627656387 -51 27022961628184576;-12243421459331 -50 270\
    22961628152320;18065781162711 -52 27022961628151816;-9500489607743 -50 27022961628151809;2\
    7398952455585 -50 27022961628151808;2405605113445 -51 27022961626087424;-1581718745931 -4\
    7 27022961626055168;9775155657187 -51 27022961626054657;78983104969827 -50 270229616260546\
    56;585503397763 -50 27022961623990272;842787524775 -50 27022961623958016;-22912167172939 -\
    51 27022961623957512;-1937470605247 -51 27022961623957505;-38820883675077 -50 270229616239\
    57504;-12738842982599 -51 27022961435246592;-12218792030357 -51 27022961435217920;62672763\
    4371 -47 27022961435214336;7095100391457 -50 27022961435213825;-47948199406245 -50 2702296\
    1435213824;6387215240345 -50 27022961428955136;-3973473677921 -49 27022961428926464;-17759\
    923182277 -51 27022961428922880;18079874973871 -51 27022961428922369;-20349265812019 -50 2\
    7022961428922368;538936776465 -49 27022961426857984;3835435194347 -48 27022961426829312;-3\
    0549265184513 -51 27022961426825728;-1539080711905 -47 27022961426825217;59047767906063 -5\
    1 27022961426825216;46407819233 -47 27022961422663680;26888258123071 -51 27022961422635008\
    \x3b-26967690519317 -51 27022961422631424;16376822282423 -51 27022961422630920;17079292261\
    715 -51 27022961422630913;-37733601882041 -50 27022961422630912;-4160680645209 -50 2702296\
    1418469376;11357097507411 -51 27022961418437120;-30514763588351 -51 27022961418436609;-566\
    03415038701 -51 27022961418436608;7251960999389 -51 27022961416372224;-5001271065275 -49 2\
    7022961416343552;-948179097507 -50 27022961416339968;30331315771025 -51 27022961416339457;\
    4540692101497 -49 27022961416339456;-227193429281 -49 27021870842806272;4079573720013 -51 \
    27021870842777600;-7587677480513 -50 27021870842773568;-18626755196151 -51 270218708427735\
    05;-8507038878797 -50 27021870842773504;-155904208129 -47 27021870840709120;1037446501204\
    5 -51 27021870840680448;8333728012015 -51 27021870840676864;2368357163217 -50 270218708406\
    76353;-8117920805467 -51 27021870840676352;3325072813913 -48 27021870706491392;-5487425202\
    1615 -51 27021870706462720;-36418640555995 -51 27021870706459136;7956676505397 -51 2702187\
    0706458688;-64354004267995 -52 27021870706458632;968041652699 -50 27021870706458625;-26162\
    769380247 -50 27021870706458624;-331037526659 -45 27021870704394240;43233755916833 -51 270\
    21870704365568;-2554713723083 -48 27021870704361536;16980891109157 -51 27021870704361473;9\
    420669511803 -51 27021870704361472;-988709955385 -51 27021870702297088;-19001383283545 -5\
    1 27021870702268416;7353348732647 -50 27021870702264384;-647869698945 -50 2702187070226432\
    8;-34962984918357 -52 27021870702264321;114891420772293 -51 27021870702264320;-13830132024\
    81 -51 27021870574370816;-3131834398551 -49 27021870574342144;3411140545703 -51 2702187057\
    4338560;4247608547591 -50 27021870574338112;-13708622314923 -52 27021870574338049;35418547\
    877771 -51 27021870574338048;17429740247967 -51 27021870572273664;9063196367275 -51 270218\
    70572244992;19234212716517 -51 27021870572241408;-7175513741769 -50 27021870572240897;-425\
    44323211949 -51 27021870572240896;-25270155610521 -51 27021870568079360;29431118692429 -5\
    1 27021870568050688;33211070286121 -51 27021870568047104;11354812023659 -51 27021870568046\
    656;-34281652996697 -52 27021870568046600;-31713100880305 -52 27021870568046593;-443277252\
    29095 -49 27021870568046592;2370424572477 -51 27021870565982208;-2273831542173 -50 2702187\
    0565953536;-13965671527835 -51 27021870565949504;17756502182459 -52 27021870565949441;-171\
    56144720237 -51 27021870565949440;13683570905025 -51 27021870563885056;3397325061649 -50 2\
    7021870563856384;25592560837499 -51 27021870563852800;-67243830356845 -52 2702187056385228\
    9;19257383764543 -50 27021870563852288;-1548129518849 -51 27021870505164800;-294715756760\
    9 -49 27021870505136128;-5287450851569 -50 27021870505132544;2477555189459 -50 27021870505\
    132096;19249855370679 -52 27021870505132033;1397012644751 -48 27021870505132032;8096595177\
    7 -44 27021870500970496;2701987589397 -50 27021870500941824;-13549024610825 -49 2702187050\
    0937792;64975312628065 -52 27021870500937736;14547097495691 -52 27021870500937729;23365994\
    16745 -48 27021870500937728;-2061278049947 -50 27021870496776192;800143645977 -47 27021870\
    496747520;14369974890783 -51 27021870496743936;-210492293843 -50 27021870496743488;-106946\
    00565891 -51 27021870496743425;6484599683695 -51 27021870496743424;-21534486503425 -51 270\
    21870494679040;-8648731279225 -50 27021870494650368;-1022919754769 -50 27021870494646336;8\
    75366932957 -47 27021870494646273;492005394559 -48 27021870494646272;7267200258817 -51 270\
    21862252871680;22023214254413 -51 27021862252843008;96601057123 -50 27021862252839424;1291\
    0181439557 -52 27021862252838913;18566971915 -49 27021862252838912;11838793496785 -51 2702\
    1862250774528;1979599035907 -48 27021862250745856;1161652562181 -51 27021862250742272;2380\
    495510053 -50 27021862250741761;-9779343458443 -50 27021862250741760;1682315265113 -50 270\
    21862118653952;11221298792933 -50 27021862118625280;-38268657827705 -51 27021862118621696;\
    -14483553242159 -51 27021862118621192;-7955498445319 -51 27021862118621185;-2015986786593\
    7 -49 27021862118621184;4332390662025 -50 27021862116556800;3943984110165 -51 270218621165\
    28128;-985353003359 -48 27021862116524544;-5421266065273 -52 27021862116524040;14585252860\
    17 -52 27021862116524033;-111474874685201 -51 27021862116524032;-1986261252639 -49 2702186\
    2114459648;7899007953265 -49 27021862114430976;12260376685449 -49 27021862114427392;-97960\
    848420523 -52 27021862114426881;-163505668314109 -50 27021862114426880;15899514644215 -51 \
    27021862112362496;1390830477199 -51 27021862112333824;-84441659451755 -51 2702186211233024\
    0;23203635707383 -52 27021862112329736;36548480683633 -52 27021862112329729;36859957244687\
    7 -51 27021862112329728;-8494499791399 -50 27021861984436224;5690159407337 -50 27021861984\
    407552;40620915901985 -51 27021861984403968;-104289734719057 -52 27021861984403457;-103171\
    78669919 -51 27021861984403456;-433796101027 -47 27021861982339072;1485745841217 -48 27021\
    861982310400;-3491801974003 -49 27021861982306816;-55721643452263 -52 27021861982306305;83\
    037172841163 -51 27021861982306304;6229147853089 -50 27021861978144768;2843195213355 -47 2\
    7021861978116096;3005107318079 -48 27021861978112512;-41586805856467 -52 27021861978112008\
    \x3b-82904067278643 -52 27021861978112001;36208137583211 -51 27021861978112000;-5130464996\
    631 -51 27021861973950464;9706214167021 -50 27021861973921792;-3234084640911 -50 270218619\
    73918208;-2839841142341 -48 27021861973917697;-44322107512329 -51 27021861973917696;711660\
    9858975 -51 27021861917327360;300941823929 -51 27021861917298688;-5437862766387 -50 270218\
    61917295104;27486189989211 -51 27021861917294593;38161392932091 -51 27021861917294592;-137\
    1944849553 -50 27021861915230208;33884578754993 -51 27021861915201536;-6535015163757 -51 2\
    7021861915197952;10767012798503 -52 27021861915197441;20603258572451 -51 27021861915197440\
    \x3b26160481150385 -51 27021861911035904;5189000593175 -51 27021861911007232;-897440492454\
    3 -49 27021861911003648;140666312714807 -52 27021861911003144;45824986613795 -52 270218619\
    11003137;-2007722578541 -49 27021861911003136;3450573757453 -49 27021861906841600;20806530\
    14497 -49 27021861906812928;-1609896802585 -51 27021861906809344;-8652024707295 -51 270218\
    61906808833;-62160245266779 -51 27021861906808832;868337622731 -49 27021861904744448;-3010\
    6049305349 -51 27021861904715776;-24964635024211 -51 27021861904712192;109894830985311 -5\
    2 27021861904711681;25090427822807 -50 27021861904711680;1526198308179 -51 270217334017556\
    48;-4669359306467 -51 27021733401723392;-7246518026393 -52 27021733401722881;-146784530824\
    3 -49 27021733401722880;-6534406313945 -51 27021733200429056;-22414086544201 -51 270217332\
    00396800;-22123914698577 -52 27021733200396352;15497961685937 -52 27021733200396289;-16355\
    214177587 -50 27021733200396288;-14145860362137 -51 27021733196234752;-524398048211 -49 27\
    021733196202496;892022642963 -49 27021733196201992;-9375996977939 -50 27021733196201985;-1\
    21742476225923 -50 27021733196201984;437832155459 -46 27021733194137600;-38555604031623 -5\
    1 27021733194105344;-13485422903655 -50 27021733194104896;-6810413348035 -50 2702173319410\
    4833;89655584855121 -49 27021733194104832;7644534125691 -50 27021733066211328;219072418328\
    1 -49 27021733066182656;645911233905 -49 27021733066179072;2548691517059 -52 2702173306617\
    8561;-7631586018493 -51 27021733066178560;-15255691524537 -50 27021733059919872;5400859572\
    573 -48 27021733059891200;-4208331871 -48 27021733059887616;-33631362625 -52 2702173305988\
    7168;-28854206152935 -52 27021733059887105;-166423378696835 -51 27021733059887104;-7991536\
    26167 -49 27021733057822720;38969343608887 -51 27021733057790464;-31717657908857 -52 27021\
    733057789953;-6443963734843 -49 27021733057789952;21002152569131 -51 27021733055725568;148\
    71170637655 -51 27021733055696896;-7220976684223 -49 27021733055693312;-12022631147095 -5\
    1 27021733055692801;23769179068693 -49 27021733055692800;10058618543913 -51 22518064985677\
    824;8212380440589 -51 22518064985673792;4250600209713 -52 22518064985673729;-730090788477\
    3 -51 22518064985673728;5171541907827 -51 22518064985670208;59609145711155 -52 22518064985\
    669760;23652343129999 -51 22518064985669697;29934969392619 -51 22518064985669696;-21562883\
    254655 -52 22518064985669641;47190368232273 -52 22518064985669634;-71080108653497 -52 2251\
    8064985669633;220450463697575 -52 22518064985669632;-280765653647 -48 22518064851460096;12\
    193511988259 -51 22518064851456064;-30075396487313 -52 22518064851456008;6169400594993 -4\
    9 22518064851456001;-50328302442913 -51 22518064851456000;-9116935115783 -51 2251806485145\
    2480;-4008055164893 -50 22518064851452032;-13630716277593 -50 22518064851451976;-167282109\
    72101 -52 22518064851451969;-3626698335103 -48 22518064851451968;-92568527199 -43 22518064\
    851451920;30849796652903 -52 22518064851451913;170691436759 -45 22518064851451912;-7541243\
    150789 -50 22518064851451906;11179354668069 -50 22518064851451905;-33245731534217 -49 2251\
    8064851451904;811123324759 -51 22518064849362944;-802442605069 -48 22518064849358912;-1066\
    3102700029 -52 22518064849358849;-15868512943413 -51 22518064849358848;-4167723924627 -50 \
    22518064849355328;-27169042264655 -51 22518064849354880;1741213966583 -51 2251806484935481\
    7;16305370067121 -50 22518064849354816;-40263871131061 -52 22518064849354761;671913817235\
    7 -51 22518064849354754;-91883323877653 -52 22518064849354753;-221222178488989 -51 2251806\
    4849354752;60603898203025 -52 22518064847265792;-1316531377041 -51 22518064847261760;-4567\
    327541691 -51 22518064847261704;-33914745003961 -52 22518064847261697;30409166809567 -51 2\
    2518064847261696;-19673641068659 -51 22518064847258176;155656608733109 -52 225180648472577\
    28;41396895674345 -52 22518064847257672;10267762455625 -52 22518064847257665;-106012605395\
    21 -48 22518064847257664;1327448935679 -47 22518064847257616;2974968450637 -51 22518064847\
    257609;17885100006325 -52 22518064847257608;44882155358087 -52 22518064847257602;122914578\
    51601 -51 22518064847257601;773099436566045 -52 22518064847257600;-3878525137431 -50 22518\
    064717242368;521583345897 -46 22518064717238784;-185411260227 -50 22518064717238336;-26548\
    083011803 -52 22518064717238273;54949956657007 -51 22518064717238272;-3460542050243 -51 22\
    518064717235200;442050774817 -49 22518064717234752;-1608598070095 -51 22518064717234689;-2\
    0131755311351 -50 22518064717234688;156093013179 -51 22518064717234304;1837725811687 -51 2\
    2518064717234241;18349825254957 -51 22518064717234240;-2631351148937 -52 22518064717234185\
    \x3b417212103623 -50 22518064717234178;22332681408151 -50 22518064717234177;-5769687253476\
    7 -51 22518064717234176;-8132013122249 -51 22518064713048064;-11778483192121 -51 225180647\
    13044480;18135842476307 -50 22518064713044032;-558367179977 -49 22518064713043976;10974749\
    896659 -52 22518064713043969;-43570562844327 -51 22518064713043968;-16073647857563 -50 225\
    18064713040896;23714975777793 -51 22518064713040448;-8171471890665 -51 22518064713040392;5\
    3891822958493 -52 22518064713040385;32658875108815 -51 22518064713040384;-10431601434705 -\
    51 22518064713040000;-2760993471853 -48 22518064713039944;-49774349404389 -52 225180647130\
    39937;-53170441828237 -51 22518064713039936;1880342497293 -51 22518064713039888;-194053334\
    587 -51 22518064713039881;45520840251981 -51 22518064713039880;-11794135786721 -51 2251806\
    4713039874;-9262144158125 -50 22518064713039873;-138194525006541 -51 22518064713039872;266\
    9237107755 -50 22518064710950912;147671037111 -47 22518064710946880;3410663587895 -52 2251\
    8064710946817;-105946185627 -49 22518064710946816;-13685242616031 -51 22518064710943296;-4\
    620883581619 -49 22518064710942848;91304693320519 -52 22518064710942785;23806459782427 -4\
    9 22518064710942784;7886117516239 -51 22518064710942729;-29749663354709 -51 22518064710942\
    722;-95637138844535 -52 22518064710942721;-471848534921 -46 22518064710942720;552067561731\
    47 -52 22518064708853760;-4035250299695 -51 22518064708850176;-5694382188559 -51 225180647\
    08849728;3690531115505 -51 22518064708849665;744692381385 -47 22518064708849664;1992612026\
    1467 -50 22518064708846592;4294677387987 -50 22518064708846144;-61972451983645 -52 2251806\
    4708846081;-14807691122981 -51 22518064708846080;66645242809965 -52 22518064708845696;-545\
    33321934107 -52 22518064708845633;-5675558579035 -48 22518064708845632;-3344351577003 -51 \
    22518064708845577;84969603053049 -52 22518064708845570;42847133634935 -52 2251806470884556\
    9;210509732573259 -52 22518064708845568"
theorem prefixPageLength : rows.length = 462 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0000.rows.drop 4185).take 429) =
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice008.rows ++
        EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice009.rows).drop 89).take
        429 := by
  have h := PrefixCheck000325.two 89 429 (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice008.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice009.prefixPageLength (by
      decide)
  exact PrefixCheck000325.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.rows.drop 7167).take 188) =
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice013.rows ++
        EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice014.rows).drop 511).take
        188 := by
  have h := PrefixCheck000325.two 511 188 (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice013.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice014.prefixPageLength (by
      decide)
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 617
    (certificateNumeral% "205667385514935250846330260582615049706569525765238213405195307961378\
    1769683502263567722562729448308142041387862251834524343884918768551978230796934264411264\
    2279273300249192401416904620964379636428833245319659045782263850143877532814605897632752\
    789654029829259526634437057554074")
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0000.rows.drop 4185).take 429)
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.rows.drop 7167).take 188) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice018
end

section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice000



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice000.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice000.prefixPageLength

theorem checked : ReplayPlan000325.merge 512 0
    [] (EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows.take 512) = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice001



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice001.rows -- repeated ordered
    -- page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice001.prefixPageLength

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows.drop 512).take 512) =
      (EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice001.rows.drop 0).take 512 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.one 0 512
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice001.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice002.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice013.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 512 0
    [] ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows.drop 512).take 512) =
      rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice002



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-7851195834285 -51 60488719;-10421879\
    136667 -51 60488717;-6837092478973 -51 60488708;-448285328411 -47 60488707;4471717420455 -\
    51 60488706;9959139298755 -50 60488705;4756049746977 -49 60488175;-6594132863539 -50 60488\
    111;-8293215902297 -49 60487983;4618656030683 -51 60487982;5028849136973 -51 60487981;-324\
    63561956671 -51 60487919;21396127311235 -51 60487917;16606744489731 -51 60487823;292643907\
    6673 -50 60487822;-1170202089863 -49 60487821;-9240572295605 -50 60487818;-46563227777511 \
    -51 60487817;-21025009674495 -50 60487815;-24722887245707 -51 60487813;587521640663 -51 60\
    487812;-7640180286771 -50 60487791;-10942179252849 -51 60487789;16633265910137 -51 6048778\
    5;24667926751297 -51 60487783;12210652129785 -51 60487780;318059339339 -48 60487779;-11071\
    910900541 -51 60487759;-12628272778893 -51 60487757;347648410183 -46 60487753;-14731254435\
    07 -48 60487751;202936944177 -50 60487748;-695543487655 -46 60487747;1888184468437 -48 604\
    87746;2228561169619 -49 60487727;287546269535 -51 60487721;-13850684114887 -51 60487719;26\
    075050068255 -51 60487716;-13996803869521 -51 60487715;6422231365351 -51 60487714;-4000697\
    707893 -51 60487151;1420268059597 -50 60487087;442404181637 -50 60486959;-4924138420133 -5\
    0 60486958;-6552819515977 -51 60486957;1539242223947 -48 60486895;-785268858759 -46 604868\
    93;38318794789343 -51 60486799;-5774495637367 -51 60486798;-36311943949287 -51 60486797;11\
    61074922273 -51 60486794;-24364732335045 -51 60486793;-7870702364081 -50 60486791;-1000682\
    1243697 -49 60486789;9501303127935 -51 60486788;7259016604581 -51 60486767;907228336445 -4\
    9 60486765;-82572277866303 -51 60486761;-35637555377375 -51 60486759;-7711850646085 -51 60\
    486756;-8676456206681 -51 60486755;-7548923327673 -51 60486735;-12963516872231 -51 6048673\
    3;39388325103163 -51 60486729;705832321665 -47 60486727;-23757437629157 -51 60486724;-2499\
    9961611 -46 60486723;402923272145 -51 60486722;-355668784727 -51 60486671;-3081471320023 -\
    51 60486669;-39436459493523 -51 60486660;-17263649872259 -51 60486659;-2220294374243 -50 6\
    0486658;17138568701945 -51 60423663;3798594897871 -50 60423471;2078598099201 -51 60423470;\
    57878314514909 -52 60423469;373710128759 -47 60423311;-7461750229625 -50 60423306;-4904454\
    74479 -49 60423305;-7675903635917 -51 60423301;33486817910737 -51 60423300;-1647154921415 \
    -49 60423247;2185907768975 -49 60423241;-16297668436799 -51 60423236;528109125577 -50 6042\
    3235;57261725142119 -52 60423234;5511932386961 -50 60423183;-5477381972657 -51 60423181;27\
    03069400529 -51 60423172;-12503278111505 -51 60423170;36240735361369 -52 60423169;34495868\
    37981 -51 60421615;-452785917281 -47 60421551;-2948771404721 -51 60421423;-218938628855 -5\
    0 60421422;209215256845 -45 60421421;25034338181205 -51 60421263;-2486864386463 -49 604212\
    62;-15122421303267 -51 60421261;-666250784249 -48 60421258;1460673488891 -49 60421257;1068\
    8890121203 -51 60421253;275420367247 -45 60421252;1273113245789 -47 60421199;917884558844\
    9 -51 60421197;3836429332873 -51 60421193;9987992423827 -49 60421188;-396745628231 -48 604\
    21187;-15387090112269 -51 60421186;954064521967 -50 60421135;-6003402081543 -50 60421133;1\
    602365128573 -51 60421124;1772065974585 -49 60421122;11891201634547 -51 60420591;-39781790\
    39505 -49 60420399;-6170200284905 -50 60420398;49647014344169 -51 60420397;19001402682415 \
    -51 60420239;19807860915533 -51 60420234;-16503853388159 -50 60420233;-6558522306003 -50 6\
    0420229;59649245680199 -51 60420228;1259466443729 -49 60420175;-10683588126853 -50 6042016\
    9;57940527200517 -51 60420164;-9112669741753 -50 60420163;106821617273135 -52 60420162;171\
    38568701945 -51 60358127;3798594897871 -50 60357935;2078598099201 -51 60357934;57878314514\
    909 -52 60357930;-1647154921415 -49 60357711;2185907768975 -49 60357705;528109125577 -50 6\
    0357699;57261725142119 -52 60357698;8501613417033 -50 60357647;-20400882431907 -51 6035764\
    5;-490445474479 -49 60357641;2703069400529 -51 60357636;-1800059159269 -47 60357634;208889\
    28089535 -52 60357633;33486817910737 -51 60357632;-5255530877517 -52 50331119;116787622580\
    07 -51 50331055;14661708460409 -52 50330991;-12042457806215 -52 50330799;-1343907690551 -4\
    8 50330797;-53316319657873 -52 50330795;4569803875455 -51 50330794;-5614500529993 -51 5033\
    0789;11308186596905 -52 50330767;6912506090377 -52 50330765;65899618409 -52 50330763;39623\
    79683091 -51 50330762;-12211198952217 -52 50330761;-6008218247847 -52 50330757;16302979894\
    7 -52 50330756;-6855808481385 -52 50330703;9236391276607 -51 50330701;1395588484445 -50 50\
    330700;309139748311 -51 50330699;1719513132093 -49 50330698;-40483105125747 -52 50330697;-\
    6925860142987 -51 50330696;-13855310780811 -52 50330695;8029967490407 -52 50330693;5472473\
    346849 -52 50330692;1965753103191 -48 50330691;1649244381107 -50 50330690;5114296917271 -5\
    1 50330671;-19117757696967 -52 50330666;3327193890081 -50 50330665;-15746340968351 -52 503\
    30663;-10477058403621 -52 50330661;1439966728735 -50 50330660;-12229188724331 -51 50330658\
    \x3b738472968979 -52 50330639;1482022021377 -50 50330637;5716737085291 -52 50330635;456698\
    3969227 -51 50330629;-5255608694713 -52 50330628;4246197702779 -51 50330626;-94010428067 -\
    46 50330625;3229005561703 -51 50330095;4231368679269 -51 50330031;-1623576447583 -49 50329\
    967;-33105776317863 -52 50329775;-21626349585307 -51 50329773;-36654769909043 -50 50329771\
    \x3b1426162672709 -50 50329770;-6719254684131 -51 50329765;45649627063533 -52 50329743;-94\
    13368742051 -48 50329741;45807658640525 -51 50329739;-31835455731777 -51 50329738;59708577\
    3205 -46 50329737;-3149900939503 -49 50329733;-631580678317 -50 50329732;40092665115631 -5\
    2 50329679;-21966883633771 -51 50329677;-3042131049657 -50 50329676;793614657829 -48 50329\
    675;66920535021001 -52 50329674;256396002997 -45 50329673;-14086318249323 -52 50329672;300\
    87438680323 -51 50329671;10841891413917 -52 50329669;-2419606998937 -50 50329668;186375916\
    88101 -52 50329667;6451468726471 -51 50329666;-3778940296925 -51 50329647;-5290889428421 -\
    48 50329642;21969078912865 -52 50329641;-30380097569103 -52 50329639;-56536360164691 -52 5\
    0329637;-48447359595131 -52 50329636;-19326791826071 -52 50329634;2854434853179 -52 502655\
    83;5944044168751 -50 50265519;1731061649673 -50 50265455;9061146980313 -51 50265423;-30577\
    23827963 -50 50265421;-19256553793549 -51 50265419;368648398979 -49 50265418;679664410137\
    7 -52 50265391;12048579765461 -52 50265389;-8307261903809 -51 50265387;2791674797003 -50 5\
    0265386;-2563493690285 -51 50265385;-31899547551711 -51 50265327;864649219595 -52 50265325\
    \x3b-6760879039789 -51 50265324;-5140013575105 -50 50265323;-6822169546253 -52 50265322;-1\
    1755600014359 -52 50265321;2893903056423 -50 50265320;7006990618701 -52 50265319;-24331858\
    885927 -52 50265263;-12813852208911 -51 50265261;-31787309593589 -52 50265259;270600134776\
    9 -49 50265258;8325599029 -45 50265257;-1562919068917 -51 50265255;-5614500529993 -51 5026\
    5253;12064606070897 -52 50265231;1552007152451 -49 50265229;-3758859716739 -51 50265227;35\
    37371836297 -52 50265226;-5075602779763 -50 50265225;-24801091946069 -52 50265223;-6008218\
    247847 -52 50265221;163029798947 -52 50265220;5824410599585 -52 50265167;1661247697377 -5\
    1 50265165;-1290422326503 -51 50265164;-3843363013225 -51 50265163;17820745696939 -51 5026\
    5162;-17648281816363 -52 50265161;-3053437882551 -49 50265160;-1135855474753 -48 50265159;\
    8029967490407 -52 50265157;5472473346849 -52 50265156;1965753103191 -48 50265155;164924438\
    1107 -50 50265154;5114296917271 -51 50265135;-19117757696967 -52 50265130;3327193890081 -5\
    0 50265129;-15746340968351 -52 50265127;-10477058403621 -52 50265125;1439966728735 -50 502\
    65124;-12229188724331 -51 50265122;-313369374643 -47 50265103;-354100675401 -52 50265101;6\
    850102981867 -52 50265099;-7049937054091 -52 50265098;4477786750903 -52 50265097;201327676\
    3875 -52 50265095;4566983969227 -51 50265093;-5255608694713 -52 50265092;4246197702779 -5\
    1 50265090;-94010428067 -46 50265089;5139819470135 -52 50264559;13353817071053 -51 5026449\
    5;2151776368383 -52 50264431;-6515514559365 -49 50264399;-83706812104489 -52 50264397;-156\
    10732081995 -49 50264395;1202038663405 -47 50264394;74642466021749 -52 50264367;-125283944\
    020057 -52 50264365;40414063869025 -51 50264363;-3749056076343 -50 50264362;-830365729827 \
    -48 50264361;79592411185547 -52 50264303;-12775898094849 -51 50264301;-9041424053547 -51 5\
    0264300;8029311428775 -50 50264299;-5168545747663 -48 50264298;18560946518383 -52 50264297\
    \x3b-139077056703 -51 50264296;-467076483165 -50 50264295;-243738645813 -45 50264239;-5003\
    4020760991 -52 50264237;-15135814266575 -49 50264235;72137081598063 -52 50264234;-32694556\
    012291 -51 50264233;-32576835067339 -50 50264231;-6719254684131 -51 50264229;-85403338609\
    1 -51 50264207;2528393369233 -50 50264205;7311104760329 -52 50264203;-632964374663 -45 502\
    64202;31329850014703 -52 50264201;21172547572663 -49 50264199;-3149900939503 -49 50264197;\
    -631580678317 -50 50264196;10253882297671 -51 50264143;-10324028934505 -52 50264141;-13627\
    8218135179 -52 50264140;85753335951163 -52 50264139;14532289127839 -51 50264138;2992172691\
    6387 -52 50264137;4443447852537 -49 50264136;54978318268397 -52 50264135;10841891413917 -5\
    2 50264133;-2419606998937 -50 50264132;18637591688101 -52 50264131;6451468726471 -51 50264\
    130;-3778940296925 -51 50264111;-5290889428421 -48 50264106;21969078912865 -52 50264105;-3\
    0380097569103 -52 50264103;-56536360164691 -52 50264101;-48447359595131 -52 50264100;-1932\
    6791826071 -52 50264098;1013745716337 -49 50263535;209326079495 -51 50263471;-773746186171\
    7 -52 50263407;2916446440457 -51 50263215;-8178038340429 -51 50263213;-8492048761407 -51 5\
    0263211;6254201515621 -51 50263210;368648398979 -49 50263205;7553063575369 -52 50263183;43\
    88032723673 -50 50263181;-24198142859505 -52 50263179;-3321710854173 -52 50263178;-8091212\
    166835 -52 50263177;2791674797003 -50 50263173;-2563493690285 -51 50263172;-1277971900561\
    3 -50 50263119;-14285637938865 -52 50263117;-5421239167591 -50 50263116;-7216264955873 -5\
    0 50263115;4689887049825 -50 50263114;-1966268636685 -52 50263113;-5287891387217 -51 50263\
    112;-4318376815237 -52 50263111;-6822169546253 -52 50263109;-11755600014359 -52 50263108;2\
    893903056423 -50 50263107;7006990618701 -52 50263106;-10766292957555 -52 50263055;-6282188\
    760909 -52 50263053;8854421067 -45 50263051;-7049937054091 -52 50263045;4477786750903 -52 \
    50263044;2013276763875 -52 50263042;-1318191653271 -52 50262511;1140306048973 -48 50262447\
    \x3b15140387949047 -52 50262383;-50216886821121 -52 50262191;-45244066847433 -51 50262189;\
    -24838322788097 -50 50262187;66432430907227 -52 50262186;1202038663405 -47 50262181;136423\
    86093017 -51 50262159;35443529329691 -52 50262157;-3476084782671 -52 50262155;-20684410129\
    473 -50 50262154;-6883639470417 -52 50262153;-3749056076343 -50 50262149;-830365729827 -4\
    8 50262148;30003755332629 -51 50262095;8057942143339 -52 50262093;-142192542043645 -52 502\
    62092;105172747140999 -52 50262091;-168163297034679 -52 50262090;166483419114075 -52 50262\
    089;49633901069619 -52 50262088;-5196559092249 -52 50262087;-5168545747663 -48 50262085;18\
    560946518383 -52 50262084;-139077056703 -51 50262083;-467076483165 -50 50262082;4118710062\
    5673 -51 50068975;3357539308573 -50 50068911;-1422283052071 -49 50068879;2766789819435 -4\
    8 50068847;-6281210507753 -49 50068815;2322444083097 -48 50068813;7233516898789 -51 500688\
    12;-7592754128523 -51 50068811;7307001764467 -51 50068783;-4684234768743 -50 50068781;-356\
    36261689375 -51 50068780;9731396461385 -49 50068779;132624111181 -51 50068719;201557170074\
    91 -51 50068717;-2215506036923 -48 50068716;-6681839680299 -50 50068715;-50608520815941 -5\
    2 50068655;5052181850593 -49 50068653;2344270263271 -50 50068652;5946582842375 -51 5006865\
    1;-4894376245215 -52 50068650;-6237307358225 -52 50068649;20761884965825 -52 50068647;-501\
    1771630209 -51 50068645;-9281990056385 -52 50068623;1315867522147 -48 50068621;20888930734\
    73 -49 50068620;11079141399589 -51 50068619;-31536461809907 -52 50068618;-2486480277983 -4\
    8 50068617;-5038969806909 -51 50068615;-83794202591541 -52 50068613;-41784509906089 -52 50\
    068612;45017768767731 -52 50068591;-8314614536169 -51 50068589;-7528752453337 -50 50068588\
    \x3b19288716237911 -51 50068587;31662510530971 -52 50068586;19037723637917 -52 50068585;10\
    986659743331 -52 50068583;-12760484248171 -52 50068581;3222701732685 -50 50068580;11169417\
    213151 -51 50068579;-21794306255557 -52 50068559;268529129529 -50 50068557;23317546658141 \
    -51 50068556;-10925684618317 -50 50068555;11784842591059 -52 50068554;-64324867038363 -52 \
    50068553;30397257650485 -51 50068551;-30683928472461 -51 50068549;-48849843209201 -52 5006\
    8548;54381126561917 -52 50068547;-6934703769845 -51 50068546;-884700461241 -51 50068527;16\
    138939464247 -51 50068522;-3940696505885 -51 50068521;-3359087588237 -49 50068519;-5148922\
    331695 -49 50068517;2710081780837 -49 50068516;-2598834269873 -51 50068515;4997904521211 -\
    52 50068514;-1949033275647 -50 50068495;523415616093 -51 50068493;8370980260475 -50 500684\
    92;-1673993098649 -51 50068491;4923358694523 -51 50068485;-1866346432473 -52 50068484;2815\
    7989106277 -52 50068483;19835950243075 -52 50068482;-47036221191261 -52 50068481;-37587424\
    36319 -49 50067951;5264274736431 -50 50067887;7881414516401 -51 50067855;-9007903129097 -5\
    1 50067823;-174549477637 -51 50067791;-6068444778815 -49 50067789;588976488889 -49 5006778\
    8;54778892912849 -51 50067787;15169545271427 -51 50067759;410041351311 -49 50067757;-29944\
    073954705 -51 50067756;-14756889266353 -50 50067755;-164854996655 -50 50067695;-2163951509\
    5349 -51 50067693;-1059264091063 -48 50067692;6070701325269 -50 50067691;-42477680867349 -\
    52 50067631;-76291213431 -50 50067629;-17067509137455 -50 50067628;-8994462420441 -50 5006\
    7627;-13203542721631 -52 50067626;106831103908495 -52 50067625;15404051060879 -51 50067623\
    \x3b28001350998127 -52 50067621;6908319922211 -52 50067599;14958079007645 -51 50067597;-13\
    116702515543 -51 50067596;-31666397163403 -51 50067595;14900659979737 -51 50067594;-186984\
    65999135 -51 50067593;5483825485687 -51 50067591;-11886327452087 -51 50067589;-14356369543\
    3 -46 50067588;-7221866632075 -52 50067567;9493916626809 -51 50067565;-1527858672717 -49 5\
    0067564;16065983377453 -49 50067563;-5294223305845 -52 50067562;7841022641541 -52 50067561\
    \x3b-17992744320771 -52 50067559;15959019903559 -52 50067557;29544232638953 -51 50067556;-\
    6455144941377 -51 50067555;-46340433736031 -52 50067535;-4841993733751 -51 50067533"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows.drop 1024).take 452) =
      (EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice002.rows.drop 0).take 452 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.one 0 452
    (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice002.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice013.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 782
    (certificateNumeral% "119846208990821060515287012682964007182893900501843543737080623440441\
    2119690748525744023018620183148968210303854837794671598358891658685573840027088931807089\
    7200419811071151932754572215881494253978211867876360932784193236807644934950168872058190\
    2203087532747337192254171380135906002666368574685852095405708629")
    (EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.rows.take 330)
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows.drop 1024).take 452) =
      rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice002
end

section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice003



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-1070226945255 -48 50067532;-13843026\
    489885 -51 50067531;12266126676441 -52 50067530;12128582660115 -51 50067529;5718793734104\
    7 -52 50067527;-25329187881045 -51 50067525;-41110092975637 -52 50067524;4933791075209 -5\
    0 50067523;-10595630952389 -51 50067522;66306239371361 -52 50067503;-5681987260309 -51 500\
    67498;-2634195940627 -48 50067497;86441208162525 -52 50067495;-9167872154829 -52 50067493;\
    2438727129369 -52 50067492;4276755383981 -48 50067491;-523033702059 -51 50067490;530384899\
    83081 -52 50066927;38281785810407 -52 50066863;10119734070501 -52 50066831;58055541538171 \
    -52 50066799;-31566814729827 -52 50066767;-24794508011587 -52 50066765;-36863760552623 -5\
    2 50066764;736045476183 -49 50066763;-3388549618257 -49 50066735;-15016668764183 -52 50066\
    733;-16947069138601 -52 50066732;-15223659699091 -50 50066731;-12977485752083 -51 50066671\
    \x3b-19793810932775 -52 50066669;-16044691746819 -52 50066668;2321591357165 -51 50066667;-\
    97161997379291 -52 50066607;-18684669158209 -52 50066605;-55592046666295 -52 50066604;-818\
    6418925879 -52 50066603;7219899131709 -51 50066602;37956570118721 -52 50066601;-1090768194\
    5315 -52 50066599;10598558083905 -52 50066597;-17077813951361 -51 50066575;14693182632479 \
    -52 50066573;19901592413355 -52 50066572;-20421489069823 -52 50066571;6650081323033 -51 50\
    066570;6907261291249 -52 50066569;-4746043558573 -50 50066567;96143630964365 -52 50066565;\
    -830952132805 -50 50066564;59931435063829 -52 50066543;704205323211 -52 50066541;187704717\
    36781 -52 50066540;-13414735291009 -52 50066539;-10829597003081 -52 50066538;-237485745299\
    1 -50 50066537;-371674129371 -48 50066535;7080788333087 -50 50066533;-45205882315287 -52 5\
    0066532;10445067000343 -52 50066531;4660668818349 -51 50066511;18246315004757 -51 50066509\
    \x3b10139114653799 -51 50066508;-75034575085671 -52 50066507;-780667425703 -51 50066506;-1\
    6391934678203 -51 50066505;8190192991821 -52 50066503;-1759891055277 -51 50066501;-5848180\
    413511 -50 50066500;-38239585814139 -52 50066499;-3655030998271 -49 50066498;1098068643757\
    1 -52 50066447;-94575974544605 -52 50066445;-1522420201157 -47 50066444;-10277890173511 -5\
    1 50066443;47261368477125 -52 50066437;-12522689582197 -51 50066436;-17749582226589 -52 50\
    066435;-3656636893603 -49 50066434;-1422003999725 -50 50065903;13621307009643 -52 50065839\
    \x3b-10037856605289 -51 50065807;13681974316653 -50 50065775;29755977832701 -52 50065743;5\
    0421484785907 -52 50065741;-45082371553755 -52 50065740;22405234915231 -52 50065739;375144\
    93579617 -52 50065711;-2159797384371 -47 50065709;-23694427686435 -49 50065708;12105109188\
    797 -49 50065707;83508953112275 -52 50065647;98474184246167 -52 50065645;-63951032288635 -\
    52 50065644;32111903286175 -51 50065643;77570135780633 -52 50065583;-16637687051577 -52 50\
    065581;-90352298932945 -52 50065580;11015814416869 -50 50065579;-19773389945923 -50 500655\
    78;18297540127789 -50 50065577;-4566416533839 -49 50065575;3043125028211 -49 50065573;-561\
    8639456465 -49 50065551;-30523695012535 -52 50065549;-12453365697289 -50 50065548;22389894\
    76301 -48 50065547;-6826193377131 -51 50065546;659038984697 -49 50065545;-12352057448725 -\
    51 50065543;-3453582342969 -51 50065541;-18583404710597 -51 50065540;-27229650593509 -52 5\
    0065519;9094301664335 -50 50065517;3381794714921 -49 50065516;21761444754233 -52 50065515;\
    92635222242727 -52 50065514;-26150018485621 -50 50065513;2576778933721 -52 50065511;-44579\
    449240237 -51 50065509;-57028487421275 -52 50065508;82474290812069 -52 50065507;-617675554\
    6809 -52 50065487;1874169395115 -51 50065485;34467761190005 -52 50065484;-25260581822513 -\
    52 50065483;-34846034066821 -52 50065482;6661392763183 -51 50065481;1871067642163 -51 5006\
    5479;3701378328899 -50 50065477;-25511854248981 -51 50065476;4617725766029 -51 50065475;-8\
    603380467751 -50 50065474;41187100625673 -51 50003439;3357539308573 -50 50003375;-14222830\
    52071 -49 50003343;2766789819435 -48 50003311;-6281210507753 -49 50003279;2322444083097 -4\
    8 50003277;7233516898789 -51 50003276;-7592754128523 -51 50003275;7307001764467 -51 500032\
    47;-4684234768743 -50 50003245;-35636261689375 -51 50003244;9731396461385 -49 50003243;132\
    624111181 -51 50003183;20155717007491 -51 50003181;-2215506036923 -48 50003180;-6681839680\
    299 -50 50003179;-50608520815941 -52 50003119;5052181850593 -49 50003117;2344270263271 -5\
    0 50003116;5946582842375 -51 50003115;-4894376245215 -52 50003114;-6237307358225 -52 50003\
    113;20761884965825 -52 50003111;-5011771630209 -51 50003109;-9281990056385 -52 50003087;13\
    15867522147 -48 50003085;2088893073473 -49 50003084;11079141399589 -51 50003083;-315364618\
    09907 -52 50003082;-2486480277983 -48 50003081;-5038969806909 -51 50003079;-8379420259154\
    1 -52 50003077;-41784509906089 -52 50003076;45017768767731 -52 50003055;-8314614536169 -5\
    1 50003053;-7528752453337 -50 50003052;19288716237911 -51 50003051;31662510530971 -52 5000\
    3050;19037723637917 -52 50003049;10986659743331 -52 50003047;-12760484248171 -52 50003045;\
    3222701732685 -50 50003044;11169417213151 -51 50003043;-21794306255557 -52 50003023;268529\
    129529 -50 50003021;23317546658141 -51 50003020;-10925684618317 -50 50003019;1178484259105\
    9 -52 50003018;-64324867038363 -52 50003017;30397257650485 -51 50003015;-30683928472461 -5\
    1 50003013;-48849843209201 -52 50003012;54381126561917 -52 50003011;-6934703769845 -51 500\
    03010;-884700461241 -51 50002991;16138939464247 -51 50002986;-3940696505885 -51 50002985;-\
    3359087588237 -49 50002983;-5148922331695 -49 50002981;2710081780837 -49 50002980;-2598834\
    269873 -51 50002979;4997904521211 -52 50002978;-1949033275647 -50 50002959;523415616093 -5\
    1 50002957;8370980260475 -50 50002956;-1673993098649 -51 50002955;4923358694523 -51 500029\
    49;-1866346432473 -52 50002948;28157989106277 -52 50002947;19835950243075 -52 50002946;-47\
    036221191261 -52 50002945;-3758742436319 -49 50002415;5264274736431 -50 50002351;788141451\
    6401 -51 50002319;-9007903129097 -51 50002287;-174549477637 -51 50002255;-6068444778815 -4\
    9 50002253;588976488889 -49 50002252;54778892912849 -51 50002251;15169545271427 -51 500022\
    23;410041351311 -49 50002221;-29944073954705 -51 50002220;-14756889266353 -50 50002219;-16\
    4854996655 -50 50002159;-21639515095349 -51 50002157;-1059264091063 -48 50002156;607070132\
    5269 -50 50002155;-42477680867349 -52 50002095;-76291213431 -50 50002093;-17067509137455 -\
    50 50002092;-8994462420441 -50 50002091;-13203542721631 -52 50002090;106831103908495 -52 5\
    0002089;15404051060879 -51 50002087;28001350998127 -52 50002085;6908319922211 -52 50002063\
    \x3b14958079007645 -51 50002061;-13116702515543 -51 50002060;-31666397163403 -51 50002059;\
    14900659979737 -51 50002058;-18698465999135 -51 50002057;5483825485687 -51 50002055;-11886\
    327452087 -51 50002053;-143563695433 -46 50002052;-7221866632075 -52 50002031;949391662680\
    9 -51 50002029;-1527858672717 -49 50002028;16065983377453 -49 50002027;-5294223305845 -52 \
    50002026;7841022641541 -52 50002025;-17992744320771 -52 50002023;15959019903559 -52 500020\
    21;29544232638953 -51 50002020;-6455144941377 -51 50002019;-46340433736031 -52 50001999;-4\
    841993733751 -51 50001997;-1070226945255 -48 50001996;-13843026489885 -51 50001995;1226612\
    6676441 -52 50001994;12128582660115 -51 50001993;57187937341047 -52 50001991;-253291878810\
    45 -51 50001989;-41110092975637 -52 50001988;4933791075209 -50 50001987;-10595630952389 -5\
    1 50001986;66306239371361 -52 50001967;-5681987260309 -51 50001962;-2634195940627 -48 5000\
    1961;86441208162525 -52 50001959;-9167872154829 -52 50001957;2438727129369 -52 50001956;42\
    76755383981 -48 50001955;-523033702059 -51 50001954;53038489983081 -52 50001391;3828178581\
    0407 -52 50001327;10119734070501 -52 50001295;58055541538171 -52 50001263;-31566814729827 \
    -52 50001231;-24794508011587 -52 50001229;-36863760552623 -52 50001228;736045476183 -49 50\
    001227;-3388549618257 -49 50001199;-15016668764183 -52 50001197;-16947069138601 -52 500011\
    96;-15223659699091 -50 50001195;-12977485752083 -51 50001135;-19793810932775 -52 50001133;\
    -16044691746819 -52 50001132;2321591357165 -51 50001131;-97161997379291 -52 50001071;-1868\
    4669158209 -52 50001069;-55592046666295 -52 50001068;-8186418925879 -52 50001067;721989913\
    1709 -51 50001066;37956570118721 -52 50001065;-10907681945315 -52 50001063;10598558083905 \
    -52 50001061;-17077813951361 -51 50001039;14693182632479 -52 50001037;19901592413355 -52 5\
    0001036;-20421489069823 -52 50001035;6650081323033 -51 50001034;6907261291249 -52 50001033\
    \x3b-4746043558573 -50 50001031;96143630964365 -52 50001029;-830952132805 -50 50001028;599\
    31435063829 -52 50001007;704205323211 -52 50001005;18770471736781 -52 50001004;-1341473529\
    1009 -52 50001003;-10829597003081 -52 50001002;-2374857452991 -50 50001001;-371674129371 -\
    48 50000999;7080788333087 -50 50000997;-45205882315287 -52 50000996;10445067000343 -52 500\
    00995;4660668818349 -51 50000975;18246315004757 -51 50000973;10139114653799 -51 50000972;-\
    75034575085671 -52 50000971;-780667425703 -51 50000970;-16391934678203 -51 50000969;819019\
    2991821 -52 50000967;-1759891055277 -51 50000965;-5848180413511 -50 50000964;-382395858141\
    39 -52 50000963;-3655030998271 -49 50000962;10980686437571 -52 50000911;-94575974544605 -5\
    2 50000909;-1522420201157 -47 50000908;-10277890173511 -51 50000907;47261368477125 -52 500\
    00901;-12522689582197 -51 50000900;-17749582226589 -52 50000899;-3656636893603 -49 5000089\
    8;-1422003999725 -50 50000367;13621307009643 -52 50000303;-10037856605289 -51 50000271;136\
    81974316653 -50 50000239;29755977832701 -52 50000207;50421484785907 -52 50000205;-45082371\
    553755 -52 50000204;22405234915231 -52 50000203;37514493579617 -52 50000175;-215979738437\
    1 -47 50000173;-23694427686435 -49 50000172;12105109188797 -49 50000171;83508953112275 -5\
    2 50000111;98474184246167 -52 50000109;-63951032288635 -52 50000108;32111903286175 -51 500\
    00107;77570135780633 -52 50000047;-16637687051577 -52 50000045;-90352298932945 -52 5000004\
    4;11015814416869 -50 50000043;-19773389945923 -50 50000042;18297540127789 -50 50000041;-45\
    66416533839 -49 50000039;3043125028211 -49 50000037;-5618639456465 -49 50000015;-305236950\
    12535 -52 50000013;-12453365697289 -50 50000012;2238989476301 -48 50000011;-6826193377131 \
    -51 50000010;659038984697 -49 50000009;-12352057448725 -51 50000007;-3453582342969 -51 500\
    00005;-18583404710597 -51 50000004;-27229650593509 -52 49999983;9094301664335 -50 49999981\
    \x3b3381794714921 -49 49999980;21761444754233 -52 49999979;92635222242727 -52 49999978;-26\
    150018485621 -50 49999977;2576778933721 -52 49999975;-44579449240237 -51 49999973;-5702848\
    7421275 -52 49999972;82474290812069 -52 49999971;-6176755546809 -52 49999951;187416939511\
    5 -51 49999949;34467761190005 -52 49999948;-25260581822513 -52 49999947;-34846034066821 -5\
    2 49999946;6661392763183 -51 49999945;1871067642163 -51 49999943;3701378328899 -50 4999994\
    1;-25511854248981 -51 49999940;4617725766029 -51 49999939;-8603380467751 -50 49999938;-633\
    8094497845 -51 49992175;-9619737808541 -48 49992111;-5794847993563 -49 49992079;-285460869\
    35781 -51 49992077;-811086221421 -47 49992076;84076245098281 -51 49992047;49580072011583 -\
    51 49992045;52232992308899 -51 49992044;-40808522337321 -51 49992043;-6582766271455 -50 49\
    991855;33277122084365 -50 49991853;-1137832300823 -48 49991852;723513767387 -51 49991851;-\
    182662679444861 -51 49991823;-357679332385 -45 49991820;7589086994377 -48 49991819;8304916\
    745877 -48 49991818;23852311513719 -51 49991813;-4986128252725 -49 49991759;842131549731 -\
    51 49991757;-23442613825059 -51 49991756;28385317191687 -51 49991755;-27587134212475 -51 4\
    9991754;-103000992249869 -51 49991753;-2508180712091 -48 49991751;3073485175371 -49 499917\
    49;-201192970527 -46 49991748;-3998794114571 -50 49991746;12058503156949 -51 49937903;1179\
    99348629 -47 49937839;-3000220909355 -49 49937775;548734783935 -49 49937743;-546932602974\
    3 -50 49937741;-10736328705729 -51 49937739;-606655989587 -49 49937711;722324038643 -51 49\
    937709;13738693930847 -51 49937707;-1577302608921 -49 49937583;4738046414173 -50 49937581;\
    994554854181 -49 49937579;1243520167817 -50 49937578;-6406681880811 -51 49937577;204774454\
    20591 -52 49937573;-4172970209339 -52 49937551;4457798863665 -50 49937549;6311407379941 -5\
    1 49937547;-9027057470533 -52 49937546;-600539396569 -51 49937545;-41381331075009 -52 4993\
    7541;2293494410385 -48 49937540;5715035843367 -52 49937487;-23338694167951 -51 49937485;-2\
    551362300129 -49 49937484;-32035123663631 -51 49937483;19639085610281 -52 49937482;2551012\
    8739825 -52 49937481;-8856500016365 -52 49937477;-15662312594755 -52 49937476;414861515319\
    61 -52 49937475;488705993395 -51 49937474;-642409655479 -52 49937455;-4046372519971 -49 49\
    937450;368127659023 -48 49937449;-7016827116745 -52 49937445;9140862754971 -52 49937444;-1\
    1798563690315 -52 49937442;11285591735393 -51 49937423;1437538646057 -48 49937421;-1419440\
    0130373 -51 49937419;6869889448125 -51 49937413;35328206282299 -52 49937412;4575126129780\
    5 -52 49937410;-4977787851503 -51 49937409;-8858396680033 -51 49936879;4021572360041 -50 4\
    9936815;-480773610883 -47 49936751;1386693503713 -48 49936719;-17451324748903 -50 49936717\
    \x3b-5156656536213 -51 49936715;4715364658663 -51 49936687;-1345624515843 -48 49936685;293\
    91385831639 -51 49936683;1687116968807 -50 49936559;-128769737285 -45 49936557;23704169595\
    155 -51 49936555;35309073700249 -52 49936554;-10938177445855 -51 49936553;-39647676452607 \
    -52 49936549;1081274398711 -50 49936527;484966128273 -48 49936525;-40518330247185 -51 4993\
    6523;10953740252727 -52 49936522;5369659175569 -52 49936521;2922041223465 -51 49936517;656\
    0387209917 -51 49936516;9145321310089 -50 49936463;5521651052265 -51 49936461;-71619329323\
    1 -48 49936460;9603679059805 -50 49936459;14296357173895 -51 49936458;-12894924223927 -52 \
    49936457;-47538761813715 -52 49936453;71070271480323 -52 49936452;-15655060532671 -52 4993\
    6451;5544025455481 -50 49936450;-11738756650735 -52 49936431;-12946811259773 -51 49936426;\
    42583119127211 -52 49936425;38713920224255 -52 49936421;-3989974122707 -52 49936420;340462\
    1027855 -51 49936418;-14324568477183 -52 49935855;-15471226754023 -52 49935791;49643994832\
    629 -52 49935727;-7842115431637 -50 49935695;-16172225501355 -52 49935693;-2719243643871 -\
    51 49935691;-23347289450183 -52 49935663;7113550373343 -51 49935661;6148517120839 -52 4993\
    5659;22238411536937 -52 49935535;-11089232473505 -52 49935533;-2784778256069 -50 49935531;\
    -5424343432423 -52 49935530;517038615831 -50 49935529;11170692764373 -51 49935525;12285073\
    023891 -52 49935503;15859180185943 -51 49935501;27599840975191 -51 49935499;8028546650185 \
    -52 49935498"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows.drop 1476).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice002.rows ++
        EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice003.rows).drop 452).take
        512 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.two 452 512 (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice002.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice003.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice013.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 958
    (certificateNumeral% "119846208990603114753485821315835437510197721108728140211103639277693\
    9798455919553723432840369368619226542184418221165987441827198063915143645683322043311527\
    7896432844530491132183601656337176671896324643154144407313550590154612874333183729797596\
    6475780675688738905731442753901920092855101098872669400999570090")
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.rows.drop 330).take 446)
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows.drop 1476).take 512) =
      rows := by
  rw [rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice003
end

section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice004



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "16646894190255 -52 49935497;681794677\
    2707 -52 49935493;13384978715365 -52 49935492;-2143139584553 -52 49935439;-9289566404599 -\
    52 49935437;11273423340939 -52 49935436;-17440370537739 -51 49935435;-31167954546719 -52 4\
    9935434;7324334532083 -49 49935433;-39681192037715 -52 49935429;9560553489281 -51 49935428\
    \x3b19231863748179 -52 49935427;-1034782201893 -49 49935426;4729148532633 -51 49935375;-20\
    645314433201 -52 49935373;23311654475183 -52 49935371;4184476601561 -51 49935365;664879459\
    2101 -52 49935364;1049530182567 -51 49935362;-50195022429955 -52 49934831;-3264214139165 -\
    50 49934767;5220122269369 -51 49934703;13381475622531 -52 49934671;-21739915682655 -52 499\
    34669;18533067673357 -52 49934667;401500274389 -46 49934639;30002189698029 -51 49934637;-6\
    168404658137 -51 49934635;-1190325548711 -50 49934511;20520164223993 -51 49934509;84669736\
    55971 -49 49934507;217076535859 -50 49934506;-12663907528471 -50 49934505;-10929297267545\
    9 -52 49934501;14328978467231 -52 49934479;-189219786349 -47 49934477;8880450962187 -50 49\
    934475;-1643914198111 -48 49934474;3126427269255 -51 49934473;37685581874215 -51 49934469;\
    17272793439353 -51 49934468;3023408249819 -50 49934415;1037450713635 -48 49934413;37455205\
    986653 -52 49934412;57964296374371 -52 49934411;8313342846917 -52 49934410;11356771997099 \
    -51 49934409;52420965702321 -52 49934405;5685202581067 -51 49934404;9538876708213 -51 4993\
    4403;16590055112203 -52 49934402;3449586837981 -51 49924591;954064521967 -50 49924527;1273\
    113245789 -47 49924463;1772065974585 -49 49924461;-396745628231 -48 49924460;-153870901122\
    69 -51 49924459;-452785917281 -47 49924271;-6003402081543 -50 49924269;9178845588449 -51 4\
    9924267;-2948771404721 -51 49924239;3836429332873 -51 49924235;-218938628855 -50 49924234;\
    209215256845 -45 49924229;25034338181205 -51 49924143;1602365128573 -51 49924141;998799242\
    3827 -49 49924139;-2486864386463 -49 49924138;-666250784249 -48 49924137;10688890121203 -5\
    1 49924134;-15122421303267 -51 49924133;1460673488891 -49 49924132;275420367247 -45 499241\
    29;12058503156949 -51 49872367;117999348629 -47 49872303;-3000220909355 -49 49872239;54873\
    4783935 -49 49872207;-5469326029743 -50 49872205;-10736328705729 -51 49872203;-60665598958\
    7 -49 49872175;722324038643 -51 49872173;13738693930847 -51 49872171;-1577302608921 -49 49\
    872047;4738046414173 -50 49872045;994554854181 -49 49872043;1243520167817 -50 49872042;-64\
    06681880811 -51 49872041;20477445420591 -52 49872037;-4172970209339 -52 49872015;445779886\
    3665 -50 49872013;6311407379941 -51 49872011;-9027057470533 -52 49872010;-600539396569 -5\
    1 49872009;-41381331075009 -52 49872005;2293494410385 -48 49872004;5715035843367 -52 49871\
    951;-23338694167951 -51 49871949;-2551362300129 -49 49871948;-32035123663631 -51 49871947;\
    19639085610281 -52 49871946;25510128739825 -52 49871945;-8856500016365 -52 49871941;-15662\
    312594755 -52 49871940;41486151531961 -52 49871939;488705993395 -51 49871938;-64240965547\
    9 -52 49871919;-4046372519971 -49 49871914;368127659023 -48 49871913;-7016827116745 -52 49\
    871909;9140862754971 -52 49871908;-11798563690315 -52 49871906;11285591735393 -51 49871887\
    \x3b1437538646057 -48 49871885;-14194400130373 -51 49871883;6869889448125 -51 49871877;353\
    28206282299 -52 49871876;45751261297805 -52 49871874;-4977787851503 -51 49871873;-88583966\
    80033 -51 49871343;4021572360041 -50 49871279;-480773610883 -47 49871215;1386693503713 -4\
    8 49871183;-17451324748903 -50 49871181;-5156656536213 -51 49871179;4715364658663 -51 4987\
    1151;-1345624515843 -48 49871149;29391385831639 -51 49871147;1687116968807 -50 49871023;-1\
    28769737285 -45 49871021;23704169595155 -51 49871019;35309073700249 -52 49871018;-10938177\
    445855 -51 49871017;-39647676452607 -52 49871013;1081274398711 -50 49870991;484966128273 -\
    48 49870989;-40518330247185 -51 49870987;10953740252727 -52 49870986;5369659175569 -52 498\
    70985;2922041223465 -51 49870981;6560387209917 -51 49870980;9145321310089 -50 49870927;552\
    1651052265 -51 49870925;-716193293231 -48 49870924;9603679059805 -50 49870923;142963571738\
    95 -51 49870922;-12894924223927 -52 49870921;-47538761813715 -52 49870917;71070271480323 -\
    52 49870916;-15655060532671 -52 49870915;5544025455481 -50 49870914;-11738756650735 -52 49\
    870895;-12946811259773 -51 49870890;42583119127211 -52 49870889;38713920224255 -52 4987088\
    5;-3989974122707 -52 49870884;3404621027855 -51 49870882;-14324568477183 -52 49870319;-154\
    71226754023 -52 49870255;49643994832629 -52 49870191;-7842115431637 -50 49870159;-16172225\
    501355 -52 49870157;-2719243643871 -51 49870155;-23347289450183 -52 49870127;711355037334\
    3 -51 49870125;6148517120839 -52 49870123;22238411536937 -52 49869999;-11089232473505 -52 \
    49869997;-2784778256069 -50 49869995;-5424343432423 -52 49869994;517038615831 -50 49869993\
    \x3b11170692764373 -51 49869989;12285073023891 -52 49869967;15859180185943 -51 49869965;27\
    599840975191 -51 49869963;8028546650185 -52 49869962;16646894190255 -52 49869961;681794677\
    2707 -52 49869957;13384978715365 -52 49869956;-2143139584553 -52 49869903;-9289566404599 -\
    52 49869901;11273423340939 -52 49869900;-17440370537739 -51 49869899;-31167954546719 -52 4\
    9869898;7324334532083 -49 49869897;-39681192037715 -52 49869893;9560553489281 -51 49869892\
    \x3b19231863748179 -52 49869891;-1034782201893 -49 49869890;4729148532633 -51 49869839;-20\
    645314433201 -52 49869837;23311654475183 -52 49869835;4184476601561 -51 49869829;664879459\
    2101 -52 49869828;1049530182567 -51 49869826;-50195022429955 -52 49869295;-3264214139165 -\
    50 49869231;5220122269369 -51 49869167;13381475622531 -52 49869135;-21739915682655 -52 498\
    69133;18533067673357 -52 49869131;401500274389 -46 49869103;30002189698029 -51 49869101;-6\
    168404658137 -51 49869099;-1190325548711 -50 49868975;20520164223993 -51 49868973;84669736\
    55971 -49 49868971;217076535859 -50 49868970;-12663907528471 -50 49868969;-10929297267545\
    9 -52 49868965;14328978467231 -52 49868943;-189219786349 -47 49868941;8880450962187 -50 49\
    868939;-1643914198111 -48 49868938;3126427269255 -51 49868937;37685581874215 -51 49868933;\
    17272793439353 -51 49868932;3023408249819 -50 49868879;1037450713635 -48 49868877;37455205\
    986653 -52 49868876;57964296374371 -52 49868875;8313342846917 -52 49868874;11356771997099 \
    -51 49868873;52420965702321 -52 49868869;5685202581067 -51 49868868;9538876708213 -51 4986\
    8867;16590055112203 -52 49868866;-4866782943983 -50 49806831;-8094419612767 -51 49806671;2\
    202080143411 -51 49806669;-16802749311683 -51 49806575;-1543110408349 -49 49806573;-399297\
    7788159 -51 49806572;-2295521006543 -49 49806571;-2350809398647 -52 49806479;2274720930430\
    7 -52 49806477;3687815189289 -50 49806475;52854882881 -49 49806474;-8965823814235 -52 4980\
    6471;-8218593971929 -52 49806469;17187737051259 -52 49806468;19871878077239 -52 49806415;-\
    24026504553113 -51 49806410;-17401766116063 -52 49806408;827901499407 -48 49806407;2082349\
    1811715 -52 49806404;-1567517570101 -50 49806403;-342772343093 -49 49806402;-233010883560\
    5 -50 49806351;-8106527719105 -51 49806349;-9633739962587 -50 49806347;3480610742359 -51 4\
    9806341;-666267591327 -51 49806340;-33763376186599 -52 49806338;-11532309119137 -52 498063\
    37;2230303789837 -49 49804783;-7059838714027 -50 49804719;-921611724329 -49 49804655;-2598\
    660979377 -51 49804623;-18890868075615 -52 49804621;4267724674527 -49 49804619;-7531321008\
    871 -52 49804527;-14936377087879 -51 49804525;-60971199562579 -52 49804524;7107318872555 -\
    51 49804523;-669533221339 -50 49804463;-1339693983785 -52 49804461;811753067937 -50 498044\
    59;3577094998197 -51 49804458;62806238514769 -52 49804455;-787119882701 -50 49804453;43799\
    4057297 -52 49804431;14713012099671 -52 49804429;5305678412043 -52 49804427;-116546401472\
    3 -50 49804426;13932030497885 -52 49804423;-15464078148401 -51 49804421;431817723431 -49 4\
    9804420;-21468742030859 -52 49804367;7708967976941 -51 49804365;22233895480377 -52 4980436\
    4;-16587920429951 -52 49804363;4362205814213 -51 49804362;-2274099155359 -51 49804360;-518\
    65853016739 -52 49804359;-10887449390151 -50 49804357;-2706307288717 -52 49804356;57342951\
    22357 -51 49804355;2163606500455 -51 49804354;1364278855613 -50 49804303;-993362954295 -5\
    1 49804301;1004285306417 -52 49804299;8772434461237 -51 49804293;4251814226211 -52 4980429\
    2;-12648203045337 -51 49804290;17897473869061 -52 49803759;7436186247689 -51 49803599;-708\
    519751421 -52 49803597;295214464087 -49 49803503;6980249428745 -52 49803501;-315510304465\
    9 -50 49803500;3030999965095 -52 49803499;-1715630627487 -49 49803407;294422390805 -47 498\
    03405;14212520592791 -51 49803403;362150888479 -48 49803402;3963715734335 -49 49803399;-87\
    85391033753 -50 49803397;-22229460421281 -52 49803396;-31867651307441 -52 49803343;-656926\
    839767 -46 49803338;-6086577373177 -52 49803336;-5060049311585 -49 49803335;4701234693997\
    9 -52 49803332;-38182111681099 -52 49803331;-24866314028493 -52 49803330;-4866782943983 -5\
    0 49741295;-8094419612767 -51 49741135;2202080143411 -51 49741133;-16802749311683 -51 4974\
    1039;-1543110408349 -49 49741037;-3992977788159 -51 49741036;-2295521006543 -49 49741035;-\
    2350809398647 -52 49740943;22747209304307 -52 49740941;3687815189289 -50 49740939;52854882\
    881 -49 49740938;-8965823814235 -52 49740935;-8218593971929 -52 49740933;17187737051259 -5\
    2 49740932;19871878077239 -52 49740879;-24026504553113 -51 49740874;-17401766116063 -52 49\
    740872;827901499407 -48 49740871;20823491811715 -52 49740868;-1567517570101 -50 49740867;-\
    342772343093 -49 49740866;-2330108835605 -50 49740815;-8106527719105 -51 49740813;-9633739\
    962587 -50 49740811;3480610742359 -51 49740805;-666267591327 -51 49740804;-33763376186599 \
    -52 49740802;-11532309119137 -52 49740801;2230303789837 -49 49739247;-7059838714027 -50 49\
    739183;-921611724329 -49 49739119;-2598660979377 -51 49739087;-18890868075615 -52 49739085\
    \x3b4267724674527 -49 49739083;-7531321008871 -52 49738991;-14936377087879 -51 49738989;-6\
    0971199562579 -52 49738988;7107318872555 -51 49738987;-669533221339 -50 49738927;-13396939\
    83785 -52 49738925;811753067937 -50 49738923;3577094998197 -51 49738922;62806238514769 -5\
    2 49738919;-787119882701 -50 49738917;437994057297 -52 49738895;14713012099671 -52 4973889\
    3;5305678412043 -52 49738891;-1165464014723 -50 49738890;13932030497885 -52 49738887;-1546\
    4078148401 -51 49738885;431817723431 -49 49738884;-21468742030859 -52 49738831;77089679769\
    41 -51 49738829;22233895480377 -52 49738828;-16587920429951 -52 49738827;4362205814213 -5\
    1 49738826;-2274099155359 -51 49738824;-51865853016739 -52 49738823;-10887449390151 -50 49\
    738821;-2706307288717 -52 49738820;5734295122357 -51 49738819;2163606500455 -51 49738818;1\
    364278855613 -50 49738767;-993362954295 -51 49738765;1004285306417 -52 49738763;8772434461\
    237 -51 49738757;4251814226211 -52 49738756;-12648203045337 -51 49738754;17897473869061 -5\
    2 49738223;7436186247689 -51 49738063;-708519751421 -52 49738061;295214464087 -49 49737967\
    \x3b6980249428745 -52 49737965;-3155103044659 -50 49737964;3030999965095 -52 49737963;-171\
    5630627487 -49 49737871;294422390805 -47 49737869;14212520592791 -51 49737867;36215088847\
    9 -48 49737866;3963715734335 -49 49737863;-8785391033753 -50 49737861;-22229460421281 -52 \
    49737860;-31867651307441 -52 49737807;-656926839767 -46 49737802;-6086577373177 -52 497378\
    00;-5060049311585 -49 49737799;47012346939979 -52 49737796;-38182111681099 -52 49737795;-2\
    4866314028493 -52 49737794;35845148644349 -51 49282543;-2151634643017 -48 49282351;7627992\
    858989 -49 49282349;1568874366045 -47 49282287;-14582581428801 -51 49282285;18571075187 -4\
    9 49282284;149207053212039 -52 49282283;1815350579703 -52 49282223;7398141650887 -52 49282\
    217;-19953719097361 -51 49282215;30209248511619 -52 49282213;28522072208705 -52 49282191;-\
    4255396857683 -51 49282185;6995395113821 -51 49282183;-7531225736795 -51 49282181;16744181\
    609877 -51 49282180;1042584015675 -48 49282127;11616664893157 -52 49282121;5946572672687 -\
    51 49282120;-5785625926425 -51 49282119;-7319627784529 -51 49282117;696389444139 -46 49282\
    116;739138129913 -51 49282115;21835196197967 -50 49282114;2553544049979 -50 49282063;54422\
    92215545 -51 49282061;448392925929 -45 49282059;-471787910105 -47 49282053;2159431436357 -\
    51 49282052;-1600776881687 -49 49282050;47487851881785 -52 49282049;84230005743 -44 492804\
    95;21388814502949 -52 49280431;19439031047977 -51 49280367;-12536336281101 -52 49280303;36\
    964836595 -47 49280301;-4936330475077 -50 49280299;13928329735373 -52 49280239;28472688810\
    745 -51 49280237;-4747067485687 -52 49280236;5472193953195 -49 49280235;-15499809379439 -5\
    1 49280175;-1672704457385 -48 49280173;-4498408766237 -51 49280171;7000876738411 -50 49280\
    169;-104624208359025 -52 49280167;838756765023 -48 49280165;6469968731037 -51 49280143;785\
    7824269145 -51 49280141;17519201771833 -51 49280139;4165539549877 -49 49280137;78433119013\
    13 -51 49280135;-115707807855 -46 49280133;-1669034614289 -50 49280132;27344005838461 -52 \
    49280079;-20374053343859 -51 49280077;-3579570343843 -51 49280076;2885389477571 -49 492800\
    75;-19755569885359 -51 49280073;82071036139469 -52 49280072;17821739099725 -51 49280071;-9\
    729462083113 -51 49280069;28850353699757 -51 49280068;11460227924863 -51 49280067;-6217080\
    97241 -50 49280066;1630925128297 -51 49280015;20269121911629 -51 49280013;2173341447861 -5\
    0 49280011;-9711273285087 -51 49280005;-2841722576919 -49 49280004;9285812865957 -50 49280\
    002;10623967644815 -50 49279471;14243482165889 -51 49279279;12735105072821 -50 49279277;49\
    60691472015 -51 49279215;10544545091573 -51 49279213;-44835554340817 -51 49279212;15181245\
    3357307 -52 49279211;-6282701678757 -51 49279151;-8160756056105 -50 49279145;-651887548409\
    1 -49 49279143;63957674181561 -52 49279141;1873604026395 -51 49279119;234776719851 -49 492\
    79113;-191161249377 -48 49279111;14210829452825 -51 49279109;24750446023665 -52 49279108;1\
    22824050339 -49 49279055;2187019390671 -48 49279049;4630178638975 -51 49279048;40544876879\
    233 -51 49279047;-10872363672095 -49 49279045;678683583035 -51 49279044;10755249776745 -5\
    1 49279043;78618977066181 -52 49279042;35845148644349 -51 49217007;-2151634643017 -48 4921\
    6815;7627992858989 -49 49216813;1568874366045 -47 49216751;-14582581428801 -51 49216749;18\
    571075187 -49 49216748;149207053212039 -52 49216747;1815350579703 -52 49216687;73981416508\
    87 -52 49216681;-19953719097361 -51 49216679;30209248511619 -52 49216677;28522072208705 -5\
    2 49216655;-4255396857683 -51 49216649"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.rows.drop 776).take 474) =
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice001.rows ++
        EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice002.rows).drop 264).take
        474 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.two 264 474
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice001.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice002.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice003.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice014.rows
  exact PrefixCheck000325.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows.drop 1988).take 386) =
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice003.rows ++
        EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice004.rows).drop 452).take
        386 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.two 452 386 (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice003.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice004.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice013.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 860
    (certificateNumeral% "114228416158528644659860408813135031985930154286923602686603695176769\
    2532674870636475581490562800330791383763367460576993144333121691982668620301585033569009\
    2249422855663885416979604557888388906772802659611665208778563188438388846060676320200965\
    0852635991552712820963432966964326532177602419046069667071961770")
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.rows.drop 776).take 474)
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows.drop 1988).take 386) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice004
end

section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice005



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "6995395113821 -51 49216647;-753122573\
    6795 -51 49216645;16744181609877 -51 49216644;1042584015675 -48 49216591;11616664893157 -5\
    2 49216585;5946572672687 -51 49216584;-5785625926425 -51 49216583;-7319627784529 -51 49216\
    581;696389444139 -46 49216580;739138129913 -51 49216579;21835196197967 -50 49216578;255354\
    4049979 -50 49216527;5442292215545 -51 49216525;448392925929 -45 49216523;-471787910105 -4\
    7 49216517;2159431436357 -51 49216516;-1600776881687 -49 49216514;47487851881785 -52 49216\
    513;84230005743 -44 49214959;21388814502949 -52 49214895;19439031047977 -51 49214831;-1253\
    6336281101 -52 49214767;36964836595 -47 49214765;-4936330475077 -50 49214763;1392832973537\
    3 -52 49214703;28472688810745 -51 49214701;-4747067485687 -52 49214700;5472193953195 -49 4\
    9214699;-15499809379439 -51 49214639;-1672704457385 -48 49214637;-4498408766237 -51 492146\
    35;7000876738411 -50 49214633;-104624208359025 -52 49214631;838756765023 -48 49214629;6469\
    968731037 -51 49214607;7857824269145 -51 49214605;17519201771833 -51 49214603;416553954987\
    7 -49 49214601;7843311901313 -51 49214599;-115707807855 -46 49214597;-1669034614289 -50 49\
    214596;27344005838461 -52 49214543;-20374053343859 -51 49214541;-3579570343843 -51 4921454\
    0;2885389477571 -49 49214539;-19755569885359 -51 49214537;82071036139469 -52 49214536;1782\
    1739099725 -51 49214535;-9729462083113 -51 49214533;28850353699757 -51 49214532;1146022792\
    4863 -51 49214531;-621708097241 -50 49214530;1630925128297 -51 49214479;20269121911629 -5\
    1 49214477;2173341447861 -50 49214475;-9711273285087 -51 49214469;-2841722576919 -49 49214\
    468;9285812865957 -50 49214466;10623967644815 -50 49213935;14243482165889 -51 49213743;127\
    35105072821 -50 49213741;4960691472015 -51 49213679;10544545091573 -51 49213677;-448355543\
    40817 -51 49213676;151812453357307 -52 49213675;-6282701678757 -51 49213615;-816075605610\
    5 -50 49213609;-6518875484091 -49 49213607;63957674181561 -52 49213605;1873604026395 -51 4\
    9213583;234776719851 -49 49213577;-191161249377 -48 49213575;14210829452825 -51 49213573;2\
    4750446023665 -52 49213572;122824050339 -49 49213519;2187019390671 -48 49213513;4630178638\
    975 -51 49213512;40544876879233 -51 49213511;-10872363672095 -49 49213509;678683583035 -5\
    1 49213508;10755249776745 -51 49213507;78618977066181 -52 49213506;12352189831077 -52 4613\
    6751;4850332948797 -51 46136749;2947253082645 -51 46136685;12691073205583 -52 46136493;-51\
    471944986149 -52 46136491;-15407732667405 -52 46136490;-1006919448229 -48 46136485;-178598\
    60650649 -51 46136431;-11295038601931 -52 46136429;20910473101 -52 46136427;-2758803350045\
    5 -52 46136426;-8925290985477 -51 46136425;-12110023728441 -51 46136424;3263510141939 -52 \
    46136421;-7071079869337 -52 46136420;-10580712223173 -52 46136419;12202476516017 -52 46136\
    367;5722899014901 -52 46136365;-2021124042661 -48 46136363;-6073014555693 -51 46136362;459\
    93429559551 -52 46136361;4158591825455 -51 46136360;3592169192269 -52 46136359;11682818456\
    17 -52 46136358;9063257264945 -50 46136357;-2497718495175 -52 46136356;-25348889098649 -5\
    2 46136355;-92770774193 -46 46136354;-19368773883173 -52 46136353;6679652166281 -52 461363\
    33;-920382961213 -50 46136331;-296127369479 -47 46136325;-9217322878599 -52 46136323;-5289\
    894588881 -51 46136321;-1571844351153 -49 46135727;-22482705692937 -52 46135725;-600980306\
    121 -48 46135661;12147713750393 -51 46135469;-44588857706657 -51 46135467;-3038290448225 -\
    48 46135466;1630080226501 -49 46135461;-46609311478771 -50 46135407;-163049187996919 -52 4\
    6135405;881706807371 -50 46135403;39699187033517 -51 46135402;-4058785129069 -50 46135401;\
    71799202821677 -52 46135400;36435965382359 -52 46135397;-19068661381045 -51 46135396;-1537\
    7111695933 -52 46135395;37570505423349 -52 46135343;-23251064171909 -52 46135341;431022160\
    04663 -52 46135339;119049030887079 -52 46135338;154937336943441 -52 46135337;-960485617888\
    73 -52 46135336;-13308217911293 -51 46135335;-52811399897439 -52 46135334;51708394482843 -\
    52 46135333;40789821388483 -51 46135332;5284484097057 -49 46135331;4899449292869 -49 46135\
    330;-6704031864997 -50 46135329;26759342390767 -51 46005743;8624399986591 -50 46005679;-96\
    05636104245 -51 46005677;2835416682241 -51 46005615;6652372179197 -51 46005613;-1863245682\
    1465 -52 46005583;-12896475289835 -50 46005581;-52253589353655 -52 46005579;1454228404697 \
    -51 46005578;13019548442001 -52 46005551;12008429899035 -51 46005549;-11548772923759 -52 4\
    6005547;-45188628617507 -52 46005546;-22417759649583 -52 46005545;-40392757130969 -52 4600\
    5519;-21547414665441 -52 46005517;-24033843020769 -51 46005515;48182086900645 -52 46005514\
    \x3b2905460828663 -51 46005513;-14916394659517 -52 46005512;3625019231929 -50 46005455;546\
    7275629139 -50 46005453;-21603783393267 -52 46005451;-37109331534011 -52 46005450;-1148310\
    5274571 -52 46005449;-3618355433439 -50 46005448;-12810079304939 -51 46005446;-91095818342\
    459 -52 46005423;34830103348967 -52 46005421;-8955309029027 -49 46005419;-5075555750959 -5\
    2 46005418;11444366185887 -51 46005417;328740742909 -51 46005416;2537810083247 -49 4600541\
    4;-21862120136975 -52 46005413;-16729270597807 -51 46005391;1069548862889 -49 46005389;883\
    2595157917 -49 46005387;-45923626332447 -52 46005386;-14440404084321 -52 46005385;-6347505\
    5867013 -52 46005384;9036148560249 -51 46005382;21457401156167 -52 46005381;-457916795024\
    1 -52 46005380;-13565632425313 -52 46005359;-2232212204619 -51 46005357;12174301451639 -5\
    1 46005355;-21214925199459 -51 46005354;15184630885927 -51 46005353;-3798010424623 -48 460\
    05352;-6017661901425 -50 46005350;-37439151782463 -52 46005349;-220986523235 -48 46005348;\
    -3694109464657 -52 46005347;9471737035943 -51 46005327;-179670448111 -52 46005325;-3923724\
    550093 -51 46005323;-3185038579297 -51 46005322;-49512012265981 -52 46005321;-115230137617\
    31 -52 46005320;3592169192269 -52 46005318;-97470466357 -51 46005317;230069054917 -48 4600\
    5316;17440995372745 -52 46005315;-2421208604849 -48 46005314;2219666962773 -50 46005295;74\
    75270229987 -52 46005293;-89538720735 -44 46005291;-778788396793 -46 46005290;713137533077\
    5 -51 46005289;12725499151563 -51 46005288;-9545025528993 -52 46005286;36302799176657 -51 \
    46005285;-11180633714933 -51 46005284;1045499440455 -50 46005283;-30302829920215 -51 46005\
    282;-19368773883173 -52 46005281;-31323948503527 -52 46005263;256372129259 -45 46005261;-8\
    9954171142673 -52 46005259;-1482074275211 -52 46005258;-6617429146331 -52 46005257;2598833\
    214993 -51 46005256;1431166927257 -50 46005254;-2540934438499 -52 46005253;26327215703671 \
    -51 46005252;-11212933732839 -50 46005251;-13821729581 -48 46005250;17312448552427 -52 460\
    05249;28400776912755 -51 46004719;-4294186616673 -49 46004655;-55024155134747 -52 46004653\
    \x3b28393635980611 -51 46004591;15475116076787 -52 46004589;83665246577803 -52 46004559;-1\
    22937779623277 -52 46004557;-256851497873611 -52 46004555;3870253071489 -49 46004554;44999\
    187804035 -52 46004527;37334896127863 -52 46004525;-49048316542727 -51 46004523;-112112282\
    088041 -52 46004522;-25018956576571 -51 46004521;-64173572204275 -51 46004495;-54214034101\
    961 -51 46004493;53640653288495 -51 46004491;-119945834039829 -52 46004490;-746469496055 -\
    47 46004489;15871637676251 -51 46004488;129548361529297 -52 46004431;-5713657873255 -50 46\
    004429;43040060955229 -52 46004427;-6947093340501 -51 46004426;19069602608045 -50 46004425\
    \x3b3429251818759 -50 46004424;-13001010853 -44 46004422;39309821481863 -51 46004399;-2264\
    2920421215 -49 46004397;-44500149403755 -52 46004395;86225989577575 -52 46004394;938272368\
    873 -49 46004393;-6416252584677 -48 46004392;43855311274319 -52 46004390;45488222917843 -5\
    2 46004389;52694627544863 -51 46004367;328724325001 -50 46004365;-52346866824069 -52 46004\
    363;224870854672045 -52 46004362;-75837493292721 -52 46004361;-208768720889375 -52 4600436\
    0;71957857702313 -52 46004358;5676604824481 -51 46004357;-30267889255477 -52 46004356;-678\
    17157122967 -52 46004335;58068851427705 -52 46004333;6637181927825 -50 46004331;-720821834\
    18289 -51 46004330;785991662691 -52 46004329;294389687097097 -52 46004328;-1232547975429 -\
    49 46004326;6363396592461 -49 46004325;-49189994248693 -52 46004324;10296228141269 -52 460\
    04323;43126036071419 -52 46004303;-2541249672235 -49 46004301;-5699207213741 -51 46004299;\
    9784234764405 -51 46004298;31093746583513 -52 46004297;21931885777917 -50 46004296;-133082\
    17911293 -51 46004294;47238343865527 -52 46004293;14449143622835 -50 46004292;485944212328\
    99 -51 46004291;45532788352975 -52 46004290;-27576971346879 -51 46004271;-3857436975119 -5\
    2 46004269;68000068688709 -52 46004267;-78849949623381 -51 46004266;18318976316417 -49 460\
    04265;28642088510571 -50 46004264;-6779751518555 -49 46004262;14910909111043 -52 46004261;\
    1333088316255 -50 46004260;2501199339713 -48 46004259;-49048243836839 -52 46004258;-670403\
    1864997 -50 46004257;4567508514609 -51 46003631;3861639671033 -50 46003629;-6115132766959\
    9 -52 46003565;-188075900239447 -52 46003375;-111006479423351 -52 46003373;-2559214360571 \
    -46 46003371;-20111034147067 -50 46003370;-50879112830565 -52 46003365;6413633395439 -49 4\
    6003343;47808275335151 -52 46003341;45139250922947 -51 46003339;-51369197506561 -52 460033\
    38;-51836235958733 -52 46003336;41094394476931 -52 46003333;9574456189927 -50 46003332;-31\
    409474216631 -52 46003311;52409087353265 -51 46003309;13485637334211 -49 46003307;-2988501\
    9328527 -50 46003306;-850169432085 -49 46003305;-66009460842783 -52 46003304;1457176454894\
    9 -51 46003301;-1393083165701 -50 46003300;-26979314576911 -51 46003299;-11743805301271 -5\
    2 46003279;-24902446198927 -52 46003277;-546097671311 -48 46003275;-29565459220133 -52 460\
    03274;-8377675538673 -52 46003273;72834072471329 -52 46003272;-4260615845013 -48 46003269;\
    -5173253965301 -50 46003268;-8687418725009 -52 46003267;-7661530565643 -50 46003266;-98222\
    52686105 -50 46003213;-3191166957733 -49 46003211;78826898080981 -51 46003205;-41884507415\
    969 -51 46003204;10607959928895 -51 46003203;57245473937637 -52 46003202;-185355403680241 \
    -52 46002607;75407359825363 -52 46002605;-15936751041591 -49 46002541;-356539586442969 -5\
    2 46002351;12368943082883 -52 46002349;-281566504277955 -52 46002347;-8406182048517 -51 46\
    002346;-74170104652121 -51 46002341;174947298513921 -52 46002319;29989162430709 -51 460023\
    17;59874134232459 -52 46002315;-49713297326677 -52 46002314;-110147159509811 -52 46002312;\
    5618732607909 -51 46002309;-21634595132387 -50 46002308;-70412029842579 -51 46002287;16422\
    499871023 -51 46002285;-232899036457333 -52 46002283;-41786517397571 -51 46002282;-9100881\
    9135307 -52 46002281;-167030185949643 -52 46002280;-22719090155009 -50 46002277;-521779095\
    22945 -50 46002276;8481020059179 -51 46002275;-14693290298887 -49 46002255;-10624793782040\
    5 -52 46002253;42975197221529 -52 46002251;-17833972289973 -52 46002250;-1407863561105 -5\
    0 46002249;29298862637209 -51 46002248;-15889340462989 -52 46002245;-97965099444139 -52 46\
    002244;-1161623154295 -46 46002243;4070084740509 -51 46002242;10765630233957 -51 46001583;\
    -7227984526521 -50 46001581;463139887069 -48 46001517;-5658625769261 -51 46001327;-3955155\
    42573 -49 46001325;-15283243290443 -52 46001323;10653953029725 -52 46001322;1454228404697 \
    -51 46001317;4197296152531 -50 46001295;2175558663455 -51 46001293;9432513858313 -50 46001\
    291;4490866847951 -49 46001290;10112366822167 -52 46001289;-45188628617507 -52 46001285;-2\
    2417759649583 -52 46001284;17321929725001 -52 46001263;-47902174266255 -52 46001261;142518\
    97345065 -51 46001259;-2144392453581 -51 46001258;3454599295357 -50 46001257;-233909474267\
    29 -52 46001256;48182086900645 -52 46001253;2905460828663 -51 46001252;-14916394659517 -5\
    2 46001251;2613529573521 -50 46001199;11810736865821 -51 46001197;-12187711218851 -52 4600\
    1195;9493462202973 -52 46001194;31573228725811 -52 46001193;-16612689695203 -52 46001192;-\
    5356653687305 -51 46001190;-37109331534011 -52 46001189;-11483105274571 -52 46001188;-3618\
    355433439 -50 46001187;-12810079304939 -51 46001185;-9329278060383 -52 46001167;-539115962\
    365 -48 46001165;410705880419 -52 46001163;-1482074275211 -52 46001157;-6617429146331 -52 \
    46001156;2598833214993 -51 46001155;1431166927257 -50 46001153;-1046792058921 -51 46000559\
    \x3b-16270724720905 -51 46000557;25090800974723 -52 46000493;160647869553627 -52 46000303;\
    -142751578264605 -52 46000301;-5785362353985 -51 46000299;13696554735495 -49 46000298;3870\
    253071489 -49 46000293;19961919810373 -50 46000271;28757804514231 -50 46000269;-1681879746\
    3827 -52 46000267;34031451561831 -50 46000266;-26427374406523 -52 46000265;-11211228208804\
    1 -52 46000261;-25018956576571 -51 46000260;28933164597537 -52 46000239;146855755151373 -5\
    2 46000237;27715219596565 -51 46000235;-216844060580213 -52 46000234;-130211822077915 -52 \
    46000233;2379617118509 -46 46000232;-119945834039829 -52 46000229;-746469496055 -47 460002\
    28;15871637676251 -51 46000227;82426302802099 -52 46000175;-1730502148115 -51 46000173;679\
    37913639275 -52 46000171;-10454924635757 -48 46000170;49415017699169 -51 46000169;50590267\
    121173 -50 46000168;-1426612251001 -52 46000166;-6947093340501 -51 46000165;1906960260804\
    5 -50 46000164;3429251818759 -50 46000163;-13001010853 -44 46000161;614149647373 -52 45940\
    143;26759342390767 -51 45940141;2835416682241 -51 45940077;-44025143998847 -52 45940045;-4\
    534943006535 -52 45940043;-3261526837591 -50 45939983;5599490294917 -52 45939981;-59785380\
    732781 -52 45939979;-80668626301927 -52 45939885;-6575741287843 -49 45939883;-32177611327\
    9 -52 45939882;10965966344935 -52 45939880;-5751408965311 -52 45939877;5707642744651 -52 4\
    5939823;-9642293865147 -52 45939821;28923525337615 -52 45939819;-79823345594699 -52 459398\
    18;-29073609305633 -52 45939817;-37709942816845 -52 45939816;-19245260768235 -52 45939813;\
    3535295497577 -52 45939812;2307434808275 -52 45939811;135619880149 -50 45939759;9471737035\
    943 -51 45939757;-3923724550093 -51 45939755;-33257486978957 -52 45939754;-56754624265045 \
    -52 45939753;-19918077762131 -51 45939752;9039407090205 -50 45939749;-1211276780973 -51 45\
    939748;33211991739141 -52 45939747;-27334165146039 -51 45939746;-2421208604849 -48 4593974\
    5;12767165333567 -52 45939725;-677213634205 -45 45939723;6935141384829 -52 45939717;170200\
    19354585 -52 45939715;27671090056893 -52 45939713;-9842577003159 -51 45939119;284007769127\
    55 -51 45939117;28393635980611 -51 45939053;-70736096012921 -52 45939021;-151422155812623 \
    -52 45939019;-26808206571333 -51 45938959;-4848076403769 -52 45938957;-8790107641955 -50 4\
    5938955;-113251876228355 -52 45938861;-49181051343459 -52 45938859;25266198865215 -52 4593\
    8858;-5789337187113 -50 45938856"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.rows.drop 1250).take 511) =
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice002.rows ++
        EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice003.rows).drop 226).take
        511 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.two 226 511
    (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice002.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice003.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice004.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice014.rows
  exact PrefixCheck000325.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows.drop 2374).take 405) =
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice004.rows ++
        EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice005.rows).drop 326).take
        405 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.two 326 405
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice004.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice005.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice013.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 916
    (certificateNumeral% "119846208990821060515287012719268315574531798596153691440309234154820\
    7264883073457922330641219634479658946624039930068297546922582730242114156116107546203821\
    1655552421393007774540358038178720023863078256900072379608026312720296988629427428977635\
    3137955088535647810351745021101190944842263568018504759291947650")
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.rows.drop 1250).take 511)
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows.drop 2374).take 405) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice005
end

section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice006



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "32447581105835 -52 45938853;-61425231\
    700361 -52 45938799;41223056125367 -52 45938797;-2948938001525 -49 45938795;5014927222963 \
    -51 45938794;-61535766632493 -52 45938793;10442434902323 -51 45938792;25824417006291 -52 4\
    5938789;-11052671486603 -52 45938788;-4594549418275 -52 45938787;-65932386767789 -52 45938\
    735;43126036071419 -52 45938733;-5699207213741 -51 45938731;-5755794394825 -49 45938730;26\
    234919501769 -51 45938729;14744605063273 -51 45938728;10440858493727 -52 45938725;52353882\
    38463 -50 45938724;13884972787573 -50 45938723;-88243838179791 -52 45938722;4553278835297\
    5 -52 45938721;4567508514609 -51 45936047;3861639671033 -50 45936045;-61151327669599 -52 4\
    5935981;-23247414625787 -51 45935951;-153830361469 -47 45935949;-9659010794699 -51 4593594\
    7;18715982518289 -51 45935919;6509910961867 -50 45935917;17201550679485 -51 45935915;-2958\
    3041875175 -51 45935887;-3218728208731 -52 45935885;16730692800061 -52 45935883;-106083907\
    856343 -52 45935791;-141581070987873 -52 45935789;-72235848743573 -51 45935787;-2011103414\
    7067 -50 45935786;-22081927282421 -51 45935785;-80378186963445 -52 45935784;-5087911283056\
    5 -52 45935781;108036902915261 -52 45935759;27756609533719 -52 45935757;91154405873627 -5\
    2 45935755;-39161890350663 -52 45935754;-67395534750953 -52 45935753;-850169432085 -49 459\
    35752;14571764548949 -51 45935749;-26979314576911 -51 45935748;21768631487683 -52 45935727\
    \x3b6938551063467 -51 45935725;13968850121731 -50 45935723;-7205342941719 -52 45935722;-51\
    836235958733 -52 45935721;693036954085 -51 45935720;41094394476931 -52 45935717;-139308316\
    5701 -50 45935716;9574456189927 -50 45935715;-24902446198927 -52 45935663;-11743805301271 \
    -52 45935661;-546097671311 -48 45935659;-29565459220133 -52 45935658;72834072471329 -52 45\
    935657;-8377675538673 -52 45935656;-4260615845013 -48 45935653;-8687418725009 -52 45935652\
    \x3b-5173253965301 -50 45935651;-7661530565643 -50 45935649;-139492646125 -46 45935631;-75\
    90370348105 -50 45935629;-3191166957733 -49 45935627;78826898080981 -51 45935621;106079599\
    28895 -51 45935620;-41884507415969 -51 45935619;57245473937637 -52 45935617;-1853554036802\
    41 -52 45935023;75407359825363 -52 45935021;-15936751041591 -49 45934957;-129458433230253 \
    -51 45934927;69024530647127 -51 45934925;-159738263552141 -52 45934923;232001513552455 -5\
    2 45934895;79785946232025 -51 45934893;85818825089145 -51 45934891;-29221576852367 -52 459\
    34863;12511305320013 -52 45934861;-202467326397455 -52 45934859;-125680118211371 -52 45934\
    767;-97622719982463 -52 45934765;-60914120362907 -51 45934763;-8406182048517 -51 45934762;\
    56267640741311 -51 45934761;-52052831822531 -52 45934760;-74170104652121 -51 45934757;2033\
    3694422033 -52 45934735;-111602482832791 -52 45934733;-15215855029939 -51 45934731;-315202\
    02972611 -52 45934730;-5704224437935 -48 45934729;-91008819135307 -52 45934728;-2271909015\
    5009 -50 45934725;8481020059179 -51 45934724;-12449195950329 -49 45934703;-28527107519267 \
    -51 45934701;-111763515945831 -52 45934699;-162248578809299 -52 45934698;-110147159509811 \
    -52 45934697;-75762594942683 -52 45934696;5618732607909 -51 45934693;-52177909522945 -50 4\
    5934692;-21634595132387 -50 45934691;-106247937820405 -52 45934639;-14693290298887 -49 459\
    34637;42975197221529 -52 45934635;-17833972289973 -52 45934634;29298862637209 -51 45934633\
    \x3b-1407863561105 -50 45934632;-15889340462989 -52 45934629;-1161623154295 -46 45934628;-\
    97965099444139 -52 45934627;4070084740509 -51 45934625;36170919397319 -52 45612527;1085004\
    2278173 -52 45612463;4894429306791 -49 45612461;-29753358191997 -52 45612399;8124943608405\
    1 -52 45612397;28240294316797 -52 45612367;26519448713429 -52 45612365;-2835607069825 -50 \
    45612363;46238960253325 -52 45612303;19203867791539 -51 45612301;-7051528093733 -49 456122\
    99;11578145809513 -51 45612271;10097983804773 -50 45612269;-48653435937601 -52 45612267;99\
    6010503881 -49 45612239;-992688533907 -52 45612237;8686629031473 -52 45612235;620577447281\
    43 -52 45612207;1375823307859 -48 45612205;-4850957522425 -51 45612203;45073603170827 -52 \
    45612202;-18014715042557 -52 45612200;24551349193139 -52 45612199;-28871174521777 -52 4561\
    2198;4666469987959 -52 45612197;9959310626393 -52 45612175;22595767661189 -51 45612173;-41\
    88903401519 -52 45612171;-3714087151377 -52 45612170;-9186867887745 -52 45612168;316524776\
    4659 -50 45612167;-5513178709285 -49 45612166;-6239311635567 -49 45612165;2746011489077 -5\
    2 45612164;48724851151923 -52 45612143;-5883557644907 -49 45612141;-8514914344559 -49 4561\
    2139;-12425167823415 -52 45612138;23690062619685 -52 45612136;46465600568097 -52 45612135;\
    -57779448450413 -52 45612134;-3508438685497 -50 45612133;285492464623 -48 45612132;1007509\
    9491177 -50 45612131;29229831456651 -52 45612111;-24012937507863 -50 45612109;-98294954587\
    37 -52 45612107;13250628026237 -51 45612106;31481996056377 -51 45612104;50231429612639 -5\
    2 45612103;1473003385237 -52 45612102;9282824273523 -51 45612101;-94129176411 -45 45612100\
    \x3b3335077345687 -51 45612099;356173876041 -47 45612098;5285886036907 -52 45612079;119882\
    20543361 -52 45612077;1163892884125 -47 45612075;-3292268737257 -50 45612074;-472028550416\
    99 -52 45612072;2052601344889 -50 45612071;-1048048086325 -51 45612070;-34609835626005 -5\
    1 45612069;556679023805 -46 45612068;36232543055129 -52 45612067;-20700805834321 -51 45612\
    066;-67581921565493 -52 45612065;25424045221757 -51 45612047;-7898185395355 -51 45612045;-\
    16710079058977 -50 45612043;4631153141371 -49 45612037;5129851026153 -51 45612036;56815707\
    58409 -50 45612035;7189546943483 -52 45612034;-63626452691999 -52 45612033;11003980892069 \
    -51 45611503;-534329945477 -52 45611439;3424403797655 -51 45611437;-2263430546613 -51 4561\
    1375;13171850709191 -52 45611373;55192541578665 -52 45611343;24810239962559 -52 45611341;1\
    12230110480821 -52 45611339;27328480539813 -50 45611279;-5196956252809 -51 45611277;-27839\
    478509379 -52 45611275;-10966431531275 -51 45611247;-4233200245709 -48 45611245;-595761989\
    77547 -52 45611243;-90276578709 -51 45611215;52994467971929 -52 45611213;74697362975715 -5\
    2 45611211;40379121113577 -52 45611183;1627717179757 -50 45611181;179645894611 -46 4561117\
    9;-77579889501209 -52 45611178;-8425818104199 -51 45611176;-32016161170197 -52 45611175;-1\
    5050094812915 -52 45611174;5251818475781 -52 45611173;57123585072765 -52 45611151;58025852\
    99881 -48 45611149;64547839152969 -51 45611147;32810487175479 -52 45611146;31549773603753 \
    -51 45611144;-16460946429961 -52 45611143;42009009431299 -52 45611142;32059695815813 -51 4\
    5611141;14796705078155 -51 45611140;76934799088947 -52 45611119;4254266924381 -50 45611117\
    \x3b-51930980776549 -52 45611115;30675505047539 -52 45611114;-23383204427381 -52 45611112;\
    62830137636795 -52 45611111;-1438334005537 -50 45611110;-37028578327127 -51 45611109;-1654\
    706493177 -50 45611108;17952826748501 -52 45611107;44188291012459 -52 45611087;12180846498\
    7 -45 45611085;-10389751946413 -50 45611083;30672520389509 -52 45611082;-68829096067427 -5\
    2 45611080;10607423315293 -50 45611079;12849581261403 -52 45611078;18500809798337 -51 4561\
    1077;-30396184172393 -51 45611076;67219608942499 -52 45611075;23729692312901 -51 45611074;\
    -2970021529933 -51 45611055;-69231915008989 -52 45611053;22105011580995 -52 45611051;-3039\
    223856229 -50 45611050;-75064340263813 -52 45611048;471070566119 -49 45611047;50584154921 \
    -48 45611046;-42791389732305 -52 45611045;41551283364497 -52 45611044;-102794255580351 -5\
    2 45611043;-120458953183 -49 45611042;-26585403290089 -51 45611041;-1248054611051 -50 4561\
    0479;-33297413458577 -52 45610415;-21537449365285 -52 45610351;871403653461 -52 45610319;-\
    92327687697075 -52 45610317;-5357807507363 -50 45610315;-35707178721625 -52 45610255;-1791\
    704471781 -52 45610253;-52823378968307 -52 45610251;335160258733 -51 45610223;-33534349955\
    281 -52 45610221;54976776873245 -52 45610219;3507103683017 -49 45610159;29002708077069 -5\
    2 45610157;9760690931015 -52 45610155;-7367596314353 -52 45610154;11467526022459 -52 45610\
    152;-6580567667003 -52 45610151;-1168827909879 -51 45610149;19156708170899 -52 45610127;-1\
    0812806128181 -51 45610125;-2201152669891 -49 45610123;2467773108169 -50 45610122;-1571361\
    8948509 -52 45610120;14599157884477 -52 45610119;47933634006799 -52 45610117;2817162326682\
    1 -52 45610116;3066150745621 -51 45610095;55384176690435 -52 45610093;40382445140831 -51 4\
    5610091;43421729036099 -52 45610090;35063249052303 -52 45610088;-940810278619 -47 45610087\
    \x3b37419954735771 -52 45610085;-5168592950531 -51 45610084;-679062294217 -50 45610083;-76\
    40106609637 -51 45610063;-3185898031227 -52 45610061;-26057656526811 -51 45610059;41937852\
    638445 -52 45610058;-1318088363605 -49 45610056;25076246169861 -52 45610055;-4404029104039\
    5 -51 45610053;-12271386640037 -51 45610052;3867588849687 -49 45610051;-1911108311361 -48 \
    45610050;4705296902313 -52 45609999;-2007168827817 -50 45609997;1138524027769 -52 45609995\
    \x3b13069353274163 -51 45609989;-3211273599377 -51 45609988;310991555873 -50 45609987;-137\
    72438395511 -52 45609986;625206203725 -47 45609455;47955217973521 -52 45609391;-1615640003\
    0061 -52 45609327;30016829748879 -52 45609295;19054543561121 -52 45609293;-5521456600213 -\
    52 45609291;21535956115493 -52 45609231;31831589447813 -50 45609229;91220551852371 -52 456\
    09227;-37700115540069 -51 45609199;-74072757759967 -52 45609197;-48892379710639 -52 456091\
    95;-1773290439387 -50 45609135;-27083323582731 -52 45609133;-997611763509 -50 45609131;-15\
    797099609683 -52 45609130;66660825696799 -50 45609128;-227126975986217 -52 45609127;-49625\
    35014855 -51 45609125;24283578620405 -52 45609103;-56964357475951 -52 45609101;-2013926281\
    5787 -51 45609099;-829450218175 -52 45609098;-19521935263793 -50 45609096;11277316777607 -\
    52 45609095;6607502176051 -50 45609093;26066052387843 -51 45609092;-33184618536409 -51 456\
    09071;16498608949031 -52 45609069;12353647646467 -51 45609067;-10420314584653 -51 45609066\
    \x3b48745995779723 -52 45609064;-4951511656373 -52 45609063;101240466397943 -52 45609061;-\
    5311780152919 -49 45609060;1007192120223 -52 45609059;-62274008399767 -52 45609039;-108653\
    4082595 -52 45609037;-9524319829323 -51 45609035;11343433091949 -52 45609034;-567776591143\
    45 -52 45609032;67532191838375 -52 45609031;101039306093377 -52 45609029;-13301302037683 -\
    49 45609028;6709520704519 -52 45609027;-4737440255689 -50 45609026;56980673509917 -52 4560\
    8367;19140886110087 -52 45608365;61970742680119 -52 45608301;33466087670659 -52 45608271;-\
    17594634681991 -52 45608269;6582945564005 -51 45608267;25556309322743 -50 45608207;-353484\
    9118799 -51 45608205;-915537840573 -51 45608203;68159713345397 -52 45608143;-146382146453\
    5 -48 45608141;-4398026678295 -49 45608139;-8104298272421 -51 45608111;-82198178929213 -5\
    2 45608109;146410316036451 -52 45608107;55262283306723 -52 45608106;5133537843993 -48 4560\
    8104;-37567177289795 -51 45608102;132366950248561 -52 45608101;20038325041425 -52 45608079\
    \x3b-6222420158325 -51 45608077;-4328237250947 -50 45608075;1265078160741 -49 45608074;743\
    8822686723 -52 45608072;19788097191979 -51 45608070;75538989908719 -52 45608069;-420320645\
    47349 -52 45608068;-83836447222347 -52 45608047;-3686967115585 -50 45608045;-3805051155066\
    5 -51 45608043;3770629928629 -50 45608042;-33873239615881 -52 45608040;-3110332449089 -49 \
    45608038;-63905902502485 -52 45608037;-33465065462419 -52 45608036;-9505783234277 -50 4560\
    8035;22316109092065 -51 45607983;62021328348765 -52 45607981;-7757241073993 -49 45607979;1\
    6950481648525 -52 45607978;-8589059568985 -52 45607976;-29065283849017 -51 45607974;-99985\
    566419401 -52 45607973;5353107379141 -51 45607972;33479760306139 -52 45607971;-46169547206\
    13 -48 45607969;-125945713660163 -52 45607951;-48515714514941 -52 45607949;-3627420888329 \
    -48 45607947;-51254933980337 -52 45607941;16954812417607 -52 45607940;17812669394961 -50 4\
    5607939;7497371451477 -50 45607937;67911990327489 -51 45607343;-1450295003455 -48 45607341\
    \x3b114919428896847 -52 45607277;84671976356677 -51 45607247;-46891407053579 -51 45607245;\
    55409360455827 -51 45607243;123661338535121 -52 45607183;-735668919067 -49 45607181;208714\
    742336901 -52 45607179;949683381271 -49 45607119;-1733647841569 -51 45607117;-525760484657\
    91 -51 45607115;4913601089341 -47 45607087;78292224354437 -51 45607085;11039759434041 -49 \
    45607083;19398707836909 -49 45607082;-19866883129349 -50 45607080;-199824487828757 -52 456\
    07078;134791960663697 -52 45607077;-9493795557007 -50 45607055;3533043165015 -52 45607053;\
    -151827004687 -48 45607051;60145405178909 -51 45607050;150006629703731 -52 45607048;129713\
    15124187 -52 45607046;115642703144451 -52 45607045;-1218926715487 -52 45607044;10347682679\
    491 -48 45607023;50897635894267 -51 45607021;4611014853745 -49 45607019;57234661882985 -5\
    0 45607018;21553809227865 -50 45607016;59262002017203 -51 45607014;104793360251485 -52 456\
    07013;137743009627691 -52 45607012;1969273933947 -48 45607011;49045563430665 -52 45606959;\
    76993072617885 -52 45606957;35334748320411 -52 45606955;2960937235705 -52 45606954;9222848\
    7625265 -52 45606952;-155108694631953 -52 45606950;5693197179837 -52 45606949;-29861036908\
    329 -52 45606948;-12278421309131 -51 45606947;38940498641397 -52 45606945;36170919397319 -\
    52 45546991;765286826769 -51 45546927;31290781202077 -52 45546925;-29753358191997 -52 4554\
    6863;-2348366530889 -52 45546861;27713726698569 -52 45546831;-5565884566671 -50 45546829;-\
    32221147517837 -52 45546827;-34185604812351 -51 45546767;10823905082647 -51 45546765;-6991\
    595230111 -50 45546763;11578145809513 -51 45546735;10097983804773 -50 45546733;-4865343593\
    7601 -52 45546731;2269783814823 -48 45546671;-6672361389585 -51 45546669;14725638510905 -5\
    1 45546667;7153262215021 -50 45546666;-16468234353313 -51 45546664;24551349193139 -52 4554\
    6663;25150023907817 -52 45546661;-10975492552183 -52 45546639;136798637593 -45 45546637;-3\
    2178057449897 -52 45546635;44507333337409 -52 45546634;1099215399433 -51 45546632;31652477\
    64659 -50 45546631;-27484889376663 -51 45546629;-7472090287771 -50 45546628;9764290446351 \
    -52 45546607;1554707669951 -49 45546605;13558172766051 -50 45546603;-3271579642781 -50 455\
    46602;-115786201849 -48 45546600;46465600568097 -52 45546599;62117479008975 -52 45546597;-\
    17517531657721 -52 45546596;-9902975868527 -52 45546595;29229831456651 -52 45546575;-19860\
    804298591 -51 45546573;-9829495458737 -52 45546571;-59296067578443 -52 45546570;1646566040\
    2501 -51 45546568;50231429612639 -52 45546567;366379842349 -47 45546565;-15408291231757 -5\
    2 45546564;-723017760087 -46 45546563;356173876041 -47 45546562;-23369832038639 -52 455465\
    43;-13811631560797 -51 45546541;9555769008107 -51 45546539;-3018356015921 -50 45546538"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.rows.drop 1761).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice003.rows ++
        EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice004.rows).drop 225).take
        512 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.two 225 512 (PrefixCheck000325.add
    (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice003.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice004.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice005.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice014.rows
  exact PrefixCheck000325.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows.drop 2779).take 431) =
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice005.rows ++
        EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice006.rows).drop 219).take
        431 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.two 219 431 (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice005.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice006.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice013.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 943
    (certificateNumeral% "119495075620246120714212213830691352981210826239357868152460737102886\
    1531642136671877979637581587144464330303489892381887123009097140563089364447483926895727\
    1784174479683745811031285205339431805762665813102430948417897534770487912919468041138726\
    0496928859920459882064645065897927901416823479844350214246410922")
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.rows.drop 1761).take 512)
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows.drop 2779).take 431) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice006
end

section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice007



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-71718401411541 -52 45546536;20526013\
    44889 -50 45546535;-26946928928053 -51 45546533;12154389975381 -52 45546532;3222980308159 \
    -52 45546531;4503379726035 -52 45546530;-35767149749573 -52 45546529;10997301461745 -51 45\
    546511;4402753748261 -52 45546509;-31125313466515 -52 45546507;-2593153619619 -52 45546501\
    \x3b-25692693740361 -52 45546500;-773538249545 -51 45546499;6946830571135 -51 45546498;-34\
    538218630347 -52 45546497;11003980892069 -51 45545967;-1981009720103 -52 45545903;-4558003\
    913005 -49 45545901;-2263430546613 -51 45545839;-2596929211021 -52 45545837;817205859379 -\
    52 45545807;5615465002431 -50 45545805;744893582721 -48 45545803;1862280949855 -51 4554574\
    3;79042606668041 -52 45545741;58574226381893 -52 45545739;-10966431531275 -51 45545711;-42\
    33200245709 -48 45545709;-59576198977547 -52 45545707;-41474159411739 -52 45545647;3920706\
    432797 -51 45545645;51143243635705 -51 45545643;-54248873064161 -52 45545642;68310658457 -\
    45 45545640;-32016161170197 -52 45545639;2796533452349 -49 45545637;-18910519963115 -52 45\
    545615;-55707966827393 -52 45545613;23825948064961 -51 45545611;32584159948627 -52 4554561\
    0;20337314484481 -52 45545608;-16460946429961 -52 45545607;2236547748971 -47 45545605;2425\
    7398142405 -52 45545604;-1686684801095 -48 45545583;-7605343367197 -51 45545581;-174937961\
    07935 -51 45545579;16646232304139 -51 45545578;9634326917487 -50 45545576;62830137636795 -\
    52 45545575;-44705838825393 -52 45545573;-1332281002593 -48 45545572;-12829323404061 -52 4\
    5545571;44188291012459 -52 45545551;83888100963597 -52 45545549;-10389751946413 -50 455455\
    47;21508316826665 -52 45545546;-26759498107179 -52 45545544;10607423315293 -50 45545543;15\
    992230803211 -52 45545541;-60369999090265 -52 45545540;116082702713103 -52 45545539;237296\
    92312901 -51 45545538;-1678966042753 -49 45545519;49798509275763 -52 45545517;541521573566\
    25 -52 45545515;8147636759725 -52 45545514;-11120701114021 -51 45545512;471070566119 -49 4\
    5545511;7285796277257 -50 45545509;19547018246375 -51 45545508;2608135851625 -51 45545507;\
    -22262177583231 -52 45545506;56990098209171 -52 45545505;-1248054611051 -50 45544943;-3329\
    7413458577 -52 45544879;-21537449365285 -52 45544815;871403653461 -52 45544783;-9232768769\
    7075 -52 45544781;-5357807507363 -50 45544779;-35707178721625 -52 45544719;-1791704471781 \
    -52 45544717;-52823378968307 -52 45544715;335160258733 -51 45544687;-33534349955281 -52 45\
    544685;54976776873245 -52 45544683;3507103683017 -49 45544623;29002708077069 -52 45544621;\
    9760690931015 -52 45544619;-7367596314353 -52 45544618;11467526022459 -52 45544616;-658056\
    7667003 -52 45544615;-1168827909879 -51 45544613;19156708170899 -52 45544591;-108128061281\
    81 -51 45544589;-2201152669891 -49 45544587;2467773108169 -50 45544586;-15713618948509 -5\
    2 45544584;14599157884477 -52 45544583;47933634006799 -52 45544581;28171623266821 -52 4554\
    4580;3066150745621 -51 45544559;55384176690435 -52 45544557;40382445140831 -51 45544555;43\
    421729036099 -52 45544554;35063249052303 -52 45544552;-940810278619 -47 45544551;374199547\
    35771 -52 45544549;-5168592950531 -51 45544548;-679062294217 -50 45544547;-7640106609637 -\
    51 45544527;-3185898031227 -52 45544525;-26057656526811 -51 45544523;41937852638445 -52 45\
    544522;-1318088363605 -49 45544520;25076246169861 -52 45544519;-44040291040395 -51 4554451\
    7;-12271386640037 -51 45544516;3867588849687 -49 45544515;-1911108311361 -48 45544514;4705\
    296902313 -52 45544463;-2007168827817 -50 45544461;1138524027769 -52 45544459;130693532741\
    63 -51 45544453;-3211273599377 -51 45544452;310991555873 -50 45544451;-13772438395511 -52 \
    45544450;625206203725 -47 45543919;47955217973521 -52 45543855;-16156400030061 -52 4554379\
    1;30016829748879 -52 45543759;19054543561121 -52 45543757;-5521456600213 -52 45543755;2153\
    5956115493 -52 45543695;31831589447813 -50 45543693;91220551852371 -52 45543691;-377001155\
    40069 -51 45543663;-74072757759967 -52 45543661;-48892379710639 -52 45543659;-177329043938\
    7 -50 45543599;-27083323582731 -52 45543597;-997611763509 -50 45543595;-15797099609683 -5\
    2 45543594;66660825696799 -50 45543592;-227126975986217 -52 45543591;-4962535014855 -51 45\
    543589;24283578620405 -52 45543567;-56964357475951 -52 45543565;-20139262815787 -51 455435\
    63;-829450218175 -52 45543562;-19521935263793 -50 45543560;11277316777607 -52 45543559;660\
    7502176051 -50 45543557;26066052387843 -51 45543556;-33184618536409 -51 45543535;164986089\
    49031 -52 45543533;12353647646467 -51 45543531;-10420314584653 -51 45543530;4874599577972\
    3 -52 45543528;-4951511656373 -52 45543527;101240466397943 -52 45543525;-5311780152919 -4\
    9 45543524;1007192120223 -52 45543523;-62274008399767 -52 45543503;-1086534082595 -52 4554\
    3501;-9524319829323 -51 45543499;11343433091949 -52 45543498;-56777659114345 -52 45543496;\
    67532191838375 -52 45543495;101039306093377 -52 45543493;-13301302037683 -49 45543492;6709\
    520704519 -52 45543491;-4737440255689 -50 45543490;-44836560648137 -52 45542831;-625150991\
    89 -48 45542829;-25236936409705 -52 45542765;15364264752161 -51 45542735;2900414856497 -5\
    2 45542733;-7323180965655 -51 45542731;16500209948579 -52 45542671;35935298270675 -52 4554\
    2669;22017727846479 -52 45542667;9740866490715 -52 45542575;-56739883383251 -52 45542573;8\
    46451791875 -48 45542571;16027877957557 -52 45542570;-27777199505351 -52 45542568;56375073\
    55981 -50 45542565;6729550146691 -50 45542543;10706970792687 -50 45542541;3376166265339 -5\
    1 45542539;-4284028238577 -49 45542538;-10930877462891 -52 45542536;9416159911775 -50 4554\
    2533;-12507747302903 -52 45542532;-57579126391819 -52 45542511;48662930785939 -51 45542509\
    \x3b-17035547690873 -52 45542507;1283615510561 -51 45542506;23642960187261 -52 45542504;-9\
    305917082621 -49 45542501;-58386758240161 -51 45542500;52894449238407 -52 45542499;1574112\
    7464303 -52 45542447;26596665836879 -51 45542445;10060015122441 -51 45542443;-461347952364\
    1 -51 45542442;-5033144256603 -52 45542440;-45278036022549 -52 45542437;-1950630852713 -5\
    0 45542436;78719435027265 -52 45542435;5949066460343 -51 45542433;-4758888550225 -50 45542\
    415;-11772796115091 -51 45542413;-621100848637 -46 45542411;33072084384431 -52 45542405;40\
    407595104291 -52 45542404;-1613994818467 -50 45542403;34625793386105 -52 45542401;-3350523\
    498981 -50 45541807;-60561941311787 -52 45541805;21015635397493 -52 45541741;-407571420254\
    5 -51 45541711;37040011969219 -51 45541709;-8321074491513 -52 45541707;38093316618503 -51 \
    45541647;31054772237707 -52 45541645;32741225108519 -52 45541643;17037103222439 -52 455415\
    51;-2573808822315 -49 45541549;1239950305173 -52 45541547;-42038178776957 -52 45541546;254\
    35259340445 -52 45541544;740162232359 -49 45541541;-7740014141477 -50 45541519;62656026960\
    033 -52 45541517;803383231979 -47 45541515;46731614770669 -52 45541514;-22318041736485 -5\
    1 45541512;-49475908191719 -52 45541509;-13720556419027 -50 45541508;72111738972879 -52 45\
    541487;-8155621428073 -51 45541485;53684566655355 -52 45541483;24047447669917 -50 45541482\
    \x3b17012830973827 -52 45541480;2748655817131 -52 45541477;-36869130176035 -52 45541476;-1\
    2949527685453 -51 45541475;30409025113347 -52 45541423;-16689331166589 -51 45541421;-19392\
    854183999 -52 45541419;11899767955289 -50 45541418;-68855977591063 -52 45541416;5516161579\
    215 -52 45541413;37843119738707 -52 45541412;106775589492715 -52 45541411;-12471110120721 \
    -52 45541409;-2662343588227 -51 45481455;20123594760925 -51 45481295;1039556949695 -48 454\
    81293;4894429306791 -49 45481290;125613406302993 -52 45481231;-922899263599 -52 45481229;-\
    3137708099829 -51 45481227;81249436084051 -52 45481226;996010503881 -49 45481167;-99268853\
    3907 -52 45481162;8686629031473 -52 45481160;97990557773931 -52 45481103;60190872232399 -5\
    2 45481101;-312656176283 -50 45481099;77152819324145 -52 45481098;-705117724743 -47 454810\
    96;-72976604196057 -52 45481094;-1882190614775 -48 45481093;26602496691811 -52 45481092;-9\
    391898653835 -52 45481039;-50440395648385 -51 45481037;27328912391281 -52 45481035;-219245\
    79350185 -51 45481034;-2651303419101 -49 45481032;-7038305633147 -49 45481030;53506888277\
    7 -47 45481029;28326749388823 -52 45481028;558832374543 -49 45481027;21092350418451 -52 45\
    481026;237242989167 -45 45480975;-36893177385647 -52 45480973;-38257723275311 -52 45480971\
    \x3b11988220543361 -52 45480970;1163892884125 -47 45480968;-1048048086325 -51 45480966;857\
    88259034195 -52 45480965;-28011147294715 -52 45480964;-487284285783 -46 45480963;940444319\
    6245 -51 45480962;-9494664485813 -50 45480961;-67581921565493 -52 45480960;39259825091669 \
    -52 45479407;129963743690091 -52 45479343;218714206620847 -52 45479279;32709211219493 -52 \
    45479247;5828091857337 -52 45479245;42789534099505 -51 45479243;3424403797655 -51 45479242\
    \x3b20939972448013 -51 45479183;53980010457843 -50 45479181;121057793211883 -52 45479179;1\
    3171850709191 -52 45479178;-90276578709 -51 45479119;52994467971929 -52 45479114;746973629\
    75715 -52 45479112;121734421950027 -52 45479087;25346187605335 -51 45479085;3020918776220\
    5 -50 45479083;77819749267473 -51 45479082;195880147958207 -52 45479080;42009009431299 -5\
    2 45479078;28052840092781 -52 45479077;53555175829211 -51 45479055;-16169443464261 -51 454\
    79053;8579110762247 -51 45479051;82883977550961 -52 45479050;-60613498278339 -52 45479048;\
    -15050094812915 -52 45479046;164393898837905 -52 45479045;-16881464054775 -52 45479044;125\
    30854379121 -52 45479023;-2271968538541 -49 45479021;-55491309891021 -51 45479019;41198174\
    34443 -51 45479018;-18352045295633 -52 45479016;12849581261403 -52 45479014;-6705032944553\
    1 -51 45479013;87421593200409 -52 45479012;-2394889041021 -52 45479011;74007299463289 -52 \
    45478991;-16202381126837 -52 45478989;-6746682171259 -49 45478987;-14672129736287 -52 4547\
    8986;-32656699687049 -51 45478984;-1438334005537 -50 45478982;43933153126453 -52 45478981;\
    -73842817142893 -52 45478980;34195551738455 -52 45478979;-7014130926817 -52 45478978;-4409\
    4389003615 -52 45478927;2307394643517 -52 45478925;-61347812017551 -51 45478923;-692319150\
    08989 -52 45478922;22105011580995 -52 45478920;50584154921 -48 45478918;-38710419726803 -5\
    2 45478917;-96649657663651 -52 45478916;-19030807878483 -52 45478915;-42538757968301 -51 4\
    5478914;-26585403290089 -51 45478912;-5309020813233 -51 45478383;145720949416075 -52 45478\
    223;-16587385434749 -52 45478221;152953495276155 -52 45478159;96032965074389 -51 45478157;\
    52378939008803 -50 45478155;11383822576309 -52 45478031;-67247480100993 -52 45478029;56984\
    4059400971 -52 45478027;50326254906555 -51 45478026;-1321282395013 -50 45478024;-504116876\
    59399 -52 45478021;287362361129451 -52 45478020;-150248750243091 -52 45477967;-39152892327\
    567 -51 45477965;12570846825447 -51 45477963;-14039576129927 -49 45477962;-10207747833048\
    7 -51 45477960;-56892890249489 -51 45477957;-1921547788129 -52 45477956;5268557755355 -51 \
    45477955;6555093450645 -51 45477954;33466087670659 -52 45473199;25556309322743 -50 4547313\
    5;56980673509917 -52 45473103;-17594634681991 -52 45473101;-3534849118799 -51 45473099;191\
    40886110087 -52 45473098;6582945564005 -51 45473037;-915537840573 -51 45473035;61970742680\
    119 -52 45473034;68159713345397 -52 45472975;-1463821464535 -48 45472970;-4398026678295 -4\
    9 45472968;20038325041425 -52 45472943;1265078160741 -49 45472941;7438822686723 -52 454729\
    39;-6222420158325 -51 45472938;-4328237250947 -50 45472936;19788097191979 -51 45472934;-42\
    032064547349 -52 45472933;-8104298272421 -51 45472911;55262283306723 -52 45472909;51335378\
    43993 -48 45472907;-82198178929213 -52 45472906;146410316036451 -52 45472904;-375671772897\
    95 -51 45472902;75538989908719 -52 45472901;132366950248561 -52 45472900;-83836447222347 -\
    52 45472847;3770629928629 -50 45472845;-33873239615881 -52 45472843;-3686967115585 -50 454\
    72842;-38050511550665 -51 45472840;-3110332449089 -49 45472838;-33465065462419 -52 4547283\
    7;-63905902502485 -52 45472836;-9505783234277 -50 45472834;-125945713660163 -52 45472815;-\
    48515714514941 -52 45472810;-3627420888329 -48 45472808;16954812417607 -52 45472805;-51254\
    933980337 -52 45472804;17812669394961 -50 45472802;22316109092065 -51 45472783;16950481648\
    525 -52 45472781;-8589059568985 -52 45472779;62021328348765 -52 45472778;-7757241073993 -4\
    9 45472776;-29065283849017 -51 45472774;5353107379141 -51 45472773;-99985566419401 -52 454\
    72772;33479760306139 -52 45472770;7497371451477 -50 45472769;-4616954720613 -48 45472768;8\
    4671976356677 -51 45471151;123661338535121 -52 45471085;-65878998167593 -51 45470895;64028\
    697753199 -50 45470893;144121278351195 -52 45470891;3533043165015 -52 45470890;-2442364677\
    0767 -52 45470885;134026977885283 -51 45470863;19398707836909 -49 45470861;12924720981950\
    5 -52 45470859;77077608316941 -51 45470858;11039759434041 -49 45470856;115281066020649 -5\
    1 45470853;134791960663697 -52 45470852;10347682679491 -48 45470799;59134028645527 -50 454\
    70797;21553809227865 -50 45470795;114766586912721 -52 45470794;-162936368998797 -52 454707\
    92;59262002017203 -51 45470790;134275713944553 -52 45470789;-358736680097 -52 45470788;196\
    9273933947 -48 45470786;26003250333185 -51 45470733;92228487625265 -52 45470731;1178300892\
    7389 -50 45470725;5128493187531 -49 45470724;-179665537250215 -52 45470722;38940498641397 \
    -52 45470720;-2662343588227 -51 45415919;30401153278987 -52 45415759;-32150075784993 -52 4\
    5415757;31290781202077 -52 45415754;5501618212483 -51 45415695;-2410096494995 -48 45415693\
    \x3b11085213814881 -51 45415691;-2348366530889 -52 45415690;12828637726095 -50 45415567;80\
    24504105591 -51 45415565;-44161532417579 -52 45415563;90016344108017 -52 45415562;27974723\
    561495 -52 45415560;-17585167752595 -51 45415557;3612919492877 -50 45415556;-4835245935940\
    7 -52 45415503;-45211800610209 -52 45415501;446567635503 -50 45415499;-70140359812423 -52 \
    45415498;17777226790029 -50 45415496;-11804700434703 -52 45415493;101118226488637 -52 4541\
    5492;-24236316170299 -51 45415491;-56857467607 -43 45415490;-13571051491097 -51 45415439;-\
    3899600490333 -50 45415437;-1691141679735 -48 45415435;-13811631560797 -51 45415434;955576\
    9008107 -51 45415432;22672812735469 -52 45415429;-24318864845739 -51 45415428;-95545624281\
    61 -52 45415427;-7496562155693 -52 45415426;-69456436575 -45 45415425;-35767149749573 -52 \
    45415424;39259825091669 -52 45413871;75588407970805 -52 45413807;113124846361305 -52 45413\
    743;31262531444867 -52 45413711;1739855952251 -51 45413709;175015587372669 -52 45413707;-4\
    558003913005 -49 45413706;20939972448013 -51 45413647;115608228674087 -52 45413645;2074714\
    98103155 -52 45413643;-2596929211021 -52 45413642;45700316914147 -52 45413551;252330239919\
    09 -51 45413549;78074518325795 -52 45413547;7090166909457 -52 45413546"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.rows.drop 2273).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice004.rows ++
        EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice005.rows).drop 225).take
        512 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.two 225 512 (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice004.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice005.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice006.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice014.rows
  exact PrefixCheck000325.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows.drop 3210).take 404) =
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice006.rows ++
        EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice007.rows).drop 138).take
        404 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.two 138 404 (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice006.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice007.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice013.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 916
    (certificateNumeral% "119840722531905827080895218986350674567275741406542950191908675662589\
    7459314330676561057496140259774481510712182018492738429740168717394786273643744249439900\
    4910964037252582339050635161960990059035608388443827926433055002933968746509737585661596\
    0446346754698328691597198124779036081869511599717503003775380138")
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.rows.drop 2273).take 512)
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows.drop 3210).take 404) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice007
end

section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice008



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "114436365782191 -52 45413544;56792070\
    19719 -50 45413541;12628535566553 -51 45413519;-4503935245737 -51 45413517;10688405503847 \
    -50 45413515;84214521697527 -52 45413514;30175651737967 -52 45413512;171844035173351 -52 4\
    5413509;59746272059 -50 45413508;12530854379121 -52 45413487;-6834987967793 -50 45413485;-\
    34456510910897 -51 45413483;76536252314147 -52 45413482;-18352045295633 -52 45413480;-1336\
    78289636541 -52 45413477;33206102203473 -51 45413476;-2394889041021 -52 45413475;-14957228\
    221589 -51 45413455;-6792710783049 -51 45413453;7947054727257 -52 45413451;-4689988416820\
    5 -52 45413450;-48370010813419 -52 45413448;29235483057673 -52 45413445;-2780718707127 -4\
    8 45413444;83058645509059 -52 45413443;-37796281079379 -52 45413442;-51586074285773 -52 45\
    413391;11305963414079 -51 45413389;-69872685999331 -52 45413387;49798509275763 -52 4541338\
    6;54152157356625 -52 45413384;-20583833299275 -51 45413381;-12357541411159 -51 45413380;-2\
    0164656918125 -51 45413379;22933011346999 -52 45413378;56990098209171 -52 45413376;-530902\
    0813233 -51 45412847;145720949416075 -52 45412687;-16587385434749 -52 45412685;15295349527\
    6155 -52 45412623;96032965074389 -51 45412621;52378939008803 -50 45412619;11383822576309 -\
    52 45412495;-67247480100993 -52 45412493;569844059400971 -52 45412491;50326254906555 -51 4\
    5412490;-1321282395013 -50 45412488;-50411687659399 -52 45412485;287362361129451 -52 45412\
    484;-150248750243091 -52 45412431;-39152892327567 -51 45412429;12570846825447 -51 45412427\
    \x3b-14039576129927 -49 45412426;-102077478330487 -51 45412424;-56892890249489 -51 4541242\
    1;-1921547788129 -52 45412420;5268557755355 -51 45412419;6555093450645 -51 45412418;153642\
    64752161 -51 45407663;16500209948579 -52 45407599;-44836560648137 -52 45407567;29004148564\
    97 -52 45407565;35935298270675 -52 45407563;-62515099189 -48 45407562;-7323180965655 -51 4\
    5407501;22017727846479 -52 45407499;-25236936409705 -52 45407498;6729550146691 -50 4540740\
    7;-4284028238577 -49 45407405;-10930877462891 -52 45407403;10706970792687 -50 45407402;337\
    6166265339 -51 45407400;-12507747302903 -52 45407397;9740866490715 -52 45407375;1602787795\
    7557 -52 45407373;-27777199505351 -52 45407371;-56739883383251 -52 45407370;846451791875 -\
    48 45407368;9416159911775 -50 45407365;5637507355981 -50 45407364;-57579126391819 -52 4540\
    7311;1283615510561 -51 45407309;23642960187261 -52 45407307;48662930785939 -51 45407306;-1\
    7035547690873 -52 45407304;-58386758240161 -51 45407301;-9305917082621 -49 45407300;528944\
    49238407 -52 45407298;-4758888550225 -50 45407279;-11772796115091 -51 45407274;-6211008486\
    37 -46 45407272;40407595104291 -52 45407269;33072084384431 -52 45407268;-1613994818467 -5\
    0 45407266;15741127464303 -52 45407247;-4613479523641 -51 45407245;-5033144256603 -52 4540\
    7243;26596665836879 -51 45407242;10060015122441 -51 45407240;-1950630852713 -50 45407237;-\
    45278036022549 -52 45407236;78719435027265 -52 45407234;34625793386105 -52 45407233;594906\
    6460343 -51 45407232;-4075714202545 -51 45405615;38093316618503 -51 45405551;-335052349898\
    1 -50 45405519;37040011969219 -51 45405517;31054772237707 -52 45405515;-60561941311787 -5\
    2 45405514;-8321074491513 -52 45405453;32741225108519 -52 45405451;21015635397493 -52 4540\
    5450;-7740014141477 -50 45405359;46731614770669 -52 45405357;-22318041736485 -51 45405355;\
    62656026960033 -52 45405354;803383231979 -47 45405352;-13720556419027 -50 45405349;1703710\
    3222439 -52 45405327;-42038178776957 -52 45405325;25435259340445 -52 45405323;-25738088223\
    15 -49 45405322;1239950305173 -52 45405320;-49475908191719 -52 45405317;740162232359 -49 4\
    5405316;72111738972879 -52 45405263;24047447669917 -50 45405261;17012830973827 -52 4540525\
    9;-8155621428073 -51 45405258;53684566655355 -52 45405256;-36869130176035 -52 45405253;274\
    8655817131 -52 45405252;-12949527685453 -51 45405250;30409025113347 -52 45405199;118997679\
    55289 -50 45405197;-68855977591063 -52 45405195;-16689331166589 -51 45405194;-193928541839\
    99 -52 45405192;37843119738707 -52 45405189;5516161579215 -52 45405188;106775589492715 -5\
    2 45405186;-12471110120721 -52 45405184;-68883937808123 -52 45350221;-119793236229 -46 453\
    50218;-20125141517561 -52 45350095;-24457200848473 -52 45350090;7501024141641 -51 45350087\
    \x3b-36840142574161 -52 45349999;5181625921369 -51 45349994;-14386633814773 -52 45349991;-\
    21480499619379 -52 45349990;8975979398383 -51 45349988;-5703472814307 -52 45349987;1506190\
    4948915 -51 45349901;6118664609689 -52 45349899;17116499908545 -52 45349898;4644819046779\
    9 -52 45349894;-33113971123743 -52 45349893;-14252439038505 -52 45349891;-4908601753659 -5\
    2 45349889;-530968607263 -50 45349888;-11831702861409 -49 45346127;240150552151 -51 453461\
    25;5025610341315 -50 45346122;-65813333391817 -51 45346029;-27873898191795 -50 45346026;20\
    423710069255 -52 45345999;-8419957305763 -52 45345994;-21436299546875 -50 45345991;2298971\
    082657 -52 45345935;-15750227344183 -50 45345933;57965229232135 -52 45345931;-962413316038\
    09 -52 45345930;-36180238092945 -51 45345927;-123360405720399 -52 45345926;-1332934025254\
    9 -51 45345925;-38593295891913 -52 45345924;-484273130683 -49 45345903;-1221156991381 -48 \
    45345898;-74866591388163 -52 45345895;-20536477247757 -52 45345894;81476023524019 -52 4534\
    5892;-7402880085243 -52 45345891;35088985387473 -51 45345807;68996199642077 -52 45345805;2\
    8546910597485 -51 45345803;12075611316065 -52 45345802;77466568234769 -52 45345799;-201620\
    96844797 -52 45345798;97385055142751 -52 45345797;5634674121591 -48 45345796;-851510840264\
    05 -52 45345795;-5296810735793 -50 45345793;-12109504156863 -52 45345792;99196553293003 -5\
    2 45344175;1459110632747 -47 45344077;-1781202544113 -51 45344074;-103037540595211 -51 453\
    43951;-56946085561399 -51 45343946;-115442186451451 -51 45343943;3916839732629 -52 4534391\
    7;-9188305545563 -50 45343914;-49647674254919 -51 45343910;-24202475376005 -52 45343909;-5\
    5711347043875 -52 45343855;-56532363445319 -52 45343853;-36446075679847 -50 45343850;-2713\
    81636998499 -51 45343847;3701190360747 -50 45343846;87297899507001 -52 45343845;-709708250\
    5613 -48 45343844;-130710841719041 -52 45343843;52519309869569 -52 45343757;-1181264950701\
    7 -51 45343754;184117053901399 -52 45343750;3558540168379 -49 45343749;208976778694951 -5\
    2 45343747;17927563683281 -52 45343744;-32720742113133 -52 45088175;5920801951579 -50 4508\
    8173;13405943253161 -50 45088109;23667275461599 -51 45088015;-21042868724053 -52 45088013;\
    -9262785298115 -51 45088011;-3010910254101 -52 45087951;33514509029397 -52 45087949;739325\
    51589089 -52 45087947;-1922229466631 -52 45087917;-7997829491657 -51 45087915;402114344898\
    91 -52 45087912;-6108431503069 -51 45087910;5459383392749 -51 45087909;-10002965794305 -4\
    9 45087855;-9401147890439 -52 45087853;1192877621721 -51 45087851;60719983475611 -52 45087\
    849;-18075270939331 -51 45087848;-18013680213219 -52 45087847;34313718025763 -52 45087846;\
    -7956754367897 -50 45087845;-4391899495393 -49 45087844;17610130604507 -51 45087843;-62035\
    80661521 -52 45087791;-1871797644347 -48 45087789;5882836640053 -50 45087787;-268116893506\
    97 -52 45087785;-2932977562359 -49 45087784;-18941361979225 -52 45087783;2105413511915 -5\
    1 45087782;-18118098991493 -51 45087781;-20950431616875 -50 45087780;-7954572493465 -50 45\
    087779;-1377471385063 -50 45087778;18582962328205 -51 45087777;-12653317450553 -51 4508775\
    7;10711093117019 -49 45087755;7742912368755 -51 45087749;8230043702757 -51 45087747;546068\
    5509853 -49 45087745;1873832630803 -51 45087151;8252148089121 -51 45087149;9261624615261 -\
    51 45087085;-2000505035375 -48 45086991;-12448557301473 -51 45086989;52697357427921 -51 45\
    086987;-459193576273 -47 45086927;6502784823441 -49 45086925;3701671198969 -48 45086923;78\
    30974469803 -50 45086893;-41116363699969 -51 45086891;3283642975423 -49 45086888;458948426\
    9799 -51 45086886;-10809084509229 -51 45086885;20518296600625 -51 45086831;-1065824649151 \
    -47 45086829;18151808966003 -50 45086827;-12387333287389 -51 45086825;-4079997369 -41 4508\
    6824;11374913058687 -50 45086823;-5119895619759 -51 45086822;1312560574293 -49 45086821;-4\
    532831042615 -50 45086820;-6885132784729 -49 45086819;-16238088758757 -51 45086767;-158882\
    196559 -49 45086765;7616822348575 -50 45086763;37008941428313 -51 45086761;26295446771457 \
    -51 45086760;-7100488119411 -49 45086759;-16497170603441 -51 45086758;-163574379763 -47 45\
    086757;-4531493736601 -49 45086756;9934991182323 -50 45086755;-6789893276465 -51 45086754;\
    -4629911645979 -51 45086753;75096667374805 -52 45084079;32061096651095 -51 45084077;162634\
    8657991 -49 45084013;-10200082127501 -50 45083951;-3886972418847 -51 45083949;-12391741612\
    781 -50 45083947;-643577118769 -51 45083919;-51881315228765 -51 45083917;-4643275161363 -5\
    2 45083915;-10325177406687 -51 45083855;6456633141351 -51 45083853;55617038888177 -52 4508\
    3851;-9798190274801 -51 45083823;-130014520720059 -52 45083821;1628993542075 -50 45083819;\
    -23087627776057 -52 45083817;9002571828683 -50 45083816;8694053539619 -50 45083814;-232207\
    7571417 -49 45083813;10475445692267 -51 45083791;21776977320503 -51 45083789;-708207580487\
    3 -49 45083787;-28075178827147 -52 45083785;-1058884084665 -51 45083784;-4272291944263 -5\
    2 45083782;-19052674004937 -51 45083781;-10712241687385 -50 45083780;1811209272191 -51 450\
    83759;64399822979679 -51 45083757;-2994669006131 -49 45083755;46971344307703 -52 45083753;\
    -82762874353055 -52 45083752;15945385132639 -51 45083750;-24713373836233 -51 45083749;-813\
    5569548095 -50 45083748;11136701869721 -51 45083747;7397988505933 -50 45083695;84288493009\
    17 -51 45083693;6895738221801 -50 45083691;-52124469943969 -52 45083689;-33736275063 -50 4\
    5083688;47384960107329 -52 45083686;45374841772609 -51 45083685;3309587106347 -51 45083684\
    \x3b29637577191825 -51 45083683;547300950899 -50 45083681;8490833006515 -51 45083663;21243\
    748198805 -51 45083661;9206016568337 -50 45083659;-12517688933075 -50 45083653;-3586648913\
    463 -50 45083652;3842404653347 -50 45083651;-3076691202851 -48 45083649;1068429356155 -50 \
    45083055;-2608788477497 -51 45083053;-1076715283717 -48 45082989;-12989975905699 -50 45082\
    927;507423327683 -50 45082925;-214593518162141 -51 45082923;43692850258187 -51 45082895;29\
    08032478259 -49 45082893;19976535648549 -51 45082891;12946625325213 -51 45082831;425277622\
    1165 -48 45082829;50874537153757 -49 45082827;-1609509128939 -50 45082799;-18513907085551 \
    -51 45082797;-78106150303 -48 45082795;-11095534581517 -50 45082793;-23704021289285 -51 45\
    082792;-63430592723 -49 45082790;18435541666453 -51 45082789;-5735780121265 -51 45082767;2\
    3253323854301 -51 45082765;-5128347925107 -49 45082763;-7347070134297 -49 45082761;-332729\
    6121773 -51 45082760;6270022497117 -50 45082758;-21422372990457 -51 45082757;748660373668\
    7 -51 45082756;2578861519649 -50 45082735;-21752634801809 -51 45082733;1133877269721 -49 4\
    5082731;4490528262569 -51 45082729;3338212193541 -51 45082728;13403855097029 -49 45082726;\
    -13135693554313 -49 45082725;60643990871785 -51 45082724;-3775827366971 -50 45082723;-5134\
    357943537 -49 45082671;22710084937319 -50 45082669;32966654136157 -51 45082667;-1112124853\
    9017 -51 45082665;-31034132765423 -51 45082664;8319401661027 -50 45082662;-7904276114659 -\
    50 45082661;705542628387 -49 45082660;6874499749161 -49 45082659;4825709204867 -50 4508265\
    7;2096018963965 -50 44957167;-54522452339695 -52 44956975;16551021990071 -51 44956973;5920\
    801951579 -50 44956969;24238984411267 -51 44956943;-80853129194657 -52 44956941;-509344229\
    3673 -49 44956939;13405943253161 -50 44956937;-3010910254101 -52 44956879;33514509029397 -\
    52 44956873;73932551589089 -52 44956872;-2212068686385 -51 44956847;207042054491 -49 44956\
    841;2552578611033 -49 44956840;-6108431503069 -51 44956838;5390428903693 -51 44956837;-160\
    4429639719 -51 44956815;-70580109901885 -52 44956809;-14196194764303 -51 44956808;-1801368\
    0213219 -52 44956806;-5718214335955 -50 44956805;6072749557259 -51 44956804;4243196806191 \
    -50 44956751;36918961849871 -51 44956749;-54396640410535 -52 44956747;-16318935398925 -51 \
    44956745;18345865295503 -51 44956744;7686178023269 -51 44956742;-2545105543241 -48 4495674\
    1;-10090992894359 -49 44956740;-36547000381025 -51 44956739;28667697057307 -51 44956738;-6\
    093945769433 -48 44956687;-28642518134207 -52 44956685;98488182254925 -52 44956683;-187179\
    7644347 -48 44956681;5882836640053 -50 44956680;2105413511915 -51 44956678;-9677878434777 \
    -51 44956677;-10212841996845 -51 44956676;12585350987257 -51 44956675;18647872899 -43 4495\
    6674;41388919227 -50 44956673;18582962328205 -51 44956672;867542773331 -49 44955119;-36625\
    493210433 -51 44955055;-31414009183927 -50 44954991;-49742787921129 -51 44954927;-17196774\
    78029 -47 44954925;-41667338743919 -51 44954923;8252148089121 -51 44954921;1899525677741 -\
    49 44954895;10186637728667 -50 44954893;-11006921897403 -50 44954891;9261624615261 -51 449\
    54889;-459193576273 -47 44954831;6502784823441 -49 44954825;3701671198969 -48 44954824;-12\
    41084180843 -46 44954799;1322972286909 -48 44954797;25158626473511 -51 44954795;-708105911\
    5099 -50 44954793;-32795399268933 -49 44954792;4589484269799 -51 44954790;-29945673259517 \
    -51 44954789;-28458740193853 -51 44954767;-7865363233993 -50 44954765;-38845952081089 -51 \
    44954763;-1855800683013 -48 44954761;25767740925729 -51 44954760;11374913058687 -50 449547\
    58;846523097403 -47 44954757;2166746417333 -50 44954756;-14242342341747 -51 44954735;-4062\
    405734371 -50 44954733;47353754312361 -51 44954731;-21470278447377 -51 44954729;-332242962\
    69385 -50 44954728;-7100488119411 -49 44954726;15962838816329 -51 44954725;15354866189829 \
    -50 44954724;3215036105671 -49 44954723;8346663289855 -51 44954703;12983595315553 -51 4495\
    4701;-5091721915347 -49 44954699;13097949810747 -50 44954697;-21688441473395 -51 44954696;\
    -5119895619759 -51 44954694;84501320539067 -51 44954693;-1970095566247 -47 44954692;-22542\
    058074539 -51 44954691;-31262233614061 -51 44954690;-32489903831009 -51 44954639;296080589\
    60439 -50 44954637;107963135205999 -51 44954635;-158882196559 -49 44954633;7616822348575 -\
    50 44954632;-16497170603441 -51 44954630;-3385365368433 -50 44954629;-5528397672183 -51 44\
    954628;31603224336919 -51 44954627;4190372216979 -51 44954626;-4629911645979 -51 44954624;\
    -3576611239745 -50 44954095;338646130209 -49 44953903;-24833216480483 -51 44953901;-930205\
    7798091 -48 44953871;-13171282300669 -48 44953869;-66419265320199 -49 44953867;-9253164035\
    5465 -51 44953775;-194224566063545 -51 44953769;-183797611682997 -51 44953768;-85821124061\
    361 -51 44953765;7984246782453 -48 44953743;-4337352285133 -48 44953737;-79042508980439 -5\
    1 44953736;-5049475080967 -49 44953733"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.rows.drop 2785).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice005.rows ++
        EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice006.rows).drop 225).take
        512 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.two 225 512
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice005.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice006.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice007.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice014.rows
  exact PrefixCheck000325.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows.drop 3614).take 213) =
      (EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice007.rows.drop 30).take 213
        := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.one 30 213 (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice007.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice013.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 725
    (certificateNumeral% "335819035882448620910077498233917457635096856574078582493065055314256\
    1128368123157676732050640120042348765046999515835343234912363779419455229173968435251618\
    7089385010094125419691848346042851481434996779225075381189517293736242583982319661892307\
    8252468553985993386")
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.rows.drop 2785).take 512)
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows.drop 3614).take 213) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice008
end

section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice009



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-24472282170707 -51 44953732;-3351492\
    3265745 -51 44953679;-80634751849989 -51 44953677;-80560123723901 -51 44953675;49646041924\
    9 -49 44953673;-16646551609227 -50 44953672;-550094834831 -49 44953669;-24560637209653 -5\
    0 44953668;-21274572582781 -51 44953667;9506331479395 -50 44953666;-10200082127501 -50 449\
    48911;-643577118769 -51 44948847;75096667374805 -52 44948783;-3886972418847 -51 44948781;-\
    51881315228765 -51 44948779;32061096651095 -51 44948777;-12391741612781 -50 44948749;-4643\
    275161363 -52 44948747;1626348657991 -49 44948745;-10325177406687 -51 44948687;64566331413\
    51 -51 44948681;55617038888177 -52 44948680;-9798190274801 -51 44948655;-23087627776057 -5\
    2 44948653;9002571828683 -50 44948651;-130014520720059 -52 44948649;1628993542075 -50 4494\
    8648;8694053539619 -50 44948646;-2322077571417 -49 44948645;10475445692267 -51 44948623;-2\
    8075178827147 -52 44948621;-1058884084665 -51 44948619;21776977320503 -51 44948617;-708207\
    5804873 -49 44948616;-4272291944263 -52 44948614;-19052674004937 -51 44948613;-10712241687\
    385 -50 44948612;1811209272191 -51 44948559;46971344307703 -52 44948557;-82762874353055 -5\
    2 44948555;64399822979679 -51 44948553;-2994669006131 -49 44948552;15945385132639 -51 4494\
    8550;-24713373836233 -51 44948549;-8135569548095 -50 44948548;11136701869721 -51 44948546;\
    8490833006515 -51 44948527;21243748198805 -51 44948521;9206016568337 -50 44948520;-1251768\
    8933075 -50 44948517;-3586648913463 -50 44948516;3842404653347 -50 44948514;7397988505933 \
    -50 44948495;-52124469943969 -52 44948493;-33736275063 -50 44948491;8428849300917 -51 4494\
    8489;6895738221801 -50 44948488;47384960107329 -52 44948486;45374841772609 -51 44948485;33\
    09587106347 -51 44948484;29637577191825 -51 44948482;-3076691202851 -48 44948481;547300950\
    899 -50 44948480;-12989975905699 -50 44946863;43692850258187 -51 44946799;1068429356155 -5\
    0 44946735;507423327683 -50 44946733;2908032478259 -49 44946731;-2608788477497 -51 4494672\
    9;-214593518162141 -51 44946701;19976535648549 -51 44946699;-1076715283717 -48 44946697;12\
    946625325213 -51 44946639;4252776221165 -48 44946633;50874537153757 -49 44946632;-16095091\
    28939 -50 44946607;-11095534581517 -50 44946605;-23704021289285 -51 44946603;-185139070855\
    51 -51 44946601;-78106150303 -48 44946600;-63430592723 -49 44946598;18435541666453 -51 449\
    46597;-5735780121265 -51 44946575;-7347070134297 -49 44946573;-3327296121773 -51 44946571;\
    23253323854301 -51 44946569;-5128347925107 -49 44946568;6270022497117 -50 44946566;-214223\
    72990457 -51 44946565;7486603736687 -51 44946564;2578861519649 -50 44946511;4490528262569 \
    -51 44946509;3338212193541 -51 44946507;-21752634801809 -51 44946505;1133877269721 -49 449\
    46504;13403855097029 -49 44946502;-13135693554313 -49 44946501;60643990871785 -51 44946500\
    \x3b-3775827366971 -50 44946498;-5134357943537 -49 44946447;-11121248539017 -51 44946445;-\
    31034132765423 -51 44946443;22710084937319 -50 44946441;32966654136157 -51 44946440;831940\
    1661027 -50 44946438;-7904276114659 -50 44946437;705542628387 -49 44946436;6874499749161 -\
    49 44946434;4825709204867 -50 44946432;-6489621153145 -48 44891403;17122730939739 -51 4489\
    1401;2096018963965 -50 44891400;-1160179522131 -50 44891304;-2154827783 -46 44891301;-2439\
    6109744361 -51 44891149;2454418907699 -50 44891147;4085152572723 -51 44891144;-15186456094\
    083 -51 44891141;1125635455253 -50 44891139;-5968334336937 -49 44891137;17130316010059 -5\
    1 44891136;-54337925765393 -51 44875055;1899525677741 -49 44875023;-65844274652879 -51 448\
    75021;-12904155137983 -49 44875019;-37169408866659 -50 44875017;867542773331 -49 44875016;\
    -90065233375763 -51 44874927;22607832867091 -51 44874921;-17384690239195 -49 44874920;-119\
    6036796893 -47 44874917;-33224296269385 -50 44874831;34780465402463 -50 44874829;-14242342\
    341747 -51 44874827;9192859620725 -48 44874825;-37722093519629 -51 44874824;1180929815567\
    1 -51 44874821;4799139701673 -48 44874819;3215036105671 -49 44874818;-4028039809959 -48 44\
    874767;-13475023478147 -51 44874765;14790353814057 -51 44874763;-15959848411759 -50 448747\
    61;-13509019387437 -50 44874760;92795447800343 -51 44874757;-4972240400159 -50 44874755;15\
    030122231991 -51 44874754;-11227933487361 -50 44874753;611790359521 -51 44874752;-66419265\
    320199 -49 44866991;-9302057798091 -48 44866925;-3576611239745 -50 44866923;-1317128230066\
    9 -48 44866829;338646130209 -49 44866827;-24833216480483 -51 44866825;-183797611682997 -5\
    1 44866733;-92531640355465 -51 44866731;-194224566063545 -51 44866728;-85821124061361 -51 \
    44866725;-16646551609227 -50 44866607;-80560123723901 -51 44866605;-33514923265745 -51 448\
    66603;-80634751849989 -51 44866601;496460419249 -49 44866600;-550094834831 -49 44866597;-2\
    1274572582781 -51 44866594;9506331479395 -50 44866593;-79042508980439 -51 44866573;7984246\
    782453 -48 44866571;-4337352285133 -48 44866568;-5049475080967 -49 44866565;-2456063720965\
    3 -50 44866561;-24472282170707 -51 44866560;3312379108569 -51 44039599;7324478272109 -52 4\
    4039597;-2383280672755 -48 44039341;-2049470130713 -50 44039338;163787035645 -51 44039333;\
    -8215884102131 -50 44039215;-21766371398059 -52 44039213;-3232623307727 -50 44039210;-1195\
    8076869525 -51 44039209;-36549124501233 -52 44039207;-33941425004565 -52 44039206;-1433065\
    7597161 -51 44039205;-2480880033087 -51 44039204;-15062410451697 -52 44039202;-13363908748\
    61 -49 44039201;-1036017416121 -52 44039181;4111109011781 -52 44039173;-1307394408967 -49 \
    44039169;-11708580668699 -52 44038575;-1411111607157 -50 44038573;-55609866722117 -52 4403\
    8317;-5102936119553 -50 44038314;-20409951122063 -52 44038309;-78017648281071 -52 44038191\
    \x3b-109965142314525 -52 44038189;-83832888289839 -52 44038186;14166926324141 -52 44038185\
    \x3b15062191755197 -52 44038183;12471422714337 -51 44038182;-4036853277711 -48 44038181;42\
    20256470969 -50 44038180;299571692923 -49 44038178;7339534504957 -50 44038177;248237278682\
    47 -52 43515375;32309880952515 -52 43515311;4444128077103 -49 43515309;-27670640319307 -5\
    2 43515215;8105507539025 -52 43515213;6252274679843 -51 43515210;-183857890067 -44 4351511\
    9;-2424632354463 -47 43515117;31031272416795 -52 43515114;-6867131954161 -50 43515112;-939\
    5880874825 -52 43515111;-16574254670671 -51 43515087;-8664880185911 -51 43515085;-13924614\
    50715 -51 43515082;12370311917365 -50 43515079;6356323321393 -52 43515078;-58634352956469 \
    -52 43515055;20177059123353 -52 43515053;21438157401743 -52 43515050;-845747277299 -48 435\
    15047;8453655620765 -51 43515046;-35677994110153 -52 43515045;-27978856478753 -52 43515023\
    \x3b569765503315 -49 43515021;38412811459407 -52 43515018;-22906538166429 -51 43515015;-20\
    085326268659 -52 43515014;-13527710624711 -50 43515013;6728685980327 -51 43515012;-5709072\
    3101813 -52 43514959;-19734082889999 -50 43514957;20722518310597 -51 43514954;254152100031\
    25 -51 43514952;-67968508708425 -52 43514951;-20818047985649 -52 43514950;-14432656120715 \
    -51 43514949;-49321927765717 -52 43514948;30594486894487 -52 43514947;-9366517433825 -52 4\
    3514946;97142463993 -45 43514927;-5859591428197 -50 43514925;-28920117675973 -52 43514922;\
    3412848037675 -50 43514919;2746799427509 -52 43514918;-30216741235817 -52 43514917;-437227\
    8212831 -49 43514916;-39958906812317 -51 43514914;5362711753869 -51 43514913;-114937069594\
    29 -51 43514895;-51179949198373 -52 43514893;-1209142833807 -51 43514890;-8585280448577 -5\
    2 43514887;-5495778276817 -51 43514886;-54051444723059 -52 43514885;-752947576795 -52 4351\
    4884;23524400160113 -52 43514882;-26027453197613 -52 43514881;14932378804951 -52 43514351;\
    30431477998677 -52 43514287;3253564677885 -51 43514285;-12727280881051 -52 43514191;-12131\
    664512189 -52 43514189;-30237139155627 -52 43514186;3597129343953 -48 43514095;-1270019688\
    58301 -52 43514093;26431143504411 -51 43514090;12504198453677 -52 43514088;-475776464913 -\
    50 43514087;-22512274769885 -52 43514063;-84893594356847 -52 43514061;3482236541449 -52 43\
    514058;39387948377495 -51 43514055;2811630580809 -49 43514054;7949014079673 -52 43514031;-\
    1284782195523 -48 43514029;762994453005 -49 43514026;60346858531041 -52 43514023;813870354\
    129 -50 43514022;-33371949763227 -51 43514021;30010963946999 -52 43513999;28931687746939 -\
    51 43513997;30019435281083 -52 43513994;-2062936222249 -48 43513991;44554664323619 -51 435\
    13990;25678912305339 -51 43513989;5388970318329 -49 43513988;-30136748298513 -52 43513935;\
    -25001569915141 -51 43513933;85204511910197 -52 43513930;-28416852874075 -50 43513928;5554\
    9249790477 -52 43513927;64502064343257 -52 43513926;715654034115 -51 43513925;-11976866517\
    089 -51 43513924;22256827561307 -52 43513923;26637958914483 -51 43513922;-101213184715635 \
    -52 43513903;-120901405175637 -52 43513901;-5453267568455 -50 43513898;-21528130700395 -5\
    2 43513895;68015492242759 -51 43513894;-47884430666501 -52 43513893;-2123657538555 -49 435\
    13892;46126300158673 -52 43513890;16360804708309 -51 43513889;-5110960652055 -52 43513327;\
    8607218697321 -51 43513263;-42909243399283 -52 43513007;-27872632569885 -52 43513005;-2503\
    112325305 -51 43513002;-225998176881 -48 43512997;-26294404887921 -51 43512975;17059871418\
    209 -51 43512973;27434685625907 -52 43512970;-5862114740377 -51 43512965;14247799145637 -5\
    1 43512964;-34396889214633 -51 43512911;2123875961773 -47 43512909;4251445706777 -49 43512\
    906;-35165638524125 -52 43512904;-31668310715349 -52 43512903;-30181707744141 -52 43512902\
    \x3b272414107013 -52 43512901;10851951126957 -51 43512900;5518583559643 -52 43512899;-1548\
    326080681 -52 43512898;-732870014927 -49 43512847;14281710266197 -51 43512845;-33769151254\
    17 -51 43512837;-7968774593053 -50 43512836;-48006115880119 -52 43512834;-5243986260823 -5\
    2 43512303;28729514533639 -52 43512239;11615455773847 -51 43511983;-45210133799089 -52 435\
    11981;-26758807868219 -52 43511978;134490228317 -52 43511973;-22291527859089 -52 43511951;\
    -30006586822119 -51 43511949;-61508809365745 -52 43511946;-4343248455899 -50 43511941;2426\
    159408847 -48 43511940;45427424673369 -51 43511887;84930541673313 -52 43511885;-3757512997\
    4143 -51 43511882;296241456923 -44 43511880;-16497473062909 -52 43511879;-35113663258995 -\
    52 43511878;-16143875547585 -51 43511877;-2699214095091 -48 43511876;92220777615 -48 43511\
    875;4126266939015 -49 43511874;1235866641091 -51 43507119;441651931235 -49 43507117;-27410\
    20090129 -51 43506863;-25068672370673 -50 43506861;-3574331783129 -52 43506858;96438729148\
    71 -50 43506853;-4644155377727 -51 43506831;-69362818346947 -52 43506829;9118386426405 -5\
    2 43506826;34282633406633 -52 43506821;5141216625097 -51 43506820;-25594149415585 -52 4350\
    6767;-96311123799755 -52 43506765;-12649870154495 -51 43506762;-2222020149285 -47 43506760\
    \x3b5740880602277 -49 43506758;25699278394843 -50 43506757;604175667979 -46 43506756;72494\
    570231991 -52 43506754;-3986826147717 -49 43506735;-78161822988569 -52 43506733;4387320020\
    5159 -52 43506730;103193902573439 -52 43506728;-306215207495 -52 43506727;113268050034749 \
    -52 43506726;26494082251719 -51 43506725;-56564520815565 -52 43506724;60800127900013 -52 4\
    3506722;9442320236421 -50 43506721;3927391856213 -50 43506701;88130163246907 -52 43506693;\
    328535544919 -48 43506692;115229829213023 -52 43506690;46764650768339 -51 43506689;3187451\
    462361 -50 43506095;487380949375 -51 43506093;-1991461925081 -47 43505839;-38261112997981 \
    -52 43505837;11116411492015 -49 43505834;10941745030091 -51 43505829;540210179149 -49 4350\
    5807;30001416761535 -51 43505805;81555011133615 -52 43505802;6775420785111 -49 43505797;-4\
    1675305369425 -51 43505796;58381899384193 -52 43505743;22729413443103 -50 43505741;1362932\
    95410897 -52 43505738;-195441514447991 -52 43505736;-83092167183451 -52 43505734;-92505142\
    17015 -52 43505733;26649376274185 -52 43505732;22093763990793 -51 43505730;-5929722594559 \
    -52 43505711;38762322652631 -52 43505709;130097348211727 -52 43505706;31257337176247 -51 4\
    3505704;-2922105670027 -49 43505703;131666550109159 -52 43505702;-2474297795225 -51 435057\
    01;-1700686231737 -47 43505700;-15707580359627 -52 43505698;-6631248760337 -52 43505697;18\
    425599737425 -52 43498991;1481773675443 -50 43498927;-3073421028459 -49 43498671;107358880\
    38869 -52 43498669;12748720310241 -52 43498666;6252274679843 -51 43498661;-34591003507727 \
    -52 43498575;3737592285847 -51 43498573;27265056429007 -51 43498570;22280303593749 -52 434\
    98568;13929128686763 -52 43498567;31031272416795 -52 43498565;-6867131954161 -50 43498563;\
    -9395880874825 -52 43498562;17066477536201 -52 43498543;-4233347483683 -51 43498541;293967\
    41643193 -52 43498538;9917073536865 -49 43498535;10554037618225 -51 43498534;-139246145071\
    5 -51 43498533;12370311917365 -50 43498530;6356323321393 -52 43498529;6547164956705 -52 43\
    498511;-1954853883841 -51 43498509;-1209142833807 -51 43498501;-8585280448577 -52 43498498\
    \x3b-5495778276817 -51 43498497;16252260003337 -52 43497967;-1145840261261 -52 43497903;64\
    997359926823 -52 43497647;-26926520859605 -52 43497645;8280183007031 -50 43497642;-3023713\
    9155627 -52 43497637;-783839671323 -51 43497551;3518480197421 -51 43497549;164249869147 -4\
    2 43497546;-136964257516931 -52 43497544;17302074280431 -50 43497543;26431143504411 -51 43\
    497541;12504198453677 -52 43497539;-475776464913 -50 43497538;-1813985690267 -46 43497519;\
    -35765850483937 -50 43497517;6545251383147 -49 43497514;60378902953977 -52 43497511;378417\
    30715391 -52 43497510;3482236541449 -52 43497509;39387948377495 -51 43497506;281163058080\
    9 -49 43497505;-926350141287 -52 43449839;775671664089 -50 43449775;294698788561 -48 43449\
    773;-4901431104417 -52 43449679;-7143802665329 -52 43449677;-9912889059955 -52 43449583;10\
    08047751649 -48 43449581;19675129446921 -52 43449519;2050930707275 -50 43449517;-342987766\
    613 -51 43449514;1385440468417 -52 43449511;-6392655207575 -51 43449509;-7012123902131 -5\
    2 43449423;171184804203 -52 43449421;-18722548639447 -51 43449418;8229261140579 -51 434494\
    16;-16141241331999 -51 43449415;1841179963233 -48 43449413;24353469045379 -52 43449411;271\
    6199590361 -49 43449410;-21830159248517 -51 43449391;-23959351943393 -51 43449389;19373580\
    333267 -50 43449386;-22659886445979 -51 43449383;-3882128744017 -52 43449381;3496218982661\
    1 -52 43449380;-16136369173339 -52 43449378;-28898419552301 -52 43449377;3190784151495 -5\
    1 43449359;372180055637 -52 43449357;-8644410778703 -51 43449349;-19511768799375 -52 43449\
    346;-942904366443 -49 43449345;2162282615121 -51 43448815;-7032341643479 -50 43448751;-904\
    955420047 -52 43448749;3470036762813 -49 43448655;5686924184835 -50 43448653;725304681893\
    1 -52 43448559;-1379322151527 -49 43448557;-7842339425167 -52 43448495;33119865681635 -52 \
    43448493"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.rows.drop 3297).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice006.rows ++
        EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice007.rows).drop 225).take
        512 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.two 225 512 (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice006.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice007.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice008.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice014.rows
  exact PrefixCheck000325.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows.drop 3827).take 305) =
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice007.rows ++
        EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice008.rows).drop 243).take
        305 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.two 243 305
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice007.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice008.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice013.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 817
    (certificateNumeral% "119844837459803862093116198735205518771862148138150186469285971787881\
    6047287544383667222463882298827073515548137946970666486971359391033966357432279804582030\
    2040364945894765158029132259752249489000856303502787434642423710562888740229199952389925\
    8797809806726303323848155592666261383237723153862795585390641152")
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.rows.drop 3297).take 512)
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows.drop 3827).take 305) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice009
end

section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice010



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "14392179005141 -52 43448490;862564632\
    9761 -52 43448487;11645006690775 -52 43448485;28633815171013 -52 43448399;4716343537105 -5\
    2 43448397;56513082563879 -52 43448394;-21903955704587 -51 43448392;38843165852179 -52 434\
    48391;50650730993991 -52 43448389;1100725609597 -52 43448387;40918767161949 -52 43448386;2\
    4785878409137 -52 43448367;21942343003121 -51 43448365;11912194253887 -50 43448362;-567161\
    7955091 -52 43448359;50973572937839 -51 43448357;73106463711991 -52 43448356;-137445217052\
    97 -52 43448354;3072571305469 -52 43448353;-20885583038347 -52 43441583;498775550735 -48 4\
    3441581;7685769707811 -52 43441487;-355052273591 -51 43441485;-6185880830391 -51 43441391;\
    1228238859831 -51 43441389;-15607134095337 -51 43441327;-6975689882611 -51 43441325;547404\
    3796453 -51 43441322;5016286456513 -52 43441319;-21361839211485 -52 43441317;-147430988147\
    13 -52 43441231;-72032655783691 -52 43441229;-11214653140561 -52 43441226;-4848050227103 -\
    51 43441223;-23408778005057 -51 43441221;-43510844570573 -52 43441218;-15154636239795 -51 \
    43441199;139114113497 -47 43441197;-4569587103297 -52 43441194;-2750235376493 -49 43441191\
    \x3b12588577582241 -50 43441189;2280873660923 -51 43441188;-9916535501813 -49 43441186;256\
    8191540451 -51 43441185;33115861146373 -52 43441167;-20669318961 -45 43441165;-24772648303\
    23 -50 43441157;4374076887291 -52 43441154;6965751436047 -51 43441153;-4456602673495 -49 4\
    3440559;31500324970869 -52 43440557;-14970457414835 -52 43440463;-4371450303291 -51 434404\
    61;27773970645461 -51 43440367;-15136112611049 -52 43440365;-63672807399945 -52 43440303;-\
    6844405134059 -50 43440301;12025022268331 -51 43440298;5066732205239 -50 43440295;-3914638\
    0437299 -51 43440293;3298275268675 -50 43440207;42408749412437 -52 43440205;-3804756333890\
    5 -51 43440202;4105773818209 -49 43440199;-171655092822907 -52 43440197;-27106977873603 -5\
    0 43440194;-6451849011545 -51 43440175;17737241676661 -51 43440173;-9892064211377 -49 4344\
    0170;49961871199309 -52 43440167;-64957489738017 -51 43440165;-43371618713661 -51 43440164\
    \x3b-46704025942855 -50 43440162;-10967922016081 -52 43440161;-5110960652055 -52 43433455;\
    8607218697321 -51 43433391;-28988827041313 -52 43433295;-6717980770897 -51 43433293;-27669\
    094310797 -52 43433199;43318984561283 -51 43433197;-6960208178985 -51 43433135;-1443667102\
    8091 -52 43433133;-2503112325305 -51 43433130;57516752787011 -52 43433127;-225998176881 -4\
    8 43433125;-41124684118469 -52 43433039;-9336969172915 -51 43433037;-23505187132795 -52 43\
    433034;-35165638524125 -52 43433032;-31668310715349 -52 43433031;272414107013 -52 43433029\
    \x3b5518583559643 -52 43433027;-1548326080681 -52 43433026;-26294404887921 -51 43433007;17\
    059871418209 -51 43433005;27434685625907 -52 43433002;-30181707744141 -52 43432999;-586211\
    4740377 -51 43432997;10851951126957 -51 43432994;14247799145637 -51 43432993;-73287001492\
    7 -49 43432975;14281710266197 -51 43432973;-3376915125417 -51 43432965;-48006115880119 -5\
    2 43432962;-7968774593053 -50 43432961;-5243986260823 -52 43432431;28729514533639 -52 4343\
    2367;6926328529589 -51 43432271;-13604797985031 -52 43432269;30064818918255 -52 43432175;3\
    8919649266717 -52 43432173;2344563622129 -50 43432111;-15802667907029 -51 43432109;-267588\
    07868219 -52 43432106;-11152960020629 -51 43432103;134490228317 -52 43432101;6079003042848\
    3 -52 43432015;11502723101649 -50 43432013;-13211084976757 -50 43432010;296241456923 -44 4\
    3432008;-16497473062909 -52 43432007;-16143875547585 -51 43432005;92220777615 -48 43432003\
    \x3b4126266939015 -49 43432002;-22291527859089 -52 43431983;-30006586822119 -51 43431981;-\
    61508809365745 -52 43431978;-35113663258995 -52 43431975;-4343248455899 -50 43431973;-2699\
    214095091 -48 43431970;2426159408847 -48 43431969;21378507421945 -52 43253167;657066413563\
    81 -52 43253165;-50968318771977 -52 43253069;-119793236229 -46 43253066;-12765127639861 -4\
    9 43252943;3632535278559 -51 43252941;-24457200848473 -52 43252938;7501024141641 -51 43252\
    935;-24990875056623 -51 43252909;-15704932654941 -52 43252906;4109138558839 -52 43252902;-\
    19568463897027 -52 43252901;1706454607427 -47 43252847;3413308253159 -52 43252845;49326043\
    886287 -52 43252842;6682820179477 -50 43252839;-27533281401359 -51 43252838;-3945562317084\
    9 -52 43252837;4332334105395 -50 43252836;11538441637483 -52 43252835;-3811440512157 -50 4\
    3252783;13687613525425 -51 43252781;-59334452032957 -52 43252778;-25430624792789 -51 43252\
    775;-26223425511319 -52 43252774;-18408129665413 -51 43252773;11853089528145 -51 43252772;\
    -36304756768181 -52 43252771;-21055204573839 -51 43252770;-2894719417881 -50 43252769;-147\
    845559118717 -52 43252749;17116499908545 -52 43252746;46448190467799 -52 43252742;-3043852\
    4630861 -50 43252741;32007938518991 -51 43252739;-41253010244213 -52 43252737;-53096860726\
    3 -50 43252736;53772662636037 -52 43252143;2333903692429 -48 43252141;14674746584477 -50 4\
    3252045;-48231478488035 -52 43251919;91690720219065 -52 43251917;-15446790823183 -52 43251\
    885;18430348936245 -52 43251882;27989531046985 -52 43251878;-70745673325497 -52 43251877;3\
    8793814571069 -51 43251823;5573534441781 -49 43251821;134640030787137 -52 43251818;1121606\
    20554267 -52 43251815;-12213969199579 -52 43251814;2793337045759 -49 43251813;-23061071711\
    757 -52 43251812;14003980483065 -52 43251811;-15197715739671 -49 43251759;3567627806133 -4\
    9 43251757;-12660946525445 -51 43251754;-3282626273367 -51 43251751;7048282526747 -49 4325\
    1750;3878293849631 -51 43251749;62065210828159 -52 43251748;30180177989 -44 43251747;66264\
    42933539 -51 43251746;-916373446857 -51 43251745;-594036751703 -47 43249071;-1440332952463\
    3 -51 43249069;-34737031187269 -51 43248975;-29964588138241 -52 43248973;5025610341315 -5\
    0 43248970;-65813333391817 -51 43248877;-27873898191795 -50 43248874;1133158418549 -47 432\
    48847;4849351136895 -50 43248845;-8419957305763 -52 43248842;-21436299546875 -50 43248839;\
    1667106292465 -50 43248815;7412416059045 -50 43248813;79108849274115 -52 43248810;57965229\
    232135 -52 43248807;-21126309685707 -51 43248806;1168913988191 -52 43248805;1116124360471\
    7 -52 43248783;-28824584756859 -50 43248781;-8024329482937 -49 43248778;-36180238092945 -5\
    1 43248775;-40007850675523 -51 43248774;-30219125597727 -52 43248773;-14520444910099 -50 4\
    3248772;2622975946193 -49 43248751;-28830958744883 -52 43248749;14227123287637 -52 4324874\
    6;-74866591388163 -52 43248743;-39627607101911 -51 43248742;9027897306413 -49 43248741;279\
    090233705 -51 43248740;4308396187141 -52 43248739;48525840794093 -52 43248687;-37845056404\
    283 -52 43248685;-14979146589817 -51 43248682;28546910597485 -51 43248679;-15387513258145 \
    -52 43248678;518339885879 -50 43248677;-4471533789717 -51 43248676;-36440715288381 -51 432\
    48675;-1447178537227 -51 43248673;17796219183919 -51 43248655;20661939901411 -50 43248653;\
    12075611316065 -52 43248650;77466568234769 -52 43248647;-20162096844797 -52 43248646;-3892\
    2448919759 -52 43248645;36969050557895 -51 43248644;-39546903001137 -51 43248643;-48657971\
    31347 -52 43248641;-12109504156863 -52 43248640;-19959697293879 -52 43248047;3474254913179\
    3 -52 43248045;-61926884428059 -52 43247951;-3838117659727 -50 43247949;-2275685920457 -5\
    1 43247823;5451916582117 -52 43247821;51310006777225 -51 43247791;3246320088673 -49 432477\
    89;-3801421063727 -47 43247786;-61966400098255 -52 43247782;9496175250807 -52 43247781;572\
    46235323527 -52 43247759;36233995266395 -51 43247757;135599049310911 -52 43247754;18247541\
    9605901 -52 43247750;98997245307939 -52 43247749;7075438871489 -51 43247748;-1337699280024\
    9 -51 43247727;-11505491242917 -51 43247725;-29578820438355 -50 43247722;-90114749270001 -\
    52 43247718;76174356499097 -52 43247717;243439321064809 -52 43247716;-11220473093607 -52 4\
    3247715;348109247051 -47 43247663;19112024823625 -52 43247661;-249293888781597 -52 4324765\
    8;-36513563669413 -49 43247654;1026600109533 -48 43247653;34306777148569 -52 43247652;-605\
    53000973515 -50 43247651;1691904408407 -51 43247649;99196553293003 -52 43247023;5060837998\
    0533 -52 43246765;-9188305545563 -50 43246762;-27764880464231 -52 43246757;-5571134704387\
    5 -52 43246703;-262607444635741 -52 43246701;-122539825614613 -51 43246698;-27138163699849\
    9 -51 43246695;3701190360747 -50 43246694;-26594271615797 -52 43246693;-172218846496355 -5\
    1 43246692;-130710841719041 -52 43246691;52519309869569 -52 43246605;2421511166499 -51 432\
    46597;196546916298175 -51 43246595;17927563683281 -52 43246592;441651931235 -49 43236847;1\
    235866641091 -51 43236783;10496787127013 -50 43236687;-489886959567 -46 43236685;363278984\
    8891 -51 43236591;161564902939 -49 43236589;-12915651391663 -52 43236559;16121946447391 -5\
    2 43236557;-17230481017601 -50 43236527;-23734594344155 -51 43236525;-3574331783129 -52 43\
    236522;-23847898405285 -52 43236519;60220844575419 -52 43236518;9643872914871 -50 43236517\
    \x3b-69362818346947 -52 43236463;-4644155377727 -51 43236461;9118386426405 -52 43236458;-2\
    222020149285 -47 43236455;103193902573439 -52 43236454;34282633406633 -52 43236453;5141216\
    625097 -51 43236451;-11785471179495 -49 43236431;-18978957790073 -52 43236429;-40869110925\
    65 -50 43236426;46039612121677 -52 43236423;-306215207495 -52 43236422;26494082251719 -51 \
    43236421;-56564520815565 -52 43236419;9442320236421 -50 43236418;-97603643023267 -52 43236\
    399;-32859729113367 -52 43236397;-1451841903705 -52 43236394;5740880602277 -49 43236391;42\
    01777369567 -48 43236390;25699278394843 -50 43236389;604175667979 -46 43236387;60800127900\
    013 -52 43236386;72494570231991 -52 43236385;-8364180646917 -50 43236367;6145786251565 -4\
    9 43236365;88130163246907 -52 43236357;328535544919 -48 43236355;46764650768339 -51 432363\
    54;115229829213023 -52 43236353;487380949375 -51 43235823;3187451462361 -50 43235759;-6497\
    1684114237 -52 43235663;14444738050015 -51 43235661;21210239524631 -51 43235567;7545022478\
    5089 -52 43235565;-436019021249 -52 43235535;90915833111491 -52 43235533;-67150589098011 -\
    52 43235503;1244902511645 -52 43235501;11116411492015 -49 43235498;-3910823199185 -50 4323\
    5495;66732730525917 -51 43235494;10941745030091 -51 43235493;30001416761535 -51 43235439;5\
    40210179149 -49 43235437;81555011133615 -52 43235434;-195441514447991 -52 43235431;3125733\
    7176247 -51 43235430;6775420785111 -49 43235429;-41675305369425 -51 43235427;-130383776147\
    15 -50 43235407;-2746851786655 -51 43235405;-3368112840107 -52 43235402;77321235139067 -5\
    2 43235399;-2922105670027 -49 43235398;-2474297795225 -51 43235397;-1700686231737 -47 4323\
    5395;-6631248760337 -52 43235394;15467428987323 -52 43235375;15961420334931 -52 43235373;1\
    51936588207637 -52 43235370;-83092167183451 -52 43235367;13586328742523 -50 43235366;-9250\
    514217015 -52 43235365;26649376274185 -52 43235363;-15707580359627 -52 43235362;2209376399\
    0793 -51 43235361;8646844653285 -52 43122159;2898861792113 -50 43121999;-4808704013259 -5\
    0 43121997;30153616739557 -52 43121994;18148359623291 -52 43121871;7753048847779 -51 43121\
    866;17903580723835 -52 43121807;43378655509287 -52 43121805;-12411519644585 -51 43121802;2\
    823250467703 -48 43121798;-41275337063329 -52 43121797;2681499241789 -51 43121796;-2536315\
    0882925 -52 43121743;53251877777245 -52 43121738;-20059277154535 -51 43121734;427378916448\
    93 -51 43121732;19062177770751 -51 43121731;-2902944979143 -48 43121730;4317802899021 -51 \
    43121679;-24271574651003 -51 43121677;82311586120747 -52 43121674;7811580024247 -52 431216\
    70;-562184514917 -50 43121669;31583342903933 -52 43121668;-2952362920357 -51 43121666;-418\
    88835338905 -52 43121665;-1899314021437 -52 43121664;-5194452228103 -52 43120111;322584579\
    55799 -52 43120047;-2391012948109 -48 43119951;84996606522679 -52 43119949;15417664861547 \
    -51 43119946;23292343807407 -52 43119823;28319123132885 -52 43119818;12194361407957 -51 43\
    119791;55572897246397 -51 43119789;13251009269239 -51 43119786;-29886539198635 -52 4311978\
    2;-8706446259657 -51 43119781;141474476389 -45 43119759;63348399842971 -52 43119757;-10764\
    134150017 -52 43119754;24322690984685 -52 43119750;5143303277849 -51 43119749;-46748977406\
    069 -52 43119748;48251123217387 -52 43119695;143706395488421 -52 43119693;-30334439096651 \
    -52 43119690;10255825230223 -50 43119686;-44879162079687 -52 43119685;-25630174772855 -52 \
    43119684;92096420507257 -52 43119683;6589955232753 -51 43119682;-21317034754413 -52 431196\
    31;60861265587769 -52 43119629;25790468130009 -51 43119626;35642065055949 -52 43119622;177\
    52298044757 -51 43119621;17741105854369 -50 43119620;30316681913427 -52 43119618;-17553368\
    957521 -52 43119616;-6761459519469 -51 43119087;17015368962431 -52 43118927;-1311865727052\
    3 -50 43118925;-41566702280189 -52 43118735;-1237711451443 -52 43118733;-1174079517235 -4\
    8 43118730;66095122631581 -52 43118725;15056480816297 -50 43118724;-22500421112069 -51 431\
    18671;-19298663599571 -52 43118666;-11193813067153 -51 43118660;-26558749555675 -52 431186\
    59;-19496831557957 -52 43118658;3085192231119 -51 43113807;-30444889242543 -52 43113805;-1\
    4403329524633 -51 43113802;15837359324313 -52 43113679;4849351136895 -50 43113674;97066860\
    5745 -48 43113615;26811419623411 -52 43113613;61696359976493 -52 43113610;1092084997939 -5\
    2 43113606;-3560445092629 -52 43113605;-4579892440073 -50 43113604;776812269219 -47 431135\
    51;2467338202425 -51 43113546;-58718736956065 -52 43113542;-8694664605305 -52 43113540;457\
    47172939 -44 43113538;13940308386985 -52 43113487;-16306733216067 -52 43113485;-3784505640\
    4283 -52 43113482;-15387513258145 -52 43113478;-18156321455243 -49 43113477;-707166264307\
    5 -51 43113476;-66824152552631 -52 43113474;16321445811825 -52 43113473;-1447178537227 -5\
    1 43113472;-61926884428059 -52 43111855;-19959697293879 -52 43111759;-3838117659727 -50 43\
    111757;34742549131793 -52 43111754;-2275685920457 -51 43111631;5451916582117 -52 43111626;\
    57246235323527 -52 43111599;135599049310911 -52 43111597;36233995266395 -51 43111594;18247\
    5419605901 -52 43111590;7075438871489 -51 43111589;51310006777225 -51 43111567;-3801421063\
    727 -47 43111565;3246320088673 -49 43111562;-61966400098255 -52 43111558;98997245307939 -5\
    2 43111557;9496175250807 -52 43111556;-13376992800249 -51 43111503;-29578820438355 -50 431\
    11501;-11505491242917 -51 43111498;-90114749270001 -52 43111494;243439321064809 -52 431114\
    93;76174356499097 -52 43111492;-11220473093607 -52 43111490;348109247051 -47 43111439;-249\
    293888781597 -52 43111437;19112024823625 -52 43111434;-36513563669413 -49 43111430;3430677\
    7148569 -52 43111429;1026600109533 -48 43111428;-60553000973515 -50 43111426;169190440840\
    7 -51 43111424;1724715619877 -51 43056461;3931664036309 -52 43056458;16816119271723 -52 43\
    056141;3080967082591 -50 43056138;599098016917 -51 43056133"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.rows.drop 3809).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice007.rows ++
        EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice008.rows).drop 225).take
        512 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.two 225 512 (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice007.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice008.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice014.rows
  exact PrefixCheck000325.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows.drop 4132).take 292) =
      (EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice008.rows.drop 36).take 292
        := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.one 36 292
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice008.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice013.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 804
    (certificateNumeral% "839701543069905145593930215593553251527546156680381215777322189796333\
    3469114491773373415121222094352645701600894084181936334219566645034438358314432266320313\
    7572647732132402993668933315531910859658386103151675974209270184444235577039887856751885\
    637154468308626090")
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.rows.drop 3809).take 512)
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows.drop 4132).take 292) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice010
end

section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice011



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-32515143668877 -52 43056129;-1962203\
    7990811 -52 43056128;7885730067849 -50 42991023;-2862502866235 -52 42991021;6557903110557 \
    -50 42990799;49739743428923 -52 42990797;-30448001817153 -52 42990765;-21015583407077 -52 \
    42990758;-4042141728041 -51 42990757;51269395110361 -52 42990639;679620487867 -45 42990637\
    \x3b-16243270598093 -51 42990633;-607544884695 -48 42990631;-45492886941 -48 42990630;-830\
    0473517825 -51 42990629;19254036081983 -51 42990628;-5767580911491 -50 42990626;1116894930\
    321 -48 42990625;14287076231533 -51 42990605;6752117382605 -51 42990597;1366623963717 -47 \
    42990593;386713736681 -48 42989999;281418178183 -50 42989997;39771879121919 -51 42989775;2\
    288705797323 -47 42989773;-25819702737247 -51 42989741;16762882407545 -50 42989734;-903681\
    9951403 -51 42989733;22144309263905 -51 42989615;24514108728529 -51 42989613;-210367703045\
    01 -51 42989609;940697641187 -48 42989607;36727780573825 -51 42989606;-2041073474447 -48 4\
    2989605;-4548536617467 -49 42989604;-1459612455427 -51 42989602;3112554518061 -49 42989601\
    \x3b-12966562460223 -52 42974703;4333778996291 -52 42974639;-7888160619607 -52 42974447;-5\
    2157464908897 -52 42974445;22581750271783 -51 42974415;4216112739439 -50 42974413;64555146\
    30693 -51 42974383;4472215414825 -51 42974381;1839739387953 -50 42974375;-1806920452191 -4\
    9 42974374;798577047221 -50 42974373;-47495200768897 -52 42974287;13686228323547 -51 42974\
    285;7508458693031 -52 42974280;-55398197278733 -52 42974279;23116485329095 -51 42974278;-1\
    2847938667641 -51 42974277;-10407692887931 -49 42974275;1764890647497 -49 42974274;-688977\
    30197605 -52 42974255;15472665265829 -51 42974253;-1389253139333 -52 42974247;570635473389\
    7 -50 42974246;-3448311988045 -50 42974245;-63005661464275 -51 42974242;-2921683162155 -5\
    0 42974241;7891686725413 -50 42974223;-22807483940261 -51 42974221;-11805743950705 -51 429\
    74213;-281919024253 -48 42974210;-5148030218311 -49 42974209;-453334125559 -47 42973679;11\
    133008707223 -51 42973615;-467541701547 -48 42973423;-4770671196511 -49 42973421;341784028\
    4831 -51 42973391;-6919028758607 -51 42973389;6702578256389 -51 42973359;22887086694637 -5\
    1 42973357;-34644185824351 -51 42973351;-422997328575 -48 42973350;5663697291875 -51 42973\
    349;-24841630003135 -51 42973263;-18503749031591 -50 42973261;-5600152257467 -47 42973256;\
    7454494956187 -51 42973255;4443329313375 -51 42973254;11957538147103 -50 42973253;-2108935\
    3768181 -50 42973251;-41577278107561 -51 42973250;1017737770983 -49 42973231;-98190602097\
    1 -51 42973229;-6695174604661 -48 42973223;2330508798889 -51 42973222;7557550151207 -49 42\
    973221;-52953403674771 -51 42973218;-1334414775119 -50 42973217;498775550735 -48 42962415;\
    -355052273591 -51 42962351;-6975689882611 -51 42962223;5474043796453 -51 42962221;-2136183\
    9211485 -52 42962217;139114113497 -47 42962159;-4569587103297 -52 42962157;12588577582241 \
    -50 42962153;2280873660923 -51 42962152;2568191540451 -51 42962151;-20669318961 -45 429621\
    27;-2477264830323 -50 42962121;6965751436047 -51 42962119;-20885583038347 -52 42962095;768\
    5769707811 -52 42962093;-15607134095337 -51 42962089;-15154636239795 -51 42962087;33115861\
    146373 -52 42962086;1228238859831 -51 42961967;5016286456513 -52 42961961;-2750235376493 -\
    49 42961959;-6185880830391 -51 42961957;-72032655783691 -52 42961935;-11214653140561 -52 4\
    2961933;-23408778005057 -51 42961929;-9916535501813 -49 42961927;4374076887291 -52 4296192\
    6;-14743098814713 -52 42961925;-4848050227103 -51 42961921;-43510844570573 -52 42961920;-5\
    153401075807 -50 42960303;-536187101007 -49 42960301;19143044745599 -52 42960079;111442021\
    01363 -52 42960077;-20284842183985 -52 42960073;21040095399643 -52 42960071;1090111435214\
    5 -51 42960070;9125803698157 -51 42960045;110233199944401 -52 42960038;-16308537745067 -5\
    1 42959885;-57585951278901 -52 42959878;23920839975713 -52 42959877;-16991129587869 -51 42\
    959872;-4735375415447 -52 41942063;835240269903 -49 41942059;350549872847 -50 41942052;-94\
    88378132547 -52 41942050;1102361740659 -52 41942049;2225989438167 -50 41941356;6263211637\
    1 -46 41941355;485803949467 -50 41941131;-2258522954529 -51 41941130;170107035295 -45 4194\
    1129;-2981347360371 -51 41941125;8138417413643 -52 41941124;3418438631221 -52 41941039;226\
    9958851321 -52 41941035;-1410150856599 -51 41941033;-889348071837 -48 41941031;6573066499 \
    -51 41941030;-8937271795611 -51 41941028;-615017706605 -48 41941026;235260242183 -49 41941\
    025;-4212385403459 -52 41680271;1307078713715 -51 41680268;-2249758503897 -50 41680236;165\
    8762310391 -52 41680172;751466199641 -49 41680171;-2822118752967 -50 41680079;-11368285254\
    113 -52 41680076;508513777529 -47 41680075;-882572060295 -52 41680073;144472206671 -50 416\
    80071;-9931555023607 -52 41680070;66558103238201 -52 41680012;8179285501907 -52 41680011;-\
    3431844989819 -50 41680010;-11477996589013 -50 41680009;-8076640524171 -51 41680006;-38344\
    065577311 -52 41680005;-10210001602381 -52 41680004;-1276734958159 -51 41679980;-373263068\
    5105 -50 41679979;6479116763901 -52 41679977;-807509076841 -49 41679974;6309710005919 -51 \
    41679972;338781966925 -49 41679971;27257129042549 -52 41679919;2090389742093 -51 41679916;\
    -9862395704409 -52 41679915;-1929879970473 -49 41679913;12608439586569 -52 41679911;-80595\
    9195697 -52 41679910;-20342220289785 -52 41679908;3202590293595 -50 41679907;-151484148808\
    23 -52 41679906;1077505412895 -49 41679905;-6109556909861 -52 41679884;8083844485973 -52 4\
    1679883;-21462672031633 -52 41679876;-8342289862147 -52 41679875;-3770662022805 -51 416798\
    73;7242253064289 -52 41679247;-1189898048023 -50 41679244;-45760560629329 -52 41679212;-21\
    82415039441 -51 41679211;18238416012787 -51 41679148;54962973320545 -52 41679147;-16846999\
    569469 -52 41679146;-51807999567611 -52 41679145;-28885102376945 -52 41679055;111122580662\
    21 -51 41679052;821494775883 -50 41679051;-11490904007333 -52 41679049;-18274104927347 -5\
    2 41679047;5407091614811 -51 41679046;-41067497861359 -52 41678988;-7317004229253 -51 4167\
    8987;-7303317050433 -50 41678986;-73570750008037 -52 41678985;3018755399311 -48 41678982;5\
    827438421197 -50 41678981;-12274409349115 -51 41678980;-20283470663655 -52 41678956;849201\
    7175577 -52 41678955;-2804320698037 -48 41678953;7163936201231 -52 41678950;1214618927926\
    7 -51 41678948;-22706540960079 -52 41678947;-22194674107769 -52 41678895;-21183621225415 -\
    52 41678892;-6060254242173 -51 41678891;-20466233179893 -51 41678889;-45769961789837 -52 4\
    1678887;13976944322439 -52 41678886;28071314264407 -52 41678884;13563935417587 -52 4167888\
    3;-1157484058563 -49 41678882;711295326325 -52 41678881;-15095551040091 -51 41676143;-5507\
    145458599 -51 41676140;-440753072087 -52 41676139;76522617736541 -52 41675919;-16511582290\
    23 -49 41675916;26739881199 -47 41675915;21890320777819 -52 41675914;2977410509067 -50 416\
    75913;5532420987497 -51 41675909;20082421481 -46 41675908;53899039811 -47 41675887;5333316\
    760581 -50 41675884;-1323463344115 -49 41675883;5707382832021 -52 41675881;3333879724013 -\
    50 41675876;13541567568909 -52 41675875;1089521376379 -52 41675823;22364915116081 -52 4167\
    5820;374569060661 -46 41675819;3283654446919 -52 41675817;-35449461172705 -52 41675815;238\
    13297400725 -52 41675814;3305492436231 -50 41675812;-8464255505973 -50 41675811;3878750155\
    251 -50 41675809;54946829035 -47 41675791;322277887339 -47 41675787;2557293481519 -51 4167\
    5780;-24512212563489 -52 41675779;3862870151173 -51 41675777;55778938261249 -52 41675119;4\
    926013793313 -52 41675116;-2467573926339 -52 41675115;33281911984073 -50 41674895;-3878100\
    8950183 -52 41674892;73577017521519 -52 41674891;-10521663253077 -50 41674890;-69146320265\
    95 -52 41674889;764311287937 -50 41674885;536257445209 -46 41674884;-11386129619437 -52 41\
    674863;26341585097763 -52 41674860;-36626512224171 -52 41674859;-4632229711115 -48 4167485\
    7;31661772373165 -52 41674852;4814310438581 -52 41674851;10410044992795 -51 41674799;15329\
    361182695 -52 41674796;-121744685719 -48 41674795;29811660619377 -52 41674793;-67468745057\
    91 -49 41674791;54728096061413 -52 41674790;10500425908629 -51 41674788;12028619638969 -5\
    2 41674787;-15279072934075 -52 41674785;-1894487259183 -50 41671727;-1863079408381 -50 416\
    71724;1189226790129 -49 41671723;-882572060295 -52 41671716;144472206671 -50 41671714;-993\
    1555023607 -52 41671713;-17403249913757 -51 41671020;-4186642763313 -51 41671019;256020328\
    3777 -51 41670796;687166362981 -47 41670795;-13177179626585 -52 41670794;-94098266209443 -\
    52 41670793;-16846999569469 -52 41670789;-51807999567611 -52 41670788;-43454762662167 -52 \
    41670703;-50555762980185 -52 41670700;-7117388762915 -51 41670699;-26339303712097 -51 4167\
    0697;-7630186776743 -50 41670695;1385946368085 -52 41670694;-11490904007333 -52 41670692;-\
    18274104927347 -52 41670690;5407091614811 -51 41670689;-4039924489259 -52 41549295;-116539\
    7893855 -49 41549167;-2249758503897 -50 41549164;1307078713715 -51 41549163;918528464749 -\
    48 41549103;-6823305028995 -52 41549099;-115953936723 -47 41549007;2842658939307 -52 41549\
    003;14130821030905 -52 41548943;46934712837311 -52 41548939;-560011561197 -47 41548938;-16\
    561574778857 -51 41548937;-8076640524171 -51 41548934;-2467697568529 -48 41548933;-4754992\
    477579 -52 41548932;-2156458405045 -50 41548879;898506899439 -51 41548876;-2290178367435 -\
    50 41548875;-2117709736279 -50 41548873;6148366971841 -52 41548870;10129815935621 -51 4154\
    8868;498596202525 -51 41548867;-5353549311745 -52 41548866;5377742063785 -51 41548847;-123\
    63538379447 -52 41548843;-482331791869 -52 41548841;-805959195697 -52 41548838;-9152019247\
    549 -52 41548836;-5148941999669 -52 41548834;7517681562501 -52 41548833;-2572867744117 -5\
    0 41548815;15370261595805 -52 41548811;-7319562221427 -50 41548804;-1851457079383 -50 4154\
    8802;6124805300695 -52 41548801;4267386827879 -52 41548271;4405636373779 -51 41548143;-198\
    58018554483 -52 41548140;-1189898048023 -50 41548139;25178144169531 -52 41548079;973474692\
    4503 -51 41548075;-14516590190055 -52 41547983;32284465919613 -52 41547979;-2073109833511 \
    -51 41547919;-42066348677457 -52 41547915;19544393648611 -52 41547914;8047640994535 -52 41\
    547913;53750993008847 -52 41547910;22873417810445 -52 41547909;-1797982438451 -52 41547908\
    \x3b-19658816825531 -52 41547855;2430197023521 -52 41547852;-17227531104059 -52 41547851;-\
    4819372814113 -49 41547849;3072145333879 -51 41547846;17095960048521 -50 41547844;10304099\
    511537 -52 41547843;-12355941696291 -52 41547842;-626569620919 -52 41547823;1122124063064\
    7 -51 41547819;-4404240245717 -51 41547817;3144462955339 -50 41547814;27290436596213 -52 4\
    1547812;3855120226935 -51 41547810;-1170786611139 -52 41547809;-9321694044533 -52 41547247\
    \x3b90895137149 -48 41547119;-7220307757305 -52 41547055;-499914066615 -49 41547051;222671\
    6130549 -51 41546895;-11285468610467 -52 41546891;14880712841947 -52 41546890;-10704644329\
    683 -52 41546889;4808473406029 -51 41546885;-3301735530911 -50 41546884;3533575792549 -50 \
    41546831;-919197223363 -50 41546828;491461168387 -51 41546827;-3014929426513 -50 41546825;\
    -3037283145629 -52 41546820;2980595254757 -52 41546819;-36590908566653 -52 41546818;668630\
    187957 -50 41546767;650619290321 -52 41546763;10567043567889 -52 41546756;-459519735977 -5\
    2 41546754;1055974965357 -51 41546223;-12592024001895 -52 41546095;-7300586686101 -52 4154\
    6031;-491305504095 -52 41546027;-28327778689641 -52 41545871;-5032154640553 -52 41545867;-\
    34004545603235 -52 41545866;-2924115211361 -50 41545865;-4824582942337 -52 41545861;-92645\
    98056045 -52 41545860;-5563344257231 -50 41545807;814026986441 -49 41545804;-1224648318307\
    3 -52 41545803;2539626215783 -52 41545801;6737403889387 -50 41545796;-11376637125097 -51 4\
    1545795;44184858782299 -52 41545794;-15095551040091 -51 41540975;-5507145458599 -51 415409\
    72;-440753072087 -52 41540971;14728603057127 -50 41540911;-10406983272849 -52 41540908;492\
    6554138437 -51 41540907;-6475776792885 -50 41540815;4309549386475 -51 41540812;94492539608\
    27 -52 41540811;17608205508033 -52 41540751;-4498716039253 -51 41540748;-2802282559335 -5\
    2 41540747;21890320777819 -52 41540746;2977410509067 -50 41540745;1324956136777 -48 415407\
    42;5532420987497 -51 41540741;20082421481 -46 41540740;53899039811 -47 41540687;-132346334\
    4115 -49 41540684;5333316760581 -50 41540683;5707382832021 -52 41540681;-35449461172705 -5\
    2 41540678;3333879724013 -50 41540676;13541567568909 -52 41540674;26992628547919 -52 41540\
    655;14523165921477 -52 41540652;13745816343131 -52 41540651;-17915643741513 -52 41540649;2\
    3813297400725 -52 41540646;3305492436231 -50 41540644;-8464255505973 -50 41540642;38787501\
    55251 -50 41540641;54946829035 -47 41540623;2282590694199 -52 41540620;8030301700649 -52 4\
    1540619;2557293481519 -51 41540612;-24512212563489 -52 41540610;3862870151173 -51 41540609\
    \x3b55778938261249 -52 41539951;4926013793313 -52 41539948;-2467573926339 -52 41539947;206\
    97373116265 -52 41539887;-28403692936145 -51 41539884;5414189760165 -52 41539883;187221130\
    59491 -52 41539791;3187800257369 -51 41539788;-4052274855623 -50 41539787;112430274820027 \
    -52 41539727;34081413880677 -51 41539724;18026376922107 -52 41539723;-10521663253077 -50 4\
    1539722;-6914632026595 -52 41539721;1651450151787 -50 41539718;764311287937 -50 41539717;5\
    36257445209 -46 41539716;-11386129619437 -52 41539663;-36626512224171 -52 41539660;2634158\
    5097763 -52 41539659;-4632229711115 -48 41539657;-6746874505791 -49 41539654;3166177237316\
    5 -52 41539652;4814310438581 -52 41539650;2097976926099 -52 41539631;3565296112747 -50 415\
    39628;8953760667957 -52 41539627;23205860012229 -52 41539625;54728096061413 -52 41539622;1\
    0500425908629 -51 41539620;12028619638969 -52 41539618;-15279072934075 -52 41539617;118912\
    01634547 -51 41535983;1259466443729 -49 41535855;-9112669741753 -50 41535852;1068216172731\
    35 -52 41535851;-3978179039505 -49 41535631;-10683588126853 -50 41535627;-6170200284905 -5\
    0 41535626;49647014344169 -51 41535621;19001402682415 -51 41535535;57940527200517 -51 4153\
    5531;19807860915533 -51 41535529;-6558522306003 -50 41535526;-16503853388159 -50 41535524;\
    59649245680199 -51 41535521;-5110797747381 -52 41483628;-4039924489259 -52 41483627;101329\
    249735 -51 41483563;-3417963717973 -50 41483403;-1048247499757 -50 41483402;6394418399169 \
    -51 41483401;-1139095519153 -52 41483397;2727504562401 -51 41483396;-563685473891 -49 4148\
    3311;-7616538586801 -51 41483307;3376131449 -51 41483305;5058153098257 -50 41483300;-11302\
    074020723 -52 41483298;-8063805047145 -52 41483297"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.rows.drop 4321).take 137) =
      (EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice008.rows.drop 225).take 137
        := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.one 225 137 (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice008.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice009.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice014.rows
  exact PrefixCheck000325.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows.drop 4424).take 440) =
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice008.rows ++
        EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice009.rows).drop 328).take
        440 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.two 328 440 (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice008.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice009.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice013.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 577
    (certificateNumeral% "301541899055510925320670201152346452893717457956577443183602775100525\
    947552")
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.rows.drop 4321).take 137)
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows.drop 4424).take 440) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice011
end

section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice012



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "3104503043225 -52 41483275;-781557685\
    4075 -52 41483268;1825323861365 -49 41483265;1569019683269 -52 41482604;4267386827879 -52 \
    41482603;4056340900305 -51 41482539;-2045370646499 -49 41482379;7765859078675 -50 41482378\
    \x3b9293825310889 -52 41482377;-6399030595085 -52 41482373;15444626836711 -51 41482372;-50\
    80763754631 -51 41482287;-16602877265935 -52 41482283;-11609867993481 -52 41482281;1271802\
    0188067 -51 41482276;967498427661 -50 41482274;2587649815947 -50 41482273;90895137149 -48 \
    41475436;-9321694044533 -52 41475435;-499914066615 -49 41475372;-7220307757305 -52 4147537\
    1;-11285468610467 -52 41475212;2226716130549 -51 41475211;14880712841947 -52 41475210;-107\
    04644329683 -52 41475209;4808473406029 -51 41475205;-3301735530911 -50 41475204;-919197223\
    363 -50 41475119;491461168387 -51 41475116;3533575792549 -50 41475115;-3014929426513 -50 4\
    1475113;-3037283145629 -52 41475108;2980595254757 -52 41475106;-36590908566653 -52 4147510\
    5;650619290321 -52 41475084;668630187957 -50 41475083;10567043567889 -52 41475076;-4595197\
    35977 -52 41475073;-12592024001895 -52 41474412;1055974965357 -51 41474411;-491305504095 -\
    52 41474348;-7300586686101 -52 41474347;-5032154640553 -52 41474188;-28327778689641 -52 41\
    474187;-34004545603235 -52 41474186;-2924115211361 -50 41474185;-4824582942337 -52 4147418\
    1;-9264598056045 -52 41474180;814026986441 -49 41474095;-12246483183073 -52 41474092;-5563\
    344257231 -50 41474091;2539626215783 -52 41474089;6737403889387 -50 41474084;-113766371250\
    97 -51 41474082;44184858782299 -52 41474081;183037172801 -51 40893804;-2882996348441 -51 4\
    0893803;4892373786893 -52 40893739;404999560255 -49 40893647;26723345136383 -52 40893643;2\
    654447578255 -50 40893611;-1415182670419 -48 40893609;-500181694031 -49 40893606;-16663088\
    60707 -52 40893605;1977105532629 -51 40893579;-2901449979743 -51 40893577;15495054028833 -\
    52 40893574;-4238889014961 -52 40893573;9760442739633 -52 40893572;456809229349 -50 408934\
    87;-131100744449 -49 40893483;-2386736236835 -52 40893481;-17486297955937 -52 40893479;238\
    3742319715 -49 40893478;-27818852201173 -52 40893477;6932100802987 -50 40893476;4140357939\
    575 -50 40893474;678712254669 -51 40893473;8890053373615 -52 40893451;1328734095725 -51 40\
    893445;15201301371199 -52 40893444;3252110316419 -51 40893441;-4270823852157 -52 40892780;\
    10254950680705 -52 40892779;14446225347857 -52 40892715;-3475330456505 -49 40892623;753426\
    0934371 -51 40892619;46431580625 -48 40892587;304801108539 -49 40892585;11017109819217 -5\
    1 40892582;-13234985990165 -51 40892581;8163988624881 -51 40892555;2129549774903 -49 40892\
    553;19094678546261 -52 40892550;-28848034080279 -52 40892549;1035357277601 -50 40892548;12\
    8544673519 -49 40892463;17836035741405 -52 40892459;8780507374137 -51 40892457;5987104334\
    3 -45 40892455;973563717953 -52 40892454;1699738191367 -49 40892453;6670215315261 -50 4089\
    2452;5955992695765 -51 40892450;-14242144166247 -52 40892449;-14300929661927 -51 40885612;\
    -485561122495 -50 40885611;-19152321092599 -52 40885548;-714814196551 -50 40885547;-187357\
    77884563 -52 40885455;-3134943671007 -49 40885452;12962918500733 -52 40885451;-58480337058\
    55 -50 40885420;4741558948609 -52 40885419;11312250101759 -52 40885417;23771009678591 -52 \
    40885414;870824724077 -52 40885413;-824782437327 -51 40885388;-25226028470275 -52 40885387\
    \x3b3970665841035 -49 40885385;-30875860743473 -52 40885382;1193745356993 -49 40885381;-28\
    27299833307 -50 40885380;-1098576035069 -49 40885295;20648089732801 -52 40885292;212764372\
    55605 -52 40885291;-174063952423 -51 40885289;8198130378679 -50 40885287;-11596083720907 -\
    51 40885286;-796287725467 -48 40885285;14915038839721 -52 40885284;-14894471615431 -52 408\
    85282;-2762379890941 -52 40885281;14786933707921 -52 40885260;2745988946407 -52 40885259;-\
    1703928031519 -52 40885253;-3188148185131 -52 40885252;18580786795425 -52 40885249;-629353\
    1670495 -52 40884588;-4135499458839 -51 40884587;3016944904481 -52 40884524;-59064564653 -\
    49 40884523;947070212261 -49 40884431;-37008808287097 -52 40884428;-3464421833169 -50 4088\
    4427;9768139616439 -52 40884396;2291372113495 -51 40884395;147526742381 -50 40884393;-5042\
    23838175 -52 40884390;7508155028687 -51 40884389;-23731073129629 -52 40884364;-37174601088\
    23 -51 40884363;-3058255001159 -50 40884361;-18424772399819 -52 40884358;13597857572933 -5\
    1 40884357;278266380437 -52 40884356;-18238325243887 -51 40884271;-46711857467785 -52 4088\
    4268;346638161079 -46 40884267;17001540506675 -52 40884265;3280784782781 -51 40884263;1787\
    3627812519 -52 40884262;-13957552678005 -52 40884261;-28812816929389 -51 40884260;-9275403\
    39351 -48 40884258;22490833954035 -52 40884257;767331536303 -46 40631695;-4121687334955 -5\
    1 40631692;264062887111 -52 40631660;-2882996348441 -51 40631659;7684572050057 -51 4063159\
    6;5862527911049 -52 40631595;68378420836343 -52 40631593;-8110560442839 -51 40631503;12015\
    225346479 -51 40631500;-5095595208837 -51 40631499;38950290757193 -51 40631497;68487669334\
    583 -51 40631495;37808888788293 -52 40631468;17863387550641 -52 40631467;-2382703394279 -5\
    1 40631465;36176738635977 -52 40631462;34806502620435 -51 40631461;29442143200673 -52 4063\
    1436;5742792541969 -51 40631435;-35348047027167 -52 40631433;11336638487457 -50 40631430;-\
    7198753407643 -51 40631429;82478297874395 -52 40631428;9547325344255 -50 40631404;45284815\
    1539 -47 40631403;-1237134544725 -51 40631401;8435850995071 -52 40631398;7525285061559 -5\
    1 40631397;7242279688331 -50 40631396;34238502680183 -51 40631395;-28816063040629 -51 4063\
    1343;11913286552599 -51 40631340;-11026955264273 -52 40631339;-1529366609659 -52 40631337;\
    -19815501274179 -52 40631335;31167563005497 -52 40631334;12651296780511 -52 40631333;-3955\
    711495215 -50 40631332;-26189944789185 -52 40631331;109568680374329 -52 40631330;-58071623\
    68643 -52 40631329;38727226811221 -52 40631308;905935627021 -52 40631307;15845977308109 -5\
    1 40631305;-2509271844423 -49 40631302;-7449672680713 -52 40631301;11264869138765 -52 4063\
    1300;-9825978567731 -51 40631299;9700065594597 -51 40631297;63457790485155 -52 40631296;-9\
    325990834275 -51 40630671;-8167562476711 -52 40630668;2452324500371 -52 40630636;102549506\
    80705 -52 40630635;15705542427933 -51 40630572;2671043694831 -52 40630571;-59308613877439 \
    -52 40630479;3735238511503 -49 40630476;20930766861195 -51 40630475;21354301745847 -52 406\
    30444;-16462609882641 -51 40630443;94493295767 -47 40630441;3665617609875 -50 40630438;-68\
    83268694899 -50 40630437;4614041124267 -52 40630412;2610894069883 -49 40630411;21719328309\
    455 -52 40630409;19354546603471 -52 40630406;-25225517543835 -52 40630405;14879133301013 -\
    51 40630404;1476378794895 -49 40630380;25171088812029 -52 40630379;5676763098461 -50 40630\
    377;11999165211895 -51 40630374;-2214285025907 -50 40630373;-2000379224569 -50 40630372;-1\
    1548533164611 -51 40630371;15448257342173 -51 40630319;8824550484189 -52 40630316;73465060\
    575 -52 40630315;19106239921721 -52 40630313;-8781935397385 -52 40630311;-33043557750495 -\
    52 40630310;-16288602327391 -52 40630309;24254027087027 -52 40630308;-4736186954371 -50 40\
    630307;7976290460691 -52 40630306;-225123782449 -45 40630305;52605287204919 -52 40627599;-\
    295243310609 -51 40627596;9716685827155 -52 40627564;66251554788007 -52 40627503;171619953\
    2047 -50 40627500;3160363384233 -52 40627499;16778411088403 -51 40627497;3165335161761 -4\
    8 40627436;32624509110071 -51 40627433;39636519449565 -51 40627407;1300113133349 -52 40627\
    404;8208883024063 -51 40627403;57151082264839 -51 40627401;36849648612355 -50 40627399;-23\
    378841518137 -52 40627375;58976835993703 -51 40627372;-3556608976947 -49 40627371;43455828\
    190247 -51 40627369;-4435387545985 -49 40627367;14299931976641 -52 40627366;-3067069946529\
    1 -51 40627365;-31811622932497 -52 40627343;3182872770287 -49 40627340;10134204061051 -51 \
    40627339;-27056697184371 -52 40627337;10985615200789 -51 40627335;-1076851667939 -50 40627\
    334;-22225407689987 -50 40627333;-11348826216355 -51 40627332;2808576942049 -49 40627311;-\
    6165222639261 -50 40627308;16497573650601 -52 40627307;42981883076307 -51 40627305;2913993\
    9306155 -51 40627303;149203695795033 -52 40627302;89102375039909 -52 40627301;254665520485\
    33 -51 40627300;-3613342891797 -49 40627299;17476299404579 -52 40627247;21550127394101 -5\
    2 40627244;2131810197491 -50 40627243;-13475081553217 -52 40627241;-6630199481077 -48 4062\
    7239;30171751040157 -52 40627238;-17104550304219 -51 40627237;33266803393867 -52 40627236;\
    -759444598047 -47 40627235;-470569068519 -50 40627233;7613605403909 -52 40627215;-26178586\
    201041 -52 40627212;-1605758479935 -51 40627211;-28943337576349 -50 40627209;-435737425723\
    63 -51 40627207;-20599307667357 -51 40627206;8186524737617 -52 40627205;-51671735731 -49 4\
    0627204;12701886628625 -52 40627203;-28665817970139 -52 40627201;-211792021951 -46 4062720\
    0;12836881198905 -52 40626575;8803311182419 -52 40626572;-3529694846175 -51 40626540;22046\
    933050989 -51 40626479;71508990211 -51 40626476;23423003720641 -52 40626475;9373408721875 \
    -51 40626383;1287831822723 -51 40626380;-18567305149581 -51 40626379;28909235112009 -52 40\
    626351;-7494719556535 -52 40626348;24089141076211 -51 40626347;-1968516651527 -51 40626345\
    \x3b-3158238865581 -52 40626342;-4288750551295 -52 40626341;-1026674112571 -48 40626319;-5\
    1388892232619 -52 40626316;-17629148939991 -52 40626315;10967500412031 -52 40626313;-70258\
    00664343 -52 40626310;4861980569875 -50 40626309;-52458250498181 -52 40626308;-24650698103\
    945 -52 40626287;1696564555193 -52 40626284;-22211352009905 -52 40626283;-747880859923 -4\
    8 40626281;-38234529857829 -52 40626278;-3767966545195 -49 40626277;-18328975940623 -51 40\
    626276;-33106746748683 -52 40626275;-4848819571295 -50 40626223;8399088570407 -52 40626220\
    \x3b-38767838844633 -52 40626219;35037631256105 -52 40626217;17345280871195 -51 40626214;7\
    037420993547 -50 40626213;3897445319569 -51 40626212;19944940106173 -51 40626211;-23131210\
    716749 -51 40626209;269888461426025 -52 40625551;8726242545455 -50 40625452;15721428523060\
    9 -52 40625449;154235635414183 -51 40625359;64920650322009 -51 40625353;583985311880057 -5\
    2 40625351;25073874089705 -49 40625324;289206348189 -46 40625321;131429617116253 -51 40625\
    318;92891061411381 -50 40625317;14545886696381 -50 40625292;5718680779921 -51 40625289;622\
    6991633313 -47 40625286;3202297114753 -47 40625285;128843278100601 -52 40625284;3161768680\
    435 -49 40625260;34432088161879 -51 40625257;17463472598595 -49 40625254;-23541559016197 -\
    50 40625253;57057499956981 -51 40625252;196690554372031 -52 40625251;-20846510676643 -50 4\
    0625164;-14789492937781 -51 40625161;11414250673979 -50 40625158;-5325242027639 -48 406251\
    57;14663291548777 -51 40625156;1571614645463 -49 40625155;105782017880947 -52 40625152;-14\
    300929661927 -51 40623468;-485561122495 -50 40623467;-19152321092599 -52 40623404;-7148141\
    96551 -50 40623403;-18735777884563 -52 40623311;-3134943671007 -49 40623308;1296291850073\
    3 -52 40623307;-5848033705855 -50 40623276;4741558948609 -52 40623275;11312250101759 -52 4\
    0623273;23771009678591 -52 40623270;870824724077 -52 40623269;-824782437327 -51 40623244;-\
    25226028470275 -52 40623243;3970665841035 -49 40623241;-30875860743473 -52 40623238;119374\
    5356993 -49 40623237;-2827299833307 -50 40623236;-1098576035069 -49 40623151;2064808973280\
    1 -52 40623148;21276437255605 -52 40623147;-174063952423 -51 40623145;8198130378679 -50 40\
    623143;-11596083720907 -51 40623142;-796287725467 -48 40623141;14915038839721 -52 40623140\
    \x3b-14894471615431 -52 40623138;-2762379890941 -52 40623137;14786933707921 -52 40623116;2\
    745988946407 -52 40623115;-1703928031519 -52 40623109;-3188148185131 -52 40623108;18580786\
    795425 -52 40623105;-6293531670495 -52 40622444;-4135499458839 -51 40622443;3016944904481 \
    -52 40622380;-59064564653 -49 40622379;947070212261 -49 40622287;-37008808287097 -52 40622\
    284;-3464421833169 -50 40622283;9768139616439 -52 40622252;2291372113495 -51 40622251;1475\
    26742381 -50 40622249;-504223838175 -52 40622246;7508155028687 -51 40622245;-2373107312962\
    9 -52 40622220;-3717460108823 -51 40622219;-3058255001159 -50 40622217;-18424772399819 -5\
    2 40622214;13597857572933 -51 40622213;278266380437 -52 40622212;-18238325243887 -51 40622\
    127;-46711857467785 -52 40622124;346638161079 -46 40622123;17001540506675 -52 40622121;328\
    0784782781 -51 40622119;17873627812519 -52 40622118;-13957552678005 -52 40622117;-28812816\
    929389 -51 40622116;-927540339351 -48 40622114;22490833954035 -52 40622113;2714689562537 -\
    52 40500719;39746437680061 -52 40500591;-102011458491 -52 40500588;-4121687334955 -51 4050\
    0587;15966353434297 -50 40500527;-1986271256247 -50 40500523;4619183698723 -49 40500521;83\
    92797289121 -49 40500431;-12884084861099 -52 40500427;13683720299939 -50 40500425;-3423614\
    587069 -51 40500399;1767799017385 -51 40500395;53941912640951 -52 40500393;28776062961387 \
    -51 40500390;4495272018335 -52 40500389;18608699083559 -52 40500367;22012059310345 -52 405\
    00363;-1990320648505 -51 40500361;34209713269645 -51 40500358;3918882124663 -49 40500357;2\
    7239488264993 -51 40500356;77846689187303 -52 40500303;-540634473975 -51 40500300;-9556941\
    918785 -52 40500299;488618119883 -46 40500297;7052514797971 -52 40500294;36280048667395 -5\
    2 40500293;-1941816803023 -52 40500292;24782222475679 -52 40500291;13747555768337 -52 4050\
    0290;-15931518253243 -51 40500271;13848423796517 -52 40500267;2357298425883 -49 40500265;1\
    2097624447777 -52 40500262;24636443165997 -52 40500261;35005077849821 -52 40500260;4238058\
    9887807 -52 40500258;-7164586877981 -52 40500257;316745935405 -45 40500239;23033695240357 \
    -52 40500235;10258933075097 -51 40500233;-5679522218521 -49 40500230;12626144689011 -51 40\
    500229;-11475789816197 -52 40500228;-123224757887 -44 40500226;19214849456885 -51 40500225\
    \x3b177068853775 -49 40500224;1988223400799 -52 40499695;-20012914417181 -52 40499567;4201\
    96772033 -48 40499564;-8167562476711 -52 40499563;4644486047599 -52 40499503;2681376343625\
    1 -52 40499499;-31505970225399 -52 40499407;7084364993209 -49 40499403;1925766994423 -50 4\
    0499375;6519716341559 -52 40499371;-18720531283757 -52 40499369;-3685874599467 -51 4049936\
    6;-18607089775959 -52 40499365;-14586422338313 -52 40499343;20822118490875 -51 40499339;12\
    83172836259 -52 40499337;129934028605 -51 40499334;-9171693852401 -50 40499333;27963587768\
    81 -52 40499332;14924902970711 -51 40499279;11024664246071 -52 40499276;27674569622607 -5\
    2 40499275;7370770339571 -51 40499273;7552901478501 -52 40499270"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.rows.drop 4458).take 443) =
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice008.rows ++
        EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice009.rows).drop 362).take
        443 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.two 362 443
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice008.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice009.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice014.rows
  exact PrefixCheck000325.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows.drop 4864).take 170) =
      (EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice009.rows.drop 256).take 170
        := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.one 256 170 (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice009.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice010.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice013.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 613
    (certificateNumeral% "801702266889700326440784705669231402809242072831433993671223310293716\
    4133226726971687696535448499800795164874969292078326024495473857094210035442031296422849\
    3285526057751037481582528614015231821142948803752122919531572231985976922503307509209985\
    209726701964380639285981513190630056197449143637")
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.rows.drop 4458).take 443)
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows.drop 4864).take 170) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice012
end

section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice013



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-69693059605705 -52 40499269;-1001178\
    8910301 -50 40499268;-495691804149 -51 40499267;-9440783844009 -51 40499266;2289440648311 \
    -49 40499247;-8938020196641 -52 40499243;19823775483037 -52 40499241;-1063035045889 -47 40\
    499238;-12596981727089 -51 40499237;-2821559693505 -52 40499236;-46801133195667 -52 404992\
    34;-14573699987225 -52 40499233;-313770686723 -49 40498671;12638880011267 -50 40498543;553\
    12552339853 -52 40498479;2465790804033 -48 40498475;-722619517553 -51 40498473;10378521439\
    71 -49 40498383;-4260740721763 -51 40498377;-8599187598827 -49 40498351;31218733150953 -5\
    2 40498347;-7474611888975 -52 40498345;13350965508363 -51 40498342;-15014826692621 -51 404\
    98341;-34167516796095 -51 40498319;44245504331711 -52 40498315;-2328503352219 -48 40498313\
    \x3b-32859825746277 -51 40498310;1603087507673 -48 40498309;9514252589199 -51 40498308;987\
    97325345783 -52 40498255;-56631018578769 -52 40498252;10795532788633 -50 40498251;93001711\
    702471 -52 40498249;-8735922372809 -51 40498246;-14151152047309 -52 40498245;1363924454035\
    01 -52 40498244;-177419472237 -49 40498243;34499454560445 -52 40498242;9124787603265 -50 4\
    0498191;34716982296731 -52 40498187;-314832511265 -50 40498185;16751180997541 -51 40498182\
    \x3b-3008752983667 -48 40498181;-41206726177031 -51 40498180;-60102088799199 -52 40498178;\
    2894236333579 -51 40498176;-7643541832625 -52 40497647;15445697600707 -52 40497519;3456401\
    769921 -51 40497455;10943639139717 -52 40497451;1541245102313 -50 40497327;-5427094490879 \
    -51 40497323;12406491734995 -52 40497321;-921349834197 -51 40497317;3439277881763 -49 4049\
    7295;34770079369953 -52 40497291;24193562354249 -52 40497289;10669241776637 -52 40497285;1\
    1842353448729 -52 40497284;-1977367550725 -52 40497231;5627473366823 -49 40497228;26417426\
    222173 -51 40497227;-8421476730211 -52 40497225;-11370019434805 -51 40497221;108444036815\
    9 -50 40497220;-29153800171915 -52 40497219;17510679996821 -52 40497218;68796220949983 -5\
    2 40492399;9716685827155 -52 40492396;-295243310609 -51 40492395;-16310346934747 -52 40492\
    335;3160363384233 -52 40492332;4897238632321 -51 40492331;470225843039 -49 40492329;-49039\
    872828013 -51 40492239;8208883024063 -51 40492236;1300113133349 -52 40492235;286702400009\
    7 -50 40492233;-4118819582425 -52 40492207;-3556608976947 -49 40492204;1611300856279 -48 4\
    0492203;-45946802265139 -51 40492201;-89038771461431 -52 40492198;1725605063275 -49 404921\
    97;11629118154811 -52 40492175;10134204061051 -51 40492172;15761667078173 -51 40492171;-21\
    059694017499 -52 40492169;-55095172271457 -51 40492166;-5839920600175 -48 40492165;-639014\
    005807 -50 40492164;37065989486913 -51 40492111;16497573650601 -52 40492108;1492341801124\
    7 -51 40492107;-933335964739 -45 40492105;-100304812310655 -52 40492102;69301558734071 -5\
    2 40492101;906524701195 -50 40492100;8283204424815 -49 40492098;-69422281371443 -52 404920\
    79;2131810197491 -50 40492076;21550127394101 -52 40492075;37881323966005 -52 40492073;3017\
    1751040157 -52 40492070;1229432177241 -49 40492069;67082090853883 -52 40492068;80145014603\
    5 -51 40492066;-470569068519 -50 40492065;-22758453364171 -52 40492047;-1605758479935 -51 \
    40492044;19243609911451 -52 40492043;16404488629379 -51 40492041;-5035463112605 -49 404920\
    38;499697610567 -52 40492037;2092735768579 -51 40492036;27444732803381 -52 40492034;323037\
    90891009 -52 40492033;-5309301161941 -49 40492032;12836881198905 -52 40491375;-35296948461\
    75 -51 40491372;8803311182419 -52 40491371;22046933050989 -51 40491311;23423003720641 -52 \
    40491308;71508990211 -51 40491307;9373408721875 -51 40491215;-18567305149581 -51 40491212;\
    1287831822723 -51 40491211;28909235112009 -52 40491183;24089141076211 -51 40491180;-749471\
    9556535 -52 40491179;-1968516651527 -51 40491177;-3158238865581 -52 40491174;-428875055129\
    5 -52 40491173;-1026674112571 -48 40491151;-17629148939991 -52 40491148;-51388892232619 -5\
    2 40491147;10967500412031 -52 40491145;-7025800664343 -52 40491142;4861980569875 -50 40491\
    141;-52458250498181 -52 40491140;-24650698103945 -52 40491087;-22211352009905 -52 40491084\
    \x3b1696564555193 -52 40491083;-747880859923 -48 40491081;-38234529857829 -52 40491078;-37\
    67966545195 -49 40491077;-18328975940623 -51 40491076;-33106746748683 -52 40491074;-484881\
    9571295 -50 40491055;-38767838844633 -52 40491052;8399088570407 -52 40491051;3503763125610\
    5 -52 40491049;17345280871195 -51 40491046;7037420993547 -50 40491045;3897445319569 -51 40\
    491044;19944940106173 -51 40491042;-23131210716749 -51 40491041;15302772169215 -51 4049035\
    1;280274537513 -48 40490287;6454603966015 -50 40490283;-11102513521599 -49 40490281;-26051\
    189431773 -51 40490191;15570927250577 -51 40490185;23462950438781 -51 40490159;-1048223368\
    979 -49 40490155;8872795608579 -50 40490153;2198805322989 -50 40490150;-2433773815641 -51 \
    40490149;-1985433909919 -51 40490127;22256529243289 -50 40490123;-46288669493989 -51 40490\
    121;-24699710995021 -50 40490118;2825109846779 -47 40490117;7267294509143 -49 40490116;-37\
    648857915293 -51 40490063;7650682033773 -50 40490059;-22671338523045 -50 40490057;99316813\
    85379 -51 40490054;19677585803179 -51 40490053;-17844760226351 -50 40490052;-1582207418572\
    9 -49 40490050;1317846709801 -49 40489999;11129206771457 -51 40489995;-12689973001613 -50 \
    40489993;44133514319733 -50 40489990;41222899553623 -51 40489989;10036810034071 -49 404899\
    88;-4204214483829 -48 40489986;-24957727581449 -50 40489984;31500324970869 -52 40487407;17\
    737241676661 -51 40487279;-43371618713661 -51 40487276;-10967922016081 -52 40487275;-43714\
    50303291 -51 40487215;-9892064211377 -49 40487211;-6844405134059 -50 40487119;-64957489738\
    017 -51 40487115;12025022268331 -51 40487113;-39146380437299 -51 40487110;-4456602673495 -\
    49 40487087;-6451849011545 -51 40487083;-14970457414835 -52 40487081;-63672807399945 -52 4\
    0487078;-15136112611049 -52 40487055;49961871199309 -52 40487051;5066732205239 -50 4048704\
    6;27773970645461 -51 40487045;42408749412437 -52 40486959;-46704025942855 -50 40486955;-38\
    047563338905 -51 40486953;-171655092822907 -52 40486950;3298275268675 -50 40486949;4105773\
    818209 -49 40486948;-27106977873603 -50 40486945;-12966562460223 -52 40484335;-78881606196\
    07 -52 40484207;4333778996291 -52 40484143;-52157464908897 -52 40484139;22581750271783 -5\
    1 40484047;4216112739439 -50 40484041;6455514630693 -51 40484015;1839739387953 -50 4048401\
    1;4472215414825 -51 40484009;-1806920452191 -49 40484006;798577047221 -50 40484005;-474952\
    00768897 -52 40483919;7508458693031 -52 40483916;-55398197278733 -52 40483915;136862283235\
    47 -51 40483913;23116485329095 -51 40483910;-12847938667641 -51 40483909;-10407692887931 -\
    49 40483907;1764890647497 -49 40483906;7891686725413 -50 40483887;-22807483940261 -51 4048\
    3881;-11805743950705 -51 40483877;-281919024253 -48 40483874;-68897730197605 -52 40483855;\
    -1389253139333 -52 40483851;15472665265829 -51 40483849;5706354733897 -50 40483846;-344831\
    1988045 -50 40483845;-63005661464275 -51 40483842;-5148030218311 -49 40483841;-29216831621\
    55 -50 40483840;-453334125559 -47 40482287;-467541701547 -48 40482159;11133008707223 -51 4\
    0482095;-4770671196511 -49 40482091;3417840284831 -51 40481999;-6919028758607 -51 40481993\
    \x3b6702578256389 -51 40481967;-34644185824351 -51 40481963;22887086694637 -51 40481961;-4\
    22997328575 -48 40481958;5663697291875 -51 40481957;-24841630003135 -51 40481871;-56001522\
    57467 -47 40481868;7454494956187 -51 40481867;-18503749031591 -50 40481865;4443329313375 -\
    51 40481862;11957538147103 -50 40481861;-21089353768181 -50 40481859;-41577278107561 -51 4\
    0481858;1017737770983 -49 40481807;-6695174604661 -48 40481803;-981906020971 -51 40481801;\
    2330508798889 -51 40481798;7557550151207 -49 40481797;-52953403674771 -51 40481794;-133441\
    4775119 -50 40481792;-6761459519469 -51 40471023;-22500421112069 -51 40470895;-26558749555\
    675 -52 40470892;-19496831557957 -52 40470891;17015368962431 -52 40470703;-19298663599571 \
    -52 40470699;-13118657270523 -50 40470697;-41566702280189 -52 40470575;-11193813067153 -5\
    1 40470571;-1174079517235 -48 40470569;66095122631581 -52 40470566;-1237711451443 -52 4047\
    0565;15056480816297 -50 40470561;25803249733065 -52 40435052;1394298107193 -50 40435051;16\
    42859074547 -49 40434987;2662247166445 -48 40434985;24357609428385 -52 40434859;2503266937\
    0529 -52 40434857;26350640424741 -51 40434853;-12004402883955 -52 40434735;6802691048319 -\
    50 40434731;800611122657 -48 40434729;5526481034131 -49 40434725;12784576894799 -52 404347\
    22;11421424235537 -51 40434721;702665384669 -48 40434699;25588240166407 -52 40434697;17908\
    054299889 -51 40434693;-5454661517449 -52 40434692;7045284310175 -50 40434689;477367264663\
    67 -51 40434688;-177560219921 -50 40426860;-908959551629 -50 40426859;-6036978577705 -50 4\
    0426796;-8270241075799 -52 40426795;1015023097085 -50 40426793;-33622297289393 -52 4042666\
    8;-18834716595167 -51 40426667;-21565226017925 -52 40426665;-19571271194515 -51 40426661;-\
    30347524483755 -52 40426543;-1731259857553 -51 40426540;-55068975725811 -52 40426539;-3580\
    0866797427 -52 40426537;-87329784522473 -52 40426533;-2428763231529 -51 40426530;-35704943\
    306503 -52 40426529;-16243985465263 -51 40426508;-10987853496591 -49 40426507;-18347488892\
    351 -50 40426505;-25401716450631 -50 40426501;-19883055193891 -51 40426500;-3523706140863 \
    -47 40426497;-8983707734951 -51 40426496;78398785533247 -52 40422764;-12845837362543 -50 4\
    0422699;5430458769769 -49 40422697;28834252596803 -51 40422571;-25573130257877 -51 4042256\
    9;52660856418407 -52 40422565;21218390121263 -50 40422443;-23490546183011 -51 40422441;473\
    05522883127 -51 40422437;100006620576159 -52 40422433;2535847409175 -51 40422411;200138239\
    80999 -51 40422409;9429990414989 -49 40422405;-298762834715 -50 40422404;95917577082317 -5\
    1 40422401;96220322875067 -51 40422400;-1360932748631 -52 40418668;1988223400799 -52 40418\
    667;5911173140505 -51 40418603;13268303814343 -51 40418475;-19305907879989 -52 40418473;-1\
    7543986976693 -52 40418469;-1606191042229 -48 40418351;45713345204869 -52 40418347;1289129\
    824361 -49 40418345;-7017921887241 -49 40418341;-12456037027821 -51 40418338;105387466030\
    1 -50 40418337;4471149552467 -50 40418315;-849939318493 -50 40418313;-629832686657 -46 404\
    18309;-2027522766401 -48 40418305;-22820478714741 -52 40418304;15445697600707 -52 40410476\
    \x3b-7643541832625 -52 40410475;10943639139717 -52 40410412;3456401769921 -51 40410411;-54\
    27094490879 -51 40410284;1541245102313 -50 40410283;12406491734995 -52 40410281;-921349834\
    197 -51 40410277;5627473366823 -49 40410159;26417426222173 -51 40410156;-1977367550725 -5\
    2 40410155;-8421476730211 -52 40410153;-11370019434805 -51 40410149;-29153800171915 -52 40\
    410146;17510679996821 -52 40410145;34770079369953 -52 40410124;3439277881763 -49 40410123;\
    24193562354249 -52 40410121;10669241776637 -52 40410117;1084440368159 -50 40410113;1184235\
    3448729 -52 40410112;-4063967574019 -51 8387660;-9070063926223 -52 8387659;-5110480009221 \
    -52 8387652;2639986748745 -52 8387651;448309909415 -49 8387650;-5947165801409 -51 8387627;\
    32432053172465 -52 8387620;5944640364557 -52 8387618;3252646671213 -52 8387617;12392662768\
    099 -52 8386924;8374172255961 -52 8386923;-12535066539315 -52 8386699;25335585693943 -52 8\
    386698;62004043085513 -52 8386697;27290634703375 -51 8386693;75744044991099 -52 8386692;-3\
    8792014893713 -52 8386636;4728911462615 -52 8386635;3845546920569 -48 8386633;270829129610\
    3 -52 8386632;33648389947443 -52 8386631;39048364555131 -51 8386628;4399501885253 -50 8386\
    627;1728773194605 -52 8386626;-8264727730869 -52 8386603;-24638425515181 -52 8386601;-9794\
    70280929 -52 8386599;-241900027481 -50 8386598;27143104968563 -52 8386596;-6727759337749 -\
    52 8386594;-826432346415 -49 8386593;-2037358406903 -50 8322412;3206488440887 -52 8322411;\
    -15126495127873 -52 8322347;-3802797432455 -49 8322284;-11916381145519 -52 8322283;5823624\
    54097 -47 8322187;14781785043847 -51 8322186;16334639932133 -52 8322185;19129842711535 -5\
    2 8322183;-13811895902271 -52 8322181;24425737466243 -51 8322180;-3761130466669 -50 832212\
    4;-34475997013465 -52 8322123;46064933203 -47 8322121;12093173975613 -52 8322120;308552753\
    005 -51 8322119;8152661614407 -52 8322116;3785876631857 -52 8322115;-16622517846801 -52 83\
    22114;8946975486993 -50 8322091;-37869158151 -43 8322089;9934254386413 -52 8322087;-226722\
    6786889 -49 8322084;-18929215420003 -52 8322082;2661130599561 -51 8322081;-13191543855251 \
    -51 8322059;25523871390609 -52 8322052;2936467068081 -51 8322050;5358225009815 -52 8322049\
    \x3b-2062537893391 -51 8321388;6281528606821 -51 8321387;220619379189 -50 8321323;-2710280\
    2835803 -51 8321260;-29688195938601 -52 8321259;4878847113057 -51 8321163;93523836398773 -\
    52 8321162;124407121401585 -52 8321161;-688283095617 -48 8321159;29376250687421 -50 832115\
    7;53477226918751 -51 8321156;3774013697685 -52 8321100;-25685198260163 -52 8321099;1008985\
    20819741 -52 8321097;58822370411113 -52 8321096;-2799570412733 -51 8321095;46758523071915 \
    -51 8321092;-7764667568947 -51 8321091;351963054725 -52 8321090;-2009819369143 -51 8321067\
    \x3b-10586206131151 -52 8321065;-13008291301611 -51 8321063;38135879148553 -52 8321060;480\
    435396843 -47 8321058;-16580129713611 -52 8321057;-1173120446951 -52 8125836;1861207015449\
    9 -52 8125804;-1191593682619 -49 8125740;-815870560195 -52 8125739;-25148620275 -43 812567\
    6;880450610455 -51 8125675;463848424957 -49 8125673;5988082955209 -52 8125671;294750524884\
    3 -52 8125644;-230344059 -38 8125643;4694111424861 -51 8125641;3903197589799 -52 8125639;-\
    5230528253341 -52 8125638;-1485688382779 -49 8125580;475867658713 -51 8125579;-4996557142\
    5 -46 8125578;6490347402319 -51 8125577;-8328692392819 -52 8125574;29295895988747 -52 8125\
    573;-12351075941615 -51 8125572;-17386636184485 -52 8125548;-23419451518851 -52 8125547;40\
    76087454835 -51 8125545;-736536958093 -48 8125542;32053407949489 -52 8125540;-203981198037\
    3 -50 8125539;1468304007579 -51 8125516;-9070063926223 -52 8125515;-3197480168921 -50 8125\
    513;-25960539992959 -52 8125510;-5974738624061 -52 8125508;4807066023701 -50 8125507;44830\
    9909415 -49 8125506;5449388841307 -50 8125484;-14935702973515 -52 8125483;8782106177175 -5\
    2 8125481;-6298801197029 -52 8125478;35242685781553 -52 8125476;3947080288631 -51 8125475;\
    -2625911030387 -52 8125474;2803243961875 -50 8125473;-3526606728177 -51 8125452;1819741048\
    131 -49 8125451;65870774891355 -52 8125444;-8181863405623 -51 8125443;3891991790825 -51 81\
    25442"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.rows.drop 4901).take 381) =
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice009.rows ++
        EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice010.rows).drop 293).take
        381 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.two 293 381 (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice009.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice010.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice014.rows
  exact PrefixCheck000325.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows.drop 5034).take 177) =
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice009.rows ++
        EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice010.rows).drop 426).take
        177 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.two 426 177 (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice009.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice010.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice013.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 558
    (certificateNumeral% "162538991021170511320472434063919592949771304257680876229105844131086\
    2630633084949914205867890659068058593128314669645833117075164585475862050111488")
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.rows.drop 4901).take 381)
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows.drop 5034).take 177) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice013
end

section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice014



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "6826480545893 -51 8125441;-1152015086\
    7833 -52 8124812;33503919306825 -52 8124780;6194937727223 -51 8124779;299174316153 -48 812\
    4716;52324641035173 -52 8124715;-35894717860655 -52 8124714;80943058331325 -52 8124713;-62\
    23799410567 -49 8124652;-1243646057399 -49 8124651;-1953631309909 -51 8124649;-44795161638\
    37 -50 8124647;2057815240217 -51 8124620;-350786105747 -50 8124619;-18991333945741 -52 812\
    4617;-7350314466821 -52 8124615;-10229355386765 -52 8124614;8043476006907 -50 8124556;-409\
    58275833215 -52 8124555;-3285956222581 -47 8124554;76529152289873 -52 8124553;-63208676294\
    11 -52 8124551;-43482408069907 -52 8124550;5183861326419 -50 8124549;405185857891 -51 8124\
    548;-15065941145185 -51 8124524;1295447343001 -49 8124523;5747663547825 -52 8124521;270829\
    1296103 -52 8124519;-136927117551 -45 8124518;-147613113768697 -52 8124516;11407782487421 \
    -52 8124515;-8587567470317 -52 8124492;4807889032699 -51 8124491;-47162590045601 -52 81244\
    89;-7242904648857 -52 8124487;-8331943363537 -50 8124486;6943383300027 -51 8124484;7395506\
    7785 -50 8124483;1728773194605 -52 8124482;4881224151019 -51 8124460;2379430925705 -50 812\
    4459;13888718764953 -51 8124457;6944394892565 -50 8124455;9245173311251 -51 8124454;715509\
    771615 -51 8124452;-25791686401641 -52 8124451;45005933779677 -52 8124450;-5313855701399 -\
    50 8124449;12424131970189 -52 8123756;3336043155225 -50 8123755;28056798354107 -52 8123692\
    \x3b-37459491763885 -52 8123691;-7109714184647 -52 8123690;1741698684099 -49 8123689;-5195\
    8577878405 -52 8123628;-16636101846391 -52 8123627;-3509358168397 -49 8123625;-69281309805\
    13 -52 8123623;24657509821545 -52 8123596;35671081526257 -52 8123595;32945466692737 -52 81\
    23593;364475978105 -47 8123591;2097864578181 -49 8123590;-3465494039811 -51 8123532;-87135\
    5310085 -52 8123531;3288020685367 -49 8123530;34491954214089 -52 8123529;34683181563703 -5\
    2 8123527;40919316422829 -52 8123526;-7091146479211 -49 8123468;-1921543049305 -51 8123467\
    \x3b-7067615756763 -51 8123465;-32038831319637 -52 8123463;-11567387288453 -51 8123462;-29\
    50066675057 -52 8123404;-505692686809 -48 8123403;-8583468184483 -52 8123401;-248863418912\
    43 -52 8123399;-17939060303875 -52 8123398;7303917092017 -50 8122732;-28977762593927 -52 8\
    122731;-16269282313375 -50 8122668;-7540052316631 -49 8122667;-5829977816577 -52 8122666;8\
    817512759703 -51 8122665;495416714963 -47 8122604;9613755592575 -51 8122603;-391276170891 \
    -50 8122601;-1866942549551 -51 8122599;-11103734977871 -52 8122572;11468049079009 -51 8122\
    571;-55226536529467 -52 8122569;17215792105911 -52 8122567;51611578557921 -52 8122566;1254\
    7476034745 -52 8122508;-11234198462845 -51 8122507;71710627894321 -51 8122506;-44783852301\
    975 -51 8122505;-910907431075 -47 8122503;2794720232579 -48 8122502;-94567154637051 -52 81\
    22444;-8561486407965 -51 8122443;-39682989797987 -52 8122441;-17663992152883 -51 8122439;5\
    68169691633 -50 8122438;-26451365869769 -52 8121708;12165487814061 -52 8121707;-5766908183\
    0625 -52 8121484;-24962967717391 -52 8121483;-33204308135395 -52 8121482;-1548532352013 -4\
    8 8121481;-11972244840763 -52 8121477;-8379502945081 -52 8121476;-16915925260463 -52 81214\
    52;-44434826129873 -52 8121451;-32730804073919 -52 8121449;-22592419519927 -51 8121444;-23\
    679303887021 -52 8121443;-18433734350385 -52 8121388;1902521801905 -51 8121387;11474706853\
    865 -51 8121385;8269429545009 -52 8121383;16518276999777 -52 8121382;23130259870657 -51 81\
    21380;12619242211709 -52 8121379;13795444357739 -51 8121377;18186792704437 -52 8121355;277\
    53210261417 -52 8121348;4392555665509 -52 8121347;-591041759827 -52 8121345;-4381268307921\
    1 -52 8120684;-775844690723 -51 8120683;-3178034443307 -49 8120460;-13641821348721 -52 812\
    0459;13297093442199 -52 8120458;-6477410733611 -52 8120457;37235525912333 -52 8120453;-377\
    43924984819 -52 8120452;-389654372419 -50 8120428;-5864277613673 -52 8120427;184913868712\
    9 -52 8120425;5508913771257 -51 8120420;-10453647290249 -52 8120419;285324157481 -47 81203\
    64;-8814471805535 -51 8120363;14153921833357 -50 8120361;20458587604175 -51 8120359;454859\
    13866429 -52 8120358;-2273627851223 -51 8120356;-1362900088295 -48 8120355;-2993496111733 \
    -49 8120353;-25148620275 -43 8117324;880450610455 -51 8117323;463848424957 -49 8117316;598\
    8082955209 -52 8117314;-286931812877 -49 8117292;-2119495349295 -51 8117291;4694111424861 \
    -51 8117284;3903197589799 -52 8117282;-5230528253341 -52 8117281;14025142185211 -52 811658\
    8;4015703198485 -52 8116587;1703581781117 -46 8116364;63962788906703 -52 8116363;-70689501\
    905399 -52 8116362;139479292022139 -52 8116361;-35894717860655 -52 8116357;80943058331325 \
    -52 8116356;-19361768821747 -51 8116300;-5062301856409 -52 8116299;-27074408728865 -52 811\
    6297;-10222823649075 -50 8116295;-1953631309909 -51 8116292;-4479516163837 -50 8116290;104\
    14460331173 -51 8116268;47397207567999 -52 8116267;27635173627207 -52 8116265;371936527672\
    3 -49 8116263;7960528114459 -52 8116262;-18991333945741 -52 8116260;-7350314466821 -52 811\
    6258;-10229355386765 -52 8116257;14886832597143 -52 8060300;3468647104085 -50 8060268;3206\
    488440887 -52 8060267;-14892723065063 -52 8060204;-5916099764301 -51 8060203;-380279743245\
    5 -49 8060140;-11916381145519 -52 8060139;402201432669 -52 8060044;1705356417569 -51 80600\
    43;6607958687527 -50 8060042;248666408061 -50 8060041;19129842711535 -52 8060039;-52374703\
    04257 -50 8060037;43940943108611 -52 8060036;-2102760372205 -50 8060012;-3827722452501 -4\
    9 8060011;918573314495 -48 8060009;12093173975613 -52 8060007;3799399121267 -52 8060004;33\
    01099706991 -50 8060003;2466547800701 -51 8059980;-34475997013465 -52 8059979;-60093704025\
    1 -50 8059977;308552753005 -51 8059975;1931098895641 -49 8059972;-551396643737 -51 8059971\
    \x3b-16622517846801 -52 8059970;734910846471 -49 8059948;12550567643251 -51 8059947;-62409\
    56070319 -50 8059945;9934254386413 -52 8059943;-4677244257877 -51 8059940;-4043875804007 -\
    52 8059939;-2113573704723 -49 8059938;-3228021860125 -51 8059937;-3221103704271 -50 805991\
    6;-2202996148791 -51 8059915;8355601072255 -51 8059908;-17040426675929 -52 8059907;4435366\
    200891 -52 8059906;119101924419 -47 8059905;-1770626314913 -52 8059276;-1491487054513 -51 \
    8059244;6281528606821 -51 8059243;-4660294877499 -49 8059180;23432988750313 -52 8059179;-2\
    7102802835803 -51 8059116;-29688195938601 -52 8059115;-21802458426563 -52 8059020;74197931\
    17751 -50 8059019;25752955275613 -50 8059018;96660100874329 -52 8059017;-688283095617 -48 \
    8059015;48651860921083 -51 8059013;76331868778213 -52 8059012;11262074453883 -52 8058988;1\
    66698734875 -49 8058987;20491505345227 -50 8058985;58822370411113 -52 8058983;115186702176\
    89 -49 8058980;5169281181549 -52 8058979;-2438110672649 -51 8058956;-25685198260163 -52 80\
    58955;43098675745561 -52 8058953;-2799570412733 -51 8058951;698398816513 -52 8058948;10484\
    5633793 -49 8058947;351963054725 -52 8058946;-12970009169905 -52 8058924;25499312592999 -5\
    2 8058923;-1111175902117 -48 8058921;-13008291301611 -51 8058919;5770759432807 -52 8058916\
    \x3b-4382890084375 -50 8058915;3975643642237 -52 8058914;-2443004775623 -52 8058913;363762\
    4083099 -52 8056204;14990879153653 -52 8056172;-7908627663809 -52 8056108;-4845849626465 -\
    52 8056107;7621293981807 -52 8055948;20266574462039 -52 8055947;-6726793318707 -51 8055946\
    \x3b6586569571131 -50 8055945;-11474353716663 -50 8055941;29432077735559 -52 8055940;66093\
    61122359 -51 8055916;-6824494738051 -51 8055915;18133691358357 -52 8055913;3968085797831 -\
    51 8055908;-7367130451623 -52 8055907;-753173543695 -52 8055852;-25060306785969 -52 805585\
    1;7306592996253 -52 8055849;-3211816278217 -51 8055844;8306186527919 -51 8055843;162318786\
    3755 -52 8055841;6325829285711 -52 8055820;17717594584943 -52 8055819;454179900363 -52 805\
    5812;-14170403916133 -52 8055811;-24224380201645 -52 8055809;4701614314115 -51 8055180;104\
    8665777311 -49 8055148;-16651829536595 -52 8055084;6538148652129 -50 8055083;1886832880146\
    7 -52 8054924;2001544047255 -49 8054923;32429814378069 -52 8054922;-15147571638917 -51 805\
    4921;-1098772852827 -52 8054917;-3079124292429 -49 8054916;-14231526757355 -52 8054892;195\
    94040065139 -52 8054891;1767520029837 -50 8054889;-4397397947733 -52 8054884;-258451733673\
    1 -51 8054883;-3100452377921 -52 8054828;3561880148689 -50 8054827;19349913634577 -51 8054\
    825;-54333138106395 -52 8054820;-8334279915179 -51 8054819;113095361895 -52 8054817;124241\
    31970189 -52 8052076;3336043155225 -50 8052075;-3465494039811 -51 8052012;-871355310085 -5\
    2 8052011;-7091146479211 -49 8051948;-1921543049305 -51 8051947;28056798354107 -52 8051852\
    \x3b-37459491763885 -52 8051851;3288020685367 -49 8051850;34491954214089 -52 8051849;-7067\
    615756763 -51 8051847;-7109714184647 -52 8051845;1741698684099 -49 8051844;-5195857787840\
    5 -52 8051788;-16636101846391 -52 8051787;34683181563703 -52 8051785;-32038831319637 -52 8\
    051783;-3509358168397 -49 8051780;-6928130980513 -52 8051778;24657509821545 -52 8051756;35\
    671081526257 -52 8051755;40919316422829 -52 8051753;-11567387288453 -51 8051751;3294546669\
    2737 -52 8051748;364475978105 -47 8051746;2097864578181 -49 8051745;-2950066675057 -52 805\
    1724;-505692686809 -48 8051723;-8583468184483 -52 8051716;-24886341891243 -52 8051714;-179\
    39060303875 -52 8051713;7303917092017 -50 8051052;-28977762593927 -52 8051051;125474760347\
    45 -52 8050988;-11234198462845 -51 8050987;-94567154637051 -52 8050924;-8561486407965 -51 \
    8050923;-16269282313375 -50 8050828;-7540052316631 -49 8050827;71710627894321 -51 8050826;\
    -44783852301975 -51 8050825;-39682989797987 -52 8050823;-5829977816577 -52 8050821;8817512\
    759703 -51 8050820;495416714963 -47 8050764;9613755592575 -51 8050763;-910907431075 -47 80\
    50761;-17663992152883 -51 8050759;-391276170891 -50 8050756;-1866942549551 -51 8050754;-11\
    103734977871 -52 8050732;11468049079009 -51 8050731;2794720232579 -48 8050729;56816969163\
    3 -50 8050727;-55226536529467 -52 8050724;17215792105911 -52 8050722;51611578557921 -52 80\
    50721;-10348620021147 -52 7994667;18612070154499 -52 7994666;-1173120446951 -52 7994665;57\
    07993387793 -52 7994569;-15552704926855 -52 7994444;-4405941379847 -52 7994443;-3892879377\
    705 -50 7994441;-23036911857633 -51 7994438;31189149334649 -52 7994436;22942086667403 -51 \
    7994435;-16430699902361 -51 7994434;16286821105869 -52 7994379;18756183994531 -52 7994377;\
    -6298801197029 -52 7994374;65194384073673 -52 7994372;-1442277655127 -50 7994370;682648054\
    5893 -51 7994369;7960329176287 -52 7994368;-15195120398241 -51 7992619;7086114353515 -52 7\
    992618;-11520150867833 -52 7992617;-13234653651303 -51 7992521;-41095068063713 -51 7992459\
    \x3b14750584263181 -51 7992458;-15065941145185 -51 7992457;-51852316863271 -52 7992454;-10\
    81386704367 -48 7992453;11407782487421 -52 7992452;-1868646340973 -47 7992396;-12495418281\
    7779 -52 7992395;-10217457159295 -49 7992393;-15778225418061 -52 7992390;-211823076278905 \
    -52 7992388;-16922912050537 -51 7992387;-74933673275317 -52 7992386;-1461746616983 -51 799\
    2331;-5749717567283 -51 7992329;11497418617967 -52 7992326;25942006715785 -52 7992324;-257\
    12085425333 -52 7992322;-3660991008569 -50 7992320;-181225429153 -46 7929131;137650137774\
    7 -48 7929130;14886832597143 -52 7929129;-3443974372379 -50 7928908;-23751015788709 -52 79\
    28907;-4003337254877 -52 7928905;2773882167997 -50 7928900;-1503331904261 -49 7928899;8293\
    867004089 -52 7928898;54966645123 -46 7928843;-2403739944851 -51 7928841;-10835919267887 -\
    52 7928836;-4847334415921 -51 7928834;-1546963428407 -52 7928833;-2944576229843 -50 792883\
    2;-14731847786435 -52 7927083;285525419439 -50 7927082;-1770626314913 -52 7927081;30207720\
    38341 -49 7926923;-7316645163983 -52 7926922;11262074453883 -52 7926921;8184050104119 -51 \
    7926917;5169281181549 -52 7926916;9487984703679 -52 7926860;-3468377565907 -49 7926859;-18\
    80980181673 -52 7926857;-669285585805 -52 7926852;-10100640453759 -51 7926851;-30622585059\
    289 -52 7926850;-7192608302721 -52 7926795;4137235540345 -50 7926793;-28929849394239 -52 7\
    926788;-16182559857873 -51 7926786;3534281234497 -50 7926784;6097215554669 -50 7339372;344\
    0281690567 -52 7339371;-4002798915963 -51 7339307;2806176469567 -49 7339244;1173366870997 \
    -49 7339243;-11994509461695 -52 7339211;-13378826782579 -52 7339179;6358973767011 -51 7339\
    177;-562866334089 -50 7339175;-500331369669 -50 7339174;5948267199259 -52 7339173;-2622482\
    4755027 -52 7339147;-26110562770957 -52 7339145;2553545162915 -50 7339143;-1977858400419 -\
    49 7339142;-13083128288845 -51 7339141;841310931809 -51 7339140;-23339157495115 -52 733908\
    4;-3301211706941 -52 7339083;-11775538299631 -52 7339081;-14883003591739 -52 7339080;27729\
    36499935 -51 7339079;19861674175101 -52 7339078;-241930055335 -49 7339077;-21054214848485 \
    -52 7339076;-4979022883067 -51 7339075;979682068689 -52 7339074;-6298452594865 -52 7339051\
    \x3b4993981932393 -51 7339049;616397739187 -52 7339047;118486685201 -45 7339046;-132094430\
    78801 -52 7339045;13355327502193 -51 7339044;-11629546572101 -52 7339042;1198047160869 -5\
    0 7339041;-6842929728245 -52 7339019;2732207508293 -52 7339013;-10250708745867 -52 7339012\
    \x3b7851828548567 -51 7339010;-21201010270005 -52 7339009;702335164627 -47 7338348;1200964\
    61509 -52 7338347;6515464056747 -51 7338283;-61149155263 -44 7338220;4662789373453 -51 733\
    8219;6100472872713 -52 7338187;-4479939670765 -52 7338155;1888235854197 -52 7338153;219989\
    04791205 -52 7338151;-62293284786835 -52 7338150;947137382829 -48 7338149;16013491921021 -\
    52 7338123;-16974086108231 -51 7338121;2174058257501 -49 7338119;-47452615071093 -52 73381\
    18;1710835942599 -51 7338117;-16859651273999 -52 7338116;6261038356193 -50 7338060;-475630\
    0401849 -52 7338059;395900141863 -49 7338057;2490691576087 -51 7338056;5193309963067 -51 7\
    338055;-3300897342495 -52 7338054;-8724297913295 -50 7338053;-3800765875169 -52 7338052;54\
    76438079547 -52 7338051;28367085432717 -52 7338050;15037016866141 -52 7338027;-13852595193\
    945 -52 7338025;3403489964217 -51 7338023;505136448571 -52 7338022;-32299548412413 -52 733\
    8021;-7725509504287 -51 7338020;5074018592915 -52 7338018"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.rows.drop 5282).take 69) =
      (EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice010.rows.drop 162).take 69
        := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.more (PrefixCheck000325.one 162 69 (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice010.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice011.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice014.rows
  exact PrefixCheck000325.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows.drop 5211).take 467) =
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice010.rows ++
        EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice011.rows).drop 91).take
        467 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.two 91 467
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice010.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice011.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice013.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 536
    (certificateNumeral% "202830649265258736869480236918090247577806884200396361136050206757594\
    0811311578231317742586332375356428865826923989121660466684701600305850815561607346861761\
    1282169146546687477233406356096091717288359103249962121838668274168349992338959825806443\
    1740549612042434560933299812970807845803349")
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.rows.drop 5282).take 69)
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows.drop 5211).take 467) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice014
end
end

/- ENReplay.Coefficients.Block316Merge06Part0001Slice015 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice015



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-3058970879961 -50 7338017;6537873044\
    529 -51 7331180;5968827223431 -50 7331179;-5313561819583 -51 7331116;2305770470841 -51 733\
    1115;60550286857139 -52 7331052;4075780006073 -51 7331051;-6781276948225 -52 7331020;-2236\
    1792103471 -52 7331019;-4661129611397 -52 7330988;-27735935768471 -52 7330987;225271893135\
    19 -51 7330985;-606898463709 -50 7330983;-87324897134211 -52 7330982;29485064768313 -52 73\
    30981;18171553665473 -52 7330956;39604291380919 -52 7330955;-51183765177135 -52 7330953;12\
    64968169951 -47 7330951;9546343356641 -51 7330950;-69062452086993 -52 7330949;531730782869\
    3 -49 7330948;-6536957035843 -52 7330892;-5605331159711 -52 7330891;-9732602589123 -52 733\
    0889;14243353387517 -51 7330887;-28742374874781 -52 7330886;-27682689433157 -52 7330885;95\
    5633216775 -48 7330884;-11857695768501 -52 7330882;379159730393 -49 7330860;-125787798664\
    3 -51 7330859;-11978263023337 -51 7330857;56473130599009 -52 7330855;-11268489416795 -51 7\
    330854;1373867272337 -52 7330853;-28783198169417 -52 7330852;-2431776582157 -52 7330850;-3\
    574855088771 -52 7330849;-1573288071021 -49 7330828;-200868910517 -48 7330827;-22213678307\
    269 -52 7330821;1617189000779 -51 7330820;4835493782305 -51 7330818;2545939915305 -51 7330\
    817;2688223189681 -50 7330156;2028690656035 -51 7330155;2530244704459 -50 7330092;-4375124\
    868489 -52 7330091;28670627620885 -52 7330028;-9959471996951 -52 7330027;3038658494219 -5\
    2 7329996;20903885337417 -52 7329995;-23606048623785 -52 7329964;2635194854281 -50 7329963\
    \x3b-2606448343201 -50 7329961;6248813198635 -52 7329959;-1664084503215 -47 7329958;333623\
    09308697 -52 7329957;5744658218467 -51 7329932;2362135127 -40 7329931;7191067994129 -51 73\
    29929;-6269485339349 -49 7329927;37428047248087 -51 7329926;202408180087 -47 7329925;-2062\
    1640564305 -52 7329924;6526922807993 -51 7329868;6044023557949 -51 7329867;12335948400803 \
    -52 7329865;-13033158808435 -52 7329863;16816575261345 -52 7329862;-28295402048067 -52 732\
    9861;-190473083627 -49 7329860;-1297079708505 -50 7329858;1749597619711 -48 7329836;912461\
    0643427 -51 7329835;10184244731075 -52 7329833;-26794751809663 -52 7329831;9912377660613 -\
    51 7329830;-8847930454539 -49 7329829;1847022669091 -47 7329828;-10736343374765 -51 732982\
    6;21635056558907 -52 7329825;-32730804073919 -52 7327019;-23679303887021 -52 7327017;-3320\
    4308135395 -52 7326956;-1548532352013 -48 7326955;-22592419519927 -51 7326953;-11972244840\
    763 -52 7326952;-8379502945081 -52 7326951;4392555665509 -52 7326921;27753210261417 -52 73\
    26919;-50802286678313 -52 7326891;-44434826129873 -52 7326889;-6622370398699 -52 7326887;1\
    5874514599813 -52 7326886;-4585149329673 -50 7326859;-16915925260463 -52 7326857;-85834939\
    4039 -49 7326855;144517381539 -48 7326854;-26451365869769 -52 7326853;12165487814061 -52 7\
    326852;8269429545009 -52 7326761;24347842726311 -52 7326759;-1363944778889 -50 7326757;114\
    5141995057 -49 7326756;-1398429018581 -52 7326731;12619242211709 -52 7326729;2313025987065\
    7 -51 7326727;-591041759827 -52 7326726;-2678046178323 -51 7326725;-12977955234829 -52 732\
    6724;16518276999777 -52 7326721;13795444357739 -51 7326720;18133691358357 -52 7324971;-736\
    7130451623 -52 7324969;-6726793318707 -51 7324908;6586569571131 -50 7324907;3968085797831 \
    -51 7324905;-11474353716663 -50 7324904;29432077735559 -52 7324903;-14170403916133 -52 732\
    4873;454179900363 -52 7324871;-4845849626465 -52 7324843;-6824494738051 -51 7324841;202665\
    74462039 -52 7324839;17717594584943 -52 7324838;-7908627663809 -52 7324811;6609361122359 -\
    51 7324809;7621293981807 -52 7324807;6325829285711 -52 7324806;14990879153653 -52 7324805;\
    3637624083099 -52 7324804;7306592996253 -52 7324683;8306186527919 -51 7324681;-32118162782\
    17 -51 7324679;-24224380201645 -52 7324678;-25060306785969 -52 7324677;-753173543695 -52 7\
    324676;1623187863755 -52 7324672;50516918173977 -52 7273836;2585885836089 -52 7273835;-295\
    1325371137 -52 7273771;68378420836343 -52 7273769;-34827411315817 -52 7273708;287508980794\
    3 -50 7273707;38950290757193 -51 7273705;68487669334583 -51 7273704;717773967185 -49 72736\
    43;10612311208711 -50 7273641;3139213190845 -48 7273639;9112204991969 -49 7273637;-2489832\
    723611 -50 7273611;5367052760953 -51 7273609;-13109068638553 -51 7273607;-21179974036521 -\
    52 7273605;93381009924257 -52 7273604;-2787991510973 -48 7273548;-509121810355 -51 7273547\
    \x3b2534377948513 -52 7273545;-1355068809085 -50 7273544;7664618212377 -51 7273543;1404891\
    6168931 -51 7273541;-15163897516413 -50 7273540;97525656167055 -52 7273539;-287968310163 -\
    48 7273538;7241108595961 -50 7273515;-1537463527831 -52 7273513;6957255199877 -52 7273511;\
    4912189264125 -51 7273509;964234506263 -52 7273508;-10577347891489 -50 7273506;62929653636\
    439 -52 7273505;1867044781201 -50 7273483;15845977308109 -51 7273481;-2509271844423 -49 72\
    73479;-11268742518133 -52 7273477;-21409603364027 -52 7273476;36571825518505 -52 7273474;-\
    5463943372773 -51 7273473;63457790485155 -52 7273472;-721711896549 -50 7272812;54354046849\
    55 -50 7272811;-12524691193221 -50 7272747;-36885660975699 -52 7272684;27217634255199 -52 \
    7272683;-7896157078475 -52 7272619;75579649870221 -52 7272617;72910024361281 -51 7272615;1\
    8469762069779 -51 7272613;1419342367891 -50 7272587;6178003378477 -49 7272585;146615791348\
    67 -50 7272583;4483875246187 -51 7272581;4520429875499 -52 7272580;29734897306491 -52 7272\
    524;16151469924239 -51 7272523;2173680861655 -52 7272521;-2186210627243 -50 7272520;171294\
    64977755 -51 7272519;-21917664651943 -52 7272517;54664459897815 -51 7272516;-1353300674519\
    3 -51 7272515;3966400238839 -51 7272514;25478750333485 -52 7272491;20038142771887 -51 7272\
    489;160079270385 -48 7272487;14601172921673 -50 7272485;12111942644015 -51 7272484;1308006\
    8593893 -50 7272482;-5615788261715 -52 7272481;18829633168799 -51 7265644;-361898110931 -5\
    1 7265643;2321562209825 -48 7265580;-1408742305831 -50 7265579;16778411088403 -51 7265577;\
    3165335161761 -48 7265547;32624509110071 -51 7265545;10156341494765 -49 7265516;7941039597\
    405 -51 7265515;57151082264839 -51 7265513;36849648612355 -50 7265512;-1577660758385 -51 7\
    265452;59195321222625 -51 7265451;68910800807385 -51 7265449;-4435387545985 -49 7265448;22\
    3161393635 -46 7265447;-99587098467113 -52 7265445;-42565918217515 -52 7265420;-1468832445\
    5355 -52 7265419;-113261046782325 -52 7265417;10985615200789 -51 7265416;29865247887691 -5\
    2 7265415;-76008547385151 -52 7265413;-11176716984653 -51 7265412;19155985858737 -51 72653\
    56;3366183643745 -50 7265355;-22166425138165 -52 7265353;-6630199481077 -48 7265352;-13397\
    99397277 -51 7265351;-38057456598899 -52 7265349;52523490114367 -52 7265348;1835397641571\
    5 -52 7265346;4815825043221 -52 7265324;-35716919755689 -52 7265323;103341931337561 -52 72\
    65321;29139939306155 -51 7265320;17976286125321 -49 7265319;1872151317303 -47 7265317;4504\
    643438297 -50 7265316;7821875478639 -52 7265314;-5577010208227 -50 7265313;24717230920075 \
    -52 7265292;-183505439049 -48 7265291;-28943337576349 -50 7265289;-43573742572363 -51 7265\
    288;-20599307667357 -51 7265287;-4104439585663 -52 7265285;8264932971007 -49 7265284;52983\
    06916795 -52 7265282;-1599709294425 -52 7265281;-211792021951 -46 7265280;-6109256909817 -\
    51 7264620;1052832544087 -50 7264619;-14991611127455 -52 7264556;-34773515307553 -52 72645\
    55;3110831398423 -49 7264492;-18987350385065 -51 7264491;-18130944767 -48 7264428;-3669646\
    227081 -50 7264427;12158278029403 -50 7264425;86172465524129 -52 7264423;42148643021999 -5\
    1 7264421;30993473859649 -52 7264396;-23842291915085 -52 7264395;-847158552425 -50 7264393\
    \x3b-126986271057713 -52 7264391;-69319036964591 -51 7264389;19238022188791 -50 7264388;19\
    692673188069 -50 7264332;30118642319609 -52 7264331;1090930273899 -52 7264329;-13032684688\
    571 -50 7264327;12057272992203 -51 7264325;108771155117 -47 7264324;-1797022078029 -52 726\
    4322;14452859437581 -51 7264300;-4956786399091 -52 7264299;3016418772377 -52 7264297;-1536\
    6059077189 -50 7264295;-25340969163321 -52 7264293;23735639622181 -51 7264292;-11951792103\
    03 -48 7264290;-2951416050781 -52 7264289;269888461426025 -52 7261548;36754108868949 -52 7\
    261483;18345079742545 -49 7261481;321768364270565 -52 7261420;-6477410733611 -52 7261419;3\
    5214782046633 -50 7261417;310610418896195 -51 7261416;-37743924984819 -52 7261415;19641942\
    7252607 -52 7261355;12644928670423 -52 7261353;241447043690481 -52 7261351;92891061411381 \
    -50 7261349;16488478994707 -50 7261323;4939372035083 -51 7261321;178011022184593 -52 72613\
    19;58660824592885 -52 7261317;127291588719155 -52 7261316;3161768680435 -49 7261227;274453\
    37883027 -50 7261225;182729159938857 -52 7261223;-17942897774455 -50 7261221;5153443437281\
    3 -51 7261220;196690554372031 -52 7261217;-69791734523241 -52 7261195;-25692693644141 -51 \
    7261193;20554873496735 -51 7261191;-45893342442479 -51 7261189;8031155584989 -51 7261188;5\
    8058831030133 -52 7261185;81834048987083 -52 7261184;1767520029837 -50 7259435;-2584517336\
    731 -51 7259433;32429814378069 -52 7259372;-15147571638917 -51 7259371;-4397397947733 -52 \
    7259369;-1098772852827 -52 7259368;-3079124292429 -49 7259367;6538148652129 -50 7259307;19\
    594040065139 -52 7259305;2001544047255 -49 7259303;-16651829536595 -52 7259275;-1423152675\
    7355 -52 7259273;18868328801467 -52 7259271;1048665777311 -49 7259269;4701614314115 -51 72\
    59268;19349913634577 -51 7259147;-8334279915179 -51 7259145;-54333138106395 -52 7259143;35\
    61880148689 -50 7259141;-3100452377921 -52 7259140;113095361895 -52 7259136;-1277686226620\
    7 -52 7077164;4424278715051 -51 7077161;12870820302485 -51 7077100;1173366870997 -49 70770\
    99;5226358449723 -49 7077097;3440281690567 -52 7077095;-5334498598427 -51 7077065;-3298899\
    15711 -49 7077063;-5321649464241 -50 7077033;19624585264917 -52 7077031;-5770799808459 -4\
    9 7077030;8602769418161 -51 7077029;-49375459780581 -52 7076972;2624641930841 -50 7076971;\
    -13158267385377 -52 7076969;-12937074353763 -51 7076967;-3848281544477 -51 7076966;-877706\
    282107 -50 7076965;-3065317936031 -51 7076964;103046469723 -46 7076963;-19300905463731 -5\
    1 7076937;2244661292929 -52 7076935;16112908090133 -52 7076934;994433426627 -48 7076933;-1\
    6212880311713 -52 7076931;979682068689 -52 7076930;10531601203983 -52 7076876;90269663993 \
    -49 7076875;14951003417265 -52 7076873;-2853403395161 -50 7076871;13550927225325 -51 70768\
    70;3708103009647 -50 7076869;4931334266911 -49 7076868;52872084756765 -52 7076867;-1516749\
    535661 -51 7076866;-15752160626751 -51 7076865;868479700749 -49 7076864;-3023369932233 -5\
    0 7075116;-61149155263 -44 7075115;-3896119031963 -50 7075113;23504528278475 -52 7075052;4\
    662789373453 -51 7075051;176201623739 -45 7075049;120096461509 -52 7075047;-3524399166871 \
    -50 7075017;4565146900065 -49 7075015;-32311339108991 -52 7074988;21998904791205 -52 70749\
    87;-45992952556307 -52 7074985;16536415396383 -51 7074983;-47895211400513 -50 7074982;-210\
    54012100005 -52 7074981;-6103412542461 -50 7074956;2490691576087 -51 7074955;-227868324579\
    5 -49 7074953;37722990467721 -52 7074951;-1359487286829 -52 7074950;-24948535952171 -50 70\
    74949;-15438931657559 -52 7074948;-68835127015293 -52 7074924;2174058257501 -49 7074923;26\
    82314431921 -49 7074921;29525185518255 -52 7074919;-122001426134509 -52 7074918;-691648217\
    43267 -52 7074917;-62641929093295 -52 7074916;-7794365113491 -51 7074915;-10834551568353 -\
    52 7074892;5193309963067 -51 7074891;24887343787855 -52 7074889;-4756300401849 -52 7074887\
    \x3b-5034470226739 -52 7074886;-9782783499411 -52 7074885;-3424979054095 -52 7074884;-1216\
    424718029 -52 7074883;28367085432717 -52 7074882;-38341530109121 -52 7074828;340348996421\
    7 -51 7074827;-17687404680715 -51 7074825;-1887871852383 -51 7074823;-4956932024215 -50 70\
    74822;-13460980456107 -50 7074821;-34813750845347 -52 7074820;-56206304665955 -52 7074819;\
    29890524551831 -52 7074818;-7990690667373 -52 7074816;-82554491295 -48 7073068;-3449651478\
    43 -51 7073065;233271563215 -51 7073004;-7300716553175 -52 7073001;-548569566001 -50 70729\
    69;-1771487645199 -52 7072967;17348779766103 -52 7072937;9273925485383 -51 7072935;-142805\
    8860149 -48 7072934;17231156624989 -52 7072933;-894858580139 -52 7072876;-6595902833145 -5\
    2 7072875;-12871812203993 -51 7072873;33686737362325 -52 7072871;30902010883955 -52 707287\
    0;18140204534865 -51 7072869;-5071501966393 -50 7072868;12093919044831 -50 7072867;-441174\
    3282315 -51 7072780;-9585842269267 -51 7072779;152923048507 -47 7072777;-10649486543099 -5\
    2 7072775;-2402107603167 -52 7072774;-12113938985521 -51 7072773;-9906971457297 -51 707277\
    2;-71796680830717 -52 7072771;-22724682007165 -52 7072769;87396362313 -47 7072768;18395708\
    363699 -52 7071020;-12400714421 -47 7071017;-11813179590989 -50 7070956;-3410938038791 -5\
    2 7070953;39725792859215 -52 7070921;-6478631323971 -50 7070919;-1953437963343 -50 7070892\
    \x3b-18254216310327 -50 7070889;31538771721477 -52 7070887;-93393241124181 -52 7070886;-67\
    180371408989 -52 7070885;-5886893953335 -52 7070860;30114502445889 -52 7070857;11105321447\
    223 -51 7070855;20812391857879 -51 7070854;-49927799172991 -52 7070853;916841814603 -52 70\
    70852;8962708354237 -52 7070828;113187508888119 -52 7070825;14404550522749 -52 7070823;722\
    75734477083 -51 7070822;4891124800771 -52 7070821;19242611160833 -50 7070820;-319585151033\
    9 -52 7070819;-4872699703625 -52 7070732;8143695002957 -52 7070729;-34519167208497 -52 707\
    0727;64772000919425 -52 7070726;-10530456165687 -52 7070725;-54339120145309 -52 7070724;-1\
    1071014608589 -52 7070723;-33411238219257 -52 7070720;-5313561819583 -51 7060780;605502868\
    57139 -52 7060779;2305770470841 -51 7060716;4075780006073 -51 7060715;6537873044529 -51 70\
    60713;5968827223431 -50 7060711;-6781276948225 -52 7060681;-22361792103471 -52 7060679;225\
    27189313519 -51 7060652;-606898463709 -50 7060651;-4661129611397 -52 7060649;-277359357684\
    71 -52 7060647;-87324897134211 -52 7060646;29485064768313 -52 7060645;-51183765177135 -52 \
    7060588;1264968169951 -47 7060587;18171553665473 -52 7060585;39604291380919 -52 7060583;95\
    46343356641 -51 7060582;-69062452086993 -52 7060581;5317307828693 -49 7060579"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.rows.drop 5351).take 426) =
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice010.rows ++
        EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice011.rows).drop 231).take
        426 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.more
    (PrefixCheck000325.two 231 426 (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice010.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice011.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice014.rows
  exact PrefixCheck000325.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows.drop 5678).take 177) =
      (EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice011.rows.drop 46).take 177
        := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.one 46 177
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice011.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice013.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 603
    (certificateNumeral% "713370427673890174338194585679469464526656067598369842460456563865815\
    7588980678165684977300971668113975432889995111539589244079739446316729742852065916695161\
    0067909700785249683816974934085151117708152584270359481778875269484610790165385579506690\
    56604985232238206646315961231358287218728140411699942972893864")
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.rows.drop 5351).take 426)
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows.drop 5678).take 177) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice015
end

section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice016



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-9732602589123 -52 7060556;1424335338\
    7517 -51 7060555;-6536957035843 -52 7060553;-5605331159711 -52 7060551;-28742374874781 -5\
    2 7060550;-27682689433157 -52 7060549;955633216775 -48 7060547;-11857695768501 -52 7060546\
    \x3b-1573288071021 -49 7060521;-200868910517 -48 7060519;-22213678307269 -52 7060517;16171\
    89000779 -51 7060515;4835493782305 -51 7060514;-11978263023337 -51 7060492;56473130599009 \
    -52 7060491;379159730393 -49 7060489;-1257877986643 -51 7060487;-11268489416795 -51 706048\
    6;1373867272337 -52 7060485;-28783198169417 -52 7060483;-2431776582157 -52 7060482;2545939\
    915305 -51 7060481;-3574855088771 -52 7060480;2530244704459 -50 7058732;28670627620885 -5\
    2 7058731;-4375124868489 -52 7058668;-9959471996951 -52 7058667;2688223189681 -50 7058665;\
    2028690656035 -51 7058663;3038658494219 -52 7058633;20903885337417 -52 7058631;-2606448343\
    201 -50 7058604;6248813198635 -52 7058603;-23606048623785 -52 7058601;2635194854281 -50 70\
    58599;-1664084503215 -47 7058598;33362309308697 -52 7058597;7191067994129 -51 7058540;-626\
    9485339349 -49 7058539;5744658218467 -51 7058537;2362135127 -40 7058535;37428047248087 -5\
    1 7058534;202408180087 -47 7058533;-20621640564305 -52 7058531;12335948400803 -52 7058508;\
    -13033158808435 -52 7058507;6526922807993 -51 7058505;6044023557949 -51 7058503;1681657526\
    1345 -52 7058502;-28295402048067 -52 7058501;-190473083627 -49 7058499;-1297079708505 -50 \
    7058498;10184244731075 -52 7058444;-26794751809663 -52 7058443;1749597619711 -48 7058441;9\
    124610643427 -51 7058439;9912377660613 -51 7058438;-8847930454539 -49 7058437;184702266909\
    1 -47 7058435;-10736343374765 -51 7058434;21635056558907 -52 7058432;22060606700579 -52 70\
    11628;2345327919537 -48 7011625;14430139105577 -52 7011564;2875089807943 -50 7011563;10171\
    658440377 -50 7011561;2585885836089 -52 7011559;5168185279929 -49 7011497;61875815539473 -\
    52 7011495;-27290383883791 -52 7011493;-1139338105493 -49 7011436;47792009917767 -52 70114\
    35;-9711694719355 -52 7011433;-33292595183069 -52 7011431;-1970793359179 -52 7011429;45649\
    29709135 -51 7011428;26452781621953 -52 7011427;-6299696658455 -49 7011401;3577748201011 -\
    50 7011399;-1871319055423 -51 7011397;24109403555487 -52 7011395;-287968310163 -48 7011394\
    \x3b10531133121601 -52 7011340;12821014466623 -51 7011339;-28401744020931 -52 7011337;-318\
    67927942197 -51 7011335;18534329522341 -51 7011333;13798553094825 -51 7011332;-12748290094\
    15 -51 7011331;2275034129197 -48 7011330;20691857977751 -52 7011329;-631768462965 -52 7011\
    328;-50270212546741 -52 7009580;-36885660975699 -52 7009579;-3837952112635 -52 7009577;-27\
    85379000589 -51 7009516;27217634255199 -52 7009515;-5997461991271 -51 7009513;543540468495\
    5 -50 7009511;76567629240215 -52 7009452;72910024361281 -51 7009451;-8448512668631 -52 700\
    9449;2768747188051 -49 7009447;44920030078455 -52 7009445;-11358049068565 -51 7009420;-218\
    6210627243 -50 7009419;-14499654322123 -52 7009417;-17153774262847 -52 7009415;62912781953\
    991 -52 7009413;-2090324064863 -50 7009412;69676026169887 -52 7009388;14661579134867 -50 7\
    009387;-35576951106221 -52 7009385;31589344126363 -52 7009383;80110095285951 -52 7009381;-\
    15797965935559 -51 7009380;39349259390235 -52 7009379;-12927699993131 -52 7009356;17129464\
    977755 -51 7009355;30631587737667 -52 7009353;16151469924239 -51 7009351;-5597148654949 -5\
    0 7009349;-4472340315643 -50 7009348;20580168543637 -50 7009347;3966400238839 -51 7009346;\
    36610432480697 -52 7009292;160079270385 -48 7009291;38127598124363 -52 7009289;21410438919\
    849 -51 7009287;50390532042045 -52 7009285;-7863159695551 -51 7009284;22386550012645 -50 7\
    009283;42087801102057 -52 7009282;-1857929331785 -50 7009280;12476858157367 -50 7007532;-1\
    957589373781 -52 7007529;-9356253269761 -51 7007468;9857187294897 -52 7007465;-58469519710\
    177 -52 7007401;4518244673601 -52 7007399;-5860636864349 -50 7007397;-8903788556605 -50 70\
    07340;-105961161813693 -52 7007339;-13983703328611 -51 7007337;2931401895957 -48 7007335;-\
    635252823765 -47 7007333;-24425693982733 -52 7007332;9694021478005 -50 7007331;66544583431\
    535 -52 7007244;13508410647739 -52 7007243;23351834911005 -51 7007241;-2498304354659 -52 7\
    007239;-4697957940453 -50 7007237;-19764926262457 -50 7007236;215182092707425 -52 7007235;\
    -30077672831899 -50 7007233;24759745307675 -52 7007232;-5148965127699 -50 7005484;44281600\
    26855 -52 7005481;640090784817 -52 7005420;-13972369277249 -52 7005417;46061915345203 -52 \
    7005356;-1858213433197 -52 7005353;10591078631911 -52 7005351;4068005799123 -50 7005349;-1\
    274298819837 -50 7005324;-15532290546359 -51 7005321;-19056257739907 -51 7005319;-24780753\
    032639 -52 7005317;-32699223743201 -52 7005316;-23922813362173 -52 7005292;-3993326695045 \
    -48 7005289;-3558080246295 -52 7005287;19903809773989 -51 7005285;-9525007634907 -51 70052\
    84;4340828245723 -50 7005283;-8339484870133 -52 7005196;-875147512195 -51 7005193;26303421\
    698609 -52 7005191;14354432874865 -50 7005189;-5607217885389 -52 7005188;24972506024715 -5\
    2 7005187;34746649260169 -52 7005184;470225843039 -49 6995340;2867024000097 -50 6995308;-2\
    2708453182777 -51 6995244;-24025513149259 -50 6995243;-1352645043435 -51 6995180;794103959\
    7405 -51 6995179;26925100041331 -51 6995177;-361898110931 -51 6995175;-20491829648001 -51 \
    6995116;-11132046780679 -49 6995115;8052350209471 -51 6995113;6554446039577 -50 6995111;-2\
    4440859030331 -52 6995109;-107264043615453 -52 6995052;-76017689983467 -52 6995051;8748228\
    69793 -52 6995049;-8627972461305 -52 6995047;-80545646228003 -52 6995045;-138239847489 -4\
    8 6995043;29189980381057 -52 6995020;-1339799397277 -51 6995019;-12146652264637 -50 699501\
    7;3366183643745 -50 6995015;5987101427467 -52 6995013;86338777574383 -52 6995011;183539764\
    15715 -52 6995010;16404488629379 -51 6994988;-5035463112605 -49 6994987;-5654827848005 -5\
    2 6994985;10621527271927 -50 6994983;-11791266712713 -52 6994981;35359154595531 -51 699497\
    9;66267915777943 -52 6994978;-5309301161941 -49 6994977;-102088838301645 -52 6994956;-6606\
    138693945 -48 6994955;56479188480655 -52 6994953;18790806823849 -52 6994951;2005401292392\
    9 -51 6994949;-14644215769549 -51 6994947;33727002908213 -52 6994946;13143136880331 -52 69\
    94945;18216084424997 -50 6994944;-14991611127455 -52 6993196;3110831398423 -49 6993195;-34\
    773515307553 -52 6993132;-18987350385065 -51 6993131;-6109256909817 -51 6993129;1052832544\
    087 -50 6993127;12158278029403 -50 6993068;86172465524129 -52 6993067;-18130944767 -48 699\
    3065;-3669646227081 -50 6993063;42148643021999 -51 6993061;-847158552425 -50 6993004;-1269\
    86271057713 -52 6993003;30993473859649 -52 6993001;-23842291915085 -52 6992999;-6931903696\
    4591 -51 6992997;19238022188791 -50 6992995;1090930273899 -52 6992972;-13032684688571 -50 \
    6992971;19692673188069 -50 6992969;30118642319609 -52 6992967;12057272992203 -51 6992965;1\
    08771155117 -47 6992963;-1797022078029 -52 6992962;3016418772377 -52 6992908;-153660590771\
    89 -50 6992907;14452859437581 -51 6992905;-4956786399091 -52 6992903;-25340969163321 -52 6\
    992901;23735639622181 -51 6992899;-1195179210303 -48 6992898;-2951416050781 -52 6992896;-1\
    1102513521599 -49 6991244;15570927250577 -51 6991212;280274537513 -48 6991148;-26051189431\
    773 -51 6991147;6454603966015 -50 6991084;15302772169215 -51 6991081;8872795608579 -50 699\
    1020;2198805322989 -50 6991019;23462950438781 -51 6991017;-1048223368979 -49 6991015;-2433\
    773815641 -51 6991013;-46288669493989 -51 6990956;-24699710995021 -50 6990955;-19854339099\
    19 -51 6990953;22256529243289 -50 6990951;2825109846779 -47 6990949;7267294509143 -49 6990\
    947;-12689973001613 -50 6990892;44133514319733 -50 6990891;1317846709801 -49 6990889;11129\
    206771457 -51 6990887;41222899553623 -51 6990885;10036810034071 -49 6990883;-2495772758144\
    9 -50 6990881;-22671338523045 -50 6990860;9931681385379 -51 6990859;-37648857915293 -51 69\
    90857;7650682033773 -50 6990855;19677585803179 -51 6990853;-17844760226351 -50 6990851;-42\
    04214483829 -48 6990849;-15822074185729 -49 6990848;-1033853278319 -52 4193323;-3444266148\
    833 -52 4193315;3997480250539 -51 4193314;102471037775 -51 4193313;1444198393719 -52 41926\
    19;-17862409170267 -51 4192363;-52178554226543 -51 4192361;49316371490875 -51 4192360;5227\
    9592102323 -52 4192356;16805247579317 -50 4192355;3616176410471 -50 4192299;-4241885412834\
    1 -52 4192296;5741318709315 -50 4192295;4574145903215 -50 4192294;-4085430131365 -51 41922\
    91;833576079155 -47 4192290;-8658842229161 -52 4192289;880168167247 -49 4062571;-132237936\
    22753 -52 4062475;4215806573083 -51 4062411;-48793793445343 -52 4062315;7525749519375 -52 \
    4062313;9283739904151 -51 4062312;-313571183755 -48 4062310;6900263133585 -49 4062308;1770\
    0433923915 -50 4062307;6301468073041 -52 4062283;19097504726873 -52 4062280;-163156668158\
    7 -49 4062278;-24319514107129 -52 4062275;-6950245849655 -51 4062274;931589731453 -51 4062\
    251;-19967914568219 -51 4062248;1566807609499 -52 4062246;-188992715413 -52 4062243;220237\
    10051273 -52 4062242;-30910022909349 -52 4062241;-5031918027407 -52 4062219;1982718773837\
    1 -51 4062211;-7907780527339 -51 4062210;-6599505799869 -52 4062209;2822407457571 -51 4061\
    547;-8637396937371 -52 4061451;132716671915 -52 4061387;8570897075383 -51 4061291;-1032833\
    14240941 -52 4061289;-12752815341253 -50 4061288;-171951335827245 -52 4061286;161657853517\
    85 -52 4061284;17433994685971 -51 4061283;5247519786337 -52 4061259;27611794685915 -51 406\
    1256;312645898421 -46 4061254;-43565047333475 -52 4061251;54374987440169 -52 4061250;-1571\
    4289938155 -51 4061227;-64038752276441 -52 4061224;-49279461245 -46 4061222;-8482939080283\
    9 -52 4061219;-18108233849319 -52 4061218;-1595484465863 -52 4061217;-1208718837001 -52 39\
    97035;-8882018157115 -52 3996939;19933230914727 -52 3996779;-2799011476419 -49 3996777;671\
    2546149247 -52 3996776;6163776640913 -51 3996772;18326069097715 -51 3996771;-223216880003\
    3 -50 3996715;4092941884225 -52 3996712;-6068205129913 -50 3996707;2515514913333 -50 39967\
    06;4873265453427 -51 3996705;1810593302117 -52 3996683;4325959019789 -51 3996675;-16296271\
    854055 -52 3996673;109566229901 -48 3996011;-6048144805667 -52 3995915;33895495778281 -52 \
    3995755;-75464326896735 -52 3995753;-7106050724997 -50 3995752;44010710905979 -51 3995748;\
    -18953881871467 -50 3995747;2812797691677 -50 3995691;4920140859015 -51 3995688;3508215538\
    2939 -51 3995683;580752611103 -50 3995682;2568972281189 -50 3995681;-6203841920295 -52 314\
    5067;7703670157535 -52 3144971;-2263952957843 -50 3144907;-47082706674505 -52 3144875;7015\
    15440895 -46 3144872;-6841191190577 -49 3144870;8389657538397 -52 3144869;7083330077259 -5\
    2 3144811;483363364117 -52 3144809;1495823204549 -50 3144808;40736535092777 -52 3144806;-4\
    9642498911557 -52 3144805;4612736457733 -51 3144804;8505839022017 -52 3144803;111586376992\
    9 -49 3144747;-9963022136201 -52 3144744;16594419759021 -52 3144743;3196345405357 -52 3144\
    742;-15484614890507 -52 3144741;1610419204993 -49 3144739;-10636455438177 -52 3144738;1062\
    8048085281 -52 3144737;-229982326363 -51 3144715;-24906094871311 -52 3144709;212587290035\
    1 -50 3144707;17078626157877 -52 3144705;3426836331143 -52 3144043;-7510098907639 -52 3143\
    947;-3135393947537 -52 3143883;-10744283399699 -52 3143851;-52785716399803 -52 3143848;-53\
    371785148325 -51 3143846;77819930737961 -52 3143845;-3962579080759 -49 3143787;-8648312702\
    6483 -52 3143785;24631520262839 -50 3143784;-5054721753439 -52 3143782;18899327156789 -52 \
    3143781;28504997059671 -52 3143780;31694852545249 -51 3143779;16881642266179 -52 3143723;3\
    1483215121555 -52 3143720;840056053063 -46 3143719;8180095771687 -52 3143718;-118015881562\
    351 -52 3143717;55205047741931 -52 3143715;1700969001377 -47 3143714;18187593260057 -52 31\
    43713;1188460435489 -50 3013995;-19473954674099 -52 3013899;4355501344777 -50 3013897;4424\
    278715051 -51 3013896;11751309349513 -52 3013835;-1313607060847 -52 3013832;-2031658578802\
    7 -52 3013803;10952325485057 -50 3013800;-86252672905611 -51 3013798;-15588336908119 -52 3\
    013797;-64381082339741 -52 3013739;2320163713589 -51 3013737;-1703711004871 -49 3013736;38\
    308110096893 -51 3013734;8459770397323 -50 3013733;27571893408653 -51 3013732;488902881136\
    7 -48 3013731;-19214889428069 -52 3013707;33834145775151 -52 3013704;4240894179001 -52 301\
    3702;27500779538547 -51 3013701;-5653674472243 -49 3013699;2228247378697 -51 3013698;51831\
    18754537 -51 3013675;-62720089561451 -52 3013672;2182955861867 -49 3013670;-6082173941797 \
    -51 3013669;-8065298929459 -52 3013667;7955184849667 -51 3013666;-4972401562705 -51 301366\
    5;1851204944605 -50 3013643;4917921215743 -51 3013640;5967779372461 -51 3013638;-156115106\
    68877 -51 3013637;92401405730309 -52 3013635;-1579132025575 -50 3013634;4416041524813 -51 \
    3013633;538912240629 -50 3013632;1572440150893 -52 3012971;329489186289 -51 3012875;215726\
    7713853 -51 3012811;-105980715363997 -52 3012779;-8489068565 -38 3012776;-8028607291717 -4\
    9 3012774;128595905607319 -52 3012773;8541937942115 -50 3012715;14031373121 -44 3012713;-5\
    805016627263 -49 3012712;-49218904013357 -51 3012710;-237691019353945 -52 3012709;43584335\
    190983 -51 3012708;50380900551745 -52 3012707;7310651636903 -52 3012683;1391264393149 -47 \
    3012680;41466484131593 -52 3012678;37388719049603 -52 3012677;-29088857627853 -50 3012675;\
    25556087629683 -51 3012674;-15940253246011 -51 3012651;-82537653767669 -52 3012648;-115884\
    8907827 -51 3012646;-1282462763723 -52 3012645;-27578362806985 -51 3012643;2115112821389 -\
    50 3012642;10653563925931 -52 3012641;-1619879563951 -52 3011851;2471330329 -47 3011849;-3\
    896119031963 -50 3011848;16323105660323 -52 3011784;-8549893740797 -50 3011755;-1055022761\
    597 -49 3011752;-129287560815217 -52 3011750;-36208210225269 -52 3011749;-38415402873101 -\
    52 3011691;9391545207701 -50 3011689;-2278683245795 -49 3011688;-3093060171073 -52 3011686\
    \x3b-74679735654915 -52 3011685;-4450708566821 -51 3011684;-15438931657559 -52 3011683;-34\
    886954798831 -52 3011659;17485104526301 -51 3011656;-9318601382927 -49 3011654;-7258649362\
    8465 -52 3011653;-60057587936155 -52 3011651;1270921047017 -52 3011650"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.rows.drop 5777).take 414) =
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice011.rows ++
        EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice012.rows).drop 145).take
        414 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.two 145 414
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice011.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice012.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice014.rows
  exact PrefixCheck000325.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows.drop 5855).take 202) =
      (EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice011.rows.drop 223).take 202
        := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.one 223 202
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice011.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice012.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice013.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 616
    (certificateNumeral% "272498730261621189812369437963430465164978606715306684459626276737698\
    2628512473971213707987057254305489138776965238385385665202597965229299739507495151747430\
    7317620760110537332218492799197018357753411065145628192260247472406641053463401042268864\
    472322410054660065852205610474961313214433590575754")
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.rows.drop 5777).take 414)
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows.drop 5855).take 202) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice016
end

section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice017



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-3061116864397 -49 3011595;-541875699\
    32337 -52 3011592;-20332864545431 -52 3011590;-21544373412015 -52 3011589;-9997244886431 -\
    52 3011587;-40755285657381 -52 3011586;4245192852471 -52 3011584;233271563215 -51 2997547;\
    -82554491295 -48 2997515;-7300716553175 -52 2997513;-344965147843 -51 2997512;-17714876451\
    99 -52 2997449;-548569566001 -50 2997448;12213741818283 -52 2997419;9273925485383 -51 2997\
    417;1283759486955 -50 2997416;-1428058860149 -48 2997414;17231156624989 -52 2997413;291831\
    1239281 -52 2997355;-6595902833145 -52 2997353;13095731667211 -52 2997352;6536033346665 -5\
    0 2997350;23983273807403 -52 2997349;779800415541 -48 2997347;-6995295123675 -51 2997323;3\
    3686737362325 -52 2997321;-28661935647267 -52 2997320;4757877497295 -52 2997318;1229713526\
    2327 -52 2997317;-5071501966393 -50 2997315;8974717382667 -50 2997314;-9585842269267 -51 2\
    997289;-7169152785227 -51 2997288;-15105252295749 -52 2997285;-6321684804423 -50 2997283;-\
    11175304338159 -52 2997282;43084523483 -45 2997259;-10649486543099 -52 2997257;15292304850\
    7 -47 2997256;-2402107603167 -52 2997254;-9122625675293 -52 2997253;-8638638576435 -52 299\
    7251;-46509941613025 -52 2997250;-22724682007165 -52 2997249;87396362313 -47 2997248;-3441\
    654388583 -48 2995371;31538771721477 -52 2995369;-67180371408989 -52 2995365;312720360259\
    1 -50 2995307;-25403111173431 -51 2995305;30114502445889 -52 2995304;-26669368605891 -51 2\
    995301;520018953131 -52 2995299;8962708354237 -52 2995275;-9873586325179 -49 2995273;15481\
    2292603877 -52 2995272;72275734477083 -51 2995270;-21023400495113 -52 2995269;116696237502\
    547 -52 2995267;-3195851510339 -52 2995266;-4872699703625 -52 2995211;-5631202921773 -49 2\
    995205;-2887214071397 -48 2995203;13425246577709 -50 2995202;-33411238219257 -52 2995200;1\
    0515483606045 -50 2948459;7829809319153 -52 2948363;10170304096547 -51 2948361;7147214035\
    1 -49 2948360;-7235727857949 -51 2948267;-38792661716435 -52 2948264;-7921367390491 -51 29\
    48261;8994608427617 -52 2948203;-9140747251145 -52 2948201;-30145671541859 -52 2948200;289\
    50681685329 -52 2948197;24464011501643 -52 2948196;10302557982055 -52 2948195;103834524157\
    05 -52 2948139;-15003881681109 -52 2948136;-8188188036961 -50 2948133;55599318576277 -52 2\
    948131;3026749332615 -48 2948130;75127082902537 -52 2948129;4568102905087 -50 2948107;-128\
    09868133497 -52 2948104;23542187837065 -52 2948101;23846979457631 -51 2948099;947954083913\
    5 -52 2948097;30464644018635 -52 2948096;305043973037 -48 2947435;-294856126641 -48 294733\
    9;37804855586567 -52 2947243;11299249315631 -51 2947240;8865475499929 -51 2947237;52181506\
    32691 -51 2947179;-91824456344945 -52 2947177;-43250555795071 -52 2947176;106767635018271 \
    -52 2947173;-1216310821689 -52 2947172;-57521997169767 -52 2947171;18627993138501 -52 2947\
    115;-9647367673181 -51 2947112;175100592640843 -52 2947109;-11715548765391 -50 2947107;-29\
    747073280321 -52 2947106;-12094315392927 -52 2947105;-5742205775035 -52 2944267;-455403819\
    8173 -51 2944265;-3837952112635 -52 2944264;493989684997 -51 2944171;5399405478563 -50 294\
    4168;7980505938897 -52 2944165;-9454369747979 -50 2944107;-16257083831671 -52 2944105;-144\
    99654322123 -52 2944104;31220925993069 -51 2944101;4588326113907 -51 2944100;-209032406486\
    3 -50 2944099;20251999142071 -52 2944043;-4832488225711 -51 2944040;71142344793577 -52 294\
    4037;-7325522186525 -49 2944035;2176801844671 -48 2944033;-3465853063077 -52 2944011;34668\
    57851911 -48 2944008;-8014159644647 -52 2944005;-25958792664617 -52 2944003;3266115738127\
    5 -51 2944001;-1815929065425 -52 2944000;1015023097085 -50 2932075;-692008288925 -48 29320\
    11;-935992624911 -49 2931979;40351493328007 -52 2931977;-512350338675 -52 2931976;-3991161\
    4632685 -52 2931883;-19973187153291 -52 2931881;-26581928540327 -51 2931880;-2531453818199\
    5 -51 2931877;3428006528461 -50 2931819;-56031556835127 -52 2931817;6961039917171 -52 2931\
    816;-35057765108959 -52 2931813;-1545732134421 -51 2931811;-78710096077491 -52 2931755;-18\
    516609571307 -52 2931753;-14706677445551 -50 2931752;-145963195158475 -52 2931749;-3115972\
    5167971 -52 2931747;-35159202375827 -52 2931746;2435814766281 -51 2931745;-56889044323013 \
    -52 2931723;-9189756071729 -52 2931721;-28437541873733 -51 2931720;-21525494053897 -51 293\
    1717;-41079624332619 -52 2931715;-90362745457705 -52 2931713;-26332689081943 -52 2931712;6\
    40090784817 -52 2927915;-5148965127699 -50 2927883;-13972369277249 -52 2927881;44281600268\
    55 -52 2927880;46061915345203 -52 2927787;10591078631911 -52 2927785;-1858213433197 -52 29\
    27784;4068005799123 -50 2927781;-1274298819837 -50 2927723;-19056257739907 -51 2927721;-15\
    532290546359 -51 2927720;-24780753032639 -52 2927717;-32699223743201 -52 2927715;-23922813\
    362173 -52 2927659;-3558080246295 -52 2927657;-3993326695045 -48 2927656;19903809773989 -5\
    1 2927653;-9525007634907 -51 2927651;4340828245723 -50 2927649;-8339484870133 -52 2927627;\
    26303421698609 -52 2927625;-875147512195 -51 2927624;14354432874865 -50 2927621;-560721788\
    5389 -52 2927619;24972506024715 -52 2927617;34746649260169 -52 2927616;-6203841920295 -52 \
    2620779;7703670157535 -52 2620683;-2263952957843 -50 2620619;-35478190912009 -52 2620555;4\
    5380351581397 -52 2620552;-25102363665397 -51 2620550;-14659349102951 -52 2620549;83896575\
    38397 -52 2620548;-4521185685237 -52 2620523;1495823204549 -50 2620520;36211732898955 -52 \
    2620518;-6439419223285 -50 2620516;8505839022017 -52 2620515;9960763437751 -52 2620459;-99\
    63022136201 -52 2620456;16594419759021 -52 2620455;3196345405357 -52 2620454;506541334275\
    3 -52 2620452;-4222408444483 -52 2620451;-18631415939255 -52 2620450;10423106009731 -52 26\
    20449;-229982326363 -51 2620427;-19709816613965 -52 2620420;1653606672029 -51 2620419;1707\
    8626157877 -52 2620417;123914871089 -48 2619755;6807049324013 -52 2619659;1427577089563 -5\
    2 2619595;-14124072314209 -52 2619531;-2181983435825 -48 2619528;-36987817039449 -52 26195\
    26;-3671059002115 -50 2619525;77819930737961 -52 2619524;-864146702835 -49 2619499;-533309\
    65197 -51 2619496;-4526508215769 -52 2619494;9808968122597 -52 2619492;-1915642613385 -51 \
    2619491;-2146034412805 -52 2619435;3618102455025 -52 2619432;7699578139693 -50 2619431;-10\
    116487841173 -52 2619430;-86474147363489 -52 2619428;31834173805799 -52 2619427;4336964611\
    11 -46 2619426;13423217744609 -51 2619425;5430458769769 -49 2606443;-25573130257877 -51 26\
    06347;52660856418407 -52 2606344;20013823980999 -51 2606283;9429990414989 -49 2606280;-298\
    762834715 -50 2606279;96220322875067 -51 2606278;-12845837362543 -50 2606219;2883425259680\
    3 -51 2606216;2535847409175 -51 2606214;78398785533247 -52 2606213;-23490546183011 -51 260\
    6091;47305522883127 -51 2606088;95917577082317 -51 2606086;21218390121263 -50 2606084;1000\
    06620576159 -52 2606080;-4771125465499 -52 2489611;-571875899005 -50 2489608;331969620334\
    7 -52 2489544;42653194285151 -52 2489480;-34797068568351 -51 2489478;1613639815769 -51 248\
    9477;-13422804272591 -51 2489476;-8612157084689 -50 2489419;-2877445532123 -49 2489416;358\
    03113050609 -52 2489414;20975336426275 -51 2489412;-26476062888709 -52 2489411;10433679772\
    131 -51 2489410;-17839849259385 -52 2489355;1062882255771 -49 2489352;15896839285437 -52 2\
    489350;-10697239811531 -51 2489348;-9307917291131 -50 2489347;-30569654440077 -52 2489346;\
    804215619781 -47 2489345;20965219783939 -52 2489344;9296375309949 -52 2487563;-40723747642\
    49 -52 2487560;4181818755791 -52 2487496;-32209553609043 -52 2487435;-13741777975971 -49 2\
    487432;70723978089 -51 2487430;-4277733834625 -51 2487429;128595905607319 -52 2487428;-535\
    1564395531 -51 2487403;1031565925283 -51 2487400;21457146632649 -52 2487398;-159520298968\
    9 -51 2487396;-3262812180803 -52 2487395;1142782086727 -50 2487371;20979466061465 -52 2487\
    368;9143221510617 -52 2487366;-79066333327257 -51 2487364;-8052814537239 -50 2487363;15512\
    911179803 -52 2487362;-4624725372807 -50 2487307;-14122706741 -47 2487304;418093852013 -5\
    1 2487302;-602567308905 -50 2487300;26568685134875 -52 2487299;15400235830383 -51 2487298;\
    6124524195897 -51 2487296;-1145267079113 -51 2424075;674698598061 -52 2424072;-60055018380\
    33 -50 2423944;21451066454399 -52 2423941;-27055750438081 -52 2423940;1513663252471 -52 24\
    23819;2278985894845 -52 2423816;-1980372961787 -48 2423812;27091717247239 -52 2423811;1065\
    9346362291 -51 2423809;-3876565726449 -51 2423808;6108679473 -43 2415979;1330446779411 -5\
    2 2415883;36886542521255 -52 2415755;1559592295763 -50 2415752;-20047737773937 -51 2415749\
    \x3b8865475499929 -51 2415748;7376802371793 -52 2415659;-3641877133049 -49 2415656;4660815\
    0830023 -51 2415652;-32070083724733 -52 2415650;-22370204517683 -52 2415649;-2254088144758\
    7 -52 2415627;-14826352895083 -52 2415624;28812688966249 -51 2415620;-35142214846645 -52 2\
    415617;18293530316101 -52 2415616;6527981601463 -52 27023795262849025;5226183477387 -51 27\
    023794860195848;10541319844973 -52 27023794860195841;-3625804639563 -52 27023794858098689;\
    325373326859 -49 27023794856001544;-18849321942663 -52 27023794856001537;-26804144858053 -\
    52 27023794849710081;6228931058461 -51 27023794847612936;970270362451 -51 2702379484761292\
    9;2317855692435 -51 27023794726010880;-34701534783 -45 27023794725978624;691350003017 -51 \
    27023794725978176;7549659066049 -51 27023794725978113;-21571336994541 -52 2702379472597811\
    2;-99343909665 -48 27023794721783816;3346189748045 -52 27023794721783809;-8870997055897 -5\
    2 27023794719686657;20040553504915 -52 27023794717589505;-4327945079883 -52 27023794713427\
    968;-7704952131319 -52 27023794713395712;449542577335 -49 27023794713395264;3551083261065 \
    -51 27023794713395208;-67531885951 -50 27023794713395201;10874111918303 -52 27023794713395\
    200;-754100926477 -51 27023794711330816;4759626298087 -51 27023794711298112;-2890509708844\
    7 -52 27023794711298049;1829836175589 -50 27023794711298048;287926055675 -49 2702379470923\
    3664;3005112830479 -51 27023794709201408;-1579864773345 -52 27023794709200960;232598742936\
    59 -52 27023794709200897;325834992853 -52 27023794709200896;-874155739663 -50 270237946588\
    69249;1173089045927 -49 27023794646286344;-465233732923 -48 27023794646286337;-65126601077\
    9 -51 27023794642092033;5322241155107 -52 27023793115369472;5960948036645 -52 270237931153\
    65440;17125311992807 -52 27023793115365377;-6418140680895 -50 27023793115365376;4320863178\
    0671 -52 27023792712744960;6945790924727 -50 27023792712716288;17452894394745 -52 27023792\
    712712256;-9830207126771 -51 27023792712712200;7962407551965 -49 27023792712712193;-107461\
    734440109 -51 27023792712712192;-1612541767917 -50 27023792710619136;19102520481493 -51 27\
    023792710615104;23212739177823 -51 27023792710615041;-223908020059265 -52 2702379271061504\
    0;-9041723598637 -52 27023792708521984;-6735713211495 -50 27023792708517952;-5116370254892\
    5 -52 27023792708517896;-2256797005135 -51 27023792708517889;39530715448031 -50 2702379270\
    8517888;1984733112337 -52 27023792702259200;11985873794763 -52 27023792702226496;-16140266\
    433861 -52 27023792702226433;-71590438746901 -52 27023792702226432;-433344846123 -52 27023\
    792700162048;-5246348236935 -51 27023792700129344;823329255093 -49 27023792700129288;-1710\
    2220021999 -52 27023792700129281;16458641238049 -50 27023792700129280;702882528133 -47 270\
    23792578527232;9609295326673 -51 27023792578498560;25464882400459 -52 27023792578494976;-2\
    056516592023 -51 27023792578494528;25292037497211 -52 27023792578494465;-14461250353021 -5\
    0 27023792578494464;-16318026247757 -52 27023792574332928;743041187813 -48 270237925743042\
    56;85369413381275 -52 27023792574300672;4994509495665 -51 27023792574300224;-887799564844\
    1 -51 27023792574300168;-4081613882691 -49 27023792574300161;9339123061453 -52 27023792574\
    300160;-6021187237355 -52 27023792572207104;6084940401093 -52 27023792572203072;-668959925\
    93755 -52 27023792572203009;67668121755549 -52 27023792572203008;12618846334507 -52 270237\
    92570109952;12271517243139 -52 27023792570106368;802144777769 -51 27023792570105920;257112\
    86546259 -51 27023792570105857;6764440992697 -51 27023792570105856;-26045137229523 -51 270\
    23792565944320;75521191243303 -52 27023792565912064;11491494613489 -52 27023792565911616;-\
    7233089412377 -50 27023792565911560;-61076878211071 -52 27023792565911553;-2016181325763 -\
    50 27023792565911552;-11634470471085 -52 27023792563847168;-6887519292485 -52 270237925638\
    14464;5507638287439 -52 27023792563814401;57790793594511 -52 27023792563814400;38151874217\
    03 -52 27023792561750016;5873179405581 -51 27023792561717760;23569968061109 -52 2702379256\
    1717312;-7878154988767 -52 27023792561717249;-13814533207677 -52 27023792561717248;8175062\
    46311 -51 27023657823928320;-983888746143 -49 27023657823896064;7826073639827 -51 27023657\
    823895616;-59848217939235 -52 27023657823895553;35032938426405 -52 27023657823895552;-1460\
    20327941 -45 27023657689710592;973802514923 -50 27023657689678336;-7581369254609 -51 27023\
    657689677888;973461903657 -47 27023657689677832;5540346415 -41 27023657689677825;-42842738\
    01255 -50 27023657689677824;-2832452651341 -52 27023657555492864;2824006954639 -51 2702365\
    7555460608;-12262892474373 -52 27023657555460160;-7879041444541 -52 27023657555460097;-446\
    2785076461 -49 27023657555460096;-228519417711 -51 27023657421275136;-17975802150321 -52 2\
    7023657421242880;4122783744531 -51 27023657421242432;1774791607375 -46 27023657421242376;-\
    35332550341041 -52 27023657421242369;-34851301858013 -50 27023657421242368;7707860463827 -\
    52 27023657419177984;-112008077 -36 27023657419145728;-75647699603 -45 27023657419145280;-\
    10937063844211 -52 27023657419145224;-33163304332827 -52 27023657419145217;50269663801731 \
    -52 27023657419145216;17706223478739 -52 27023657417080832;-21055475219967 -52 27023657417\
    048576;2546864272361 -49 27023657417048128;-23865700162679 -51 27023657417048072;514452004\
    063 -51 27023657417048065;22757809458157 -51 27023657417048064;-6191552607655 -51 27023657\
    412886528;-291364935617 -49 27023657412854272;-12165778988211 -52 27023657412853824;543580\
    4775347 -49 27023657412853768;-53868760607563 -52 27023657412853761;50860525878435 -52 270\
    23657412853760;7152862333735 -51 27023657410789376;-3021624562331 -50 27023657410757120;92\
    10575226189 -52 27023657410756672;4939106034207 -52 27023657410756609;27202468893509 -51 2\
    7023657410756608;-702680088821 -52 27023657408692224;-23849955281351 -52 27023657408659968\
    \x3b-4549710290675 -52 27023657408659520;-57692064532787 -52 27023657408659464;-1906212270\
    2647 -52 27023657408659457;7612006938401 -49 27023657408659456;12280197277619 -52 27023657\
    354166272;633891213331 -52 27023657354134016;-2982098257937 -52 27023657354133568;32885800\
    944827 -52 27023657354133505;11086905242511 -50 27023657354133504;35748605780643 -52 27023\
    657349971968;-16868074929997 -51 27023657349939712;-3652894293539 -50 27023657349939264;82\
    849483062055 -52 27023657349939208;3953357716361 -50 27023657349939201;3306019951909 -51 2\
    7023657349939200;-4658630012673 -50 27023657345777664;5087142738739 -51 27023657345745408;\
    3460572641819 -51 27023657345744960;-3252749990069 -52 27023657345744897;6548259978561 -5\
    2 27023657345744896;-5664477550803 -52 27023657341583360;-629281946125 -51 270236573415511\
    04;6829635107515 -51 27023657341550656;946261907599 -48 27023657341550600;-29580307569803 \
    -52 27023657341550593;-9210234627599 -50 27023657341550592;1459130546083 -50 2702365733948\
    6208;-1459417664909 -51 27023657339453952;-2461010749445 -51 27023657339453504;40963421802\
    281 -52 27023657339453441;58153154387 -49 27023657339453440;-8779535570129 -52 27023657287\
    057408;-9121533627049 -52 27023657287025152;-5073208987009 -51 27023657287024704;-63123691\
    55787 -52 27023657287024641;12276256354821 -51 27023657287024640;-7117982695175 -51 270236\
    57282863104;-1280238261991 -52 27023657282830848;9008109816967 -50 27023657282830400;-5639\
    9921536559 -52 27023657282830344;21376024001305 -52 27023657282830337;-61929256396367 -52 \
    27023657282830336;7724564247931 -52 27023657278668800"
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.rows.drop 6191).take 381) =
      (EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice012.rows.drop 47).take 381
        := by
  have h := PrefixCheck000325.more (PrefixCheck000325.more (PrefixCheck000325.one 47 381
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice012.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice013.rows)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice014.rows
  exact PrefixCheck000325.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows.drop 6057).take 228) =
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice011.rows ++
        EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice012.rows).drop 425).take
        228 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.two 425 228 (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice011.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice012.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice013.rows
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 609
    (certificateNumeral% "725699987101025365384357928469590119587201846206466090601765037534604\
    4182546358476239873369063141740889105976400616714667356024448042109290122855535026932787\
    4314236655982355503100510265666605734966279568935250907367500946135126999038789449550693\
    93771447804833227378696817971386686725869910602721853637132288")
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.rows.drop 6191).take 381)
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows.drop 6057).take 228) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice017
end

section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice018



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "-16550726271795 -52 27023657278636544\
    \x3b-10775187237641 -52 27023657278636096;45195597662261 -52 27023657278636033;29432627964\
    897 -52 27023657278636032;1261690186821 -51 27023657274474496;18817856823843 -52 270236572\
    74442240;-6998744611313 -50 27023657274441792;-31710979001027 -51 27023657274441736;-45191\
    42567865 -49 27023657274441729;20394774927347 -51 27023657274441728;-11120123127033 -52 27\
    023657272377344;-48213444767 -50 27023657272345088;-1522404613631 -52 27023657272344640;-2\
    224167638127 -47 27023657272344577;1366896376825 -49 27023657272344576;-12694700681067 -5\
    2 27023657270280192;-7517303646539 -51 27023657270247936;2747772389373 -51 270236572702474\
    88;9379183551245 -49 27023657270247425;-18160434510725 -51 27023657270247424;365976779619 \
    -52 27023657219948544;-2536527300443 -51 27023657219916288;-10377062277433 -51 27023657219\
    915840;-3069124794675 -51 27023657219915777;-13944709542695 -50 27023657219915776;-3411855\
    3218373 -52 27023657207365632;-5290051684873 -52 27023657207333376;-36677029055 -49 270236\
    57207332928;-10396153318293 -52 27023657207332872;3757507468539 -50 27023657207332865;2796\
    4122763645 -51 27023657207332864;-7613750747093 -52 27023657205268480;-3793464958579 -51 2\
    7023657205236224;11614740212867 -52 27023657205235776;-11310163298407 -50 2702365720523571\
    3;-567107050613 -48 27023657205235712;-9950322250453 -52 27023657203171328;3069936827651 -\
    50 27023657203139072;-19469959850551 -52 27023657203138624;25988428538571 -52 270236572031\
    38561;-3235712438583 -52 27023657203138560;-4739047102537 -50 27023655676444672;-143806848\
    937 -51 27023655676412416;-2912350490069 -51 27023655676411968;-33485285971261 -52 2702365\
    5676411905;11401315401397 -49 27023655676411904;-8434372662289 -52 27023655542226944;18703\
    948184649 -51 27023655542194688;-43379461187403 -52 27023655542194240;-1610500177207 -51 2\
    7023655542194184;8933753097407 -51 27023655542194177;-126007616501019 -52 2702365554219417\
    6;-1814049104107 -52 27023655408009216;12682472114265 -51 27023655407976960;-1083298069249\
    1 -50 27023655407976512;6801074553361 -50 27023655407976449;34363934992933 -51 27023655407\
    976448;-6381226398679 -49 27023655273791488;9459547735135 -51 27023655273759232;-270390705\
    10099 -51 27023655273758784;10787365556279 -50 27023655273758728;-6413187780049 -51 270236\
    55273758721;75257684305729 -52 27023655273758720;904464018181 -48 27023655271694336;-83118\
    98052465 -52 27023655271662080;-4571768360891 -50 27023655271661632;-47709405759927 -51 27\
    023655271661576;-1507952330041 -51 27023655271661569;28879028214309 -50 27023655271661568;\
    2218710746125 -51 27023655269597184;30225000466875 -51 27023655269564928;-18951778243359 -\
    52 27023655269564480;61105207584219 -52 27023655269564424;10305062018077 -51 2702365526956\
    4417;-61436532271899 -52 27023655269564416;-4226493876581 -50 27023655265402880;2090715339\
    6101 -51 27023655265370624;3986654874401 -51 27023655265370176;-12181140144127 -52 2702365\
    5265370120;74271108698805 -52 27023655265370113;-75688755513675 -52 27023655265370112;-254\
    07607669865 -52 27023655263305728;-7044806695153 -52 27023655263273472;11023101555929 -52 \
    27023655263273024;-31789283197457 -51 27023655263272961;102519253821021 -52 27023655263272\
    960;-12423609805213 -52 27023655261208576;-3303465001639 -52 27023655261176320;41059208517\
    5 -46 27023655261175872;-25795551003759 -51 27023655261175816;3310025520431 -48 2702365526\
    1175809;19902731476731 -52 27023655261175808;1618943589489 -52 27023655206682624;-17263357\
    111085 -51 27023655206650368;-39087441691253 -52 27023655206649920;19822114175455 -52 2702\
    3655206649857;9892016936307 -49 27023655206649856;782975756777 -47 27023655202488320;-1098\
    89756557675 -52 27023655202456064;-3819473004077 -52 27023655202455616;17641793346117 -51 \
    27023655202455560;65567125323535 -52 27023655202455553;154236567998419 -52 270236552024555\
    52;6667380738535 -51 27023655198294016;-570292248281 -51 27023655198261760;470761937109 -5\
    2 27023655198261312;-77728589085825 -52 27023655198261249;27403891609627 -52 2702365519826\
    1248;-10212636791467 -52 27023655194099712;-69208343752423 -52 27023655194067456;-79847188\
    1521 -46 27023655194067008;16234793362833 -49 27023655194066952;43849177299695 -52 2702365\
    5194066945;162365731661 -50 27023655194066944;9335066264047 -52 27023655192002560;-3814133\
    5542001 -52 27023655191970304;1476612721685 -52 27023655191969856;-3915166211461 -52 27023\
    655191969793;54025265614557 -52 27023655191969792;-1844836424181 -51 27023655139573760;-99\
    30725653599 -52 27023655139541504;15098769579133 -51 27023655139541056;-22076377159929 -5\
    2 27023655139540993;-26391431884595 -50 27023655139540992;-8095430030301 -51 2702365513537\
    9456;-423186890339 -51 27023655135347200;47632558687187 -51 27023655135346752;387619334963\
    5 -51 27023655135346696;-21627174939599 -52 27023655135346689;-50619182834205 -51 27023655\
    135346688;30635933401427 -52 27023655131185152;-43555710413931 -52 27023655131152896;18088\
    14411795 -50 27023655131152448;21138102594513 -49 27023655131152385;-9125079472849 -52 270\
    23655131152384;-19604002428439 -52 27023655126990848;-83965145431 -44 27023655126958592;35\
    021573299423 -51 27023655126958144;-35058304240679 -52 27023655126958088;4418147089539 -5\
    2 27023655126958081;-86900118153979 -51 27023655126958080;-30920469785 -47 270236551248936\
    96;-14599012876955 -52 27023655124861440;13610115397773 -52 27023655124860992;273693725269\
    65 -52 27023655124860929;-8757657696455 -50 27023655124860928;-188956495437 -52 2702365512\
    2796544;22114326317917 -52 27023655122764288;-151914957079 -47 27023655122763840;-35426305\
    784873 -52 27023655122763777;-5052622338417 -51 27023655122763776;-974810438439 -51 270235\
    89104451584;16806700058127 -52 27023589104418880;-20885283967431 -52 27023589104418817;612\
    8832939637 -50 27023589104418816;-1823765445257 -52 27023588970233856;5946991948631 -50 27\
    023588970201152;17506539481019 -52 27023588970201096;167711353493 -45 27023588970201089;10\
    853171609963 -52 27023588970201088;2239875545013 -52 27023588701798400;1159906059411 -50 2\
    7023588701765696;-1889260761923 -52 27023588701765640;3313908252761 -51 27023588701765633;\
    -342030260899 -52 27023588701765632;1228577959227 -49 27023588699701248;-418422945239 -47 \
    27023588699668544;-40864756535397 -52 27023588699668488;-11445143877591 -52 27023588699668\
    481;-3329846502911 -48 27023588699668480;-116789572075 -50 27023588697604096;768071752744\
    1 -52 27023588697571392;4787528583315 -52 27023588697571336;8830367793133 -52 270235886975\
    71329;28001675855203 -52 27023588697571328;100213364829 -51 27023588691312640;129823661423\
    05 -52 27023588691279936;-3194123914595 -51 27023588691279873;-72563033960877 -52 27023588\
    691279872;8535733790755 -52 27023588689215488;-10804954394749 -52 27023588689182784;124830\
    146515 -50 27023588689182728;6205071508205 -51 27023588689182721;40193794522693 -52 270235\
    88689182720;9829890479273 -51 27023588567580672;-4236552986885 -52 27023588567548416;23884\
    77957101 -49 27023588567547968;20466937838361 -52 27023588567547905;-16249489336933 -51 27\
    023588567547904;6546775778795 -51 27023588563386368;-5017616571391 -52 27023588563354112;1\
    0666363695767 -51 27023588563353664;8479781922713 -52 27023588563353608;-1182210349039 -5\
    1 27023588563353601;11698284208983 -52 27023588563353600;-807844534045 -50 270235885549977\
    60;7400608559625 -52 27023588554965504;6507599522891 -52 27023588554965056;13839491465709 \
    -52 27023588554965000;-4277070718573 -48 27023588554964993;1638297413971 -52 2702358855496\
    4992;6634100306063 -52 27023588552900608;-4557102323463 -52 27023588552867904;508900329371\
    7 -49 27023588552867841;47868961971 -43 27023588552867840;-1908775978489 -50 2702358855080\
    3456;6730133236723 -52 27023588550771200;-1973382533885 -51 27023588550770752;-32143090463\
    025 -52 27023588550770689;65913690351 -46 27023588550770688;-1770272099721 -50 27023588500\
    471808;-971110585675 -52 27023588500439104;-7442226496277 -51 27023588500439041;-540481727\
    65 -45 27023588500439040;-23270380348275 -52 27023588487888896;-2146488702945 -52 27023588\
    487856192;12669433440575 -52 27023588487856136;-403186907501 -51 27023588487856129;1607703\
    616389 -50 27023588487856128;2155658605307 -51 27023588483694592;3376781282909 -51 2702358\
    8483662336;-5455846028199 -52 27023588483661888;8968055955097 -52 27023588483661825;286667\
    8243191 -50 27023588483661824;3511944415519 -52 27023586956967936;-392738129579 -51 270235\
    86956935232;1850112495 -41 27023586956935169;-26684856331577 -52 27023586956935168;3310008\
    532543 -52 27023586822750208;13557080153219 -52 27023586822717504;42503448805213 -52 27023\
    586822717448;-24161075703869 -51 27023586822717441;25193403104763 -52 27023586822717440;43\
    55944407519 -51 27023586554314752;14334990772267 -52 27023586554282048;48060496640409 -52 \
    27023586554281992;-27046359228481 -52 27023586554281985;6911028444301 -49 2702358655428198\
    4;4767335497575 -51 27023586552217600;2851211645063 -50 27023586552184896;59636483614259 -\
    52 27023586552184840;13603981845273 -52 27023586552184833;-8089591678463 -51 2702358655218\
    4832;-10032656123873 -52 27023586550120448;10229097115313 -52 27023586550087744;-728791830\
    03413 -52 27023586550087688;36431304884719 -52 27023586550087681;-24458508832703 -51 27023\
    586550087680;-1723184815963 -52 27023586543828992;7524223346525 -52 27023586543796288;-113\
    64522421827 -50 27023586543796225;-1720374728389 -49 27023586543796224;-1559104083291 -49 \
    27023586541731840;4301426910847 -52 27023586541699136;41661913127415 -51 27023586541699080\
    \x3b13794183413329 -52 27023586541699073;-27347922520873 -50 27023586541699072;89161821923\
    97 -52 27023586420097024;54227751582363 -52 27023586420064768;-12756464799051 -52 27023586\
    420064320;-6185523457333 -50 27023586420064257;98274474106091 -52 27023586420064256;377237\
    909711 -48 27023586415902720;-737857493651 -49 27023586415870464;-209573988371 -48 2702358\
    6415870016;6729818096281 -51 27023586415869960;9713760862483 -52 27023586415869953;8024033\
    462253 -51 27023586415869952;2360290473563 -50 27023586407514112;12364362545345 -52 270235\
    86407481856;11208809506805 -52 27023586407481408;10736234517661 -52 27023586407481352;-928\
    029265099 -47 27023586407481345;-40870849448983 -52 27023586407481344;1678243083707 -51 27\
    023586405416960;8407163865795 -52 27023586405384256;-20997489483895 -51 27023586405384193;\
    3754122596025 -52 27023586405384192;-173091332417 -47 27023586403319808;-347437364611 -48 \
    27023586403287552;7362483521083 -51 27023586403287104;34456610935 -46 27023586403287041;-5\
    4225261357 -52 27023586403287040;3912005077071 -52 27023245507067904;17902024485699 -52 27\
    023245507035200;-4557373980931 -50 27023245507035144;-12890971789645 -51 27023245507035137\
    \x3b10695919269825 -51 27023245507035136;-1275576278483 -52 27023245372850176;-49914770686\
    09 -51 27023245372817472;68374985071 -43 27023245372817416;-10547474004735 -51 27023245372\
    817409;-20693715903971 -52 27023245372817408;-456107366567 -50 27023245238632448;-16317823\
    605375 -52 27023245238600192;1730643076171 -52 27023245238599744;-15677449235139 -52 27023\
    245238599688;-1802100457525 -49 27023245238599681;16771909786217 -51 27023245238599680;-36\
    6466011977 -51 27023245171523584;412820824437 -51 27023245171490880;-19568370253329 -52 27\
    023245171490824;17402720147051 -52 27023245171490817;-63179117684487 -51 27023245171490816\
    \x3b20286013763003 -52 27023245167329280;-18201272283729 -52 27023245167296576;-4658390301\
    933 -50 27023245167296520;9288603853801 -52 27023245167296513;81354302965687 -52 270232451\
    67296512;-1979603463379 -52 27023245163134976;-3787985163919 -52 27023245163102720;9994538\
    60285 -52 27023245163102272;21117131093183 -51 27023245163102216;14651288105079 -52 270232\
    45163102209;-130573769786619 -52 27023245163102208;-2707385463211 -52 27023245161037824;-3\
    679163507949 -52 27023245161005120;-311358207565 -51 27023245161005064;-14559353971929 -5\
    1 27023245161005057;24375936897085 -52 27023245161005056;1940506532195 -52 270232451044147\
    20;21760421788407 -52 27023245104382016;50806916872835 -52 27023245104381960;-111099351450\
    83 -52 27023245104381953;25557945786135 -51 27023245104381952;-14328120840939 -52 27023245\
    100220416;-405927200161 -51 27023245100187712;-10653416391315 -52 27023245100187656;-28821\
    76466401 -52 27023245100187649;-16145721094119 -51 27023245100187648;17772820337883 -52 27\
    023245096026112;-3393431292423 -49 27023245095993856;30654156094301 -52 27023245095993408;\
    -26401492278481 -52 27023245095993352;-2759771604603 -51 27023245095993345;10830383021121 \
    -49 27023245095993344;-884067300783 -49 27023245093928960;31995060151609 -52 2702324509389\
    6256;24149457960955 -51 27023245093896200;4356516781809 -51 27023245093896193;-62013827800\
    809 -52 27023245093896192;-65464605301 -46 27023245091831808;-29896814128393 -52 270232450\
    91799104;-4486384198373 -51 27023245091799048;62575690233 -47 27023245091799041;3236625444\
    6123 -52 27023245091799040;-2876004820249 -52 27023244970196992;8029579273667 -52 27023244\
    970164736;-1931867159737 -51 27023244970164288;-3822384787889 -52 27023244970164232;540969\
    370659 -50 27023244970164225;66001520463365 -52 27023244970164224;-707244853701 -52 270232\
    44966002688;5576474968177 -52 27023244965970432;-683849486041 -52 27023244965969984;238323\
    2859525 -51 27023244965969928;-1005429576025 -49 27023244965969921;-7497496579297 -52 2702\
    3244965969920;1367495525259 -51 27023244963905536;1360972152253 -52 27023244963873280;-601\
    3156904265 -51 27023244963872832;21540512845991 -52 27023244963872776;-4039581861807 -52 2\
    7023244963872769;6304717832547 -50 27023244963872768;-461584334409 -52 27023244961808384;4\
    662838433913 -52 27023244961776128;1052473664473 -50 27023244961775680;-15270630645113 -5\
    0 27023244961775624;12905176404853 -52 27023244961775617;-10173256479381 -51 2702324496177\
    5616;-10147733171889 -52 27023244959711232;2056738856867 -49 27023244959678976;-1633576010\
    0985 -52 27023244959678528;-2676533967071 -50 27023244959678472;37759943835213 -52 2702324\
    4959678465;7734554301951 -52 27023244959678464;-13049105567499 -51 27023244957614080;77169\
    13082191 -51 27023244957581824;-17424742991301 -52 27023244957581376;4412185124701 -49 270\
    23244957581320;-41757803244527 -52 27023244957581313;-8730203660035 -51 27023244957581312;\
    -4504368305331 -52 27023244955516928;4364126015781 -51 27023244955484224;-1075014894699 -4\
    9 27023244955484168;-2647061888915 -51 27023244955484161;-3480137957689 -51 27023244955484\
    160;7853104251721 -51 27023244953419776;6739885593069 -51 27023244953387520;-102014765341\
    9 -50 27023244953387072;15588705465265 -51 27023244953387016;5776722932937 -51 27023244953\
    387009;16418786094585 -51 27023244953387008;3678951365947 -52 27023244903088128;-184664361\
    0237 -50 27023244903055424;3507569443359 -50 27023244903055368;-37606743373115 -52 2702324\
    4903055361;36920319888193 -52 27023244903055360;1183605707255 -51 27023244892602368;556224\
    0378969 -51 27023244892569664;11133778775309 -51 27023244892569608;13060747056465 -51 2702\
    3244892569601;-45570333079449 -52 27023244892569600;-4564919926471 -50 27023244890505216;1\
    857302730497 -52 27023244890472512;-9498349574635 -51 27023244890472456;22803124894251 -5\
    2 27023244890472449;22770576269131 -52 27023244890472448;12660684994935 -52 27023244886310\
    912;696913504189 -52 27023244886278656;-3636083955309 -51 27023244886278208;707221846311 -\
    51 27023244886278152;-3089543126803 -51 27023244886278145;-18452257058395 -52 270232448862\
    78144;6732019008165 -52 27023243359584256;-18795865501477 -52 27023243359551552;-634590673\
    5761 -51 27023243359551496;-6799688838611 -52 27023243359551489;5622133541905 -51 27023243\
    359551488;6363140820983 -52 27023243225366528;951349411727 -51 27023243225333824;156275596\
    78381 -51 27023243225333768;-1582905813533 -49 27023243225333761;5590789074879 -51 2702324\
    3225333760;6238531500531 -51 27023243091148800;13838975194639 -51 27023243091116544;558928\
    3929947 -52 27023243091116096;-13960954849013 -51 27023243091116040;14267314738033 -52 270\
    23243091116033;36562227609679 -51 27023243091116032;-209836637817 -51 27023243024039936;16\
    95689871081 -50 27023243024007232;36848509962409 -51 27023243024007176;-12855110517273 -5\
    1 27023243024007169;-30061346334899 -51 27023243024007168;2023319860917 -49 27023243019845\
    632;10860964320203 -52 27023243019812928;4513637494383 -51 27023243019812872;885229241092\
    5 -51 27023243019812865;-5562011685663 -49 27023243019812864;-16095264842939 -52 270232430\
    15651328;4531222437883 -52 27023243015619072;8534029882019 -52 27023243015618624;172097329\
    1319 -48 27023243015618568;514453845363 -47 27023243015618561;-124590770601321 -52 2702324\
    3015618560;4561748966463 -51 27023243013554176;2014233689809 -52 27023243013521472;-854370\
    8927115 -51 27023243013521416;-2943040934255 -48 27023243013521409;12048106843987 -49 2702\
    3243013521408;2389576310573 -51 27023242956931072;3542965466647 -52 27023242956898368;-248\
    453461415 -49 27023242956898312;-4805762798033 -51 27023242956898305;-6105375485243 -50 27\
    023242956898304;-317447789477 -49 27023242952736768;-1045621674511 -51 27023242952704064;-\
    25620037669955 -51 27023242952704008;7996021979429 -52 27023242952704001;17515320997827 -5\
    2 27023242952704000;254469835461 -47 27023242948542464;7026193655865 -52 27023242948510208\
    \x3b-2732331364803 -50 27023242948509760;18238911925773 -51 27023242948509704"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "-57167199371\
    45 -50 27023242948509697;15338194563465 -52 27023242948509696;-903952032889 -50 2702324294\
    6445312;-22631562218491 -52 27023242946412608;577368049077 -50 27023242946412552;109286456\
    4251 -48 27023242946412545;-1251644462695 -48 27023242946412544;15888945007 -44 2702324294\
    4348160;-77810769223 -52 27023242944315456;8237136010197 -51 27023242944315400;-2056320377\
    425 -51 27023242944315393;-21765683228133 -52 27023242944315392;6101256080041 -50 27023242\
    822713344;-511692139869 -52 27023242822681088;25866406016081 -52 27023242822680640;-273155\
    11751713 -51 27023242822680584;684347727383 -47 27023242822680577;15961472902131 -52 27023\
    242822680576;-2878018105031 -52 27023242818519040;-65168949663 -45 27023242818486784;81628\
    07867391 -51 27023242818486336;2895842041319 -50 27023242818486280;-2204786366567 -52 2702\
    3242818486273;4186914427659 -52 27023242818486272;9896556896105 -51 27023242816421888;-120\
    8538034375 -51 27023242816389632;-1736781452029 -50 27023242816389184;-13078874263941 -51 \
    27023242816389128;577343706173 -52 27023242816389121;40831789925109 -52 27023242816389120;\
    -8639324674931 -52 27023242814324736;-438762493339 -52 27023242814292480;12792663944421 -5\
    2 27023242814292032;16101216719 -42 27023242814291976;-3147319549571 -51 27023242814291969\
    \x3b-7497571075293 -52 27023242814291968;773434505437 -49 27023242812227584;6625383575939 \
    -51 27023242812195328;-1325672626993 -52 27023242812194880;7990262852581 -50 2702324281219\
    4824;3736605360543 -50 27023242812194817;-113362433333009 -51 27023242812194816;6080591156\
    925 -51 27023242810130432;20037250383463 -52 27023242810098176;-550511719881 -51 270232428\
    10097728;21565609732743 -51 27023242810097672;-2869199146549 -51 27023242810097665"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.rows.drop 6572).take 298) =
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice012.rows ++
        EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice013.rows).drop 428).take
        298 := by
  have h := PrefixCheck000325.more (PrefixCheck000325.two 428 298 (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice012.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice013.prefixPageLength (by
      decide))
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice014.rows
  exact PrefixCheck000325.finish h

private theorem rightWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows.drop 6285).take 376) =
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice012.rows ++
        EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice013.rows).drop 141).take
        376 := by
  have h := PrefixCheck000325.two 141 376 (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice012.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice013.prefixPageLength (by
      decide)
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 674
    (certificateNumeral% "736516403280715058973280559573810607239369736099580793392349419563241\
    3497476281720779043293791000127386067833801089293811907908459644594591555188603356424372\
    5709761311943750728373625444875728064425770289029196951098308933406774221934949772304728\
    6117")
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.rows.drop 6572).take 298)
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows.drop 6285).take 376) =
      rows := by
  rw [leftWindow, rightWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice018
end

section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice019



/-- Consecutive entries of rows, part 0. -/
noncomputable def rowsChunk0 : ReplayTerms :=
  packedPatterns%
    "59922799789211 -51 27023242810097664;\
    1393651262191 -49 27023242808033280;19818124980717 -52 27023242808000576;-12051194985549 -\
    51 27023242808000520;-22770669496435 -52 27023242808000513;10695714174007 -51 270232428080\
    00512;-943002451275 -52 27023242805936128;395771898699 -49 27023242805903872;134855832402\
    1 -51 27023242805903424;-859084319077 -50 27023242805903368;-3060449145933 -52 27023242805\
    903361;57076148642139 -52 27023242805903360;-10351877964385 -52 27023107933896704;-1135206\
    429533 -52 27023107933864448;3460056737689 -49 27023107933863944;-30415695984441 -52 27023\
    107933863937;1555526897119 -51 27023107933863936;-940154129575 -49 27023107929702400;18814\
    505798575 -52 27023107929673728;-12105372700417 -51 27023107929669696;-4598046130541 -52 2\
    7023107929669640;-12577436401585 -51 27023107929669633;41360438559771 -51 2702310792966963\
    2;1845987860835 -49 27023107795484672;14646028282539 -52 27023107795456000;-4870407943651 \
    -51 27023107795451968;-2060025794557 -52 27023107795451912;-19019662608227 -52 27023107795\
    451905;83503233884367 -52 27023107795451904;23102166918047 -52 27023107728375808;-10559037\
    528531 -52 27023107728347136;1285287814539 -52 27023107728343552;-22037604356679 -52 27023\
    107728343104;-6116967555941 -50 27023107728343048;60274732782139 -52 27023107728343041;115\
    857684051563 -52 27023107728343040;-1060345351309 -52 27023107724181504;28303647562617 -5\
    2 27023107724149248;8093020335097 -50 27023107724148744;14223614430553 -51 270231077241487\
    37;-9591495971777 -48 27023107724148736;-9738191031427 -51 27023107722084352;214235571586\
    1 -51 27023107722052096;86838338112715 -52 27023107722051592;-167431849279 -48 27023107722\
    051585;-56065635825039 -52 27023107722051584;16413716640877 -52 27023107598352384;-5277045\
    628293 -51 27023107598323712;23102587989595 -52 27023107598320128;-58353929169783 -52 2702\
    3107598319680;18295070327753 -51 27023107598319624;-8064442797955 -51 27023107598319617;-4\
    2994863929851 -52 27023107598319616;18674840856003 -52 27023107594158080;-10713127773489 -\
    52 27023107594129408;-9204920808635 -52 27023107594125824;-10664334451 -46 270231075941253\
    76;25055969128503 -52 27023107594125320;-1304972627323 -51 27023107594125313;-620598228575\
    7 -50 27023107594125312;3445699668587 -51 27023107589963776;-1650341767195 -50 27023107589\
    935104;3268866580653 -52 27023107589931520;18903393493159 -52 27023107589931072;2198461545\
    0249 -52 27023107589931016;41066463255447 -52 27023107589931009;6841085340445 -49 27023107\
    589931008;1343973307691 -49 27023107587866624;-1480961646871 -51 27023107587837952;-466290\
    1478493 -52 27023107587834368;30406273412317 -51 27023107587833920;-1099581593111 -50 2702\
    3107587833864;4943713647589 -52 27023107587833857;90088443570715 -52 27023107587833856;-19\
    57205882645 -52 27023107585769472;2313479891247 -52 27023107585737216;-9550832922579 -50 2\
    7023107585736712;-25052200755897 -52 27023107585736705;-105903091094109 -52 27023107585736\
    704;19159226810573 -52 27023107583672320;1642150528061 -52 27023107583643648;-165446038992\
    1 -51 27023107583640064;-115592470434627 -52 27023107583639616;-1180453845071 -50 27023107\
    583639560;3511115606007 -49 27023107583639553;6997959109517 -50 27023107583639552;28159337\
    58863 -52 27023107464134656;-4443779446023 -51 27023107464105984;-7708405710623 -52 270231\
    07464102400;-30481808374277 -52 27023107464101952;17512070455675 -52 27023107464101896;-14\
    2755128371 -47 27023107464101889;-52500779278263 -52 27023107464101888;9706170704751 -52 2\
    7023107459940352;-25897233568709 -52 27023107459911680;736627643689 -49 27023107459907648;\
    -2068439920523 -51 27023107459907592;-12727133017399 -52 27023107459907585;11474262339663 \
    -52 27023107459907584;2542896911791 -50 27023107455746048;-1051878890601 -51 2702310745571\
    7376;-9321758718983 -51 27023107455713344;50293525005 -47 27023107455713288;-130442123831 \
    -44 27023107455713281;-122740607471 -52 27023107455713280;5092348854215 -52 27023107453648\
    896;8912152123513 -51 27023107453620224;-6546028874603 -50 27023107453616640;135713243535\
    7 -48 27023107453616192;-1620822104323 -52 27023107453616136;7971670928249 -50 27023107453\
    616129;-55881218244423 -52 27023107453616128;-8722854499241 -51 27023107451551744;-6111913\
    243191 -52 27023107451523072;-5805335165345 -52 27023107451519488;34688483018109 -51 27023\
    107451519040;837545529989 -47 27023107451518984;-35935441415547 -52 27023107451518977;-347\
    3297164101 -49 27023107451518976;-22920282671773 -52 27023107449454592;-40594645827 -52 27\
    023107449425920;7203932426421 -50 27023107449422336;-9129998841635 -52 27023107449421888;2\
    8665520699741 -52 27023107449421832;43412290878947 -52 27023107449421825;-47108710612675 -\
    52 27023107449421824;6915709003655 -51 27023107447357440;3170793457257 -51 270231074473251\
    84;-11397936880977 -52 27023107447324680;-22175940147753 -52 27023107447324673;20006125066\
    427 -52 27023107447324672;11274510280845 -52 27023107445260288;-6925807943307 -52 27023107\
    445231616;-19320435143183 -51 27023107445227584;-2255404215865 -52 27023107445227528;-8633\
    741541233 -52 27023107445227521;22962071160257 -52 27023107445227520;419578469011 -52 2702\
    3103638929408;-13699589543695 -52 27023103638900736;8598635057671 -49 27023103638896704;-2\
    1510124642777 -52 27023103638896648;-16287038853747 -51 27023103638896641;361106867847 -4\
    9 27023103638896640;1994538205817 -50 27023103634735104;12829371405189 -52 270231036347064\
    32;-8194137122893 -50 27023103634702400;22595425265805 -52 27023103634702344;1505238721662\
    9 -52 27023103634702337;2706761213873 -48 27023103634702336;2677345100501 -50 270231035005\
    17376;1647585714539 -50 27023103500488704;841785701747 -47 27023103500484672;-62184049520\
    9 -47 27023103500484616;-3864844639643 -50 27023103500484609;-19771939360839 -51 270231035\
    00484608;24931166331219 -52 27023103437602816;14318146465019 -52 27023103437574144;8583177\
    74997 -51 27023103437570112;-8838504562141 -51 27023103437570056;-4789978968011 -52 270231\
    03437570049;14270625230477 -52 27023103437570048;-21311867303093 -51 27023103433408512;301\
    89718995705 -52 27023103433379840;24282115770953 -51 27023103433375808;-12534834941633 -5\
    2 27023103433375752;-42991920402711 -52 27023103433375745;-63017907484333 -51 270231034333\
    75744;6918916317005 -51 27023103429214208;20205246060525 -52 27023103429185536;-5048901512\
    547 -51 27023103429181504;-4200743532387 -49 27023103429181448;-12866620515671 -52 2702310\
    3429181441;-27011417660945 -52 27023103429181440;337533583625 -49 27023103427117056;904944\
    0764235 -51 27023103427088384;-2448315437121 -49 27023103427084352;-13268934382389 -51 270\
    23103427084296;29337312662263 -51 27023103427084289;80149980526129 -51 27023103427084288;-\
    17370215823951 -52 27023103370493952;-12227108585395 -52 27023103370465280;49698290153027 \
    -51 27023103370461248;-2807213674221 -50 27023103370461192;130500302719917 -52 27023103370\
    461185;2542587772353 -48 27023103370461184;2186706008931 -51 27023103366299648;20652743269\
    041 -52 27023103366270976;-2235589133481 -49 27023103366266944;2233736923849 -52 270231033\
    66266888;1104347721497 -47 27023103366266881;-25759916272391 -50 27023103366266880;2640595\
    9806179 -52 27023103362105344;-3324646182465 -50 27023103362076672;10015788582723 -51 2702\
    3103362072640;4118975651575 -50 27023103362072584;6086201204435 -49 27023103362072577;1500\
    7619922139 -51 27023103362072576;-20564998135073 -52 27023103360008192;-145574689819 -52 2\
    7023103359979520;6835974226935 -51 27023103359975488;-22468938884023 -52 27023103359975432\
    \x3b10833304030829 -52 27023103359975425;-65343901882289 -52 27023103359975424;-4247404316\
    801 -52 27023103357911040;-9401205871799 -51 27023103357882368;-7400809554715 -51 27023103\
    357878336;-3094868179637 -51 27023103357878280;28892171539457 -51 27023103357878273;996162\
    4309255 -50 27023103357878272;-15198530422447 -52 27023103303385088;-10136224226069 -52 27\
    023103303356416;-23824602135265 -51 27023103303352384;7267415338633 -50 27023103303352328;\
    1513961650175 -50 27023103303352321;-3732472996833 -50 27023103303352320;2392831709615 -5\
    0 27023103299190784;42872234189217 -52 27023103299162112;-9477296198991 -49 27023103299158\
    080;202711033469 -52 27023103299158024;47810332622635 -52 27023103299158017;18177089368929\
    7 -52 27023103299158016;-2801967415213 -51 27023103294996480;20157356574233 -52 2702310329\
    4967808;5831254248913 -51 27023103294963776;-13899734070357 -52 27023103294963720;30700806\
    827517 -52 27023103294963713;27593149716335 -52 27023103294963712;-4488318791503 -50 27023\
    103292899328;19897866188373 -52 27023103292870656;-7289060912983 -51 27023103292866624;-56\
    97841889443 -52 27023103292866568;-6872952720079 -52 27023103292866561;-161000861054215 -5\
    1 27023103292866560;-9496033352971 -52 27023103290802176;-1138651088111 -47 27023103290773\
    504;6495827782119 -51 27023103290769472;-6537155345701 -51 27023103290769416;155841135381\
    1 -46 27023103290769409;44459231795367 -51 27023103290769408;4494202116043 -51 27023103288\
    705024;-13948440262487 -52 27023103288676352;14739083551439 -51 27023103288672320;19951404\
    49721 -49 27023103288672264;-879185889175 -51 27023103288672257;82719710566971 -52 2702310\
    3288672256;2573099507109 -51 27023103169167360;19164527379803 -52 27023103169138688;-15914\
    416195117 -51 27023103169134656;56262703544007 -52 27023103169134600;-18638357419611 -50 2\
    7023103169134593;-22187211202865 -51 27023103169134592;10954986970373 -52 2702310316497305\
    6;-4312984657497 -49 27023103164944384;-8327709992219 -51 27023103164940352;3376130046501 \
    -52 27023103164940296;9339860133731 -50 27023103164940289;-24569734395335 -52 270231031649\
    40288;-15830891872621 -51 27023103160778752;6960805669159 -51 27023103160750080;-103302111\
    45383 -51 27023103160746048;13712790903285 -51 27023103160745992;-25800962638049 -51 27023\
    103160745985;-11253519628459 -52 27023103160745984;5767888190365 -52 27023103158681600;-19\
    384702646605 -51 27023103158652928;-17200481084761 -51 27023103158648896;14787866459133 -5\
    2 27023103158648840;-128714594535621 -52 27023103158648833;-12843479465787 -50 27023103158\
    648832;32845629179013 -52 27023103156584448;6121778952471 -52 27023103156555776;4205535275\
    3213 -51 27023103156551744;1543956808741 -51 27023103156551688;-92184808808743 -52 2702310\
    3156551681;42999818741609 -52 27023103156551680;13334045551309 -52 27023103154487296;34652\
    6901619 -47 27023103154458624;71281461064283 -51 27023103154454592;7460942948645 -51 27023\
    103154454536;-15413007368307 -49 27023103154454529;-1685988348307 -52 27023103154454528;-8\
    908901362483 -51 27023103150292992;8312795547425 -50 27023103150264320;-42916678693055 -5\
    1 27023103150260288;994672139167 -50 27023103150260232;1057559081181 -51 27023103150260225\
    \x3b16379596751945 -52 27023103150260224;-1483438768813 -52 27023039214419968;117318992956\
    79 -52 27023039214387208;-15283268438735 -52 27023039214387201;56198647362487 -52 27023039\
    214387200;4870645472873 -52 27023039210225664;-684738151321 -50 27023039210192960;18801572\
    50565 -49 27023039210192904;1139891866857 -49 27023039210192897;48758983903117 -52 2702303\
    9210192896;-1142823710935 -50 27023039008899072;15874187785823 -50 27023039008866368;40630\
    370483597 -52 27023039008866312;-22872813423265 -52 27023039008866305;-24910607100517 -51 \
    27023039008866304;88836352407 -50 27023039002607616;-8626224178987 -51 27023039002574856;3\
    960392567855 -50 27023039002574849;-14386757269737 -51 27023039002574848;19901296119531 -5\
    2 27023038744657920;-4604031601019 -52 27023038744629248;1852526352939 -50 270230387446252\
    16;-20765842336373 -52 27023038744625160;1483201978563 -50 27023038744625153;470190813402\
    7 -52 27023038744625152;20180053582477 -51 27023038740463616;-972063500241 -48 27023038740\
    434944;-250504094619 -48 27023038740430912;29650071487725 -52 27023038740430856;3854574458\
    917 -52 27023038740430849;59448946916291 -52 27023038740430848;-34370700764821 -52 2702303\
    8734172160;6196355748487 -50 27023038734143488;20843410735121 -51 27023038734139456;125098\
    9297985 -51 27023038734139400;-6063050428823 -51 27023038734139393;-69029482717939 -51 270\
    23038734139392;-13362502225 -47 27023038732075008;13270816232633 -51 27023038732042304;548\
    72899148767 -52 27023038732042248;-70453946991259 -52 27023038732042241;5404696974383 -52 \
    27023038732042240;-7715689712967 -51 27023038727880704;3224511792673 -49 27023038727848448\
    \x3b-44751335396923 -52 27023038727847944;26640689275497 -52 27023038727847937;-2417347281\
    329 -49 27023038727847936;-5714922728995 -51 27023038725783552;-5084281085849 -51 27023038\
    725754880;-29327958757077 -52 27023038725750848;-1790663129793 -49 27023038725750792;86663\
    099922993 -52 27023038725750785;21217468127799 -51 27023038725750784;-1827991058977 -51 27\
    023022168768512;13096379650673 -51 27023022168739840;-1797544551393 -50 27023022168735808;\
    -10369445776269 -51 27023022168735745;17592799845277 -52 27023022168735744;-1651565517850\
    5 -52 27023022034550784;3439225871509 -51 27023022034522112;-25898401113453 -52 2702302203\
    4518080;-20971920619 -42 27023022034518017;-16154274020835 -52 27023022034518016;243817177\
    5363 -52 27023021833224192;-6377778369201 -51 27023021833195520;-26345495836651 -52 270230\
    21833191488;10299867965619 -52 27023021833191425;-13296371303919 -51 27023021833191424;288\
    320604535 -51 27023021829029888;2037282654645 -51 27023021829001216;3713144249629 -51 2702\
    3021828997184;40974946564183 -52 27023021828997121;24150148715613 -50 27023021828997120;77\
    48757784143 -52 27023021822738432;73618560535 -48 27023021822709760;-4641196457717 -51 270\
    23021822705728;-29566731829693 -52 27023021822705665;45357373489325 -52 27023021822705664;\
    -1894942991031 -51 27023021631897600;16718735707221 -50 27023021631868928;-3065474914749 -\
    51 27023021631865344;-5077089014345 -49 27023021631864896;-21828660133431 -51 270230216318\
    64833;-21793099495045 -50 27023021631864832;-3410483807503 -50 27023021627703296;484712026\
    4507 -49 27023021627674624;-12186304454055 -52 27023021627671040;-894722736671 -51 2702302\
    1627670592;11304850141325 -52 27023021627670529;-14744480733863 -51 27023021627670528;1964\
    1711638631 -52 27023021621411840;-5563339273979 -51 27023021621383168;2666761561679 -52 27\
    023021621379584;-1514707580997 -49 27023021621379136;1934071896245 -51 27023021621379073;1\
    63989538691573 -52 27023021621379072;-10573485712591 -51 27023021617217536;-2273313793185\
    1 -50 27023021617188864;67277465226951 -52 27023021617184832;-15339928664321 -52 270230216\
    17184769;-69393026101617 -52 27023021617184768;-1399438966681 -50 27023021615120384;522443\
    07633681 -51 27023021615091712;-14060175191001 -52 27023021615088128;-28258088868563 -52 2\
    7023021615087680;27039557913507 -52 27023021615087617;-15737066490789 -52 2702302161508761\
    6;-22059646379331 -52 27023021564788736;31364231919333 -51 27023021564760064;-615456613377\
    9 -51 27023021564756032;-6274702703531 -52 27023021564755969;-150837689608645 -52 27023021\
    564755968;-1664281353887 -51 27023021560594432;-19846544955803 -51 27023021560565760;-1865\
    7344398631 -52 27023021560561728;5735653311627 -51 27023021560561665;-12934366606517 -51 2\
    7023021560561664;16361428580099 -52 27023021554302976;-36536724311707 -51 2702302155427430\
    4;-9476739483547 -52 27023021554270272;1631198011613 -51 27023021554270209;15499378416973\
    9 -52 27023021554270208;-41744388493209 -52 27023021548011520;-4879715373529 -48 270230215\
    47982848;9239957011237 -51 27023021547979264;-3884565934923 -51 27023021547978816;45450108\
    305093 -52 27023021547978753;-42851823644891 -51 27023021547978752;4776446061 -43 27023021\
    545914368;-38759474768683 -51 27023021545885696;-22370728765563 -52 27023021545881664;-535\
    675229689 -51 27023021545881601;629772269133 -47 27023021545881600;-243891948549 -51 27022\
    970354401281;-3648421352633 -52 27022970352304129;-15383835819519 -52 27022970218086408;21\
    231962594513 -52 27022970218086401;1939485632607 -49 27022970215989249;414484825549 -48 27\
    022970213892104;-577878491681 -51 27022970213892097;-34002082405489 -52 27022970025148417;\
    32455054147307 -52 27022970016759809;-20306409788197 -52 27022970012565512;-988454433089 -\
    52 27022970012565505;-10865449810091 -52 27022970008371201;2766967476779 -50 2702297000627\
    4049;31158032937795 -52 27022961764466689;-1316292641483 -51 27022961762369537;-3020680992\
    5437 -51 27022961630248968;88268493197 -49 27022961630248961;20638678886475 -52 2702296162\
    8151816;-13941868305 -43 27022961628151809;1348638178549 -50 27022961626054657;-1344489805\
    0893 -51 27022961623957512;-3107791082359 -51 27022961623957505;1589387642191 -49 27022961\
    435213825;1301018084343 -49 27022961428922369;-5020537672417 -51 27022961426825217;-713276\
    263303 -49 27022961422630920;13082508052919 -51 27022961422630913;-23464474505453 -51 2702\
    2961418436609;20758878571433 -51 27022961416339457;-11549117158303 -51 27021870842773505;-\
    419941355151 -50 27021870840676353;-5795082063587 -52 27021870706458632;311078068663 -47 2\
    7021870706458625;263196253289 -50 27021870704361473;-8962614580427 -51 27021870702264328;-\
    3402011545711 -52 27021870702264321;-5929188355491 -52 27021870574338049;-1488030128653 -5\
    1 27021870572240897;-24648533814397 -52 27021870568046600;-14492232953101 -52 270218705680\
    46593;9442127649999 -52 27021870565949441;7190836149115 -52 27021870563852289;-20817973237\
    729 -52 27021870505132033;39402999865695 -52 27021870500937736"

/-- Consecutive entries of rows, part 1. -/
noncomputable def rowsChunk1 : ReplayTerms :=
  packedPatterns%
    "20682316259039 -52 27021870\
    500937729;-1457830247849 -47 27021870496743425;-172533716877 -49 27021870494646273;-144976\
    46876009 -52 27021862252838913;-3297434987537 -50 27021862250741761;146195134859 -49 27021\
    862118621192;6248245901479 -50 27021862118621185;33664179283015 -52 27021862116524040;4105\
    146500525 -52 27021862116524033;-18774684395321 -52 27021862114426881;-106370405819 -52 27\
    021862112329736;3579058199035 -52 27021862112329729;-48663381582219 -52 27021861984403457;\
    -3582006802341 -52 27021861982306305;-64249173328917 -52 27021861978112008;-1100940275183 \
    -52 27021861978112001;-1666041203875 -48 27021861973917697;13663322725663 -51 270218619172\
    94593;6605352021391 -52 27021861915197441;17628684021009 -52 27021861911003144;35828691552\
    71 -52 27021861911003137;4066166993289 -51 27021861906808833;37936740798587 -52 2702186190\
    4711681;3075212716845 -52 27021733401722881;-7902216423763 -52 27021733200396352;192828057\
    05433 -52 27021733200396289;1479665198273 -49 27021733196201992;-1598628767461 -51 2702173\
    3196201985;-6518342020373 -51 27021733194104896;-12412590321845 -51 27021733194104833;-219\
    0207996323 -52 27021733066178561;18199166958219 -52 27021733059887168;-16227342008851 -52 \
    27021733059887105;-8320090839033 -52 27021733057789953;-2306680153067 -51 2702173305569280\
    1;924304529207 -52 22518064985673729;564520751421 -50 22518064985669697;-21562883254655 -5\
    2 22518064985669641;44967391808187 -52 22518064985669634;2788135415745 -52 225180649856696\
    33;1631440742727 -52 22518064851456008;11599795938189 -51 22518064851456001;-276390305055\
    9 -50 22518064851451976;-14283900578053 -52 22518064851451969;-16314403184715 -50 22518064\
    851451920;30849796652903 -52 22518064851451913;-12350774388793 -50 22518064851451912;-1012\
    7778539429 -51 22518064851451906;4708869844383 -48 22518064851451905"

/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
  rowsChunk0 ++ rowsChunk1
theorem prefixPageLength : rows.length = 512 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.rows.drop 6870).take 512) =
      ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice013.rows ++
        EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice014.rows).drop 214).take
        512 := by
  have h := PrefixCheck000325.two 214 512 (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice013.prefixPageLength
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice014.prefixPageLength (by
      decide)
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.rows.drop 6870).take 512) [] =
      rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice019
end

section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice020



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms := packedPatterns% "-20241529966393 -52 22518064849358849;-38\
    68385673181 -50 22518064849354817;-40263871131061 -52 22518064849354761;-10750694863537 -51 22\
    518064849354754;-63598272131017 -52 22518064849354753;-1138782116333 -51 22518064847261704;-67\
    95012573341 -52 22518064847261697;22039840747755 -52 22518064847257672;20662140009329 -52 2251\
    8064847257665;76337741611339 -52 22518064847257616;2974968450637 -51 22518064847257609;8409694\
    375265 -52 22518064847257608;39039410805127 -52 22518064847257602;-9717476791941 -50 225180648\
    47257601;-15880364373597 -52 22518064717238273;4722139234307 -50 22518064717234689;-2517255689\
    79 -48 22518064717234241;-2631351148937 -52 22518064717234185;2462357325817 -49 22518064717234\
    178;-11172239175391 -51 22518064717234177;528070484305 -50 22518064713043976;28301715521325 -5\
    2 22518064713043969;1973390333451 -48 22518064713040392;19716697255537 -52 22518064713040385;-\
    15161920440337 -51 22518064713039944;-11539186862443 -52 22518064713039937;-4988505203523 -50 \
    22518064713039888;-194053334587 -51 22518064713039881;18927233063207 -50 22518064713039880;-46\
    73084174005 -51 22518064713039874;8927872183337 -51 22518064713039873;-7731185287725 -52 22518\
    064710946817;26441366457041 -52 22518064710942785;7886117516239 -51 22518064710942729;-8658024\
    938187 -49 22518064710942722;-25068753206661 -52 22518064710942721;7233870773327 -51 225180647\
    08849665;-32420482803851 -52 22518064708846081;-2572314400069 -52 22518064708845633;-334435157\
    7003 -51 22518064708845577;24271739332365 -50 22518064708845570;13265961963663 -52 22518064708\
    845569"
theorem prefixPageLength : rows.length = 42 := by decide +kernel

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.rows.drop 7382).take 42) =
      (EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice014.rows.drop 214).take 42
        := by
  have h := PrefixCheck000325.one 214 42 (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice014.prefixPageLength (by decide)
  exact PrefixCheck000325.finish h

theorem checked : ReplayPlan000325.merge 42 0
    ((EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.rows.drop 7382).take 42) [] =
      rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice020
end
end
end

/- ENReplay.Coefficients.Block316Merge06Part0000 -/
section
section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0000



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000.source ++
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (270, 292,
    (certificateNumeral% "974593856788012050061278237508407069581163725021068112509520004666229\
    2266400135852811408185965781780148259386459910729380536633145154593545034038410418536247\
    0030041415764956424533089563831054878344690221124454317477102398541118576551985175307802\
    221572425040661566596059799691437956968830293")
    ), (427, 338,
    (certificateNumeral% "119846180863310972949165719159930753292249025163985901948353137859036\
    3497687351145138956991335514945559611988546447394065331899468383795231404427014480675785\
    7093063849955161763179817842391932588068325534169081839719576911652725339961024506681871\
    0847521559327361319011985429005127172412518188670160711758905344")
    ), (321, 491,
    (certificateNumeral% "227752241982197251817537523380143895860019822653047403224732522828222\
    8255647005312834003939593337816649265948822625224459514148628774509611870187460652602725\
    1523131637888359265803665901713107762827131741019971673256899194435975553476776291643442\
    612202822395973836603191407963502489235318630917369146026")
    ), (512, 0, 0), (489, 300,
    (certificateNumeral% "292586580198622947783005202486050408331202204787382659647999984399415\
    3978453361459611193962139623863797731235027787107714036141694995948026775269232970912368\
    6535799161880921363809565684737784831807358517773708078095220043977280134146874776944651\
    779654971310734880217304802187136957965083053989601524842496")
    ), (474, 449,
    (certificateNumeral% "268306489557182040096354552391558395224000041242615724259069134918400\
    5324930068877825773895384234296457123537152374205574519751966869337334314258822180516553\
    2968649921290921133837506471522676885207912577073160454636127013270958164382568906406074\
    955025540566296121434614571861402937187955273367552")
    ), (511, 298,
    (certificateNumeral% "119846208990821060476305756673668319253118269044653018272115146674775\
    0870961956829262871901185393196042176156563862212015379735142839764089280616076321703733\
    9886664642932562197102097790981913837485103529226282078410839841861911159637474651071384\
    6882230642692803111442801537693254469517012072604572156579971072")
    ), (465, 208,
    (certificateNumeral% "351387587043500220217484523856594343803398582621733933845975237405868\
    5030937595936058106824610034596498567014943036510668999127936747680229799072803133133110\
    8142776831519534442147919553899731950233963879425565744576197437811982957343590918907312\
    26114920728321200410755987459945884271456598833898043858397866")
    ), (358, 183,
    (certificateNumeral% "743551340274770288275255989676210856402635285465634382771460017775043\
    9035895032815278075916145557908310327254989745588584780550138699465872531951187484569401\
    2841122175187556753334588743152458004927647065370365798910483120062267940704080822059079\
    17810338525974785215337975552479644262879743310324743133200448")
    ), (358, 512,
    (certificateNumeral% "271080710812571141978287850030204347489583429505595089810661337199091\
    7469869837702885519892119705154366239687469197030655565692457946101403340236880329172301\
    2998590984184356865339084993567673129563632990776698116116380203778517409899444242348906\
    158301362732896738648059234691927206145230662494232791022478762")
    ), (429, 188,
    (certificateNumeral% "205667385514935250846330260582615049706569525765238213405195307961378\
    1769683502263567722562729448308142041387862251834524343884918768551978230796934264411264\
    2279273300249192401416904620964379636428833245319659045782263850143877532814605897632752\
    789654029829259526634437057554074"))]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice018.rows

theorem rowsMatch : ReplayPlan000325.slices schedule
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000.rows
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.Block316Merge05Part0000.rows.drop 4614 = []
    := List.drop_eq_nil_of_le (le_of_eq (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0000Slice009.prefixPageLength))
  have rightEnd : EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.rows.drop 7355 = []
    := List.drop_eq_nil_of_le (le_of_eq (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001Slice014.prefixPageLength))
  simp only [schedule, ReplayPlan000325.slices, List.drop_drop, List.drop_zero, List.take_zero,
    Nat.reduceAdd, EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice000.checked,
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice001.checked,
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice002.checked,
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice003.checked,
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice004.checked,
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice005.checked,
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice006.checked,
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice007.checked,
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice008.checked,
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice009.checked,
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice010.checked,
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice011.checked,
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice012.checked,
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice013.checked,
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice014.checked,
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice015.checked,
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice016.checked,
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice017.checked,
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0000Slice018.checked, leftEnd,
    rightEnd, List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block316Merge05Part0000.checked.append
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.checked).trans
    (ReplayPlan000325.sliceCoefficients _
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0000.rows
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block316Merge05Part0000.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.keysMatch).trans
    (ReplayPlan000325.sliceKeys _
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0000.rows
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0001.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0000
end

section
namespace EN.Certificate.ReplayResidualRows.Block316Merge06Part0001



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.source ++
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(0, 512, 0), (0, 512, 0), (330, 452,
    (certificateNumeral% "119846208990821060515287012682964007182893900501843543737080623440441\
    2119690748525744023018620183148968210303854837794671598358891658685573840027088931807089\
    7200419811071151932754572215881494253978211867876360932784193236807644934950168872058190\
    2203087532747337192254171380135906002666368574685852095405708629")
    ), (446, 512,
    (certificateNumeral% "119846208990603114753485821315835437510197721108728140211103639277693\
    9798455919553723432840369368619226542184418221165987441827198063915143645683322043311527\
    7896432844530491132183601656337176671896324643154144407313550590154612874333183729797596\
    6475780675688738905731442753901920092855101098872669400999570090")
    ), (474, 386,
    (certificateNumeral% "114228416158528644659860408813135031985930154286923602686603695176769\
    2532674870636475581490562800330791383763367460576993144333121691982668620301585033569009\
    2249422855663885416979604557888388906772802659611665208778563188438388846060676320200965\
    0852635991552712820963432966964326532177602419046069667071961770")
    ), (511, 405,
    (certificateNumeral% "119846208990821060515287012719268315574531798596153691440309234154820\
    7264883073457922330641219634479658946624039930068297546922582730242114156116107546203821\
    1655552421393007774540358038178720023863078256900072379608026312720296988629427428977635\
    3137955088535647810351745021101190944842263568018504759291947650")
    ), (512, 431,
    (certificateNumeral% "119495075620246120714212213830691352981210826239357868152460737102886\
    1531642136671877979637581587144464330303489892381887123009097140563089364447483926895727\
    1784174479683745811031285205339431805762665813102430948417897534770487912919468041138726\
    0496928859920459882064645065897927901416823479844350214246410922")
    ), (512, 404,
    (certificateNumeral% "119840722531905827080895218986350674567275741406542950191908675662589\
    7459314330676561057496140259774481510712182018492738429740168717394786273643744249439900\
    4910964037252582339050635161960990059035608388443827926433055002933968746509737585661596\
    0446346754698328691597198124779036081869511599717503003775380138")
    ), (512, 213,
    (certificateNumeral% "335819035882448620910077498233917457635096856574078582493065055314256\
    1128368123157676732050640120042348765046999515835343234912363779419455229173968435251618\
    7089385010094125419691848346042851481434996779225075381189517293736242583982319661892307\
    8252468553985993386")
    ), (512, 305,
    (certificateNumeral% "119844837459803862093116198735205518771862148138150186469285971787881\
    6047287544383667222463882298827073515548137946970666486971359391033966357432279804582030\
    2040364945894765158029132259752249489000856303502787434642423710562888740229199952389925\
    8797809806726303323848155592666261383237723153862795585390641152")
    ), (512, 292,
    (certificateNumeral% "839701543069905145593930215593553251527546156680381215777322189796333\
    3469114491773373415121222094352645701600894084181936334219566645034438358314432266320313\
    7572647732132402993668933315531910859658386103151675974209270184444235577039887856751885\
    637154468308626090")
    ), (137, 440,
    (certificateNumeral% "301541899055510925320670201152346452893717457956577443183602775100525\
    947552")
    ), (443, 170,
    (certificateNumeral% "801702266889700326440784705669231402809242072831433993671223310293716\
    4133226726971687696535448499800795164874969292078326024495473857094210035442031296422849\
    3285526057751037481582528614015231821142948803752122919531572231985976922503307509209985\
    209726701964380639285981513190630056197449143637")
    ), (381, 177,
    (certificateNumeral% "162538991021170511320472434063919592949771304257680876229105844131086\
    2630633084949914205867890659068058593128314669645833117075164585475862050111488")
    ), (69, 467,
    (certificateNumeral% "202830649265258736869480236918090247577806884200396361136050206757594\
    0811311578231317742586332375356428865826923989121660466684701600305850815561607346861761\
    1282169146546687477233406356096091717288359103249962121838668274168349992338959825806443\
    1740549612042434560933299812970807845803349")
    ), (426, 177,
    (certificateNumeral% "713370427673890174338194585679469464526656067598369842460456563865815\
    7588980678165684977300971668113975432889995111539589244079739446316729742852065916695161\
    0067909700785249683816974934085151117708152584270359481778875269484610790165385579506690\
    56604985232238206646315961231358287218728140411699942972893864")
    ), (414, 202,
    (certificateNumeral% "272498730261621189812369437963430465164978606715306684459626276737698\
    2628512473971213707987057254305489138776965238385385665202597965229299739507495151747430\
    7317620760110537332218492799197018357753411065145628192260247472406641053463401042268864\
    472322410054660065852205610474961313214433590575754")
    ), (381, 228,
    (certificateNumeral% "725699987101025365384357928469590119587201846206466090601765037534604\
    4182546358476239873369063141740889105976400616714667356024448042109290122855535026932787\
    4314236655982355503100510265666605734966279568935250907367500946135126999038789449550693\
    93771447804833227378696817971386686725869910602721853637132288")
    ), (298, 376,
    (certificateNumeral% "736516403280715058973280559573810607239369736099580793392349419563241\
    3497476281720779043293791000127386067833801089293811907908459644594591555188603356424372\
    5709761311943750728373625444875728064425770289029196951098308933406774221934949772304728\
    6117")), (512, 0, 0), (42, 0, 0)]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice020.rows

theorem rowsMatch : ReplayPlan000325.slices schedule
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.rows
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.rows.drop 7424 = []
    := List.drop_eq_nil_of_le (le_of_eq (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0002Slice014.prefixPageLength))
  have rightEnd : EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows.drop 6661 = []
    := List.drop_eq_nil_of_le (le_of_eq (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add (PrefixCheck000325.add
    (PrefixCheck000325.add (PrefixCheck000325.add
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003Slice013.prefixPageLength))
  simp only [schedule, ReplayPlan000325.slices, List.drop_drop, List.drop_zero, List.take_zero,
    Nat.reduceAdd, EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice000.checked,
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice001.checked,
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice002.checked,
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice003.checked,
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice004.checked,
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice005.checked,
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice006.checked,
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice007.checked,
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice008.checked,
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice009.checked,
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice010.checked,
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice011.checked,
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice012.checked,
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice013.checked,
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice014.checked,
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice015.checked,
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice016.checked,
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice017.checked,
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice018.checked,
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice019.checked,
    EN.Certificate.ReplayResidualRows.Block316Merge06Part0001Slice020.checked, leftEnd,
    rightEnd, List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.checked.append
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.checked).trans
    (ReplayPlan000325.sliceCoefficients _
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.rows
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.keysMatch.append
    EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.keysMatch).trans
    (ReplayPlan000325.sliceKeys _
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0002.rows
      EN.Certificate.ReplayResidualRows.Block316Merge05Part0003.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Block316Merge06Part0001
end
end
