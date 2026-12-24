/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Certificate.Numeral
public import LeanPool.ErdosNesetril.Replay.ReplayPlan000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
meta import LeanPool.ErdosNesetril.Replay.ReplayLiteral
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge08Part0001Slice051
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0932Slice011

public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0952Slice013
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0961
public import LeanPool.ErdosNesetril.Certificate.ReplayMergePageWindow

public import LeanPool.ErdosNesetril.Replay.PrefixCheckMain

/-! Check an ordered merge of rational pattern coefficients using the stored slice equalities. -/

@[expose] public section

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0932



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource312.source ++
    EN.Certificate.ReplayResidualRows.BlockSource313.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (134, 378,
    (certificateNumeral% "126344245792700922456785440141805220968171062590877002859623375490401\
    2819568991606714582038434770896769602645424097553064918278030692394524287343160027002880\
    21195880210030102990744245249967321356222574804176144917878649646306645")
    ), (512, 0, 0), (422, 181,
    (certificateNumeral% "118964543152528984464504278499512624820049212374085491497355550032693\
    7719127851881881004233205251100290732029965997835936815454534484912154077874966917773409\
    7085509272729457134908225894621050150102646535205313929166193496786168654478257011051132\
    4784053018750407796147121624065849374846532624339968686502707200")
    ), (286, 424,
    (certificateNumeral% "264031034600975852146434728728320788804487615458315744071338057610615\
    9273867458049600526535177266889138290803131638233693769868919718014212565899485067999288\
    3998383283047964287755741897269560780917097893909371486093533255044154722049451885014533\
    127206329839740423634712834506010225438232407592531771074288022")
    ), (329, 304,
    (certificateNumeral% "324692286228281380757854259005633655012718687702649145730676806113187\
    1933650727463791414193310355188603249285922516661806954020907400761992886414020313612935\
    8904829752162008884330142299503349384331817773562544709889323780831071128825821969423896\
    54514955096270426")
    ), (272, 455,
    (certificateNumeral% "108555076500586930547412023105954058171895156817461665415555550738209\
    5631868938857195178713317337434079491152839159343869981034558371719613884174394743853292\
    7840083552536279040572819502125725566220412582384728270486704182805755908682794387248758\
    5810728153816304122851504535815463309718285707447540419216970069")
    ), (272, 378,
    (certificateNumeral% "979716921401883154556145575658970929213096949211237590756025035864114\
    4658564737924044089305708518006224110084913232804675556390083696880737388778661447637768\
    4108034851367758873353924075409980789722607063426757672387658590322110492336286959338021\
    499039202690152269941212122000508076319418701470117")
    ), (406, 170,
    (certificateNumeral% "119613037321836091041081500941923932517644698491488150769897437855350\
    0231562929383710583173263929851017699223389770615306678431311785328416865515247445157872\
    2863409776287759969619440215484353107636936984091511007450363769377958525023364936754281\
    1646889594624812252558529635953682754376582817674700208062420309")
    ), (86, 55, 539199144159769488298404836120982)]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice020.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice021.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice022.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice023.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice024.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice025.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice026.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice027.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice029.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice030.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice031.rows

theorem rowsMatch : ReplayPlan000325.slices schedule
    EN.Certificate.ReplayResidualRows.BlockSource312.rows
    EN.Certificate.ReplayResidualRows.BlockSource313.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.BlockSource312.rows.drop 2719 = [] :=
    List.drop_eq_nil_of_le (by decide +kernel)
  have rightEnd : EN.Certificate.ReplayResidualRows.BlockSource313.rows.drop 14121 = [] :=
    List.drop_eq_nil_of_le (by decide +kernel)
  simp only [schedule, ReplayPlan000325.slices, List.drop_drop, List.drop_zero, List.take_zero,
    Nat.reduceAdd, EN.Certificate.ReplayResidualRows.Merge00Part0932Slice000.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice001.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice002.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice003.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice004.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice005.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice006.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice007.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice008.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice009.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice010.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice011.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice012.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice013.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice014.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice015.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice016.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice017.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice018.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice019.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice020.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice021.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice022.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice023.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice024.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice025.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice026.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice027.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice028.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice029.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice030.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0932Slice031.checked, leftEnd, rightEnd,
    List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource312.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource313.checked).trans
    (ReplayPlan000325.sliceCoefficients _ EN.Certificate.ReplayResidualRows.BlockSource312.rows
      EN.Certificate.ReplayResidualRows.BlockSource313.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource312.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource313.keysMatch).trans
    (ReplayPlan000325.sliceKeys _ EN.Certificate.ReplayResidualRows.BlockSource312.rows
      EN.Certificate.ReplayResidualRows.BlockSource313.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge00Part0932
end

section
namespace EN.Certificate.ReplayResidualRows.Merge00Part0952



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource325.source ++
    EN.Certificate.ReplayResidualRows.BlockSource326Rows000Count008.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(512, 0, 0), (512, 0, 0), (512, 0, 0), (512,
    0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512,
    0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512,
    0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (372, 140, 0), (110,
    154, 5726623061)]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice020.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice021.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice022.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice023.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice024.rows

theorem rowsMatch : ReplayPlan000325.slices schedule
    EN.Certificate.ReplayResidualRows.BlockSource325.rows
    EN.Certificate.ReplayResidualRows.BlockSource326Rows000Count008.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.BlockSource325.rows.drop 12258 = [] :=
    List.drop_eq_nil_of_le (by decide +kernel)
  have rightEnd : EN.Certificate.ReplayResidualRows.BlockSource326Rows000Count008.rows.drop 294
    = [] := List.drop_eq_nil_of_le (by decide +kernel)
  simp only [schedule, ReplayPlan000325.slices, List.drop_drop, List.drop_zero, List.take_zero,
    Nat.reduceAdd, EN.Certificate.ReplayResidualRows.Merge00Part0952Slice000.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice001.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice002.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice003.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice004.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice005.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice006.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice007.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice008.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice009.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice010.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice011.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice012.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice013.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice014.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice015.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice016.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice017.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice018.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice019.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice020.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice021.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice022.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice023.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0952Slice024.checked, leftEnd, rightEnd,
    List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource325.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource326Rows000Count008.checked).trans
    (ReplayPlan000325.sliceCoefficients _ EN.Certificate.ReplayResidualRows.BlockSource325.rows
      EN.Certificate.ReplayResidualRows.BlockSource326Rows000Count008.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource325.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource326Rows000Count008.keysMatch).trans
    (ReplayPlan000325.sliceKeys _ EN.Certificate.ReplayResidualRows.BlockSource325.rows
      EN.Certificate.ReplayResidualRows.BlockSource326Rows000Count008.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge00Part0952
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0483Slice000



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice000.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice000.prefixPageLength

theorem checked : ReplayPlan000325.merge 512 0
    (EN.Certificate.ReplayResidualRows.Merge00Part0966.rows.take 512) [] = rows := by
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0483Slice000
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0483Slice001



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice001.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice001.prefixPageLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0966.rows.drop 512).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0966Slice001.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice001.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice002.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice020.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge00Part0966.rows.drop 512).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0483Slice001
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0483Slice002



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice002.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice002.prefixPageLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0966.rows.drop 1024).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0966Slice002.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice002.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice003.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice020.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge00Part0966.rows.drop 1024).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0483Slice002
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0483Slice003



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice003.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice003.prefixPageLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0966.rows.drop 1536).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0966Slice003.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice003.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice004.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice020.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge00Part0966.rows.drop 1536).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0483Slice003
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0483Slice004



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice004.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice004.prefixPageLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0966.rows.drop 2048).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0966Slice004.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice004.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice005.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice020.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge00Part0966.rows.drop 2048).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0483Slice004
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0483Slice005



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice005.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice005.prefixPageLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0966.rows.drop 2560).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0966Slice005.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice005.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice006.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice020.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge00Part0966.rows.drop 2560).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0483Slice005
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0483Slice006



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice006.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice006.prefixPageLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0966.rows.drop 3072).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0966Slice006.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice006.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice007.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice020.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge00Part0966.rows.drop 3072).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0483Slice006
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0483Slice007



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice007.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice007.prefixPageLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0966.rows.drop 3584).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0966Slice007.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice007.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice008.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice020.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge00Part0966.rows.drop 3584).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0483Slice007
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0483Slice008



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice008.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice008.prefixPageLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0966.rows.drop 4096).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0966Slice008.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice008.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice009.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice020.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge00Part0966.rows.drop 4096).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0483Slice008
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0483Slice009



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice009.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice009.prefixPageLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0966.rows.drop 4608).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0966Slice009.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice009.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice010.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice020.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge00Part0966.rows.drop 4608).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0483Slice009
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0483Slice010



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice010.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice010.prefixPageLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0966.rows.drop 5120).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0966Slice010.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice010.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice011.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice020.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge00Part0966.rows.drop 5120).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0483Slice010
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0483Slice011



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice011.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice011.prefixPageLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0966.rows.drop 5632).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0966Slice011.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice011.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice012.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice020.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge00Part0966.rows.drop 5632).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0483Slice011
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0483Slice012



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice012.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice012.prefixPageLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0966.rows.drop 6144).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0966Slice012.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice012.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice013.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice020.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge00Part0966.rows.drop 6144).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0483Slice012
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0483Slice013



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice013.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice013.prefixPageLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0966.rows.drop 6656).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0966Slice013.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.one 0 512 (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice013.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice014.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice020.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge00Part0966.rows.drop 6656).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0483Slice013
end

section
namespace EN.Certificate.ReplayResidualRows.Merge01Part0483Slice014



/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice014.rows -- repeated ordered page
theorem prefixPageLength : rows.length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice014.prefixPageLength

-- Residual merge page-window format v1

private theorem leftWindow :
    ((EN.Certificate.ReplayResidualRows.Merge00Part0966.rows.drop 7168).take 512) =
      ((EN.Certificate.ReplayResidualRows.Merge00Part0966Slice014.rows).drop 0).take 512 := by
  have h := PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more
    (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.more (PrefixCheckMain.one 0 512
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add (PrefixCheckMain.add
    (PrefixCheckMain.add
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice000.prefixPageLength
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice001.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice002.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice003.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice004.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice005.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice006.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice007.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice008.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice009.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice010.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice011.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice012.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice013.prefixPageLength)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice014.prefixPageLength (by decide))
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice015.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice016.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice017.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice018.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice019.rows)
    EN.Certificate.ReplayResidualRows.Merge00Part0966Slice020.rows
  exact PrefixCheckMain.finish h

theorem checked : ReplayPlan000325.merge 512 0
    ((EN.Certificate.ReplayResidualRows.Merge00Part0966.rows.drop 7168).take 512) [] = rows := by
  rw [leftWindow]
  checked_rfl



end EN.Certificate.ReplayResidualRows.Merge01Part0483Slice014
end
