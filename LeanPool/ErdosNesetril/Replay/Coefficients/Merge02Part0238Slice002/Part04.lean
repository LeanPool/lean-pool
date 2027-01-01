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
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge01Part0466
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0949
public import LeanPool.ErdosNesetril.Certificate.ReplayMergePageWindow
public import LeanPool.ErdosNesetril.Replay.PrefixCheckMain
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0963Slice017
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0964Slice001
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0965Slice000
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0965Slice029
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0971Slice014
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0972Slice003
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0972Slice032
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0974Slice004
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0974Slice032
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0975Slice008
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0975Slice035
public import LeanPool.ErdosNesetril.Replay.Coefficients.Merge00Part0977

/-! Verify an ordered batch of coefficient merge pages. -/

@[expose] public section

namespace EN.Certificate.ReplayResidualRows.Merge00Part0965



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource331.source ++
    EN.Certificate.ReplayResidualRows.BlockSource332.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0, 512, 0), (0,
    512, 0), (74, 438,
    (certificateNumeral% "167940308613988636764634381903494709815612578721402970036812054006790\
    7659393071681577101567229134839040992720900399299236559383263596488753161554268083380307\
    8600142288176380289991109138375169151720181557598469683461126591134120996438293358445709\
    1165062439785289045")
    ), (512, 0, 0), (512, 0, 0), (495, 26,
    (certificateNumeral% "163920903307802531183406963853157641700409371935486764810764382407406\
    5371587255064638546861171394094894684287631662750365082411426120748860283137727741040124\
    8094981399671563457011445626557421918511207278421884463913663582937535860507580889069926\
    19448884255327799442657792924749420978009128001253462723526656")
    ), (269, 457,
    (certificateNumeral% "290252545772849490542403548697750223201987275697461846367580804742875\
    3016402508080715015327525371237484946934328624341105190121197313322182502277811017901534\
    0635157232031817975570374365252080798275113128298132786703017015573477729144594286476741\
    638082092260126150270123724116783133610405959134476599250474661")
    ), (232, 468,
    (certificateNumeral% "297310787688767630893691294536660997392218009993344841340478521476683\
    6290937231114131955037664501716388003954050446298973989952049765928244389795491560351501\
    6545304847558771066413654264906404346755669581244216334541313560615462908742052080833364\
    709478032257579331734103008558078347945235954898016553417660053")
    ), (204, 489,
    (certificateNumeral% "181430343050380935879530839800018661636319705012599274166703634859530\
    0538524644494373967031345183838462182092266528047062635500488248715884163475296889631098\
    8440780516255921842898863666686761572357088877869571278382469175969484175208833049173712\
    36531493993952929455889951604912208753992045642618563908490917")
    ), (327, 346,
    (certificateNumeral% "453490121348105735214419199944073006899226809533249327282972675634924\
    4468292758314430186859575613347152251025001619026589008045468134862803591878044862608179\
    9369329536751611104208942593375546449784850081700352130809358947373673969592941480617161\
    9479831552664081081816089781343610763649650739881460887978330")
    ), (153, 463,
    (certificateNumeral% "116114731107350409903868615270104307270876395858934648159399482351406\
    8017810324760413053602217185236344499303229310671130158032888504266688474375171888983164\
    3807575012294153241365849116382388979958822784680477962187912898577254371079932605799695\
    7032000903643845397234636850192858222343858326830980873778795850")
    ), (238, 459,
    (certificateNumeral% "673037432817042265031658022254864364650726419959637327820893474437177\
    6720995245744425154956681166215211575091483097820817137847895125910976973956314186266899\
    4661386638732950925609724658633023935972054470687395683542458922940940253146547958324041\
    41498066530897960352216164052147527325909263089498490442963541")
    ), (268, 352,
    (certificateNumeral% "328180335445128491340371268842905701220044050993560938842518988839479\
    5404754884704432682611213175114961505378046178616248373888937043648024740430781818074824\
    7947403706660913460644631653690257079265465079313858892967491688289899929")
    ), (512, 0, 0), (209, 248,
    (certificateNumeral% "174589482225421330869509198111967354308420651870091533417555539153649\
    45921094205109404550031037589210579686332912043965685060956218325152084342661081600"))]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice020.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice021.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice022.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice023.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice024.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice025.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice026.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice027.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice028.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice030.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice031.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice032.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice033.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice034.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice035.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice036.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice037.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice038.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice039.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice040.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice041.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice042.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice043.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.rows

private theorem rightEnd :
    EN.Certificate.ReplayResidualRows.BlockSource332.rows.drop 20130 = [] := by
  apply List.drop_eq_nil_of_le
  have length000 :
      EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice000.rows.length = 512 :=
    by decide +kernel
  have length039 :
      EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice039.rows.length = 162 :=
    by decide +kernel
  simpa only [EN.Certificate.ReplayResidualRows.BlockSource332.rows,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000.rows,
    List.length_append,
    length000,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice001.windowLength,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice002.windowLength,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice003.windowLength,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice004.windowLength,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice005.windowLength,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice006.windowLength,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice007.windowLength,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice008.windowLength,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice009.windowLength,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice010.windowLength,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice011.windowLength,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice012.windowLength,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice013.windowLength,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice014.windowLength,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice015.windowLength,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice016.windowLength,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice017.windowLength,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice018.windowLength,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice019.windowLength,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice020.windowLength,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice021.windowLength,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice022.windowLength,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice023.windowLength,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice024.windowLength,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice025.windowLength,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice026.windowLength,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice027.windowLength,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice028.windowLength,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice029.windowLength,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice030.windowLength,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice031.windowLength,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice032.windowLength,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice033.windowLength,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice034.windowLength,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice035.windowLength,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice036.windowLength,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice037.windowLength,
    EN.Certificate.ReplayResidualRows.Block332UpperMerge08Part0000Slice038.windowLength,
    length039,
    Nat.reduceAdd] using (show 20130 ≤ 20130 by decide)

theorem rowsMatch : ReplayPlan000325.slices schedule
    EN.Certificate.ReplayResidualRows.BlockSource331.rows
    EN.Certificate.ReplayResidualRows.BlockSource332.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.BlockSource331.rows.drop 4005 = [] :=
    List.drop_eq_nil_of_le (by decide +kernel)
  simp only [schedule, ReplayPlan000325.slices, List.drop_drop, List.drop_zero, List.take_zero,
    Nat.reduceAdd, EN.Certificate.ReplayResidualRows.Merge00Part0965Slice000.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice001.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice002.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice003.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice004.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice005.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice006.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice007.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice008.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice009.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice010.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice011.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice012.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice013.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice014.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice015.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice016.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice017.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice018.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice019.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice020.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice021.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice022.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice023.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice024.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice025.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice026.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice027.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice028.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice029.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice030.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice031.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice032.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice033.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice034.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice035.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice036.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice037.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice038.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice039.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice040.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice041.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice042.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice043.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0965Slice044.checked, leftEnd, rightEnd,
    List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource331.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource332.checked).trans
    (ReplayPlan000325.sliceCoefficients _ EN.Certificate.ReplayResidualRows.BlockSource331.rows
      EN.Certificate.ReplayResidualRows.BlockSource332.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource331.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource332.keysMatch).trans
    (ReplayPlan000325.sliceKeys _ EN.Certificate.ReplayResidualRows.BlockSource331.rows
      EN.Certificate.ReplayResidualRows.BlockSource332.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge00Part0965
