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

namespace EN.Certificate.ReplayResidualRows.Merge00Part0972



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource339.source ++
    EN.Certificate.ReplayResidualRows.BlockSource340.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(512, 0, 0), (512, 0, 0), (512, 0, 0), (512,
    0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512,
    0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512,
    0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512,
    0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512,
    0, 0), (348, 164, 0), (28, 499,
    (certificateNumeral% "185476275898850055356056214162681704181279108514474454704781319998725\
    8515241038562469655887011884304488096882857801406231250882400820410373591337298055842914\
    7195480963989227278953290292372972905625810034402581482167348573874574696804135844080273\
    92164384466167676986745093039997303425557738434300698904843605")
    ), (407, 235,
    (certificateNumeral% "227601559123117933562570264123787880659980497365394410407307051306933\
    5490129099401215739757203286041291437611985106975680839308609525271614303882718836262685\
    727157780131906062242150389803040601393162218332683189103031945775816166305553157455913")
    ), (375, 166,
    (certificateNumeral% "440245442613054371960283154097097172099039438363434601773300590855561\
    5854639373828812694564227599296921936759449794968389770251017341176652186571249535853913\
    8546157287365365977711805192655798017620113168880003413120032968453717197785931110684537\
    679395926715898559201280")
    ), (455, 75,
    (certificateNumeral% "295006046203553827867075870442514843743227566277592072686220174738421\
    6187167219940760763267054128689940693389659509116656294382541424513177806325796191625377\
    2437871779289289515242554561050322486140594378367674994469578303858601585936580263628850\
    212972402837525740963403665031961143388877240082054257324326912")
    ), (284, 251,
    (certificateNumeral% "340623412827258847856020943024953781942178348447651420416434729168948\
    4172388753425407688943157428189516629753125159710364310565510250714370687729373892478184\
    7628639917970208279983882059738937325671638223043020518274816977566882966677535938331992\
    52739542717440878173720875593370908939766861561856")
    ), (414, 122,
    (certificateNumeral% "112355890594286188443832724070759651878802655605677370954197354123689\
    4891954902623332515446883166498250074703599984178994249243144249173995549385954362740708\
    7565564800273951308620338240344193853537943234787037737461954684901008890089620555322989\
    2906132642386445408471062507415025495966097527644165348408688640")
    ), (448, 95,
    (certificateNumeral% "625626402400391685830929807453727755271842942968650200822604065357535\
    0465214279642237906812534224872431161922462259731776901988476841287688411005162526808843\
    9301943383430461743391787707264526351987790203022030329290216652434048982629453236513837\
    6998343686")
    ), (375, 137,
    (certificateNumeral% "450811333235767676887329926489027830991329467225641461191414418706554\
    7215793194960992812875965104313972509269687217782690098966839140452237209481489940548280\
    6226544198886288539447607370296404937695624656507095834399053908059675238543386331295601\
    813480143196909161017595221")
    ), (245, 267,
    (certificateNumeral% "328350051636620641875235960976097411938145934607034010956490520925277\
    3778810550350121772254625749368107787580604416")
    ), (248, 148,
    (certificateNumeral% "8570336236047948136223797825819533880118415966841561788274005"))]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice020.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice021.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice022.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice023.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice024.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice025.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice026.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice027.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice028.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice029.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice030.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice031.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice032.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice033.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice034.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice035.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice036.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice037.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice038.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice039.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice040.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice041.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice042.rows

private theorem leftEnd :
    EN.Certificate.ReplayResidualRows.BlockSource339.rows.drop 20011 = [] := by
  apply List.drop_eq_nil_of_le
  have length032 :
      EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice032.rows.length = 512 :=
    by decide +kernel
  have length033 :
      EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice033.rows.length = 512 :=
    by decide +kernel
  have length034 :
      EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice034.rows.length = 512 :=
    by decide +kernel
  have length035 :
      EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice035.rows.length = 512 :=
    by decide +kernel
  have length036 :
      EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice036.rows.length = 512 :=
    by decide +kernel
  have length037 :
      EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice037.rows.length = 512 :=
    by decide +kernel
  have length038 :
      EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice038.rows.length = 512 :=
    by decide +kernel
  have length039 :
      EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice039.rows.length = 43 :=
    by decide +kernel
  simpa only [EN.Certificate.ReplayResidualRows.BlockSource339.rows,
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000.rows,
    List.length_append,
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice000.windowLength,
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice001.windowLength,
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice002.windowLength,
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice003.windowLength,
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice004.windowLength,
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice005.windowLength,
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice006.windowLength,
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice007.windowLength,
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice008.windowLength,
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice009.windowLength,
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice010.windowLength,
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice011.windowLength,
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice012.windowLength,
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice013.windowLength,
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice014.windowLength,
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice015.windowLength,
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice016.windowLength,
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice017.windowLength,
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice018.windowLength,
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice019.windowLength,
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice020.windowLength,
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice021.windowLength,
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice022.windowLength,
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice023.windowLength,
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice024.windowLength,
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice025.windowLength,
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice026.windowLength,
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice027.windowLength,
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice028.windowLength,
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice029.windowLength,
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice030.windowLength,
    EN.Certificate.ReplayResidualRows.Block339UpperMerge08Part0000Slice031.windowLength,
    length032,
    length033,
    length034,
    length035,
    length036,
    length037,
    length038,
    length039,
    Nat.reduceAdd] using (show 20011 ≤ 20011 by decide)

theorem rowsMatch : ReplayPlan000325.slices schedule
    EN.Certificate.ReplayResidualRows.BlockSource339.rows
    EN.Certificate.ReplayResidualRows.BlockSource340.rows = rows := by
  have rightEnd : EN.Certificate.ReplayResidualRows.BlockSource340.rows.drop 2159 = [] :=
    List.drop_eq_nil_of_le (by decide +kernel)
  simp only [schedule, ReplayPlan000325.slices, List.drop_drop, List.drop_zero, List.take_zero,
    Nat.reduceAdd, EN.Certificate.ReplayResidualRows.Merge00Part0972Slice000.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice001.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice002.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice003.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice004.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice005.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice006.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice007.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice008.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice009.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice010.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice011.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice012.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice013.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice014.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice015.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice016.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice017.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice018.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice019.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice020.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice021.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice022.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice023.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice024.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice025.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice026.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice027.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice028.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice029.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice030.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice031.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice032.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice033.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice034.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice035.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice036.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice037.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice038.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice039.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice040.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice041.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0972Slice042.checked, leftEnd, rightEnd,
    List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource339.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource340.checked).trans
    (ReplayPlan000325.sliceCoefficients _ EN.Certificate.ReplayResidualRows.BlockSource339.rows
      EN.Certificate.ReplayResidualRows.BlockSource340.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource339.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource340.keysMatch).trans
    (ReplayPlan000325.sliceKeys _ EN.Certificate.ReplayResidualRows.BlockSource339.rows
      EN.Certificate.ReplayResidualRows.BlockSource340.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge00Part0972
