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

namespace EN.Certificate.ReplayResidualRows.Merge00Part0971



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.BlockSource337.source ++
    EN.Certificate.ReplayResidualRows.BlockSource338.source
/-- The left and right slice lengths with the packed base-four merge plan. -/
noncomputable def schedule : List (ℕ × ℕ × ℕ) := [(512, 0, 0), (512, 0, 0), (512, 0, 0), (512,
    0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512,
    0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512,
    0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512, 0, 0), (512,
    0, 0), (512, 0, 0), (512, 0, 0), (104, 408, 0), (0, 512, 0), (78, 478,
    (certificateNumeral% "118347125164905841656714779519666459775403883994092838876615964726314\
    1816629328925161841256775200877550535104444883159840418309813644611254045199132866148394\
    9590990683142597452127109442678839177097773415687620453884679891290320181020974800116438\
    5994395430284159621439663614568736609687893839900367202114950485")
    ), (440, 177,
    (certificateNumeral% "243163301610284155980791782822371975778219899525822651459593859675646\
    7427660879768342440747775117819833697161930225742018757125498468166233063702223416382266\
    8586699896684241084918968779433065488003699991515516626457962998698815329031368766943616\
    774114815047552435534507712695059767867229047843082152347443794")
    ), (468, 171,
    (certificateNumeral% "117830919561765161974297941104398313718352590015976669626998458577489\
    8537721733369346750659399358127551380996378403404645994942741137608958194161773746479013\
    1425921444020650788421921821238212940015091573639233878611240156552790293964763469218153\
    74786833515454159873516539386410")
    ), (24, 488, 0), (132, 394,
    (certificateNumeral% "231748026726213249073133836706141526534044848170380437896314862192711\
    8159031334127369553952424873566793579760439725659938275683665784860525567015288152743992\
    7968720791620432309708485042785621685876053215218203694079144759340699953142417416068995\
    192289134297442645667772255229815425513785965238943045821748565")
    ), (331, 214,
    (certificateNumeral% "149259014860363225550174301555149580934688743827804747727089489385849\
    2969713830100896411417666125926596079722296429677984670427696500732793081405408828166186\
    2202394143671830596747215700120834466580920654509580654969818157883344199755715435589316\
    46966810413743485910739901213046163431064380322311768977178629")
    ), (195, 343,
    (certificateNumeral% "340623412827258847856020943024953781942178348447651420416434729375950\
    8295456365338939661594440764929859144442614088525216379627500191733180994853202406112290\
    6794763485031862212565977112648504529098305760750308402322188050911249785846279530022717\
    78464551853598372920022330982780119312536470290466")
    ), (277, 235,
    (certificateNumeral% "364162494894345108088414305797256959161399067842746130999774293293139\
    9536813469461993571505969318183317738788505427007048848070876703055915887912988183782486\
    9284714235422839805803042769474468862866987666251648472309712880239973433967361084358656")
    ), (380, 132,
    (certificateNumeral% "114909422147958068723515170988144037408502356439273174018693112421170\
    8101546711590428738871305925959834768765462953153392595568382863604220435858595269439496\
    71964106484754108323346634612120424446748179330710036807680")
    ), (113, 399, 7433581732843539396591853710375753969827840), (149, 363,
    (certificateNumeral% "117667248279509062372879535091859494306306412993815730195141747119278\
    9095983832708294114133748012498737874110624284998574218040360782662894844397120202894211\
    01283170478446505023859669687195980321823223311618105431905621")), (47, 246, 0)]
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice000.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice001.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice002.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice003.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice004.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice005.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice006.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice007.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice008.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice009.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice010.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice011.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice012.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice013.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice015.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice016.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice017.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice018.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice019.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice020.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice021.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice022.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice023.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice024.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice025.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice026.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice027.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice028.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice031.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice032.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice033.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice037.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice038.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice039.rows ++
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice040.rows

theorem rowsMatch : ReplayPlan000325.slices schedule
    EN.Certificate.ReplayResidualRows.BlockSource337.rows
    EN.Certificate.ReplayResidualRows.BlockSource338.rows = rows := by
  have leftEnd : EN.Certificate.ReplayResidualRows.BlockSource337.rows.drop 16562 = [] :=
    List.drop_eq_nil_of_le (by decide +kernel)
  have rightEnd : EN.Certificate.ReplayResidualRows.BlockSource338.rows.drop 4560 = [] :=
    List.drop_eq_nil_of_le (by decide +kernel)
  simp only [schedule, ReplayPlan000325.slices, List.drop_drop, List.drop_zero, List.take_zero,
    Nat.reduceAdd, EN.Certificate.ReplayResidualRows.Merge00Part0971Slice000.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice001.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice002.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice003.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice004.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice005.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice006.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice007.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice008.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice009.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice010.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice011.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice012.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice013.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice014.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice015.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice016.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice017.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice018.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice019.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice020.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice021.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice022.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice023.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice024.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice025.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice026.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice027.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice028.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice029.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice030.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice031.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice032.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice033.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice034.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice035.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice036.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice037.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice038.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice039.checked,
    EN.Certificate.ReplayResidualRows.Merge00Part0971Slice040.checked, leftEnd, rightEnd,
    List.append_nil, List.append_assoc, rows]

theorem checked : ReplayCoefficientsEq source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource337.checked.append
    EN.Certificate.ReplayResidualRows.BlockSource338.checked).trans
    (ReplayPlan000325.sliceCoefficients _ EN.Certificate.ReplayResidualRows.BlockSource337.rows
      EN.Certificate.ReplayResidualRows.BlockSource338.rows rows rowsMatch)

theorem keysMatch : ReplaySameKeys source rows :=
  (EN.Certificate.ReplayResidualRows.BlockSource337.keysMatch.append
    EN.Certificate.ReplayResidualRows.BlockSource338.keysMatch).trans
    (ReplayPlan000325.sliceKeys _ EN.Certificate.ReplayResidualRows.BlockSource337.rows
      EN.Certificate.ReplayResidualRows.BlockSource338.rows rows rowsMatch)



end EN.Certificate.ReplayResidualRows.Merge00Part0971
