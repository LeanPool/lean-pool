/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.DemoChecker

/-!
# Intermediate states of the demo comparison runs

Rotation powers for the initial cursors and states halfway through each demo chunk.
-/

@[expose] public section

namespace Fig8C

/-- Enclosure of the rotation by 200 base angles. -/
def rotationPower1 : CS :=
  ⟨⟨1198583291611651593444555, 1198583291666440713268407⟩, ⟨157796483883407944425269,
  157796483938197064249119⟩⟩

/-- Enclosure of the rotation by 400 base angles. -/
def rotationPower2 : CS :=
  ⟨⟨1167732671171919572693278, 1167732671294980032796849⟩, ⟨312893026170910357627238,
  312893026293970817730816⟩⟩

/-- Enclosure of the rotation by 600 base angles. -/
def rotationPower3 : CS :=
  ⟨⟨1116901820963557226334362, 1116901821169218339647095⟩, ⟨462635882022075104852753,
  462635882227736218165487⟩⟩

/-- Enclosure of the rotation by 800 base angles. -/
def rotationPower4 : CS :=
  ⟨⟨1046960470925455352635778, 1046960471228929986754092⟩, ⟨604462909655577270304325,
  604462909959051904422640⟩⟩

/-- Enclosure of the rotation by 1000 base angles. -/
def rotationPower5 : CS :=
  ⟨⟨959105336946862637427517, 959105337364307919874944⟩, ⟨735947409305417850646404,
  735947409722863133093838⟩⟩

/-- Enclosure of the rotation by 1200 base angles. -/
def rotationPower6 : CS :=
  ⟨⟨854839644726705850667154, 854839645275312579457125⟩, ⟨854839644726705850699769,
  854839645275312579489745⟩⟩

/-- Enclosure of the rotation by 1400 base angles. -/
def rotationPower7 : CS :=
  ⟨⟨735947409165082742158670, 735947409863198241525978⟩, ⟨959105336806527529008676,
  959105337504643028375995⟩⟩

/-- Evaluated value of the initial cursor `B0`. -/
def initialCursorB : CS :=
  ⟨⟨605148013884787397497393, 605148014751179653310310⟩, ⟨1046564626380601990931472,
  1046564627246994246744378⟩⟩

/-- Evaluated value of the initial cursor `C0`. -/
def initialCursorC : CS :=
  ⟨⟨603777545929844496843801, 603777546798031700485990⟩, ⟨1047355866421888399816426,
  1047355867290075603458604⟩⟩

/-- `demoBox` state after 20 steps of demo chunk 0. -/
def demoBoxMid0 : St := shootingBoxMid0

/-- `demoCursorA` state after 20 steps of demo chunk 0. -/
def demoCursorAMid0 : CS :=
  ⟨⟨1208490579831095283768501, 1208490579841269017831638⟩, ⟨32436950808933450879961,
  32436950819107184943097⟩⟩

/-- `demoCursorB` state after 20 steps of demo chunk 0. -/
def demoCursorBMid0 : CS :=
  ⟨⟨632336512892951867724052, 632336513795726126395491⟩, ⟨1030365066513922747961662,
  1030365067416697006633090⟩⟩

/-- `demoCursorC` state after 20 steps of demo chunk 0. -/
def demoCursorCMid0 : CS :=
  ⟨⟨576154066039581518540485, 576154066944104788881607⟩, ⟨1062802017327068560041210,
  1062802018231591830382318⟩⟩

/-- `demoBox` state after 20 steps of demo chunk 1. -/
def demoBoxMid1 : St := shootingBoxMid1

/-- `demoCursorA` state after 20 steps of demo chunk 1. -/
def demoCursorAMid1 : CS :=
  ⟨⟨1205136766642843331837988, 1205136766674426082477472⟩, ⟨95640007190786980578691,
  95640007222369731218170⟩⟩

/-- `demoCursorB` state after 20 steps of demo chunk 1. -/
def demoCursorBMid1 : CS :=
  ⟨⟨685395058698989879494151, 685395059677692113156064⟩, ⟨995859050868376645370936,
  995859051847078879032837⟩⟩

/-- `demoCursorC` state after 20 steps of demo chunk 1. -/
def demoCursorCMid1 : CS :=
  ⟨⟨519741706980399839664363, 519741707960187581956831⟩, ⟨1091499058074412246962963,
  1091499059054199989255419⟩⟩

/-- `demoBox` state after 20 steps of demo chunk 2. -/
def demoBoxMid2 : St := shootingBoxMid2

/-- `demoCursorA` state after 20 steps of demo chunk 2. -/
def demoCursorAMid2 : CS :=
  ⟨⟨1198479757344157489384720, 1198479757399253541586621⟩, ⟨158580920959690528011661,
  158580921014786580213556⟩⟩

/-- `demoCursorB` state after 20 steps of demo chunk 2. -/
def demoCursorBMid2 : CS :=
  ⟨⟨736574984286846957853859, 736574985345821417138786⟩, ⟨958623454782200822245516,
  958623455841175281530434⟩⟩

/-- `demoCursorC` state after 20 steps of demo chunk 2. -/
def demoCursorCMid2 : CS :=
  ⟨⟨461904772026070221422737, 461904773084672434526920⟩, ⟨1117204375769625499464212,
  1117204376828227712568386⟩⟩

/-- `demoBox` state after 20 steps of demo chunk 3. -/
def demoBoxMid3 : St := shootingBoxMid3

/-- `demoCursorA` state after 20 steps of demo chunk 3. -/
def demoCursorAMid3 : CS :=
  ⟨⟨1188537798334743605959135, 1188537798415510407273149⟩, ⟨221087175445913997640687,
  221087175526680798954687⟩⟩

/-- `demoCursorB` state after 20 steps of demo chunk 3. -/
def demoCursorBMid3 : CS :=
  ⟨⟨785736009037771186865753, 785736010181519319978692⟩, ⟨918760338435864327612150,
  918760339579612460725074⟩⟩

/-- `demoCursorC` state after 20 steps of demo chunk 3. -/
def demoCursorCMid3 : CS :=
  ⟨⟨402801788194939054154675, 402801789336024452219704⟩, ⟨1139847513923493093457202,
  1139847515064578491522217⟩⟩

/-- `demoBox` state after 20 steps of demo chunk 4. -/
def demoBoxMid4 : St := shootingBoxMid4

/-- `demoCursorA` state after 20 steps of demo chunk 4. -/
def demoCursorAMid4 : CS :=
  ⟨⟨1175338139833127425048325, 1175338139941775985848675⟩, ⟨282987445350605166883834,
  282987445459253727684169⟩⟩

/-- `demoCursorB` state after 20 steps of demo chunk 4. -/
def demoCursorBMid4 : CS :=
  ⟨⟨832743385999862481918276, 832743387233050846584326⟩, ⟨876378963860222491872787,
  876378965093410856538830⟩⟩

/-- `demoCursorC` state after 20 steps of demo chunk 4. -/
def demoCursorCMid4 : CS :=
  ⟨⟨342594752657313077924443, 342594753884677004472623⟩, ⟨1159366409268064158247709,
  1159366410495428084795875⟩⟩

/-- `demoBox` state after 20 steps of demo chunk 5. -/
def demoBoxMid5 : St := shootingBoxMid5

/-- `demoCursorA` state after 20 steps of demo chunk 5. -/
def demoCursorAMid5 : CS :=
  ⟨⟨1158916961185699575011104, 1158916961324495060880818⟩, ⟨344112066336524995079046,
  344112066475320480948742⟩⟩

/-- `demoCursorB` state after 20 steps of demo chunk 5. -/
def demoCursorBMid5 : CS :=
  ⟨⟨877468271220101058528963, 877468272547569868468334⟩, ⟨831595495456884519449374,
  831595496784353329388735⟩⟩

/-- `demoCursorC` state after 20 steps of demo chunk 5. -/
def demoCursorCMid5 : CS :=
  ⟨⟨281448688712475374659148, 281448690030048334254799⟩, ⟨1175707561867755182676576,
  1175707563185328142272215⟩⟩

/-- `demoBox` state after 20 steps of demo chunk 6. -/
def demoBoxMid6 : St := shootingBoxMid6

/-- `demoCursorA` state after 20 steps of demo chunk 6. -/
def demoCursorAMid6 : CS :=
  ⟨⟨1139319271701641729334187, 1139319271872904262144038⟩, ⟨404293500066202593644773,
  404293500237465126454607⟩⟩

/-- `demoCursorB` state after 20 steps of demo chunk 6. -/
def demoCursorBMid6 : CS :=
  ⟨⟨919788076896666253487595, 919788078323438594350139⟩, ⟨784532681599662593789679,
  784532683026434934652207⟩⟩

/-- `demoCursorC` state after 20 steps of demo chunk 6. -/
def demoCursorCMid6 : CS :=
  ⟨⟨219531193471292153886502, 219531194883148989790471⟩, ⟨1188826181758954206370499,
  1188826183170811042274460⟩⟩

/-- `demoBox` state after 20 steps of demo chunk 7. -/
def demoBoxMid7 : St := shootingBoxMid7

/-- `demoCursorA` state after 20 steps of demo chunk 7. -/
def demoCursorAMid7 : CS :=
  ⟨⟨1116598787285538510236062, 1116598787491644194894211⟩, ⟨463366793412872598581920,
  463366793618978283240054⟩⟩

/-- `demoCursorB` state after 20 steps of demo chunk 7. -/
def demoCursorBMid7 : CS :=
  ⟨⟨959586807383579738200853, 959586808914871489190191⟩, ⟨735319518189810789559148,
  735319519721102540548472⟩⟩

/-- `demoCursorC` state after 20 steps of demo chunk 7. -/
def demoCursorCMid7 : CS :=
  ⟨⟨157011978484180865286430, 157011979994550612506927⟩, ⟨1198686311716197232417746,
  1198686313226566979638241⟩⟩

/-- `demoBox` state after 20 steps of demo chunk 8. -/
def demoBoxMid8 : St := shootingBoxMid8

/-- `demoCursorA` state after 20 steps of demo chunk 8. -/
def demoCursorAMid8 : CS :=
  ⟨⟨1090817783205816570714150, 1090817783449198764973153⟩, ⟨521170030585529684825290,
  521170030828911879084276⟩⟩

/-- `demoCursorB` state after 20 steps of demo chunk 8. -/
def demoCursorBMid8 : CS :=
  ⟨⟨996755377126707750936538, 996755378767938249720554⟩, ⟨684090895087225494521308,
  684090896728455993305315⟩⟩

/-- `demoCursorC` state after 20 steps of demo chunk 8. -/
def demoCursorCMid8 : CS :=
  ⟨⟨94062404573546445437018, 94062406186822889665452⟩, ⟨1205260925808423303829411,
  1205260927421699748057848⟩⟩

/-- `demoBox` state after 20 steps of demo chunk 9. -/
def demoBoxMid9 : St := shootingBoxMid9

/-- `demoCursorA` state after 20 steps of demo chunk 9. -/
def demoCursorAMid9 : CS :=
  ⟨⟨1062046923402562329028875, 1062046923685713174154985⟩, ⟨577544776928856874305773,
  577544777212007719431868⟩⟩

/-- `demoCursorB` state after 20 steps of demo chunk 9. -/
def demoCursorBMid9 : CS :=
  ⟨⟨1031191909659681863570353, 1031191911416485353515667⟩, ⟨630987226386714842745344,
  630987228143518332690648⟩⟩

/-- `demoCursorC` state after 20 steps of demo chunk 9. -/
def demoCursorCMid9 : CS :=
  ⟨⟨30855012145677656058216, 30855013866430630130464⟩, ⟨1208532003475172397639583,
  1208532005195925371711828⟩⟩

end Fig8C
