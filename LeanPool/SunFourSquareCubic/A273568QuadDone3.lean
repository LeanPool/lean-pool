/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadFacesFamily3
public import LeanPool.SunFourSquareCubic.A273568QuadTarget
public import LeanPool.SunFourSquareCubic.A273568QuadPruneLiteProof
public import LeanPool.SunFourSquareCubic.A273568QuadMoves3
public import LeanPool.SunFourSquareCubic.A273568QuadLayers3
public import LeanPool.SunFourSquareCubic.A273568QuadCut3r0x0
public import LeanPool.SunFourSquareCubic.A273568QuadCut3r0x1
public import LeanPool.SunFourSquareCubic.A273568QuadCut3r0x2
public import LeanPool.SunFourSquareCubic.A273568QuadCut3r0x3
public import LeanPool.SunFourSquareCubic.A273568QuadCut3r0x4
public import LeanPool.SunFourSquareCubic.A273568QuadCut3r0x5
public import LeanPool.SunFourSquareCubic.A273568QuadCut3r0x6
public import LeanPool.SunFourSquareCubic.A273568QuadCut3r0x7
public import LeanPool.SunFourSquareCubic.A273568QuadCut3r0x8
public import LeanPool.SunFourSquareCubic.A273568QuadCut3r0x9
public import LeanPool.SunFourSquareCubic.A273568QuadCut3r0x10
public import LeanPool.SunFourSquareCubic.A273568QuadCut3r0x11
public import LeanPool.SunFourSquareCubic.A273568QuadCut3r1x0
public import LeanPool.SunFourSquareCubic.A273568QuadCut3r1x1
public import LeanPool.SunFourSquareCubic.A273568QuadCut3r1x2
public import LeanPool.SunFourSquareCubic.A273568QuadCut3r1x3
public import LeanPool.SunFourSquareCubic.A273568QuadCut3r1x4
public import LeanPool.SunFourSquareCubic.A273568QuadCut3r1x5
public import LeanPool.SunFourSquareCubic.A273568QuadCut3r1x6
public import LeanPool.SunFourSquareCubic.A273568QuadCut3r1x7
public import LeanPool.SunFourSquareCubic.A273568QuadCut3r1x8
public import LeanPool.SunFourSquareCubic.A273568QuadCut3r1x9
public import LeanPool.SunFourSquareCubic.A273568QuadCut3r1x10
public import LeanPool.SunFourSquareCubic.A273568QuadCut3r1x11
public import LeanPool.SunFourSquareCubic.A273568QuadCut3r2
public import LeanPool.SunFourSquareCubic.A273568QuadCut3r3

/-! # Quad Done3 -/

@[expose] public section

namespace Sun273568.Quad.Prune3
open Sun273568.Quad Sun273568.Quad.Lite Sun273568.Mark Sun273568.Field



theorem init_x0 : checkExceptionsRow 18 30 (exception3 (repAt 0)) L0 0 = true := by
  decide +kernel
theorem init_x1 : checkExceptionsRow 18 30 (exception3 (repAt 1)) L0 1 = true := by
  decide +kernel
theorem init_x2 : checkExceptionsRow 18 30 (exception3 (repAt 2)) L0 2 = true := by
  decide +kernel
theorem init_x3 : checkExceptionsRow 18 30 (exception3 (repAt 3)) L0 3 = true := by
  decide +kernel
theorem init_x4 : checkExceptionsRow 18 30 (exception3 (repAt 4)) L0 4 = true := by
  decide +kernel
theorem init_x5 : checkExceptionsRow 18 30 (exception3 (repAt 5)) L0 5 = true := by
  decide +kernel
theorem init_x6 : checkExceptionsRow 18 30 (exception3 (repAt 6)) L0 6 = true := by
  decide +kernel
theorem init_x7 : checkExceptionsRow 18 30 (exception3 (repAt 7)) L0 7 = true := by
  decide +kernel
theorem init_x8 : checkExceptionsRow 18 30 (exception3 (repAt 8)) L0 8 = true := by
  decide +kernel
theorem init_x9 : checkExceptionsRow 18 30 (exception3 (repAt 9)) L0 9 = true := by
  decide +kernel
theorem init_x10 : checkExceptionsRow 18 30 (exception3 (repAt 10)) L0 10 = true := by
  decide +kernel
theorem init_x11 : checkExceptionsRow 18 30 (exception3 (repAt 11)) L0 11 = true := by
  decide +kernel

theorem init_ok : checkInitial 18 30 exception3 L0 = true := by
  unfold checkInitial
  rw [List.all_eq_true]
  intro ix hix
  rw [List.mem_range] at hix
  have h12 : ix = 0 ∨ ix = 1 ∨ ix = 2 ∨ ix = 3 ∨ ix = 4 ∨ ix = 5 ∨ ix = 6 ∨ ix = 7 ∨ ix = 8 ∨ ix =
    9 ∨ ix = 10 ∨ ix = 11 := by omega
  rcases h12 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact init_x0
  · exact init_x1
  · exact init_x2
  · exact init_x3
  · exact init_x4
  · exact init_x5
  · exact init_x6
  · exact init_x7
  · exact init_x8
  · exact init_x9
  · exact init_x10
  · exact init_x11

theorem round0_ok : RoundOk 18 30 moves L0 L1 := by
  intro ix hix
  have h12 : ix = 0 ∨ ix = 1 ∨ ix = 2 ∨ ix = 3 ∨ ix = 4 ∨ ix = 5 ∨ ix = 6 ∨ ix = 7 ∨ ix = 8 ∨ ix =
    9 ∨ ix = 10 ∨ ix = 11 := by omega
  rcases h12 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_, cut_r0_x0⟩
  · exact ⟨_, cut_r0_x1⟩
  · exact ⟨_, cut_r0_x2⟩
  · exact ⟨_, cut_r0_x3⟩
  · exact ⟨_, cut_r0_x4⟩
  · exact ⟨_, cut_r0_x5⟩
  · exact ⟨_, cut_r0_x6⟩
  · exact ⟨_, cut_r0_x7⟩
  · exact ⟨_, cut_r0_x8⟩
  · exact ⟨_, cut_r0_x9⟩
  · exact ⟨_, cut_r0_x10⟩
  · exact ⟨_, cut_r0_x11⟩

theorem round1_ok : RoundOk 18 30 moves L1 L2 := by
  intro ix hix
  have h12 : ix = 0 ∨ ix = 1 ∨ ix = 2 ∨ ix = 3 ∨ ix = 4 ∨ ix = 5 ∨ ix = 6 ∨ ix = 7 ∨ ix = 8 ∨ ix =
    9 ∨ ix = 10 ∨ ix = 11 := by omega
  rcases h12 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_, cut_r1_x0⟩
  · exact ⟨_, cut_r1_x1⟩
  · exact ⟨_, cut_r1_x2⟩
  · exact ⟨_, cut_r1_x3⟩
  · exact ⟨_, cut_r1_x4⟩
  · exact ⟨_, cut_r1_x5⟩
  · exact ⟨_, cut_r1_x6⟩
  · exact ⟨_, cut_r1_x7⟩
  · exact ⟨_, cut_r1_x8⟩
  · exact ⟨_, cut_r1_x9⟩
  · exact ⟨_, cut_r1_x10⟩
  · exact ⟨_, cut_r1_x11⟩

theorem round2_ok : RoundOk 18 30 moves L2 L3 := by
  intro ix hix
  have h12 : ix = 0 ∨ ix = 1 ∨ ix = 2 ∨ ix = 3 ∨ ix = 4 ∨ ix = 5 ∨ ix = 6 ∨ ix = 7 ∨ ix = 8 ∨ ix =
    9 ∨ ix = 10 ∨ ix = 11 := by omega
  rcases h12 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_, cut_r2_x0⟩
  · exact ⟨_, cut_r2_x1⟩
  · exact ⟨_, cut_r2_x2⟩
  · exact ⟨_, cut_r2_x3⟩
  · exact ⟨_, cut_r2_x4⟩
  · exact ⟨_, cut_r2_x5⟩
  · exact ⟨_, cut_r2_x6⟩
  · exact ⟨_, cut_r2_x7⟩
  · exact ⟨_, cut_r2_x8⟩
  · exact ⟨_, cut_r2_x9⟩
  · exact ⟨_, cut_r2_x10⟩
  · exact ⟨_, cut_r2_x11⟩

theorem round3_ok : RoundOk 18 30 moves L3 L4 := by
  intro ix hix
  have h12 : ix = 0 ∨ ix = 1 ∨ ix = 2 ∨ ix = 3 ∨ ix = 4 ∨ ix = 5 ∨ ix = 6 ∨ ix = 7 ∨ ix = 8 ∨ ix =
    9 ∨ ix = 10 ∨ ix = 11 := by omega
  rcases h12 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_, cut_r3_x0⟩
  · exact ⟨_, cut_r3_x1⟩
  · exact ⟨_, cut_r3_x2⟩
  · exact ⟨_, cut_r3_x3⟩
  · exact ⟨_, cut_r3_x4⟩
  · exact ⟨_, cut_r3_x5⟩
  · exact ⟨_, cut_r3_x6⟩
  · exact ⟨_, cut_r3_x7⟩
  · exact ⟨_, cut_r3_x8⟩
  · exact ⟨_, cut_r3_x9⟩
  · exact ⟨_, cut_r3_x10⟩
  · exact ⟨_, cut_r3_x11⟩

/-- The quad done3 kept all data for the quad done3 construction. -/
noncomputable def quadDone3_keptAll : List (List (List (Nat × Nat))) :=
  [[[], [(975392, 104843411)], [(940292, 96332588)], [], [], [], [(760102, 28464162), (300291,
    22281812)], [(760102, 28464183)], [(796101, 41195678)], [(334304, 26600577), (796101,
    41195687)], [], [], [], [(943591, 108956265)], [(974371, 100667933)], [], [(796101,
    41195822)], [(796101, 41195831)], [(760102, 28464378)], [(760102, 28464399)], [], [], [], []],
  [[], [], [(973327, 222532755)], [], [], [(938541, 213979639)], [], [], [], [], [(945706,
    243349678)], [], [], [(976392, 235075634)], [], [], [], [], [], [], [], [], [], []],
  [[], [(736288, 318007747)], [(786690, 255320684)], [(736288, 318007782), (230854, 257173988)],
    [], [(401963, 287307323), (721422, 255137578)], [], [(790056, 267968447), (596493,
    279764206)], [], [(401963, 287307395), (726147, 276042118)], [], [(596493, 279764278),
    (797888, 301493868)], [(724418, 267640646)], [(803937, 326694621), (296196, 257435954)], [],
    [(803937, 326694655)], [], [(736288, 318008035)], [(788896, 263705665)], [(860707, 289204919),
    (790056, 267968663), (736288, 318008070), (868869, 322812358)], [(723299, 263448227)],
    [(662016, 279943306), (721422, 255137866), (803937, 326694765), (670247, 313590491)], [],
    [(803937, 326694799)]],
  [[], [], [(365697, 400457992)], [], [(955649, 402979184)], [(756235, 389623493), (955649,
    402979195)], [(491912, 380080628)], [(491912, 380080650)], [], [(756235, 389623565)], [],
    [(824833, 402422887)], [(955649, 402979328)], [(955649, 402979339)], [], [], [], [(857477,
    402592350)], [(491912, 380080844)], [(461323, 388364033), (824833, 402423031), (526893,
    388659955), (491912, 380080866)], [], [(657893, 389156793), (860720, 415277243)], [], []],
  [[(561642, 523144671)], [(773313, 586896216)], [(807271, 591284063)], [(726497, 527973621)], [],
    [(774700, 591185622)], [(969127, 583586761), (774700, 591185645)], [], [(627112, 523408333)],
    [(627112, 523408351), (956710, 533188824)], [(627112, 523408369)], [(627112, 523408387),
    (536641, 556521608)], [], [(202154, 525803428), (774700, 591185766)], [(774700, 591185789)],
    [(636068, 561165251)], [], [], [], [(636068, 561165322)], [], [(202154, 525803572)], [],
    [(536641, 556521824)]],
  [[(655814, 632708078)], [(842179, 725763477)], [(655814, 632708106)], [], [(722277, 637178051)],
    [(722277, 637178063)], [(905570, 717636350)], [], [(655814, 632708222), (363682, 644010629)],
    [(531881, 661564543)], [(655814, 632708250)], [], [(722277, 637178195), (297155, 639539934)],
    [(722277, 637178207)], [(436716, 673766043)], [], [], [(531881, 661564683)], [], [], [], [],
    [(436716, 673766184)], []],
  [[(824811, 780413631), (506244, 816749572)], [(689679, 763089153)], [(895200, 801599796)],
    [(506244, 816749634)], [(506244, 816749644)], [(573766, 825442372)], [(573766, 825442386)],
    [(506244, 816749706)], [(692387, 775588323), (670950, 821661991)], [], [(895200, 801599940),
    (869540, 830883497)], [], [(692387, 775588395)], [(573766, 825442516)], [(765353, 805311765),
    (573766, 825442530)], [(886313, 763882983)], [(404003, 799528179), (505359, 812638096)],
    [(935363, 831159669)], [(869540, 830883640)], [(886313, 763883063)], [(670950, 821662206)],
    [(689679, 763089514)], [(594432, 775150092), (640553, 829948013)], [(965888, 822875742)]],
  [[(693312, 905733794)], [(789826, 897774644)], [(789826, 897774670)], [], [(168331, 899385204),
    (600352, 926312193)], [(789826, 897774716)], [(702945, 943538667), (67076, 886315504),
    (789826, 897774742)], [(702945, 943538671)], [(301576, 908321632)], [(762081, 918620947)], [],
    [], [(660937, 905669222)], [(892453, 915017291), (660937, 905669240), (672098, 951802940),
    (164363, 882590938)], [(702945, 943538811), (660937, 905669258)], [(702945, 943538815),
    (660937, 905669276), (297320, 891523430), (164363, 882590969)], [(885254, 885631408), (730666,
    922754458)], [(942336, 986498226)], [(955777, 906865957)], [], [(927142, 923561502)],
    [(892453, 915017423)], [(833069, 939993965), (562690, 905195918)], [(297320, 891523574)]],
  [[(872677, 1095431477)], [(525674, 1014290669)], [(933158, 1074724890), (872677, 1095431515)],
    [], [(764365, 1053086485), (968164, 1083250023)], [], [(823656, 1028132039), (933158,
    1074724965)], [], [(593448, 1022955848)], [(593448, 1022955875)], [(393742, 1009565186)],
    [(393742, 1009565206)], [(968164, 1083250156), (872677, 1095431693)], [], [(872677,
    1095431731)], [(460204, 1014027403)], [(657958, 1019021334)], [(525674, 1014290956)],
    [(393742, 1009565330), (904546, 1091351126)], [(393742, 1009565350)], [(593448, 1022956064),
    (701858, 1065317978)], [(593448, 1022956091)], [(854532, 1019845264)], [(460204,
    1014027546)]],
  [[(825472, 1162435968)], [(789892, 1149733462)], [], [], [(459244, 1135800231), (877859,
    1242383259)], [(459244, 1135800249)], [(760170, 1162236935), (459244, 1135800267)], [(459244,
    1135800285)], [(940513, 1230053199)], [(867488, 1200367895)], [(332299, 1152029279)],
    [(332299, 1152029302), (840896, 1225422636)], [(825472, 1162436188), (940513, 1230053271)],
    [], [(891303, 1162774489)], [(834921, 1200300615)], [(832039, 1187690561)], [(867488,
    1200368034)], [(832039, 1187690587), (628992, 1161598212)], [(697869, 1174579846)], [(501059,
    1173659698), (832039, 1187690633)], [(501059, 1173659716), (789892, 1149733822)], [(501059,
    1173659734), (332299, 1152029495), (832039, 1187690659)], [(501059, 1173659752), (332299,
    1152029518)]],
  [[(737671, 1330035559)], [], [(701768, 1317305422)], [(399907, 1286616585), (701768,
    1317305438)], [(707109, 1338280361)], [], [(500035, 1295431606)], [(793961, 1292539385),
    (598465, 1295837708)], [(607494, 1333665368)], [(630977, 1295974248)], [(630977, 1295974261),
    (723104, 1271191721)], [(607494, 1333665420)], [(971106, 1347772394), (737671, 1330035780),
    (662985, 1291980902), (953798, 1276421126)], [(971106, 1347772412)], [(971106, 1347772430),
    (701768, 1317305638)], [(971106, 1347772448), (701768, 1317305654), (598465, 1295837852),
    (953798, 1276421172)], [(607494, 1333665512)], [(630977, 1295974392), (131428, 1260308038)],
    [(630977, 1295974405)], [(607494, 1333665564)], [(268769, 1286040601)], [(839076,
    1343030062)], [(462274, 1274290682), (723104, 1271191932)], [(903491, 1339101921), (793961,
    1292539673)]],
  [[(300515, 1407967935)], [], [(658892, 1401179090)], [(300515, 1407967977), (400706,
    1416776032)], [(369058, 1420836421)], [(723305, 1397235413)], [], [(369058, 1420836464),
    (469251, 1429660070)], [], [], [(632897, 1430341813)], [], [], [(564320, 1417457466)], [], [],
    [(369058, 1420836637)], [(640493, 1459834159), (832800, 1443774114)], [(640493, 1459834179)],
    [(369058, 1420836680)], [(300515, 1407968295)], [(640493, 1459834231)], [(640493, 1459834251),
    (901505, 1456660333)], [(300515, 1407968337)]]]

theorem final_ok : checkFinal set3 29 dirs17 dirs29 L4 quadDone3_keptAll = true := by
  decide +kernel

theorem data_done : DataFor set3 17 29 dirs17 dirs29 := by
  have s0 : SafeQuad set3 17 29 dirs17 dirs29 L0 := initialSafe shape3 faces3 init_ok
  have s1 : SafeQuad set3 17 29 dirs17 dirs29 L1 := advanceQuad shape3 (by decide) (by decide)
    Field.ok17 Field.ok29 moves_ok s0 round0_ok
  have s2 : SafeQuad set3 17 29 dirs17 dirs29 L2 := advanceQuad shape3 (by decide) (by decide)
    Field.ok17 Field.ok29 moves_ok s1 round1_ok
  have s3 : SafeQuad set3 17 29 dirs17 dirs29 L3 := advanceQuad shape3 (by decide) (by decide)
    Field.ok17 Field.ok29 moves_ok s2 round2_ok
  have s4 : SafeQuad set3 17 29 dirs17 dirs29 L4 := advanceQuad shape3 (by decide) (by decide)
    Field.ok17 Field.ok29 moves_ok s3 round3_ok
  exact dataForOfFinal shape3 faces3 s4 final_ok

end Sun273568.Quad.Prune3
