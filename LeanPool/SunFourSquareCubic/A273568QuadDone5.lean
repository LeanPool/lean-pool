/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadFacesFamily5
public import LeanPool.SunFourSquareCubic.A273568QuadTarget
public import LeanPool.SunFourSquareCubic.A273568QuadPruneLiteProof
public import LeanPool.SunFourSquareCubic.A273568QuadMoves5
public import LeanPool.SunFourSquareCubic.A273568QuadLayers5
public import LeanPool.SunFourSquareCubic.A273568QuadCut5r0x0
public import LeanPool.SunFourSquareCubic.A273568QuadCut5r0x1
public import LeanPool.SunFourSquareCubic.A273568QuadCut5r0x2
public import LeanPool.SunFourSquareCubic.A273568QuadCut5r0x3
public import LeanPool.SunFourSquareCubic.A273568QuadCut5r0x4
public import LeanPool.SunFourSquareCubic.A273568QuadCut5r0x5
public import LeanPool.SunFourSquareCubic.A273568QuadCut5r0x6
public import LeanPool.SunFourSquareCubic.A273568QuadCut5r0x7
public import LeanPool.SunFourSquareCubic.A273568QuadCut5r0x8
public import LeanPool.SunFourSquareCubic.A273568QuadCut5r0x9
public import LeanPool.SunFourSquareCubic.A273568QuadCut5r0x10
public import LeanPool.SunFourSquareCubic.A273568QuadCut5r0x11
public import LeanPool.SunFourSquareCubic.A273568QuadCut5r1x0
public import LeanPool.SunFourSquareCubic.A273568QuadCut5r1x1
public import LeanPool.SunFourSquareCubic.A273568QuadCut5r1x2
public import LeanPool.SunFourSquareCubic.A273568QuadCut5r1x3
public import LeanPool.SunFourSquareCubic.A273568QuadCut5r1x4
public import LeanPool.SunFourSquareCubic.A273568QuadCut5r1x5
public import LeanPool.SunFourSquareCubic.A273568QuadCut5r1x6
public import LeanPool.SunFourSquareCubic.A273568QuadCut5r1x7
public import LeanPool.SunFourSquareCubic.A273568QuadCut5r1x8
public import LeanPool.SunFourSquareCubic.A273568QuadCut5r1x9
public import LeanPool.SunFourSquareCubic.A273568QuadCut5r1x10
public import LeanPool.SunFourSquareCubic.A273568QuadCut5r1x11
public import LeanPool.SunFourSquareCubic.A273568QuadCut5r2
public import LeanPool.SunFourSquareCubic.A273568QuadCut5r3
public import LeanPool.SunFourSquareCubic.A273568QuadCut5r4

/-! # Quad Done5 -/

@[expose] public section

namespace Sun273568.Quad.Prune5
open Sun273568.Quad Sun273568.Quad.Lite Sun273568.Mark Sun273568.Field



theorem init_x0 : checkExceptionsRow 20 24 (exception5 (repAt 0)) L0 0 = true := by
  decide +kernel
theorem init_x1 : checkExceptionsRow 20 24 (exception5 (repAt 1)) L0 1 = true := by
  decide +kernel
theorem init_x2 : checkExceptionsRow 20 24 (exception5 (repAt 2)) L0 2 = true := by
  decide +kernel
theorem init_x3 : checkExceptionsRow 20 24 (exception5 (repAt 3)) L0 3 = true := by
  decide +kernel
theorem init_x4 : checkExceptionsRow 20 24 (exception5 (repAt 4)) L0 4 = true := by
  decide +kernel
theorem init_x5 : checkExceptionsRow 20 24 (exception5 (repAt 5)) L0 5 = true := by
  decide +kernel
theorem init_x6 : checkExceptionsRow 20 24 (exception5 (repAt 6)) L0 6 = true := by
  decide +kernel
theorem init_x7 : checkExceptionsRow 20 24 (exception5 (repAt 7)) L0 7 = true := by
  decide +kernel
theorem init_x8 : checkExceptionsRow 20 24 (exception5 (repAt 8)) L0 8 = true := by
  decide +kernel
theorem init_x9 : checkExceptionsRow 20 24 (exception5 (repAt 9)) L0 9 = true := by
  decide +kernel
theorem init_x10 : checkExceptionsRow 20 24 (exception5 (repAt 10)) L0 10 = true := by
  decide +kernel
theorem init_x11 : checkExceptionsRow 20 24 (exception5 (repAt 11)) L0 11 = true := by
  decide +kernel

theorem init_ok : checkInitial 20 24 exception5 L0 = true := by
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

theorem round0_ok : RoundOk 20 24 moves L0 L1 := by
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

theorem round1_ok : RoundOk 20 24 moves L1 L2 := by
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

theorem round2_ok : RoundOk 20 24 moves L2 L3 := by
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

theorem round3_ok : RoundOk 20 24 moves L3 L4 := by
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

theorem round4_ok : RoundOk 20 24 moves L4 L5 := by
  intro ix hix
  have h12 : ix = 0 ∨ ix = 1 ∨ ix = 2 ∨ ix = 3 ∨ ix = 4 ∨ ix = 5 ∨ ix = 6 ∨ ix = 7 ∨ ix = 8 ∨ ix =
    9 ∨ ix = 10 ∨ ix = 11 := by omega
  rcases h12 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_, cut_r4_x0⟩
  · exact ⟨_, cut_r4_x1⟩
  · exact ⟨_, cut_r4_x2⟩
  · exact ⟨_, cut_r4_x3⟩
  · exact ⟨_, cut_r4_x4⟩
  · exact ⟨_, cut_r4_x5⟩
  · exact ⟨_, cut_r4_x6⟩
  · exact ⟨_, cut_r4_x7⟩
  · exact ⟨_, cut_r4_x8⟩
  · exact ⟨_, cut_r4_x9⟩
  · exact ⟨_, cut_r4_x10⟩
  · exact ⟨_, cut_r4_x11⟩

/-- The quad done5 kept all data for the quad done5 construction. -/
noncomputable def quadDone5_keptAll : List (List (List (Nat × Nat))) :=
  [[[], [(673325, 82308997)], [], [(673325, 82309033)], [(740942, 91919134)], [], [(740942,
    91919178), (167431, 14859016)], [(167431, 14859036)], [(133728, 9993299)], [(673325,
    82309157), (133728, 9993319)], [], [(673325, 82309193)], [(740942, 91919294)], [], [(740942,
    91919338)], [], [(731627, 50417135), (133728, 9993459), (472257, 62604806)], [(731627,
    50417155), (133728, 9993479), (472257, 62604826)], [(566664, 44818932), (167431, 14859256),
    (472257, 62604846)], [(566664, 44818952), (167431, 14859276), (472257, 62604866)], [(731627,
    50417215)], [(731627, 50417235), (504300, 58298835)], [(566664, 44819012), (504300,
    58298852)], [(566664, 44819032)]],
  [[], [(428516, 122349635)], [(768228, 179561807)], [(597548, 146427432), (428516, 122349675),
    (468579, 154789999)], [], [(329889, 121740105)], [(763457, 156498378)], [(597548, 146427517),
    (763457, 156498398), (436678, 159232474)], [(688719, 114776818), (535078, 159809937), (468385,
    154768013)], [(535078, 159809957)], [(300226, 135382282)], [], [(688719, 114776895), (464259,
    136354812), (436740, 159214336)], [(537696, 173569700)], [(464259, 136354852)], [], [(464259,
    136354892), (706691, 197599044)], [(428516, 122349955)], [(464259, 136354932)], [(428516,
    122349995), (706691, 197599103)], [(535078, 159810177), (229569, 111948881)], [(535078,
    159810197)], [(763457, 156498698)], [(763457, 156498718), (229569, 111948946)]],
  [[(604420, 289194248)], [], [], [], [], [(197226, 222441239)], [], [(771560, 304020155)],
    [(494088, 233364656)], [(197226, 222441310), (494088, 233364668), (625229, 234181638),
    (500137, 261020833)], [(633226, 271013972)], [(633226, 271013990), (625229, 234181673),
    (771560, 304020228), (436811, 269874478)], [], [], [(363842, 237144290)], [], [(494088,
    233364816)], [(494088, 233364828), (704864, 298949631), (631235, 261731874)], [], [(436811,
    269874638)], [], [(500137, 261021073)], [(633226, 271014212)], [(132390, 226622389), (633226,
    271014230), (428581, 232952637)]],
  [[(434438, 371197448)], [], [(673288, 414036536)], [(672170, 409446313), (434438, 371197508),
    (329058, 338328542)], [(736736, 405127295), (434438, 371197526), (298593, 347346801)],
    [(599235, 376735786), (736736, 405127315), (298593, 347346821)], [(736736, 405127335),
    (673288, 414036608), (405067, 384882378)], [(736736, 405127355), (434438, 371197586), (405067,
    384882391)], [(433603, 366563683)], [(599235, 376735863), (567847, 381195557)], [(433603,
    366563734), (673288, 414036696), (737859, 409765658), (405067, 384882458)], [(405067,
    384882471)], [(298593, 347346961)], [(298593, 347346981)], [(673288, 414036776)], [(329058,
    338328791), (703911, 405001753)], [(433603, 366563843)], [], [(433603, 366563894), (535085,
    381061333), (673288, 414036848)], [(703911, 405001833)], [], [], [(673288, 414036928)], []],
  [[], [], [], [(534050, 486939437)], [(462181, 458933371)], [(631040, 482883948)], [(631040,
    482883968), (462181, 458933405)], [], [], [], [], [(534050, 486939597), (262568, 443987273)],
    [(462181, 458933531)], [(596097, 473483781), (500261, 482168437), (631040, 482884108)],
    [(566757, 487159485), (631040, 482884128), (462181, 458933565)], [], [], [], [], [], [(492898,
    449880891)], [(529926, 468545706), (500261, 482168585)], [(164430, 443471498)], [(558473,
    450332629), (262568, 443987508)]],
  [[(404675, 605983686)], [(362055, 559755878)], [(331368, 568789968), (528546, 574485642),
    (368009, 587420209)], [(396512, 569091420), (755841, 566603584), (368009, 587420229)],
    [(404675, 605983763)], [(571848, 620819628), (726240, 580227460), (602666, 611816270)],
    [(635365, 611959335)], [(568482, 606933742), (755841, 566603661), (602666, 611816310)], [],
    [(602666, 611816350)], [(635365, 611959405), (528546, 574485802), (199205, 563384377)],
    [(199205, 563384385), (602666, 611816390)], [], [(362055, 559756107), (726240, 580227620),
    (774535, 649609232)], [(368009, 587420449)], [(774535, 649609267), (368009, 587420469)], [],
    [], [], [], [], [], [], []],
  [[(371040, 711749291), (571852, 731449932)], [], [(730208, 709249483), (571852, 731449974)],
    [(371040, 711749351), (754055, 668041027), (665060, 708909675)], [], [(692748, 686138992),
    (229968, 665058356), (563713, 694481381)], [], [(738732, 746233592), (692748, 686139036),
    (754055, 668041107)], [(400581, 698163046)], [], [(730208, 709249640)], [], [(400581,
    698163125), (361008, 665826017)], [(506150, 731006189), (563713, 694481541), (398946,
    688924599)], [(506150, 731006209), (361008, 665826056)], [], [(371040, 711749600), (571852,
    731450252)], [(229968, 665058598)], [(571852, 731450294)], [(371040, 711749660)], [(361008,
    665826177)], [(506150, 731006346)], [(506150, 731006366), (361008, 665826216)], [(738732,
    746233913)]],
  [[(368128, 808519696)], [(365037, 794820035)], [(361829, 780917331), (706884, 861163244),
    (402985, 818014609)], [(565704, 814355594), (361829, 780917351), (692816, 796770318)],
    [(368128, 808519760)], [(234062, 794063158), (265762, 789531462), (667873, 833293061)],
    [(234062, 794063178), (361829, 780917411), (667873, 833293087), (435528, 818193728), (402985,
    818014689)], [(628329, 800927679), (361829, 780917431), (435528, 818193750)], [], [(667873,
    833293141)], [(667873, 833293167)], [], [], [(365037, 794820273)], [(369196, 813243652)],
    [(675331, 865572796)], [(674977, 865548321)], [], [], [(565704, 814355908), (675331,
    865572876)], [(674977, 865548405)], [(234062, 794063478)], [(234062, 794063498), (435528,
    818194048)], [(435528, 818194070)]],
  [[(595499, 911345777), (470540, 938234896), (438820, 942574577)], [], [(232941, 900036055),
    (365088, 905288217), (470540, 938234932)], [(438820, 942574624)], [(434537, 924187771),
    (733479, 944327607), (702918, 953344406), (438820, 942574657)], [(303554, 923354022)],
    [(434537, 924187809), (302433, 918735001), (365088, 905288280), (303554, 923354054)],
    [(438820, 942574704)], [(269538, 918550722), (760033, 916813127), (733479, 944327687)], [],
    [(760033, 916813161), (734337, 948875724), (302433, 918735081)], [], [(739954, 972086179),
    (702918, 953344574), (470540, 938235136)], [(303554, 923354182)], [(658889, 902493414),
    (470540, 938235172), (303554, 923354214)], [], [(269538, 918550887)], [], [(595559,
    911308687)], [], [(658913, 902417201)], [], [(734337, 948875961)], []],
  [[(672069, 1072948805)], [(371111, 1043593467), (166473, 1005599069)], [(692806, 1017858298)],
    [(567904, 1044681180), (692806, 1017858306), (462410, 1011944710), (672069, 1072948870)],
    [(769481, 1068957214), (663809, 1036045521)], [(466402, 1030298502)], [(769481, 1068957249),
    (663809, 1036045561)], [], [(629263, 1026775856), (672069, 1072948965)], [], [(635170,
    1054295722), (775722, 1096616370), (567821, 1044804696)], [(567821, 1044804716), (672069,
    1072949030)], [(629263, 1026775935)], [], [], [(726561, 1022610077)], [], [], [(335395,
    1029541337)], [(726561, 1022610141)], [(769481, 1068957534), (663809, 1036045841)], [(466402,
    1030298822), (166473, 1005599478)], [(775722, 1096616610), (692806, 1017858698), (769481,
    1068957569), (567821, 1044804936), (663809, 1036045881)], [(692806, 1017858706), (567821,
    1044804956)]],
  [[(625254, 1118850726)], [(295494, 1107714266), (625254, 1118850746)], [(762448, 1147362298),
    (494146, 1118043882), (295494, 1107714298)], [], [], [], [(494146, 1118043978)], [(600425,
    1155547829)], [(532965, 1145911365), (625254, 1118850886), (572996, 1178351218)], [(625254,
    1118850906), (333155, 1130914263), (532965, 1145911385)], [(532965, 1145911405), (666225,
    1156012537), (333155, 1130914283)], [(367809, 1140300706), (532965, 1145911425), (572996,
    1178351264)], [(626983, 1128071767)], [], [(637120, 1174083166)], [(568648, 1159953910)],
    [(626983, 1128071849)], [(761092, 1142634588), (333155, 1130914423)], [(528712, 1127505970),
    (761092, 1142634604), (333155, 1130914443)], [], [(572996, 1178351458)], [(761092,
    1142634668)], [(499210, 1141160136), (762448, 1147362698), (761092, 1142634684), (666225,
    1156012779)], [(499210, 1141160150), (568648, 1159954070), (572996, 1178351504), (600425,
    1155548151)]],
  [[], [(665860, 1266474264)], [], [], [], [], [(465153, 1246861561)], [], [], [], [], [], [], [],
    [], [], [], [(597614, 1252367879), (529933, 1242756833)], [(597614, 1252367894), (529933,
    1242756856), (755181, 1225668375)], [(624172, 1224891752)], [], [(597614, 1252367959),
    (625232, 1229538678), (529933, 1242756913)], [(597614, 1252367974), (529933, 1242756936)],
    [(624172, 1224891837)]]]

theorem final_ok : checkFinal set5 23 dirs19 dirs23 L5 quadDone5_keptAll = true := by
  decide +kernel

theorem data_done : DataFor set5 19 23 dirs19 dirs23 := by
  have s0 : SafeQuad set5 19 23 dirs19 dirs23 L0 := initialSafe shape5 faces5 init_ok
  have s1 : SafeQuad set5 19 23 dirs19 dirs23 L1 := advanceQuad shape5 (by decide) (by decide)
    Field.ok19 Field.ok23 moves_ok s0 round0_ok
  have s2 : SafeQuad set5 19 23 dirs19 dirs23 L2 := advanceQuad shape5 (by decide) (by decide)
    Field.ok19 Field.ok23 moves_ok s1 round1_ok
  have s3 : SafeQuad set5 19 23 dirs19 dirs23 L3 := advanceQuad shape5 (by decide) (by decide)
    Field.ok19 Field.ok23 moves_ok s2 round2_ok
  have s4 : SafeQuad set5 19 23 dirs19 dirs23 L4 := advanceQuad shape5 (by decide) (by decide)
    Field.ok19 Field.ok23 moves_ok s3 round3_ok
  have s5 : SafeQuad set5 19 23 dirs19 dirs23 L5 := advanceQuad shape5 (by decide) (by decide)
    Field.ok19 Field.ok23 moves_ok s4 round4_ok
  exact dataForOfFinal shape5 faces5 s5 final_ok

end Sun273568.Quad.Prune5
