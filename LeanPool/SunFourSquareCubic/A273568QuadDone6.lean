/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadFacesFamily6
public import LeanPool.SunFourSquareCubic.A273568QuadTarget
public import LeanPool.SunFourSquareCubic.A273568QuadPruneLiteProof
public import LeanPool.SunFourSquareCubic.A273568QuadMoves6
public import LeanPool.SunFourSquareCubic.A273568QuadLayers6
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r0x0
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r0x1
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r0x2
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r0x3
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r0x4
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r0x5
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r0x6
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r0x7
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r0x8
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r0x9
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r0x10
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r0x11
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r1x0
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r1x1
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r1x2
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r1x3
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r1x4
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r1x5
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r1x6
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r1x7
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r1x8
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r1x9
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r1x10
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r1x11
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r2x0
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r2x1
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r2x2
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r2x3
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r2x4
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r2x5
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r2x6
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r2x7
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r2x8
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r2x9
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r2x10
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r2x11
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r3
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r4
public import LeanPool.SunFourSquareCubic.A273568QuadCut6r5

/-! # Quad Done6 -/

@[expose] public section

namespace Sun273568.Quad.Prune6
open Sun273568.Quad Sun273568.Quad.Lite Sun273568.Mark Sun273568.Field



theorem init_x0 : checkExceptionsRow 20 30 (exception6 (repAt 0)) L0 0 = true := by
  decide +kernel
theorem init_x1 : checkExceptionsRow 20 30 (exception6 (repAt 1)) L0 1 = true := by
  decide +kernel
theorem init_x2 : checkExceptionsRow 20 30 (exception6 (repAt 2)) L0 2 = true := by
  decide +kernel
theorem init_x3 : checkExceptionsRow 20 30 (exception6 (repAt 3)) L0 3 = true := by
  decide +kernel
theorem init_x4 : checkExceptionsRow 20 30 (exception6 (repAt 4)) L0 4 = true := by
  decide +kernel
theorem init_x5 : checkExceptionsRow 20 30 (exception6 (repAt 5)) L0 5 = true := by
  decide +kernel
theorem init_x6 : checkExceptionsRow 20 30 (exception6 (repAt 6)) L0 6 = true := by
  decide +kernel
theorem init_x7 : checkExceptionsRow 20 30 (exception6 (repAt 7)) L0 7 = true := by
  decide +kernel
theorem init_x8 : checkExceptionsRow 20 30 (exception6 (repAt 8)) L0 8 = true := by
  decide +kernel
theorem init_x9 : checkExceptionsRow 20 30 (exception6 (repAt 9)) L0 9 = true := by
  decide +kernel
theorem init_x10 : checkExceptionsRow 20 30 (exception6 (repAt 10)) L0 10 = true := by
  decide +kernel
theorem init_x11 : checkExceptionsRow 20 30 (exception6 (repAt 11)) L0 11 = true := by
  decide +kernel

theorem init_ok : checkInitial 20 30 exception6 L0 = true := by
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

theorem round0_ok : RoundOk 20 30 moves L0 L1 := by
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

theorem round1_ok : RoundOk 20 30 moves L1 L2 := by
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

theorem round2_ok : RoundOk 20 30 moves L2 L3 := by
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

theorem round3_ok : RoundOk 20 30 moves L3 L4 := by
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

theorem round4_ok : RoundOk 20 30 moves L4 L5 := by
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

theorem round5_ok : RoundOk 20 30 moves L5 L6 := by
  intro ix hix
  have h12 : ix = 0 ∨ ix = 1 ∨ ix = 2 ∨ ix = 3 ∨ ix = 4 ∨ ix = 5 ∨ ix = 6 ∨ ix = 7 ∨ ix = 8 ∨ ix =
    9 ∨ ix = 10 ∨ ix = 11 := by omega
  rcases h12 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_, cut_r5_x0⟩
  · exact ⟨_, cut_r5_x1⟩
  · exact ⟨_, cut_r5_x2⟩
  · exact ⟨_, cut_r5_x3⟩
  · exact ⟨_, cut_r5_x4⟩
  · exact ⟨_, cut_r5_x5⟩
  · exact ⟨_, cut_r5_x6⟩
  · exact ⟨_, cut_r5_x7⟩
  · exact ⟨_, cut_r5_x8⟩
  · exact ⟨_, cut_r5_x9⟩
  · exact ⟨_, cut_r5_x10⟩
  · exact ⟨_, cut_r5_x11⟩

/-- The quad done6 kept all data for the quad done6 construction. -/
noncomputable def quadDone6_keptAll : List (List (List (Nat × Nat))) :=
  [[[], [(658530, 21140663)], [(940487, 132169974)], [], [], [(658530, 21140743), (329957,
    13491465)], [(760327, 39051016)], [(760327, 39051036)], [(796256, 56457299)], [(796256,
    56457319)], [(884900, 5225004), (164928, 6721162)], [], [], [(943520, 149382513)], [(884900,
    5225084)], [], [(537067, 72305135), (796256, 56457459), (98796, 698735)], [(537067, 72305155),
    (796256, 56457479), (873832, 126034431)], [(638344, 90130932), (760327, 39051256), (873832,
    126034448)], [(638344, 90130952), (760327, 39051276), (98796, 698792)], [(537067, 72305215),
    (964108, 80571292)], [(537067, 72305235), (977248, 155333711), (842220, 131642835)], [(638344,
    90131012), (972039, 126599488), (842220, 131642852)], [(638344, 90131032), (969327,
    109401595)]],
  [[], [(266724, 197421635), (905509, 293236345)], [(491849, 175771249)], [(538156, 250875432),
    (266724, 197421675)], [], [(591177, 182107310)], [(202305, 202770378), (842055, 304392127)],
    [(538156, 250875517), (202305, 202770398)], [(605775, 262808818), (337446, 226625937)],
    [(842016, 304324500), (337446, 226625957)], [(428361, 186907409)], [], [(605775, 262808895),
    (368003, 215266812)], [(527689, 193243470)], [(905538, 293208282), (368003, 215266852)], [],
    [(368003, 215266892), (332931, 203551044), (959877, 230262085)], [(266724, 197421955),
    (962883, 247521950)], [(368003, 215266932), (970020, 287851089)], [(266724, 197421995),
    (332931, 203551103), (956898, 212954782)], [(337446, 226626177), (929319, 241611767), (269505,
    214668881)], [(337446, 226626197), (935233, 276110830)], [(202305, 202770698), (932134,
    258878369)], [(202305, 202770718), (922176, 201225100), (269505, 214668946)]],
  [[], [], [(233038, 364367094), (786759, 350280047)], [(728421, 390197351)], [], [(402026,
    394089239), (721156, 349866348), (164384, 346568277)], [], [(789826, 367512150), (596456,
    383700155), (363974, 365056474)], [(295469, 347461137)], [(402026, 394089310), (539213,
    429445638)], [(233038, 364367254)], [(539213, 429445673), (596456, 383700228)], [(724225,
    367117681), (295469, 347461217)], [(795939, 402081389)], [], [], [], [(970054, 460670750)],
    [(856389, 373685170), (877089, 488850137)], [(789826, 367512390), (868711, 442824871),
    (877089, 488850141)], [(665859, 407073048), (741831, 465098334)], [(721156, 349866668),
    (669985, 430094349), (741831, 465098347)], [], [(931072, 425860308)]],
  [[(876837, 661684325), (768262, 603517446)], [], [(298597, 537465179)], [(768262, 603517506),
    (592226, 533400542)], [(768262, 603517528), (956001, 552786801), (633126, 579710009)],
    [(755907, 534367786), (956001, 552786821), (900387, 610017229), (633126, 579710026)],
    [(908481, 656076601)], [(768262, 603517588)], [], [(755907, 534367863), (900387, 610017309)],
    [], [(824710, 552063592)], [(956001, 552786961)], [(956001, 552786981)], [], [(592226,
    533400791)], [], [(592257, 533391701), (166048, 530882745)], [(930178, 592921332)], [(824710,
    552063752), (526925, 533125838), (166048, 530882780)], [], [(860577, 569488261)], [], []],
  [[(197195, 692466258), (201165, 715523533)], [(759905, 730187061), (200064, 709637792)],
    [(952640, 708292850), (437874, 757237979)], [], [], [(774400, 810819948)], [(774400,
    810819968)], [(465517, 728582073), (132680, 697813598)], [(627040, 717893451), (333127,
    721992167)], [(627040, 717893471)], [(627040, 717893491), (437874, 757238139)], [(627040,
    717893511), (537000, 763475273)], [(333127, 721992247)], [(861738, 748136430), (438597,
    762869065), (202277, 721208437), (774400, 810820108)], [(952640, 708293090), (861738,
    748136457), (235974, 727168606), (774400, 810820128)], [(761322, 736039510)], [], [],
    [(235974, 727168686)], [(499937, 740173341), (761322, 736039590)], [], [(438597, 762869225),
    (202277, 721208585)], [], [(465517, 728582393), (537000, 763475508)]],
  [[(267459, 894367686), (622982, 867711372), (800070, 943550406)], [], [(331145, 883292209),
    (622982, 867711406)], [(741505, 983435584), (331145, 883292229)], [(267459, 894367763),
    (558627, 873061057), (704803, 960225203)], [(558627, 873061063), (231978, 876968270)], [],
    [(741505, 983435661), (231978, 876968310)], [(360998, 866177926)], [(231978, 876968350)],
    [(536168, 930518139), (200229, 882488377)], [(764522, 926121350), (200229, 882488385),
    (231978, 876968390)], [(296323, 871522803)], [(133511, 876361232), (435656, 918419794)],
    [(331145, 883292449)], [(859593, 909405429), (133511, 876361267), (331145, 883292469)],
    [(800070, 943550726)], [(602721, 936595061), (435656, 918419874)], [], [], [(704803,
    960225523)], [], [(536168, 930518379), (506308, 947565564)], []],
  [[(824874, 1070504170), (893280, 1088069280)], [(502370, 1097308359), (888064, 1059267860)],
    [(895072, 1099585483), (800864, 1122049483)], [(800864, 1122049500), (893280, 1088069340)],
    [], [(268812, 1073018992), (502370, 1097308439)], [], [(268812, 1073019036), (561636,
    1063149755)], [(692421, 1063923046), (505450, 1114665299), (671104, 1127045920)], [],
    [(895072, 1099585640), (640488, 1138452215), (869894, 1139777486)], [], [(737477, 1133235125),
    (692421, 1063923125)], [(694566, 1075454186), (737477, 1133235146)], [(694566, 1075454206),
    (765384, 1104659808)], [(561636, 1063149915), (688454, 1040894706)], [(893280, 1088069611)],
    [], [(869894, 1139777646)], [(893280, 1088069671)], [(671104, 1127046160)], [(694566,
    1075454349)], [(694566, 1075454369)], []],
  [[], [(735725, 1294596035), (560619, 1230256831), (658031, 1225113155)], [(917861, 1215029331),
    (560619, 1230256855)], [(792008, 1243091594), (917861, 1215029351)], [(907776, 1341511776)],
    [(532046, 1253135158)], [(532046, 1253135178), (917861, 1215029411), (907776, 1341511800),
    (67113, 1215838697), (462283, 1229680454)], [(917861, 1215029431)], [(301605, 1245944337)],
    [(658031, 1225113315)], [], [], [(661002, 1242343936)], [(661002, 1242343956), (735725,
    1294596273)], [(661002, 1242343976)], [(661002, 1242343996), (166502, 1222147026), (297124,
    1222889104)], [(594081, 1236108321)], [(640492, 1311290755)], [(400713, 1252315570)],
    [(792008, 1243091908)], [], [(532046, 1253135478)], [(532046, 1253135498)], [(297124,
    1222889264)]],
  [[(404997, 1448119685), (506307, 1465955534), (825504, 1421762400), (872972, 1502714896)],
    [(670053, 1466933305)], [(825504, 1421762445), (573989, 1477880217), (933408, 1474184217),
    (872972, 1502714932)], [(940613, 1514552718)], [(636265, 1461019771), (968134, 1485952406)],
    [(670053, 1466933385)], [(636265, 1461019809), (933408, 1474184280)], [(868643, 1479585263)],
    [(906465, 1508557127), (404997, 1448119845)], [], [(595331, 1414690763), (906465,
    1508557161)], [], [(762051, 1432927923), (506307, 1465955774), (968134, 1485952574), (872972,
    1502715136)], [(975267, 1526243313)], [(595331, 1414690843), (762051, 1432927966), (573989,
    1477880457), (872972, 1502715172)], [(868643, 1479585423)], [(938562, 1503004178)], [(975267,
    1526243393)], [(904652, 1497146294)], [], [(702000, 1461474177)], [], [(977316, 1537773093)],
    [(940613, 1514553118)]],
  [[(825633, 1594573921)], [(790089, 1577183069), (132676, 1561775064)], [], [], [(601345,
    1622029521)], [], [(601345, 1622029561)], [], [(758287, 1582807855), (940559, 1687447856)],
    [(928360, 1618262108), (723456, 1570951876)], [(758287, 1582807896), (734733, 1634436696)],
    [(734733, 1634436716), (841281, 1680978461)], [(825633, 1594574161), (878193, 1704364577),
    (940559, 1687447935)], [(533865, 1610203951), (132676, 1561775304)], [(699721, 1622683490)],
    [(878193, 1704364639)], [], [(928360, 1618262268)], [(629097, 1593500049)], [(959520,
    1612608861)], [(501290, 1610024570), (601345, 1622029841)], [(501290, 1610024590), (790089,
    1577183478)], [(501290, 1610024610), (823816, 1583124936), (734733, 1634436936), (601345,
    1622029881), (979563, 1722163171)], [(501290, 1610024630), (734733, 1634436956)]],
  [[(724582, 1749570726)], [(963142, 1802754266), (834147, 1813477943), (724582, 1749570746)],
    [(963142, 1802754298), (530819, 1765666603)], [(432390, 1765117506)], [(878023, 1877066014)],
    [(364993, 1753168421), (934400, 1825543796)], [(893090, 1779285722)], [(893090, 1779285745),
    (793961, 1773019829), (598606, 1777679198)], [(724582, 1749570886)], [(464493, 1759622113),
    (724582, 1749570906), (631139, 1777762263)], [(464493, 1759622139), (772653, 1836229173),
    (723569, 1743916537), (631139, 1777762283)], [(776811, 1859250951)], [(971011, 1848800883),
    (898343, 1808135767)], [(971011, 1848800903)], [(971011, 1848800923)], [(971011, 1848800943),
    (969249, 1837266061), (598606, 1777679358)], [(898343, 1808135849), (869767, 1830985287),
    (960839, 1791240330)], [(631139, 1777762423)], [(772653, 1836229333), (631139, 1777762443),
    (530819, 1765666923), (869767, 1830985332)], [], [(960839, 1791240410)], [(934400,
    1825544116)], [(655882, 1731944136), (723569, 1743916779)], [(655882, 1731944150), (793961,
    1773020151)]],
  [[], [], [(229408, 1902144521), (659056, 1922082779)], [(234889, 1931036229)], [], [(328834,
    1908501224), (723405, 1916675634)], [], [(336426, 1948904310)], [], [(303365, 1948660028)],
    [(229408, 1902144681), (900713, 1992479739)], [(972364, 2027452078)], [], [(328834,
    1908501384), (838090, 2009382994)], [(365831, 1931783328)], [(942639, 2044568475)], [],
    [(640622, 2002511879)], [(640622, 2002511894), (263721, 1908190929), (365831, 1931783408),
    (900713, 1992479899)], [(263721, 1908190957), (201260, 1925115752), (942639, 2044568555)], [],
    [(640622, 2002511959), (164234, 1901862190), (838090, 2009383154), (303365, 1948660268)],
    [(640622, 2002511974)], [(164234, 1901862232), (201260, 1925115837), (972364, 2027452318)]]]

theorem final_ok : checkFinal set6 29 dirs19 dirs29 L6 quadDone6_keptAll = true := by
  decide +kernel

theorem data_done : DataFor set6 19 29 dirs19 dirs29 := by
  have s0 : SafeQuad set6 19 29 dirs19 dirs29 L0 := initialSafe shape6 faces6 init_ok
  have s1 : SafeQuad set6 19 29 dirs19 dirs29 L1 := advanceQuad shape6 (by decide) (by decide)
    Field.ok19 Field.ok29 moves_ok s0 round0_ok
  have s2 : SafeQuad set6 19 29 dirs19 dirs29 L2 := advanceQuad shape6 (by decide) (by decide)
    Field.ok19 Field.ok29 moves_ok s1 round1_ok
  have s3 : SafeQuad set6 19 29 dirs19 dirs29 L3 := advanceQuad shape6 (by decide) (by decide)
    Field.ok19 Field.ok29 moves_ok s2 round2_ok
  have s4 : SafeQuad set6 19 29 dirs19 dirs29 L4 := advanceQuad shape6 (by decide) (by decide)
    Field.ok19 Field.ok29 moves_ok s3 round3_ok
  have s5 : SafeQuad set6 19 29 dirs19 dirs29 L5 := advanceQuad shape6 (by decide) (by decide)
    Field.ok19 Field.ok29 moves_ok s4 round4_ok
  have s6 : SafeQuad set6 19 29 dirs19 dirs29 L6 := advanceQuad shape6 (by decide) (by decide)
    Field.ok19 Field.ok29 moves_ok s5 round5_ok
  exact dataForOfFinal shape6 faces6 s6 final_ok

end Sun273568.Quad.Prune6
