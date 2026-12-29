/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadFacesFamily1
public import LeanPool.SunFourSquareCubic.A273568QuadTarget
public import LeanPool.SunFourSquareCubic.A273568QuadPruneLiteProof
public import LeanPool.SunFourSquareCubic.A273568QuadMoves1
public import LeanPool.SunFourSquareCubic.A273568QuadLayers1
public import LeanPool.SunFourSquareCubic.A273568QuadCut1r0x0
public import LeanPool.SunFourSquareCubic.A273568QuadCut1r0x1
public import LeanPool.SunFourSquareCubic.A273568QuadCut1r0x2
public import LeanPool.SunFourSquareCubic.A273568QuadCut1r0x3
public import LeanPool.SunFourSquareCubic.A273568QuadCut1r0x4
public import LeanPool.SunFourSquareCubic.A273568QuadCut1r0x5
public import LeanPool.SunFourSquareCubic.A273568QuadCut1r0x6
public import LeanPool.SunFourSquareCubic.A273568QuadCut1r0x7
public import LeanPool.SunFourSquareCubic.A273568QuadCut1r0x8
public import LeanPool.SunFourSquareCubic.A273568QuadCut1r0x9
public import LeanPool.SunFourSquareCubic.A273568QuadCut1r0x10
public import LeanPool.SunFourSquareCubic.A273568QuadCut1r0x11
public import LeanPool.SunFourSquareCubic.A273568QuadCut1r1x0
public import LeanPool.SunFourSquareCubic.A273568QuadCut1r1x1
public import LeanPool.SunFourSquareCubic.A273568QuadCut1r1x2
public import LeanPool.SunFourSquareCubic.A273568QuadCut1r1x3
public import LeanPool.SunFourSquareCubic.A273568QuadCut1r1x4
public import LeanPool.SunFourSquareCubic.A273568QuadCut1r1x5
public import LeanPool.SunFourSquareCubic.A273568QuadCut1r1x6
public import LeanPool.SunFourSquareCubic.A273568QuadCut1r1x7
public import LeanPool.SunFourSquareCubic.A273568QuadCut1r1x8
public import LeanPool.SunFourSquareCubic.A273568QuadCut1r1x9
public import LeanPool.SunFourSquareCubic.A273568QuadCut1r1x10
public import LeanPool.SunFourSquareCubic.A273568QuadCut1r1x11
public import LeanPool.SunFourSquareCubic.A273568QuadCut1r2
public import LeanPool.SunFourSquareCubic.A273568QuadCut1r3

/-! # Quad Done1 -/

@[expose] public section

namespace Sun273568.Quad.Prune1
open Sun273568.Quad Sun273568.Quad.Lite Sun273568.Mark Sun273568.Field



theorem init_x0 : checkExceptionsRow 18 20 (exception1 (repAt 0)) L0 0 = true := by
  decide +kernel
theorem init_x1 : checkExceptionsRow 18 20 (exception1 (repAt 1)) L0 1 = true := by
  decide +kernel
theorem init_x2 : checkExceptionsRow 18 20 (exception1 (repAt 2)) L0 2 = true := by
  decide +kernel
theorem init_x3 : checkExceptionsRow 18 20 (exception1 (repAt 3)) L0 3 = true := by
  decide +kernel
theorem init_x4 : checkExceptionsRow 18 20 (exception1 (repAt 4)) L0 4 = true := by
  decide +kernel
theorem init_x5 : checkExceptionsRow 18 20 (exception1 (repAt 5)) L0 5 = true := by
  decide +kernel
theorem init_x6 : checkExceptionsRow 18 20 (exception1 (repAt 6)) L0 6 = true := by
  decide +kernel
theorem init_x7 : checkExceptionsRow 18 20 (exception1 (repAt 7)) L0 7 = true := by
  decide +kernel
theorem init_x8 : checkExceptionsRow 18 20 (exception1 (repAt 8)) L0 8 = true := by
  decide +kernel
theorem init_x9 : checkExceptionsRow 18 20 (exception1 (repAt 9)) L0 9 = true := by
  decide +kernel
theorem init_x10 : checkExceptionsRow 18 20 (exception1 (repAt 10)) L0 10 = true := by
  decide +kernel
theorem init_x11 : checkExceptionsRow 18 20 (exception1 (repAt 11)) L0 11 = true := by
  decide +kernel

theorem init_ok : checkInitial 18 20 exception1 L0 = true := by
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

theorem round0_ok : RoundOk 18 20 moves L0 L1 := by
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

theorem round1_ok : RoundOk 18 20 moves L1 L2 := by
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

theorem round2_ok : RoundOk 18 20 moves L2 L3 := by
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

theorem round3_ok : RoundOk 18 20 moves L3 L4 := by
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

/-- The quad done1 kept all data for the quad done1 construction. -/
noncomputable def quadDone1_keptAll : List (List (List (Nat × Nat))) :=
  [[[], [], [(466180, 21589676)], [], [(328102, 1452037), (592361, 8194689)], [], [(531750,
    21885666)], [(531750, 21885687)], [(623045, 2704478)], [(623045, 2704487)], [], [(302405,
    20898640), (562632, 16444724)], [], [(426471, 1880745)], [], [], [(623045, 2704622)],
    [(623045, 2704631)], [(531750, 21885882)], [(531750, 21885903)], [(328102, 1452318), (592361,
    8194977)], [], [], [(302405, 20898851), (562632, 16444940)]],
  [[], [(461251, 63574880), (434304, 80203414)], [(233933, 68271601)], [], [], [(165355,
    59578521)], [(622946, 58667015), (532609, 80631184)], [], [], [(531841, 77835342), (634082,
    89458297)], [(199048, 62493308)], [], [], [(98633, 56481652)], [(431392, 71807733), (470243,
    88766323)], [], [], [(461251, 63575157), (634082, 89458441)], [(431392, 71807796), (532609,
    80631400)], [], [], [(531841, 77835547), (434304, 80203774)], [(622946, 58667294), (470243,
    88766467)], []],
  [[], [], [(504333, 147774292), (335106, 132988652)], [], [], [(633387, 142720379), (266766,
    124407466)], [], [(330280, 119042495), (500237, 136576942)], [(164332, 112774191)], [(633387,
    142720451)], [(200009, 121286781)], [(500237, 136577014)], [(639531, 159516665), (263618,
    115915334)], [], [], [], [(639531, 159516737), (164332, 112774332)], [(462311, 122393265)],
    [(427427, 116622625)], [(330280, 119042711), (427427, 116622633), (368133, 133155718)],
    [(597344, 134094467)], [(266766, 124407754), (597344, 134094474), (296487, 116095643)],
    [(504333, 147774652), (200009, 121286998)], [(562469, 128393847)]],
  [[(134659, 176949795), (558144, 173141280)], [], [(532770, 192615453)], [], [(623873,
    173431664)], [(200203, 177292037), (623873, 173431675)], [(532770, 192615518)], [], [],
    [(200203, 177292109)], [(567558, 198384956), (532770, 192615597), (501125, 195299616)],
    [(399873, 186452263)], [(623873, 173431808)], [(623873, 173431819)], [(532770, 192615669),
    (501125, 195299681)], [], [(134659, 176950083), (558144, 173141570)], [(365925, 183541991)],
    [(532770, 192615734)], [(399873, 186452407), (365925, 183542033), (603693, 206981491)], [],
    [(427568, 172712699)], [(567558, 198385170), (532770, 192615806)], []],
  [[(429382, 234217446)], [(429382, 234217468)], [(531552, 245785143)], [(559653, 231973271)],
    [(525859, 229018409), (628106, 240688018)], [(262700, 225169302)], [(262700, 225169325)], [],
    [(360872, 225556429), (628106, 240688090)], [(360872, 225556447)], [(531552, 245785287),
    (360872, 225556465)], [(360872, 225556483), (559653, 231973403), (434241, 248172104)],
    [(525859, 229018539)], [(562602, 240408676), (262700, 225169446)], [(295106, 225226914),
    (262700, 225169469)], [], [], [], [(295106, 225226982)], [], [], [(562602, 240408820)], [],
    [(434241, 248172320)]],
  [[], [(597185, 302061336)], [(534949, 310213633)], [], [], [(435686, 307003065)], [(496800,
    296034593)], [], [], [], [(496800, 296034660), (534949, 310213769)], [], [], [(597185,
    302061547), (435686, 307003200)], [], [], [(538059, 318659054)], [], [], [], [(538059,
    318659123)], [], [], []],
  [[(567787, 366388287), (300578, 351202610)], [], [(333284, 351357315), (98528, 336346164)],
    [(303591, 359638765)], [(265510, 345491646)], [(370981, 365499315), (606597, 383276550)],
    [(333284, 351357376)], [(438599, 371393992), (303591, 359638845)], [(201891, 350785443),
    (393446, 337652647)], [], [(98528, 336346308), (530596, 354992297)], [], [(265510, 345491793),
    (201891, 350785515)], [(370981, 365499455)], [(467369, 360353493), (364034, 345883646)], [],
    [(300578, 351202913)], [(606597, 383276759)], [(530596, 354992440)], [], [(393446,
    337652862)], [], [(364034, 345883804)], [(438599, 371394277)]],
  [[(524778, 394234143)], [], [(630313, 414242693)], [], [(524778, 394234210)], [], [(566788,
    419522224)], [], [(562696, 408355936)], [], [], [], [(534985, 422219750)], [(268802,
    409849018), (534985, 422219768)], [(534985, 422219786)], [(268802, 409849040), (534985,
    422219804), (168296, 403874918)], [(165219, 395437979)], [], [], [], [(165219, 395438043)],
    [], [(630313, 414243045)], [(168296, 403875062)]],
  [[(639535, 495470751), (536805, 483771317)], [], [(557350, 450327642), (536805, 483771355)],
    [(501923, 478016267)], [(465380, 466690983)], [(631008, 472954986)], [(557350, 450327717)],
    [(501923, 478016337)], [(231881, 454552281), (432489, 466588233)], [(563725, 467181391)],
    [(132584, 451325715), (590317, 450524787)], [(459307, 449950241)], [(465380, 466691116),
    (536805, 483771533)], [(631008, 472955137)], [(504329, 483666597), (536805, 483771571)], [],
    [(231881, 454552430), (639535, 495471041), (432489, 466588379)], [], [(471394, 483470102)],
    [(459307, 449950391)], [(573858, 495088346)], [(563725, 467181610)], [(132584, 451325924),
    (504329, 483666748), (590317, 450525001)], []],
  [[(296064, 507945600)], [(599428, 531634774)], [], [(622787, 506570172), (400744, 525226961),
    (134657, 512857510)], [(537004, 539815621)], [(493984, 511588759)], [(197088, 504731211)], [],
    [(601600, 537204256), (540129, 548129103)], [], [(197088, 504731268)], [(366919, 522279565),
    (591040, 509206380)], [(296064, 507945820), (540129, 548129175)], [], [], [(400744,
    525227174), (558308, 509098021), (366919, 522279640)], [(601600, 537204384)], [], [(369920,
    530622468)], [(558308, 509098090), (267392, 519003418), (134657, 512857783)], [(567619,
    534285874), (537004, 539815908)], [(493984, 511589034), (567619, 534285892), (599428,
    531635134)], [(567619, 534285910)], [(567619, 534285928), (267392, 519003486)]],
  [[], [], [(592430, 568106405), (624172, 565431456)], [], [], [], [(592430, 568106474), (624172,
    565431533), (494912, 570374038)], [(370025, 586680761), (604609, 601596428)], [], [(363713,
    569820264)], [(640160, 610122857), (363713, 569820277)], [(198050, 563532536)], [(265570,
    569410346), (573734, 607091982)], [(265570, 569410364)], [(265570, 569410382)], [(265570,
    569410400), (573734, 607092039), (604609, 601596572)], [], [(363713, 569820408)], [(363713,
    569820421), (494912, 570374244)], [], [], [], [(640160, 610123068)], [(370025, 586681049)]],
  [[], [], [(366884, 634230045), (639436, 663407762)], [], [], [(472425, 654285269), (363908,
    625833318)], [], [], [], [(468422, 643065872)], [(366884, 634230189)], [(66029, 616246917)],
    [], [(363908, 625833462)], [(633189, 646556087)], [(66029, 616246987)], [], [(637421,
    657817519)], [(637421, 657817539), (633189, 646556153)], [], [], [(637421, 657817591),
    (468422, 643066080)], [(637421, 657817611)], []]]

theorem final_ok : checkFinal set1 19 dirs17 dirs19 L4 quadDone1_keptAll = true := by
  decide +kernel

theorem data_done : DataFor set1 17 19 dirs17 dirs19 := by
  have s0 : SafeQuad set1 17 19 dirs17 dirs19 L0 := initialSafe shape1 faces1 init_ok
  have s1 : SafeQuad set1 17 19 dirs17 dirs19 L1 := advanceQuad shape1 (by decide) (by decide)
    Field.ok17 Field.ok19 moves_ok s0 round0_ok
  have s2 : SafeQuad set1 17 19 dirs17 dirs19 L2 := advanceQuad shape1 (by decide) (by decide)
    Field.ok17 Field.ok19 moves_ok s1 round1_ok
  have s3 : SafeQuad set1 17 19 dirs17 dirs19 L3 := advanceQuad shape1 (by decide) (by decide)
    Field.ok17 Field.ok19 moves_ok s2 round2_ok
  have s4 : SafeQuad set1 17 19 dirs17 dirs19 L4 := advanceQuad shape1 (by decide) (by decide)
    Field.ok17 Field.ok19 moves_ok s3 round3_ok
  exact dataForOfFinal shape1 faces1 s4 final_ok

end Sun273568.Quad.Prune1
