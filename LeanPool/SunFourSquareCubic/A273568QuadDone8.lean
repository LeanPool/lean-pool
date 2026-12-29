/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadFacesFamily8
public import LeanPool.SunFourSquareCubic.A273568QuadTarget
public import LeanPool.SunFourSquareCubic.A273568QuadPruneLiteProof
public import LeanPool.SunFourSquareCubic.A273568QuadMoves8
public import LeanPool.SunFourSquareCubic.A273568QuadLayers8
public import LeanPool.SunFourSquareCubic.A273568QuadCut8r0x0
public import LeanPool.SunFourSquareCubic.A273568QuadCut8r0x1
public import LeanPool.SunFourSquareCubic.A273568QuadCut8r0x2
public import LeanPool.SunFourSquareCubic.A273568QuadCut8r0x3
public import LeanPool.SunFourSquareCubic.A273568QuadCut8r0x4
public import LeanPool.SunFourSquareCubic.A273568QuadCut8r0x5
public import LeanPool.SunFourSquareCubic.A273568QuadCut8r0x6
public import LeanPool.SunFourSquareCubic.A273568QuadCut8r0x7
public import LeanPool.SunFourSquareCubic.A273568QuadCut8r0x8
public import LeanPool.SunFourSquareCubic.A273568QuadCut8r0x9
public import LeanPool.SunFourSquareCubic.A273568QuadCut8r0x10
public import LeanPool.SunFourSquareCubic.A273568QuadCut8r0x11
public import LeanPool.SunFourSquareCubic.A273568QuadCut8r1x0
public import LeanPool.SunFourSquareCubic.A273568QuadCut8r1x1
public import LeanPool.SunFourSquareCubic.A273568QuadCut8r1x2
public import LeanPool.SunFourSquareCubic.A273568QuadCut8r1x3
public import LeanPool.SunFourSquareCubic.A273568QuadCut8r1x4
public import LeanPool.SunFourSquareCubic.A273568QuadCut8r1x5
public import LeanPool.SunFourSquareCubic.A273568QuadCut8r1x6
public import LeanPool.SunFourSquareCubic.A273568QuadCut8r1x7
public import LeanPool.SunFourSquareCubic.A273568QuadCut8r1x8
public import LeanPool.SunFourSquareCubic.A273568QuadCut8r1x9
public import LeanPool.SunFourSquareCubic.A273568QuadCut8r1x10
public import LeanPool.SunFourSquareCubic.A273568QuadCut8r1x11
public import LeanPool.SunFourSquareCubic.A273568QuadCut8r2
public import LeanPool.SunFourSquareCubic.A273568QuadCut8r3
public import LeanPool.SunFourSquareCubic.A273568QuadCut8r4

/-! # Quad Done8 -/

@[expose] public section

namespace Sun273568.Quad.Prune8
open Sun273568.Quad Sun273568.Quad.Lite Sun273568.Mark Sun273568.Field



theorem init_x0 : checkExceptionsRow 24 30 (exception8 (repAt 0)) L0 0 = true := by
  decide +kernel
theorem init_x1 : checkExceptionsRow 24 30 (exception8 (repAt 1)) L0 1 = true := by
  decide +kernel
theorem init_x2 : checkExceptionsRow 24 30 (exception8 (repAt 2)) L0 2 = true := by
  decide +kernel
theorem init_x3 : checkExceptionsRow 24 30 (exception8 (repAt 3)) L0 3 = true := by
  decide +kernel
theorem init_x4 : checkExceptionsRow 24 30 (exception8 (repAt 4)) L0 4 = true := by
  decide +kernel
theorem init_x5 : checkExceptionsRow 24 30 (exception8 (repAt 5)) L0 5 = true := by
  decide +kernel
theorem init_x6 : checkExceptionsRow 24 30 (exception8 (repAt 6)) L0 6 = true := by
  decide +kernel
theorem init_x7 : checkExceptionsRow 24 30 (exception8 (repAt 7)) L0 7 = true := by
  decide +kernel
theorem init_x8 : checkExceptionsRow 24 30 (exception8 (repAt 8)) L0 8 = true := by
  decide +kernel
theorem init_x9 : checkExceptionsRow 24 30 (exception8 (repAt 9)) L0 9 = true := by
  decide +kernel
theorem init_x10 : checkExceptionsRow 24 30 (exception8 (repAt 10)) L0 10 = true := by
  decide +kernel
theorem init_x11 : checkExceptionsRow 24 30 (exception8 (repAt 11)) L0 11 = true := by
  decide +kernel

theorem init_ok : checkInitial 24 30 exception8 L0 = true := by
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

theorem round0_ok : RoundOk 24 30 moves L0 L1 := by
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

theorem round1_ok : RoundOk 24 30 moves L1 L2 := by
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

theorem round2_ok : RoundOk 24 30 moves L2 L3 := by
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

theorem round3_ok : RoundOk 24 30 moves L3 L4 := by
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

theorem round4_ok : RoundOk 24 30 moves L4 L5 := by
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

/-- The quad done8 kept all data for the quad done8 construction. -/
noncomputable def quadDone8_keptAll : List (List (List (Nat × Nat))) :=
  [[[(332931, 53127940)], [(563394, 65391002), (975531, 248664429), (332931, 53127964)], [(332931,
    53127987), (563394, 65391026)], [(563394, 65391050), (332931, 53128011)], [], [], [(759971,
    67395029)], [(759971, 67395051), (708228, 196146620)], [(795778, 97572292), (864867,
    128118163)], [(795778, 97572314)], [], [], [(468129, 94241381), (332931, 53128228)], [(332931,
    53128252), (468129, 94241405)], [(468129, 94241429), (974408, 238668258), (332931, 53128275)],
    [(332931, 53128299)], [(537290, 124899094), (795778, 97572484)], [(537290, 124899118),
    (795778, 97572506)], [(638505, 155737601), (759971, 67395317)], [(638505, 155737625), (759971,
    67395339)], [(537290, 124899190)], [(537290, 124899214), (842220, 227441607)], [(638505,
    155737697), (842220, 227441628)], [(638505, 155737721)]],
  [[], [(266658, 341100901)], [(972929, 527208244)], [(538183, 433406682), (266658, 341100949)],
    [], [(938707, 507229198)], [(202473, 350493273)], [(538183, 433406778), (202473, 350493297)],
    [(605856, 453881877), (337418, 391643338)], [(337418, 391643362)], [(945809, 576873473)], [],
    [(605856, 453881973), (368069, 371998382)], [(976067, 557097147)], [(368069, 371998430)], [],
    [(368069, 371998478), (333490, 351943893)], [(266658, 341101285)], [(368069, 371998526)],
    [(266658, 341101333), (333490, 351943962)], [(337418, 391643626), (269536, 370930080)],
    [(337418, 391643650)], [(202473, 350493657)], [(202473, 350493681), (269536, 370930159)]],
  [[(875210, 824946058)], [(875210, 824946082)], [], [(230848, 609480648), (875210, 824946130)],
    [], [(401600, 680807934)], [], [(596721, 663136895)], [], [(401600, 680808030), (539234,
    741889963), (561703, 642756895)], [], [(539234, 741889994), (596721, 663136991), (502464,
    701719198)], [], [(296491, 610298249), (807399, 804330759)], [(807399, 804330783)], [(807399,
    804330807)], [], [], [(788643, 625110773)], [(502464, 701719390)], [(723602, 624663284)],
    [(561703, 642757183)], [], []],
  [[(768424, 1042890061)], [], [(365959, 949314871)], [(768424, 1042890133), (592193, 921693394)],
    [(955683, 955229859), (768424, 1042890157)], [(756297, 923467530), (955683, 955229889)], [],
    [(768424, 1042890229)], [(399026, 949804053), (295202, 898814217)], [(756297, 923467626)], [],
    [], [(955683, 955230051), (472290, 1029864674)], [(955683, 955230081), (472290, 1029864698)],
    [], [(592193, 921693682), (472290, 1029864746)], [], [(857120, 954188761)], [], [(769381,
    1052801171)], [(295202, 898814505)], [(657795, 922386180)], [], [(769381, 1052801267)]],
  [[(561505, 1239867073)], [(773479, 1391239907)], [(807566, 1401626942)], [(726502, 1251550743)],
    [], [(802209, 1351676869), (774760, 1401211723)], [(774760, 1401211736)], [], [], [(957038,
    1263939499)], [], [(536832, 1319146256)], [], [(202216, 1246270215), (774760, 1401211915)],
    [(774760, 1401211928)], [(636645, 1330172735)], [], [], [], [(636645, 1330172831)], [(430504,
    1238638376)], [(202216, 1246270407)], [(866563, 1342412312)], [(536832, 1319146544)]],
  [[(267659, 1545571596)], [(842282, 1720406626)], [(331111, 1526272763)], [(742114, 1699397642),
    (331111, 1526272787)], [(267659, 1545571691)], [(232012, 1515397380)], [(905667, 1701065246)],
    [(742114, 1699397738), (232012, 1515397428)], [(363879, 1526604683), (196771, 1495027203)],
    [(532068, 1568039851), (232012, 1515397476)], [(199874, 1524873842)], [(199874, 1524873870),
    (232012, 1515397524)], [(297548, 1516061100), (132656, 1504503665)], [(133876, 1514515727)],
    [(331111, 1526273051), (436929, 1596864721)], [(133876, 1514515772), (331111, 1526273075)],
    [], [(532068, 1568040043)], [], [], [], [], [(436929, 1596864913)], []],
  [[(736976, 1948422550), (893290, 1880319178)], [(689891, 1808565743)], [(895689, 1900218310)],
    [(893290, 1880319250)], [], [(268964, 1854031821)], [], [(268964, 1854031852)], [(692615,
    1838474695)], [], [(895689, 1900218502)], [], [(692615, 1838474791)], [(694766, 1858479879)],
    [(694766, 1858479903), (804065, 1968776983)], [(886342, 1810595310)], [(403744, 1895110080),
    (893290, 1880319562)], [(935429, 1970164637)], [], [(893290, 1880319634), (886342,
    1810595406)], [], [(694766, 1858480071), (689891, 1808566223)], [(694766, 1858480095),
    (594476, 1837551713)], [(966273, 1950537020)]],
  [[(694002, 2147184599)], [(735588, 2236895459)], [(917857, 2099498737)], [(792104, 2148038297),
    (917857, 2099498761)], [], [(531684, 2165229631)], [(531684, 2165229655), (917857,
    2099498833), (462310, 2124785238)], [(917857, 2099498857)], [(939725, 2308690006), (529865,
    2145396302)], [(762183, 2177548642), (939725, 2308690021), (529865, 2145396326)], [(939725,
    2308690054), (529865, 2145396350)], [(939725, 2308690069)], [(763364, 2187463407), (939725,
    2308690102)], [(892588, 2168998029), (735588, 2236895740), (939725, 2308690117)], [(939725,
    2308690150)], [(939725, 2308690165)], [], [(942539, 2338517798)], [(956108, 2149755718)],
    [(721122, 2097520015), (792104, 2148038681)], [(927265, 2189082145)], [(531684, 2165230015),
    (892588, 2168998221)], [(531684, 2165230039), (833155, 2227929363)], []],
  [[(872907, 2596639115)], [(525608, 2404164705)], [(933220, 2547437819), (872907, 2596639166)],
    [], [(636328, 2524601768), (590379, 2394921137), (968366, 2567820206)], [], [(636328,
    2524601821), (396736, 2422636560), (933220, 2547437915)], [], [(906982, 2606860422)], [],
    [(906982, 2606860487)], [], [(968366, 2567820398), (872907, 2596639403)], [], [(872907,
    2596639454)], [(460204, 2403559092)], [(658156, 2415508812)], [(525608, 2404165089)],
    [(396736, 2422636848)], [], [(590379, 2394921521)], [], [(854310, 2417408601)], [(460204,
    2403559284)]],
  [[], [(789666, 2725238618)], [(733666, 2814160370), (596709, 2753159687)], [], [(459268,
    2692095088), (601736, 2802965864)], [(459268, 2692095112)], [(459268, 2692095136), (601736,
    2802965912)], [(459268, 2692095160)], [(940646, 2915741587)], [(868053, 2845614189)],
    [(734762, 2824225601)], [(337254, 2780372430), (734762, 2824225625)], [(940646, 2915741683)],
    [], [(891554, 2756103333)], [(834916, 2845041203)], [], [(868053, 2845614381)], [(733666,
    2814160754)], [(697869, 2784121816)], [(601736, 2802966248), (823712, 2735501088)], [(789666,
    2725239098)], [(734762, 2824225889), (601736, 2802966296), (823712, 2735501136)], [(734762,
    2824225913), (823712, 2735501160)]],
  [[(738031, 3152756175), (724578, 3023181523)], [(962848, 3115050081), (724578, 3023181547)],
    [(962848, 3115050096)], [(964133, 3125077133), (399555, 3049729995)], [(707012, 3172173796)],
    [], [(500448, 3070600272)], [(794186, 3063768378)], [(724578, 3023181715)], [(724578,
    3023181739), (631109, 3071989085)], [(723594, 3013339642), (631109, 3071989114)], [],
    [(692421, 3032837285), (738031, 3152756463), (898660, 3124401139)], [(692421, 3032837310),
    (860836, 3074304124)], [(692421, 3032837334)], [(692421, 3032837357)], [(898660, 3124401220)],
    [(631109, 3071989277)], [(631109, 3071989306)], [(606818, 3151247515)], [(692421, 3032837477),
    (268930, 3048397538), (658890, 3022626158)], [(839233, 3183415434), (692421, 3032837502),
    (885059, 2994989691)], [(655847, 2992725463), (692421, 3032837526), (723594, 3013339930)],
    [(655847, 2992725495), (692421, 3032837549), (794186, 3063768762)]],
  [[(890437, 3343386245)], [(890437, 3343386269)], [], [(890437, 3343386317), (401043,
    3358510940)], [(827911, 3372609136)], [], [(827911, 3372609184)], [(827911, 3372609208),
    (469185, 3388777518)], [], [], [(632996, 3390477364)], [], [], [(564944, 3360129742)], [], [],
    [(503392, 3399056448)], [(640583, 3460199455)], [(640583, 3460199490)], [(201313,
    3326411419)], [(599713, 3380160309)], [(640583, 3460199551)], [(640583, 3460199586)],
    [(201313, 3326411497)]]]

theorem final_ok : checkFinal set8 29 dirs23 dirs29 L5 quadDone8_keptAll = true := by
  decide +kernel

theorem data_done : DataFor set8 23 29 dirs23 dirs29 := by
  have s0 : SafeQuad set8 23 29 dirs23 dirs29 L0 := initialSafe shape8 faces8 init_ok
  have s1 : SafeQuad set8 23 29 dirs23 dirs29 L1 := advanceQuad shape8 (by decide) (by decide)
    Field.ok23 Field.ok29 moves_ok s0 round0_ok
  have s2 : SafeQuad set8 23 29 dirs23 dirs29 L2 := advanceQuad shape8 (by decide) (by decide)
    Field.ok23 Field.ok29 moves_ok s1 round1_ok
  have s3 : SafeQuad set8 23 29 dirs23 dirs29 L3 := advanceQuad shape8 (by decide) (by decide)
    Field.ok23 Field.ok29 moves_ok s2 round2_ok
  have s4 : SafeQuad set8 23 29 dirs23 dirs29 L4 := advanceQuad shape8 (by decide) (by decide)
    Field.ok23 Field.ok29 moves_ok s3 round3_ok
  have s5 : SafeQuad set8 23 29 dirs23 dirs29 L5 := advanceQuad shape8 (by decide) (by decide)
    Field.ok23 Field.ok29 moves_ok s4 round4_ok
  exact dataForOfFinal shape8 faces8 s5 final_ok

end Sun273568.Quad.Prune8
