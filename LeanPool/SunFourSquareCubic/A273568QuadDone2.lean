/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadFacesFamily2
public import LeanPool.SunFourSquareCubic.A273568QuadTarget
public import LeanPool.SunFourSquareCubic.A273568QuadPruneLiteProof
public import LeanPool.SunFourSquareCubic.A273568QuadMoves2
public import LeanPool.SunFourSquareCubic.A273568QuadLayers2
public import LeanPool.SunFourSquareCubic.A273568QuadCut2r0x0
public import LeanPool.SunFourSquareCubic.A273568QuadCut2r0x1
public import LeanPool.SunFourSquareCubic.A273568QuadCut2r0x2
public import LeanPool.SunFourSquareCubic.A273568QuadCut2r0x3
public import LeanPool.SunFourSquareCubic.A273568QuadCut2r0x4
public import LeanPool.SunFourSquareCubic.A273568QuadCut2r0x5
public import LeanPool.SunFourSquareCubic.A273568QuadCut2r0x6
public import LeanPool.SunFourSquareCubic.A273568QuadCut2r0x7
public import LeanPool.SunFourSquareCubic.A273568QuadCut2r0x8
public import LeanPool.SunFourSquareCubic.A273568QuadCut2r0x9
public import LeanPool.SunFourSquareCubic.A273568QuadCut2r0x10
public import LeanPool.SunFourSquareCubic.A273568QuadCut2r0x11
public import LeanPool.SunFourSquareCubic.A273568QuadCut2r1x0
public import LeanPool.SunFourSquareCubic.A273568QuadCut2r1x1
public import LeanPool.SunFourSquareCubic.A273568QuadCut2r1x2
public import LeanPool.SunFourSquareCubic.A273568QuadCut2r1x3
public import LeanPool.SunFourSquareCubic.A273568QuadCut2r1x4
public import LeanPool.SunFourSquareCubic.A273568QuadCut2r1x5
public import LeanPool.SunFourSquareCubic.A273568QuadCut2r1x6
public import LeanPool.SunFourSquareCubic.A273568QuadCut2r1x7
public import LeanPool.SunFourSquareCubic.A273568QuadCut2r1x8
public import LeanPool.SunFourSquareCubic.A273568QuadCut2r1x9
public import LeanPool.SunFourSquareCubic.A273568QuadCut2r1x10
public import LeanPool.SunFourSquareCubic.A273568QuadCut2r1x11
public import LeanPool.SunFourSquareCubic.A273568QuadCut2r2
public import LeanPool.SunFourSquareCubic.A273568QuadCut2r3

/-! # Quad Done2 -/

@[expose] public section

namespace Sun273568.Quad.Prune2
open Sun273568.Quad Sun273568.Quad.Lite Sun273568.Mark Sun273568.Field



theorem init_x0 : checkExceptionsRow 18 24 (exception2 (repAt 0)) L0 0 = true := by
  decide +kernel
theorem init_x1 : checkExceptionsRow 18 24 (exception2 (repAt 1)) L0 1 = true := by
  decide +kernel
theorem init_x2 : checkExceptionsRow 18 24 (exception2 (repAt 2)) L0 2 = true := by
  decide +kernel
theorem init_x3 : checkExceptionsRow 18 24 (exception2 (repAt 3)) L0 3 = true := by
  decide +kernel
theorem init_x4 : checkExceptionsRow 18 24 (exception2 (repAt 4)) L0 4 = true := by
  decide +kernel
theorem init_x5 : checkExceptionsRow 18 24 (exception2 (repAt 5)) L0 5 = true := by
  decide +kernel
theorem init_x6 : checkExceptionsRow 18 24 (exception2 (repAt 6)) L0 6 = true := by
  decide +kernel
theorem init_x7 : checkExceptionsRow 18 24 (exception2 (repAt 7)) L0 7 = true := by
  decide +kernel
theorem init_x8 : checkExceptionsRow 18 24 (exception2 (repAt 8)) L0 8 = true := by
  decide +kernel
theorem init_x9 : checkExceptionsRow 18 24 (exception2 (repAt 9)) L0 9 = true := by
  decide +kernel
theorem init_x10 : checkExceptionsRow 18 24 (exception2 (repAt 10)) L0 10 = true := by
  decide +kernel
theorem init_x11 : checkExceptionsRow 18 24 (exception2 (repAt 11)) L0 11 = true := by
  decide +kernel

theorem init_ok : checkInitial 18 24 exception2 L0 = true := by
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

theorem round0_ok : RoundOk 18 24 moves L0 L1 := by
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

theorem round1_ok : RoundOk 18 24 moves L1 L2 := by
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

theorem round2_ok : RoundOk 18 24 moves L2 L3 := by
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

theorem round3_ok : RoundOk 18 24 moves L3 L4 := by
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

/-- The quad done2 kept all data for the quad done2 construction. -/
noncomputable def quadDone2_keptAll : List (List (List (Nat × Nat))) :=
  [[[], [(699936, 39898259)], [], [], [], [(299433, 14772343)], [(167206, 10828194)], [(167206,
    10828215)], [(133573, 7323422)], [(133573, 7323431)], [(331210, 11561374)], [], [], [],
    [(598563, 29424221)], [], [(133573, 7323566)], [(133573, 7323575)], [(167206, 10828410)],
    [(167206, 10828431)], [], [(299433, 14772627)], [(331210, 11561594)], []],
  [[], [], [(768461, 130977265), (132623, 84664275)], [], [], [(330219, 88831833), (740909,
    147634807)], [], [], [], [], [(300424, 98745020), (673322, 140613166)], [], [], [(537929,
    126605620), (200200, 91608434)], [], [], [(435232, 112674960)], [], [], [(469090, 116190633)],
    [(435232, 112675033)], [], [], [(469090, 116190704)]],
  [[], [], [(500165, 190261490)], [(459206, 163255460)], [], [(197163, 162175931)], [], [(771597,
    221677486)], [(301570, 182680864)], [(197163, 162176003), (667013, 201038286), (766498,
    204796259)], [(766498, 204796277)], [(464199, 180057808), (771597, 221677558), (301570,
    182680918)], [(436487, 196713152)], [(568580, 200608946)], [], [], [], [(667013, 201038423),
    (631271, 190837617), (766498, 204796403)], [(766498, 204796421), (167328, 172026625)], [],
    [(301570, 182681080), (674147, 224537123)], [], [], [(464199, 180058021), (301570, 182681134),
    (428325, 169824375)]],
  [[], [], [(673058, 301790493), (400513, 267068488)], [], [(298241, 253213424)], [(599563,
    274709765), (298241, 253213435), (768527, 292236873)], [(673058, 301790558), (524747,
    244195898), (768527, 292236891)], [], [], [(599563, 274709837)], [(673058, 301790637)], [],
    [(298241, 253213568)], [(298241, 253213579)], [(673058, 301790709), (524747, 244196039)], [],
    [], [(33157, 242049054), (768527, 292237089)], [(740768, 308775348), (673058, 301790774),
    (768527, 292237107)], [], [], [(396773, 253667769)], [(740768, 308775433), (673058,
    301790846)], []],
  [[(397737, 337678429), (361962, 327469407)], [(397737, 337678447), (367809, 347550936)],
    [(670055, 372374111)], [(534053, 355005143), (498145, 344755509), (771431, 382871729)], [],
    [(631340, 352120278)], [(631340, 352120301)], [(394627, 327553770)], [(729540, 352476734)],
    [(637222, 372225624)], [(721387, 325657779)], [(534053, 355005275), (394627, 327553833),
    (262209, 323614856)], [(397737, 337678645)], [(397737, 337678663), (500138, 351543268),
    (631340, 352120422)], [(631340, 352120445)], [(758948, 342535235)], [], [], [], [(771431,
    382872013), (758948, 342535306)], [], [(500138, 351543412)], [], [(262209, 323615072)]],
  [[], [(661536, 426063043), (361665, 408017112), (567747, 439109013)], [(661536, 426063061)], [],
    [], [(661536, 426063114)], [(661536, 426063132), (635040, 446080289), (462178, 415165502)],
    [], [(367778, 428179973)], [(627113, 419279935)], [(635040, 446080356), (460035, 408453596)],
    [(560325, 415606667)], [(602307, 445964190)], [(361665, 408017323), (633154, 439379668)],
    [(722412, 409646427)], [(560325, 415606740)], [], [(633154, 439379732), (627113, 419280075)],
    [], [], [], [], [(460035, 408453807), (722412, 409646568)], []],
  [[], [(757263, 497149953), (527716, 496082477)], [(730336, 517044852), (233797, 498189353)],
    [(233797, 498189371)], [], [(229765, 484753350), (527716, 496082542)], [], [(738631,
    543974536), (591270, 489660468)], [(400547, 508949283)], [], [(730336, 517044996)], [],
    [(400547, 508949355), (742791, 557412415)], [(742791, 557412433)], [], [(596521, 506481831),
    (591270, 489660619)], [(295459, 485020083), (742791, 557412492)], [(229765, 484753559),
    (742791, 557412510), (529859, 502794741)], [], [(596521, 506481911)], [], [(757263,
    497150314)], [(569856, 526426956), (233797, 498189718)], [(738631, 543974821), (233797,
    498189736), (656640, 489891870)]],
  [[(772160, 628037282), (506339, 613509555), (368106, 589489503)], [], [(506339, 613509591)], [],
    [(368106, 589489570)], [], [], [], [], [(335073, 589276243)], [], [], [], [(700965,
    607647563)], [], [], [(675171, 631004123)], [(533921, 596837251), (470272, 603265842)],
    [(606469, 620660777), (733569, 607754341)], [], [(675171, 631004187), (558502, 570142302),
    (506339, 613509927)], [(700965, 607647695)], [(658989, 577336877), (506339, 613509963)], []],
  [[(470245, 683925557)], [(303466, 673188653)], [(694466, 668085446), (364838, 659999709),
    (470245, 683925595)], [(694466, 668085464)], [(674307, 708268408), (757890, 661646090),
    (702948, 694978780)], [(757890, 661646108)], [(167456, 655757549), (694466, 668085518),
    (364838, 659999778)], [(694466, 668085536)], [(269769, 669683097), (674307, 708268467)], [],
    [(167456, 655757604), (734696, 691790739)], [], [(757890, 661646234), (702948, 694978935),
    (470245, 683925773)], [(757890, 661646252)], [(470245, 683925811)], [(438700, 687202123)],
    [(269769, 669683246), (766502, 688556886)], [(303466, 673188940)], [], [], [], [], [(734696,
    691790948), (301572, 666426064)], [(438700, 687202266)]],
  [[], [(166276, 733048726)], [], [(567491, 761591868)], [(431652, 744248393), (528876,
    741370407)], [(466336, 751074007), (528876, 741370425), (732678, 765678624)], [(431652,
    744248429), (528876, 741370443)], [(528876, 741370461)], [(431652, 744248452), (629217,
    748423311)], [(742560, 799219607), (732678, 765678706)], [(431652, 744248488)], [], [(629217,
    748423383)], [(336231, 753927077)], [(626118, 738384162), (690599, 735312217)], [(364905,
    740645703), (726244, 745503973)], [], [(742560, 799219746)], [], [(726244, 745504042),
    (538125, 771611974)], [], [(466336, 751074282), (166276, 733049086), (336231, 753927217)], [],
    []],
  [[(769415, 859883047)], [(398890, 824776588)], [(494126, 815149925), (539113, 855560931)],
    [(200227, 817163913)], [(463397, 821658473), (371215, 841471287)], [(398890, 824776667)],
    [(494126, 815149994), (753987, 809462710)], [(600425, 842402297)], [], [(332993, 824422056)],
    [(393573, 807939113), (665760, 842609700), (332993, 824422069)], [(393573, 807939131),
    (368034, 831291320), (724096, 819374598)], [(769415, 859883268)], [], [], [], [], [(332993,
    824422200)], [(332993, 824422213)], [], [(657889, 815748121)], [(591268, 812131438)],
    [(393573, 807939329), (539113, 855561285), (665760, 842609921)], [(393573, 807939347),
    (724096, 819374818), (600425, 842402585)]],
  [[], [], [(199202, 894418469)], [(675138, 953481952)], [], [(774659, 957271498)], [], [(197891,
    891063206)], [], [], [(168001, 900982837)], [], [], [(737376, 943665786)], [], [], [],
    [(597485, 912979183)], [(597485, 912979203)], [], [], [(597485, 912979255)], [(597485,
    912979275)], []]]

theorem final_ok : checkFinal set2 23 dirs17 dirs23 L4 quadDone2_keptAll = true := by
  decide +kernel

theorem data_done : DataFor set2 17 23 dirs17 dirs23 := by
  have s0 : SafeQuad set2 17 23 dirs17 dirs23 L0 := initialSafe shape2 faces2 init_ok
  have s1 : SafeQuad set2 17 23 dirs17 dirs23 L1 := advanceQuad shape2 (by decide) (by decide)
    Field.ok17 Field.ok23 moves_ok s0 round0_ok
  have s2 : SafeQuad set2 17 23 dirs17 dirs23 L2 := advanceQuad shape2 (by decide) (by decide)
    Field.ok17 Field.ok23 moves_ok s1 round1_ok
  have s3 : SafeQuad set2 17 23 dirs17 dirs23 L3 := advanceQuad shape2 (by decide) (by decide)
    Field.ok17 Field.ok23 moves_ok s2 round2_ok
  have s4 : SafeQuad set2 17 23 dirs17 dirs23 L4 := advanceQuad shape2 (by decide) (by decide)
    Field.ok17 Field.ok23 moves_ok s3 round3_ok
  exact dataForOfFinal shape2 faces2 s4 final_ok

end Sun273568.Quad.Prune2
