/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568StripProof
public import LeanPool.SunFourSquareCubic.A273568EvenChoice
public import LeanPool.SunFourSquareCubic.A273568StripData0
public import LeanPool.SunFourSquareCubic.A273568StripData1
public import LeanPool.SunFourSquareCubic.A273568StripData2
public import LeanPool.SunFourSquareCubic.A273568StripData3
public import LeanPool.SunFourSquareCubic.A273568StripData4
public import LeanPool.SunFourSquareCubic.A273568StripData5
public import LeanPool.SunFourSquareCubic.A273568StripData6
public import LeanPool.SunFourSquareCubic.A273568StripData7
public import LeanPool.SunFourSquareCubic.A273568StripData8
public import LeanPool.SunFourSquareCubic.A273568StripData9
public import LeanPool.SunFourSquareCubic.A273568StripData10
public import LeanPool.SunFourSquareCubic.A273568StripData11
public import LeanPool.SunFourSquareCubic.A273568StripData12
public import LeanPool.SunFourSquareCubic.A273568StripData13
public import LeanPool.SunFourSquareCubic.A273568StripData14
public import LeanPool.SunFourSquareCubic.A273568StripData15
public import LeanPool.SunFourSquareCubic.A273568StripData16
public import LeanPool.SunFourSquareCubic.A273568StripData17
public import LeanPool.SunFourSquareCubic.A273568StripData18
public import LeanPool.SunFourSquareCubic.A273568StripData19
public import LeanPool.SunFourSquareCubic.A273568StripData20
public import LeanPool.SunFourSquareCubic.A273568StripData21
public import LeanPool.SunFourSquareCubic.A273568StripData22
public import LeanPool.SunFourSquareCubic.A273568StripData23

/-! # Strip Total -/

@[expose] public section

namespace Sun273568.Strips

/-- The section ok condition used in the strip total argument. -/
def SectionOK (a len : ℕ) : Prop :=
  ∀ i : ℕ, i < len → ¬64 ∣ a + 6 * i → Forever (start (a + 6 * i))

lemma single (a : ℕ) (h : ¬64 ∣ a → Forever (start a)) : SectionOK a 1 := by
  intro i hi
  obtain rfl : i = 0 := by omega
  exact h

lemma checked (a : ℕ) (p : Plan) (h : verify a p = true) : SectionOK a 1 :=
  single a (fun _ => scan_sound (r:=p.2) (bs:=p.1) h)

lemma join (a l r : ℕ) (h : SectionOK a l) (g : SectionOK (a + 6 * l) r) :
    SectionOK a (l + r) := by
  intro i hi
  by_cases e : i < l
  · exact h i e
  rw [show a + 6 * i = a + 6 * l + 6 * (i - l) by omega]
  exact g (i - l) (by omega)

theorem group4_20 : SectionOK 4 20 :=
  (join 4 10 10
    (join 4 5 5
    (join 4 2 3
    (join 4 1 1
    (checked 4 hints4 checked4)
    (checked 10 hints10 checked10))
    (join 16 1 2
    (checked 16 hints16 checked16)
    (join 22 1 1
    (checked 22 hints22 checked22)
    (checked 28 hints28 checked28))))
    (join 34 2 3
    (join 34 1 1
    (checked 34 hints34 checked34)
    (checked 40 hints40 checked40))
    (join 46 1 2
    (checked 46 hints46 checked46)
    (join 52 1 1
    (checked 52 hints52 checked52)
    (checked 58 hints58 checked58)))))
    (join 64 5 5
    (join 64 2 3
    (join 64 1 1
    (single 64 (fun h => False.elim (h (by decide))))
    (checked 70 hints70 checked70))
    (join 76 1 2
    (checked 76 hints76 checked76)
    (join 82 1 1
    (checked 82 hints82 checked82)
    (checked 88 hints88 checked88))))
    (join 94 2 3
    (join 94 1 1
    (checked 94 hints94 checked94)
    (checked 100 hints100 checked100))
    (join 106 1 2
    (checked 106 hints106 checked106)
    (join 112 1 1
    (checked 112 hints112 checked112)
    (checked 118 hints118 checked118))))))

theorem group124_20 : SectionOK 124 20 :=
  (join 124 10 10
    (join 124 5 5
    (join 124 2 3
    (join 124 1 1
    (checked 124 hints124 checked124)
    (checked 130 hints130 checked130))
    (join 136 1 2
    (checked 136 hints136 checked136)
    (join 142 1 1
    (checked 142 hints142 checked142)
    (checked 148 hints148 checked148))))
    (join 154 2 3
    (join 154 1 1
    (checked 154 hints154 checked154)
    (checked 160 hints160 checked160))
    (join 166 1 2
    (checked 166 hints166 checked166)
    (join 172 1 1
    (checked 172 hints172 checked172)
    (checked 178 hints178 checked178)))))
    (join 184 5 5
    (join 184 2 3
    (join 184 1 1
    (checked 184 hints184 checked184)
    (checked 190 hints190 checked190))
    (join 196 1 2
    (checked 196 hints196 checked196)
    (join 202 1 1
    (checked 202 hints202 checked202)
    (checked 208 hints208 checked208))))
    (join 214 2 3
    (join 214 1 1
    (checked 214 hints214 checked214)
    (checked 220 hints220 checked220))
    (join 226 1 2
    (checked 226 hints226 checked226)
    (join 232 1 1
    (checked 232 hints232 checked232)
    (checked 238 hints238 checked238))))))

theorem group4_40 : SectionOK 4 40 :=
  (join 4 20 20
    group4_20
    group124_20)

theorem group244_20 : SectionOK 244 20 :=
  (join 244 10 10
    (join 244 5 5
    (join 244 2 3
    (join 244 1 1
    (checked 244 hints244 checked244)
    (checked 250 hints250 checked250))
    (join 256 1 2
    (single 256 (fun h => False.elim (h (by decide))))
    (join 262 1 1
    (checked 262 hints262 checked262)
    (checked 268 hints268 checked268))))
    (join 274 2 3
    (join 274 1 1
    (checked 274 hints274 checked274)
    (checked 280 hints280 checked280))
    (join 286 1 2
    (checked 286 hints286 checked286)
    (join 292 1 1
    (checked 292 hints292 checked292)
    (checked 298 hints298 checked298)))))
    (join 304 5 5
    (join 304 2 3
    (join 304 1 1
    (checked 304 hints304 checked304)
    (checked 310 hints310 checked310))
    (join 316 1 2
    (checked 316 hints316 checked316)
    (join 322 1 1
    (checked 322 hints322 checked322)
    (checked 328 hints328 checked328))))
    (join 334 2 3
    (join 334 1 1
    (checked 334 hints334 checked334)
    (checked 340 hints340 checked340))
    (join 346 1 2
    (checked 346 hints346 checked346)
    (join 352 1 1
    (checked 352 hints352 checked352)
    (checked 358 hints358 checked358))))))

theorem group364_20 : SectionOK 364 20 :=
  (join 364 10 10
    (join 364 5 5
    (join 364 2 3
    (join 364 1 1
    (checked 364 hints364 checked364)
    (checked 370 hints370 checked370))
    (join 376 1 2
    (checked 376 hints376 checked376)
    (join 382 1 1
    (checked 382 hints382 checked382)
    (checked 388 hints388 checked388))))
    (join 394 2 3
    (join 394 1 1
    (checked 394 hints394 checked394)
    (checked 400 hints400 checked400))
    (join 406 1 2
    (checked 406 hints406 checked406)
    (join 412 1 1
    (checked 412 hints412 checked412)
    (checked 418 hints418 checked418)))))
    (join 424 5 5
    (join 424 2 3
    (join 424 1 1
    (checked 424 hints424 checked424)
    (checked 430 hints430 checked430))
    (join 436 1 2
    (checked 436 hints436 checked436)
    (join 442 1 1
    (checked 442 hints442 checked442)
    (single 448 (fun h => False.elim (h (by decide)))))))
    (join 454 2 3
    (join 454 1 1
    (checked 454 hints454 checked454)
    (checked 460 hints460 checked460))
    (join 466 1 2
    (checked 466 hints466 checked466)
    (join 472 1 1
    (checked 472 hints472 checked472)
    (checked 478 hints478 checked478))))))

theorem group244_40 : SectionOK 244 40 :=
  (join 244 20 20
    group244_20
    group364_20)

theorem group4_80 : SectionOK 4 80 :=
  (join 4 40 40
    group4_40
    group244_40)

theorem group484_20 : SectionOK 484 20 :=
  (join 484 10 10
    (join 484 5 5
    (join 484 2 3
    (join 484 1 1
    (checked 484 hints484 checked484)
    (checked 490 hints490 checked490))
    (join 496 1 2
    (checked 496 hints496 checked496)
    (join 502 1 1
    (checked 502 hints502 checked502)
    (checked 508 hints508 checked508))))
    (join 514 2 3
    (join 514 1 1
    (checked 514 hints514 checked514)
    (checked 520 hints520 checked520))
    (join 526 1 2
    (checked 526 hints526 checked526)
    (join 532 1 1
    (checked 532 hints532 checked532)
    (checked 538 hints538 checked538)))))
    (join 544 5 5
    (join 544 2 3
    (join 544 1 1
    (single 544 (fun _ => chain_sound chain544))
    (checked 550 hints550 checked550))
    (join 556 1 2
    (checked 556 hints556 checked556)
    (join 562 1 1
    (checked 562 hints562 checked562)
    (checked 568 hints568 checked568))))
    (join 574 2 3
    (join 574 1 1
    (checked 574 hints574 checked574)
    (checked 580 hints580 checked580))
    (join 586 1 2
    (checked 586 hints586 checked586)
    (join 592 1 1
    (checked 592 hints592 checked592)
    (checked 598 hints598 checked598))))))

theorem group604_20 : SectionOK 604 20 :=
  (join 604 10 10
    (join 604 5 5
    (join 604 2 3
    (join 604 1 1
    (checked 604 hints604 checked604)
    (checked 610 hints610 checked610))
    (join 616 1 2
    (checked 616 hints616 checked616)
    (join 622 1 1
    (checked 622 hints622 checked622)
    (checked 628 hints628 checked628))))
    (join 634 2 3
    (join 634 1 1
    (checked 634 hints634 checked634)
    (single 640 (fun h => False.elim (h (by decide)))))
    (join 646 1 2
    (checked 646 hints646 checked646)
    (join 652 1 1
    (checked 652 hints652 checked652)
    (checked 658 hints658 checked658)))))
    (join 664 5 5
    (join 664 2 3
    (join 664 1 1
    (checked 664 hints664 checked664)
    (checked 670 hints670 checked670))
    (join 676 1 2
    (checked 676 hints676 checked676)
    (join 682 1 1
    (checked 682 hints682 checked682)
    (checked 688 hints688 checked688))))
    (join 694 2 3
    (join 694 1 1
    (checked 694 hints694 checked694)
    (checked 700 hints700 checked700))
    (join 706 1 2
    (checked 706 hints706 checked706)
    (join 712 1 1
    (checked 712 hints712 checked712)
    (checked 718 hints718 checked718))))))

theorem group484_40 : SectionOK 484 40 :=
  (join 484 20 20
    group484_20
    group604_20)

theorem group724_20 : SectionOK 724 20 :=
  (join 724 10 10
    (join 724 5 5
    (join 724 2 3
    (join 724 1 1
    (checked 724 hints724 checked724)
    (checked 730 hints730 checked730))
    (join 736 1 2
    (checked 736 hints736 checked736)
    (join 742 1 1
    (checked 742 hints742 checked742)
    (checked 748 hints748 checked748))))
    (join 754 2 3
    (join 754 1 1
    (checked 754 hints754 checked754)
    (checked 760 hints760 checked760))
    (join 766 1 2
    (checked 766 hints766 checked766)
    (join 772 1 1
    (checked 772 hints772 checked772)
    (checked 778 hints778 checked778)))))
    (join 784 5 5
    (join 784 2 3
    (join 784 1 1
    (checked 784 hints784 checked784)
    (checked 790 hints790 checked790))
    (join 796 1 2
    (checked 796 hints796 checked796)
    (join 802 1 1
    (checked 802 hints802 checked802)
    (checked 808 hints808 checked808))))
    (join 814 2 3
    (join 814 1 1
    (checked 814 hints814 checked814)
    (checked 820 hints820 checked820))
    (join 826 1 2
    (checked 826 hints826 checked826)
    (join 832 1 1
    (single 832 (fun h => False.elim (h (by decide))))
    (checked 838 hints838 checked838))))))

theorem group844_20 : SectionOK 844 20 :=
  (join 844 10 10
    (join 844 5 5
    (join 844 2 3
    (join 844 1 1
    (checked 844 hints844 checked844)
    (checked 850 hints850 checked850))
    (join 856 1 2
    (checked 856 hints856 checked856)
    (join 862 1 1
    (checked 862 hints862 checked862)
    (checked 868 hints868 checked868))))
    (join 874 2 3
    (join 874 1 1
    (checked 874 hints874 checked874)
    (checked 880 hints880 checked880))
    (join 886 1 2
    (checked 886 hints886 checked886)
    (join 892 1 1
    (checked 892 hints892 checked892)
    (checked 898 hints898 checked898)))))
    (join 904 5 5
    (join 904 2 3
    (join 904 1 1
    (checked 904 hints904 checked904)
    (checked 910 hints910 checked910))
    (join 916 1 2
    (checked 916 hints916 checked916)
    (join 922 1 1
    (checked 922 hints922 checked922)
    (single 928 (fun _ => chain_sound chain928)))))
    (join 934 2 3
    (join 934 1 1
    (checked 934 hints934 checked934)
    (checked 940 hints940 checked940))
    (join 946 1 2
    (checked 946 hints946 checked946)
    (join 952 1 1
    (checked 952 hints952 checked952)
    (checked 958 hints958 checked958))))))

theorem group724_40 : SectionOK 724 40 :=
  (join 724 20 20
    group724_20
    group844_20)

theorem group484_80 : SectionOK 484 80 :=
  (join 484 40 40
    group484_40
    group724_40)

theorem group4_160 : SectionOK 4 160 :=
  (join 4 80 80
    group4_80
    group484_80)

theorem group964_20 : SectionOK 964 20 :=
  (join 964 10 10
    (join 964 5 5
    (join 964 2 3
    (join 964 1 1
    (checked 964 hints964 checked964)
    (checked 970 hints970 checked970))
    (join 976 1 2
    (checked 976 hints976 checked976)
    (join 982 1 1
    (checked 982 hints982 checked982)
    (checked 988 hints988 checked988))))
    (join 994 2 3
    (join 994 1 1
    (checked 994 hints994 checked994)
    (checked 1000 hints1000 checked1000))
    (join 1006 1 2
    (checked 1006 hints1006 checked1006)
    (join 1012 1 1
    (checked 1012 hints1012 checked1012)
    (checked 1018 hints1018 checked1018)))))
    (join 1024 5 5
    (join 1024 2 3
    (join 1024 1 1
    (single 1024 (fun h => False.elim (h (by decide))))
    (checked 1030 hints1030 checked1030))
    (join 1036 1 2
    (checked 1036 hints1036 checked1036)
    (join 1042 1 1
    (checked 1042 hints1042 checked1042)
    (checked 1048 hints1048 checked1048))))
    (join 1054 2 3
    (join 1054 1 1
    (checked 1054 hints1054 checked1054)
    (checked 1060 hints1060 checked1060))
    (join 1066 1 2
    (checked 1066 hints1066 checked1066)
    (join 1072 1 1
    (checked 1072 hints1072 checked1072)
    (checked 1078 hints1078 checked1078))))))

theorem group1084_20 : SectionOK 1084 20 :=
  (join 1084 10 10
    (join 1084 5 5
    (join 1084 2 3
    (join 1084 1 1
    (checked 1084 hints1084 checked1084)
    (checked 1090 hints1090 checked1090))
    (join 1096 1 2
    (checked 1096 hints1096 checked1096)
    (join 1102 1 1
    (checked 1102 hints1102 checked1102)
    (checked 1108 hints1108 checked1108))))
    (join 1114 2 3
    (join 1114 1 1
    (checked 1114 hints1114 checked1114)
    (checked 1120 hints1120 checked1120))
    (join 1126 1 2
    (checked 1126 hints1126 checked1126)
    (join 1132 1 1
    (checked 1132 hints1132 checked1132)
    (checked 1138 hints1138 checked1138)))))
    (join 1144 5 5
    (join 1144 2 3
    (join 1144 1 1
    (checked 1144 hints1144 checked1144)
    (checked 1150 hints1150 checked1150))
    (join 1156 1 2
    (checked 1156 hints1156 checked1156)
    (join 1162 1 1
    (checked 1162 hints1162 checked1162)
    (checked 1168 hints1168 checked1168))))
    (join 1174 2 3
    (join 1174 1 1
    (checked 1174 hints1174 checked1174)
    (checked 1180 hints1180 checked1180))
    (join 1186 1 2
    (checked 1186 hints1186 checked1186)
    (join 1192 1 1
    (checked 1192 hints1192 checked1192)
    (checked 1198 hints1198 checked1198))))))

theorem group964_40 : SectionOK 964 40 :=
  (join 964 20 20
    group964_20
    group1084_20)

theorem group1204_20 : SectionOK 1204 20 :=
  (join 1204 10 10
    (join 1204 5 5
    (join 1204 2 3
    (join 1204 1 1
    (checked 1204 hints1204 checked1204)
    (checked 1210 hints1210 checked1210))
    (join 1216 1 2
    (single 1216 (fun h => False.elim (h (by decide))))
    (join 1222 1 1
    (checked 1222 hints1222 checked1222)
    (checked 1228 hints1228 checked1228))))
    (join 1234 2 3
    (join 1234 1 1
    (checked 1234 hints1234 checked1234)
    (checked 1240 hints1240 checked1240))
    (join 1246 1 2
    (checked 1246 hints1246 checked1246)
    (join 1252 1 1
    (checked 1252 hints1252 checked1252)
    (checked 1258 hints1258 checked1258)))))
    (join 1264 5 5
    (join 1264 2 3
    (join 1264 1 1
    (checked 1264 hints1264 checked1264)
    (checked 1270 hints1270 checked1270))
    (join 1276 1 2
    (checked 1276 hints1276 checked1276)
    (join 1282 1 1
    (checked 1282 hints1282 checked1282)
    (checked 1288 hints1288 checked1288))))
    (join 1294 2 3
    (join 1294 1 1
    (checked 1294 hints1294 checked1294)
    (checked 1300 hints1300 checked1300))
    (join 1306 1 2
    (checked 1306 hints1306 checked1306)
    (join 1312 1 1
    (single 1312 (fun _ => chain_sound chain1312))
    (checked 1318 hints1318 checked1318))))))

theorem group1324_20 : SectionOK 1324 20 :=
  (join 1324 10 10
    (join 1324 5 5
    (join 1324 2 3
    (join 1324 1 1
    (checked 1324 hints1324 checked1324)
    (checked 1330 hints1330 checked1330))
    (join 1336 1 2
    (checked 1336 hints1336 checked1336)
    (join 1342 1 1
    (checked 1342 hints1342 checked1342)
    (checked 1348 hints1348 checked1348))))
    (join 1354 2 3
    (join 1354 1 1
    (checked 1354 hints1354 checked1354)
    (checked 1360 hints1360 checked1360))
    (join 1366 1 2
    (checked 1366 hints1366 checked1366)
    (join 1372 1 1
    (checked 1372 hints1372 checked1372)
    (checked 1378 hints1378 checked1378)))))
    (join 1384 5 5
    (join 1384 2 3
    (join 1384 1 1
    (checked 1384 hints1384 checked1384)
    (checked 1390 hints1390 checked1390))
    (join 1396 1 2
    (checked 1396 hints1396 checked1396)
    (join 1402 1 1
    (checked 1402 hints1402 checked1402)
    (single 1408 (fun h => False.elim (h (by decide)))))))
    (join 1414 2 3
    (join 1414 1 1
    (checked 1414 hints1414 checked1414)
    (checked 1420 hints1420 checked1420))
    (join 1426 1 2
    (checked 1426 hints1426 checked1426)
    (join 1432 1 1
    (checked 1432 hints1432 checked1432)
    (checked 1438 hints1438 checked1438))))))

theorem group1204_40 : SectionOK 1204 40 :=
  (join 1204 20 20
    group1204_20
    group1324_20)

theorem group964_80 : SectionOK 964 80 :=
  (join 964 40 40
    group964_40
    group1204_40)

theorem group1444_20 : SectionOK 1444 20 :=
  (join 1444 10 10
    (join 1444 5 5
    (join 1444 2 3
    (join 1444 1 1
    (checked 1444 hints1444 checked1444)
    (checked 1450 hints1450 checked1450))
    (join 1456 1 2
    (checked 1456 hints1456 checked1456)
    (join 1462 1 1
    (checked 1462 hints1462 checked1462)
    (checked 1468 hints1468 checked1468))))
    (join 1474 2 3
    (join 1474 1 1
    (checked 1474 hints1474 checked1474)
    (checked 1480 hints1480 checked1480))
    (join 1486 1 2
    (checked 1486 hints1486 checked1486)
    (join 1492 1 1
    (checked 1492 hints1492 checked1492)
    (checked 1498 hints1498 checked1498)))))
    (join 1504 5 5
    (join 1504 2 3
    (join 1504 1 1
    (checked 1504 hints1504 checked1504)
    (checked 1510 hints1510 checked1510))
    (join 1516 1 2
    (checked 1516 hints1516 checked1516)
    (join 1522 1 1
    (checked 1522 hints1522 checked1522)
    (checked 1528 hints1528 checked1528))))
    (join 1534 2 3
    (join 1534 1 1
    (checked 1534 hints1534 checked1534)
    (checked 1540 hints1540 checked1540))
    (join 1546 1 2
    (checked 1546 hints1546 checked1546)
    (join 1552 1 1
    (checked 1552 hints1552 checked1552)
    (checked 1558 hints1558 checked1558))))))

theorem group1564_20 : SectionOK 1564 20 :=
  (join 1564 10 10
    (join 1564 5 5
    (join 1564 2 3
    (join 1564 1 1
    (checked 1564 hints1564 checked1564)
    (checked 1570 hints1570 checked1570))
    (join 1576 1 2
    (checked 1576 hints1576 checked1576)
    (join 1582 1 1
    (checked 1582 hints1582 checked1582)
    (checked 1588 hints1588 checked1588))))
    (join 1594 2 3
    (join 1594 1 1
    (checked 1594 hints1594 checked1594)
    (single 1600 (fun h => False.elim (h (by decide)))))
    (join 1606 1 2
    (checked 1606 hints1606 checked1606)
    (join 1612 1 1
    (checked 1612 hints1612 checked1612)
    (checked 1618 hints1618 checked1618)))))
    (join 1624 5 5
    (join 1624 2 3
    (join 1624 1 1
    (checked 1624 hints1624 checked1624)
    (checked 1630 hints1630 checked1630))
    (join 1636 1 2
    (checked 1636 hints1636 checked1636)
    (join 1642 1 1
    (checked 1642 hints1642 checked1642)
    (checked 1648 hints1648 checked1648))))
    (join 1654 2 3
    (join 1654 1 1
    (checked 1654 hints1654 checked1654)
    (checked 1660 hints1660 checked1660))
    (join 1666 1 2
    (checked 1666 hints1666 checked1666)
    (join 1672 1 1
    (checked 1672 hints1672 checked1672)
    (checked 1678 hints1678 checked1678))))))

theorem group1444_40 : SectionOK 1444 40 :=
  (join 1444 20 20
    group1444_20
    group1564_20)

theorem group1684_20 : SectionOK 1684 20 :=
  (join 1684 10 10
    (join 1684 5 5
    (join 1684 2 3
    (join 1684 1 1
    (checked 1684 hints1684 checked1684)
    (checked 1690 hints1690 checked1690))
    (join 1696 1 2
    (single 1696 (fun _ => chain_sound chain1696))
    (join 1702 1 1
    (checked 1702 hints1702 checked1702)
    (checked 1708 hints1708 checked1708))))
    (join 1714 2 3
    (join 1714 1 1
    (checked 1714 hints1714 checked1714)
    (checked 1720 hints1720 checked1720))
    (join 1726 1 2
    (checked 1726 hints1726 checked1726)
    (join 1732 1 1
    (checked 1732 hints1732 checked1732)
    (checked 1738 hints1738 checked1738)))))
    (join 1744 5 5
    (join 1744 2 3
    (join 1744 1 1
    (checked 1744 hints1744 checked1744)
    (checked 1750 hints1750 checked1750))
    (join 1756 1 2
    (checked 1756 hints1756 checked1756)
    (join 1762 1 1
    (checked 1762 hints1762 checked1762)
    (checked 1768 hints1768 checked1768))))
    (join 1774 2 3
    (join 1774 1 1
    (checked 1774 hints1774 checked1774)
    (checked 1780 hints1780 checked1780))
    (join 1786 1 2
    (checked 1786 hints1786 checked1786)
    (join 1792 1 1
    (single 1792 (fun h => False.elim (h (by decide))))
    (checked 1798 hints1798 checked1798))))))

theorem group1804_20 : SectionOK 1804 20 :=
  (join 1804 10 10
    (join 1804 5 5
    (join 1804 2 3
    (join 1804 1 1
    (checked 1804 hints1804 checked1804)
    (checked 1810 hints1810 checked1810))
    (join 1816 1 2
    (checked 1816 hints1816 checked1816)
    (join 1822 1 1
    (checked 1822 hints1822 checked1822)
    (checked 1828 hints1828 checked1828))))
    (join 1834 2 3
    (join 1834 1 1
    (checked 1834 hints1834 checked1834)
    (checked 1840 hints1840 checked1840))
    (join 1846 1 2
    (checked 1846 hints1846 checked1846)
    (join 1852 1 1
    (checked 1852 hints1852 checked1852)
    (checked 1858 hints1858 checked1858)))))
    (join 1864 5 5
    (join 1864 2 3
    (join 1864 1 1
    (checked 1864 hints1864 checked1864)
    (checked 1870 hints1870 checked1870))
    (join 1876 1 2
    (checked 1876 hints1876 checked1876)
    (join 1882 1 1
    (checked 1882 hints1882 checked1882)
    (checked 1888 hints1888 checked1888))))
    (join 1894 2 3
    (join 1894 1 1
    (checked 1894 hints1894 checked1894)
    (checked 1900 hints1900 checked1900))
    (join 1906 1 2
    (checked 1906 hints1906 checked1906)
    (join 1912 1 1
    (checked 1912 hints1912 checked1912)
    (checked 1918 hints1918 checked1918))))))

theorem group1684_40 : SectionOK 1684 40 :=
  (join 1684 20 20
    group1684_20
    group1804_20)

theorem group1444_80 : SectionOK 1444 80 :=
  (join 1444 40 40
    group1444_40
    group1684_40)

theorem group964_160 : SectionOK 964 160 :=
  (join 964 80 80
    group964_80
    group1444_80)

theorem group4_320 : SectionOK 4 320 :=
  (join 4 160 160
    group4_160
    group964_160)

theorem group1924_20 : SectionOK 1924 20 :=
  (join 1924 10 10
    (join 1924 5 5
    (join 1924 2 3
    (join 1924 1 1
    (checked 1924 hints1924 checked1924)
    (checked 1930 hints1930 checked1930))
    (join 1936 1 2
    (checked 1936 hints1936 checked1936)
    (join 1942 1 1
    (checked 1942 hints1942 checked1942)
    (checked 1948 hints1948 checked1948))))
    (join 1954 2 3
    (join 1954 1 1
    (checked 1954 hints1954 checked1954)
    (checked 1960 hints1960 checked1960))
    (join 1966 1 2
    (checked 1966 hints1966 checked1966)
    (join 1972 1 1
    (checked 1972 hints1972 checked1972)
    (checked 1978 hints1978 checked1978)))))
    (join 1984 5 5
    (join 1984 2 3
    (join 1984 1 1
    (single 1984 (fun h => False.elim (h (by decide))))
    (checked 1990 hints1990 checked1990))
    (join 1996 1 2
    (checked 1996 hints1996 checked1996)
    (join 2002 1 1
    (checked 2002 hints2002 checked2002)
    (checked 2008 hints2008 checked2008))))
    (join 2014 2 3
    (join 2014 1 1
    (checked 2014 hints2014 checked2014)
    (checked 2020 hints2020 checked2020))
    (join 2026 1 2
    (checked 2026 hints2026 checked2026)
    (join 2032 1 1
    (checked 2032 hints2032 checked2032)
    (checked 2038 hints2038 checked2038))))))

theorem group2044_20 : SectionOK 2044 20 :=
  (join 2044 10 10
    (join 2044 5 5
    (join 2044 2 3
    (join 2044 1 1
    (checked 2044 hints2044 checked2044)
    (checked 2050 hints2050 checked2050))
    (join 2056 1 2
    (checked 2056 hints2056 checked2056)
    (join 2062 1 1
    (checked 2062 hints2062 checked2062)
    (checked 2068 hints2068 checked2068))))
    (join 2074 2 3
    (join 2074 1 1
    (checked 2074 hints2074 checked2074)
    (checked 2080 hints2080 checked2080))
    (join 2086 1 2
    (checked 2086 hints2086 checked2086)
    (join 2092 1 1
    (checked 2092 hints2092 checked2092)
    (checked 2098 hints2098 checked2098)))))
    (join 2104 5 5
    (join 2104 2 3
    (join 2104 1 1
    (checked 2104 hints2104 checked2104)
    (checked 2110 hints2110 checked2110))
    (join 2116 1 2
    (checked 2116 hints2116 checked2116)
    (join 2122 1 1
    (checked 2122 hints2122 checked2122)
    (checked 2128 hints2128 checked2128))))
    (join 2134 2 3
    (join 2134 1 1
    (checked 2134 hints2134 checked2134)
    (checked 2140 hints2140 checked2140))
    (join 2146 1 2
    (checked 2146 hints2146 checked2146)
    (join 2152 1 1
    (checked 2152 hints2152 checked2152)
    (checked 2158 hints2158 checked2158))))))

theorem group1924_40 : SectionOK 1924 40 :=
  (join 1924 20 20
    group1924_20
    group2044_20)

theorem group2164_20 : SectionOK 2164 20 :=
  (join 2164 10 10
    (join 2164 5 5
    (join 2164 2 3
    (join 2164 1 1
    (checked 2164 hints2164 checked2164)
    (checked 2170 hints2170 checked2170))
    (join 2176 1 2
    (single 2176 (fun h => False.elim (h (by decide))))
    (join 2182 1 1
    (checked 2182 hints2182 checked2182)
    (checked 2188 hints2188 checked2188))))
    (join 2194 2 3
    (join 2194 1 1
    (checked 2194 hints2194 checked2194)
    (checked 2200 hints2200 checked2200))
    (join 2206 1 2
    (checked 2206 hints2206 checked2206)
    (join 2212 1 1
    (checked 2212 hints2212 checked2212)
    (checked 2218 hints2218 checked2218)))))
    (join 2224 5 5
    (join 2224 2 3
    (join 2224 1 1
    (checked 2224 hints2224 checked2224)
    (checked 2230 hints2230 checked2230))
    (join 2236 1 2
    (checked 2236 hints2236 checked2236)
    (join 2242 1 1
    (checked 2242 hints2242 checked2242)
    (checked 2248 hints2248 checked2248))))
    (join 2254 2 3
    (join 2254 1 1
    (checked 2254 hints2254 checked2254)
    (checked 2260 hints2260 checked2260))
    (join 2266 1 2
    (checked 2266 hints2266 checked2266)
    (join 2272 1 1
    (checked 2272 hints2272 checked2272)
    (checked 2278 hints2278 checked2278))))))

theorem group2284_20 : SectionOK 2284 20 :=
  (join 2284 10 10
    (join 2284 5 5
    (join 2284 2 3
    (join 2284 1 1
    (checked 2284 hints2284 checked2284)
    (checked 2290 hints2290 checked2290))
    (join 2296 1 2
    (checked 2296 hints2296 checked2296)
    (join 2302 1 1
    (checked 2302 hints2302 checked2302)
    (checked 2308 hints2308 checked2308))))
    (join 2314 2 3
    (join 2314 1 1
    (checked 2314 hints2314 checked2314)
    (checked 2320 hints2320 checked2320))
    (join 2326 1 2
    (checked 2326 hints2326 checked2326)
    (join 2332 1 1
    (checked 2332 hints2332 checked2332)
    (checked 2338 hints2338 checked2338)))))
    (join 2344 5 5
    (join 2344 2 3
    (join 2344 1 1
    (checked 2344 hints2344 checked2344)
    (checked 2350 hints2350 checked2350))
    (join 2356 1 2
    (checked 2356 hints2356 checked2356)
    (join 2362 1 1
    (checked 2362 hints2362 checked2362)
    (single 2368 (fun h => False.elim (h (by decide)))))))
    (join 2374 2 3
    (join 2374 1 1
    (checked 2374 hints2374 checked2374)
    (checked 2380 hints2380 checked2380))
    (join 2386 1 2
    (checked 2386 hints2386 checked2386)
    (join 2392 1 1
    (checked 2392 hints2392 checked2392)
    (checked 2398 hints2398 checked2398))))))

theorem group2164_40 : SectionOK 2164 40 :=
  (join 2164 20 20
    group2164_20
    group2284_20)

theorem group1924_80 : SectionOK 1924 80 :=
  (join 1924 40 40
    group1924_40
    group2164_40)

theorem group2404_20 : SectionOK 2404 20 :=
  (join 2404 10 10
    (join 2404 5 5
    (join 2404 2 3
    (join 2404 1 1
    (checked 2404 hints2404 checked2404)
    (checked 2410 hints2410 checked2410))
    (join 2416 1 2
    (checked 2416 hints2416 checked2416)
    (join 2422 1 1
    (checked 2422 hints2422 checked2422)
    (checked 2428 hints2428 checked2428))))
    (join 2434 2 3
    (join 2434 1 1
    (checked 2434 hints2434 checked2434)
    (checked 2440 hints2440 checked2440))
    (join 2446 1 2
    (checked 2446 hints2446 checked2446)
    (join 2452 1 1
    (checked 2452 hints2452 checked2452)
    (checked 2458 hints2458 checked2458)))))
    (join 2464 5 5
    (join 2464 2 3
    (join 2464 1 1
    (single 2464 (fun _ => chain_sound chain2464))
    (checked 2470 hints2470 checked2470))
    (join 2476 1 2
    (checked 2476 hints2476 checked2476)
    (join 2482 1 1
    (checked 2482 hints2482 checked2482)
    (checked 2488 hints2488 checked2488))))
    (join 2494 2 3
    (join 2494 1 1
    (checked 2494 hints2494 checked2494)
    (checked 2500 hints2500 checked2500))
    (join 2506 1 2
    (checked 2506 hints2506 checked2506)
    (join 2512 1 1
    (checked 2512 hints2512 checked2512)
    (checked 2518 hints2518 checked2518))))))

theorem group2524_20 : SectionOK 2524 20 :=
  (join 2524 10 10
    (join 2524 5 5
    (join 2524 2 3
    (join 2524 1 1
    (checked 2524 hints2524 checked2524)
    (checked 2530 hints2530 checked2530))
    (join 2536 1 2
    (checked 2536 hints2536 checked2536)
    (join 2542 1 1
    (checked 2542 hints2542 checked2542)
    (checked 2548 hints2548 checked2548))))
    (join 2554 2 3
    (join 2554 1 1
    (checked 2554 hints2554 checked2554)
    (single 2560 (fun h => False.elim (h (by decide)))))
    (join 2566 1 2
    (checked 2566 hints2566 checked2566)
    (join 2572 1 1
    (checked 2572 hints2572 checked2572)
    (checked 2578 hints2578 checked2578)))))
    (join 2584 5 5
    (join 2584 2 3
    (join 2584 1 1
    (checked 2584 hints2584 checked2584)
    (checked 2590 hints2590 checked2590))
    (join 2596 1 2
    (checked 2596 hints2596 checked2596)
    (join 2602 1 1
    (checked 2602 hints2602 checked2602)
    (checked 2608 hints2608 checked2608))))
    (join 2614 2 3
    (join 2614 1 1
    (checked 2614 hints2614 checked2614)
    (checked 2620 hints2620 checked2620))
    (join 2626 1 2
    (checked 2626 hints2626 checked2626)
    (join 2632 1 1
    (checked 2632 hints2632 checked2632)
    (checked 2638 hints2638 checked2638))))))

theorem group2404_40 : SectionOK 2404 40 :=
  (join 2404 20 20
    group2404_20
    group2524_20)

theorem group2644_20 : SectionOK 2644 20 :=
  (join 2644 10 10
    (join 2644 5 5
    (join 2644 2 3
    (join 2644 1 1
    (checked 2644 hints2644 checked2644)
    (checked 2650 hints2650 checked2650))
    (join 2656 1 2
    (checked 2656 hints2656 checked2656)
    (join 2662 1 1
    (checked 2662 hints2662 checked2662)
    (checked 2668 hints2668 checked2668))))
    (join 2674 2 3
    (join 2674 1 1
    (checked 2674 hints2674 checked2674)
    (checked 2680 hints2680 checked2680))
    (join 2686 1 2
    (checked 2686 hints2686 checked2686)
    (join 2692 1 1
    (checked 2692 hints2692 checked2692)
    (checked 2698 hints2698 checked2698)))))
    (join 2704 5 5
    (join 2704 2 3
    (join 2704 1 1
    (checked 2704 hints2704 checked2704)
    (checked 2710 hints2710 checked2710))
    (join 2716 1 2
    (checked 2716 hints2716 checked2716)
    (join 2722 1 1
    (checked 2722 hints2722 checked2722)
    (checked 2728 hints2728 checked2728))))
    (join 2734 2 3
    (join 2734 1 1
    (checked 2734 hints2734 checked2734)
    (checked 2740 hints2740 checked2740))
    (join 2746 1 2
    (checked 2746 hints2746 checked2746)
    (join 2752 1 1
    (single 2752 (fun h => False.elim (h (by decide))))
    (checked 2758 hints2758 checked2758))))))

theorem group2764_20 : SectionOK 2764 20 :=
  (join 2764 10 10
    (join 2764 5 5
    (join 2764 2 3
    (join 2764 1 1
    (checked 2764 hints2764 checked2764)
    (checked 2770 hints2770 checked2770))
    (join 2776 1 2
    (checked 2776 hints2776 checked2776)
    (join 2782 1 1
    (checked 2782 hints2782 checked2782)
    (checked 2788 hints2788 checked2788))))
    (join 2794 2 3
    (join 2794 1 1
    (checked 2794 hints2794 checked2794)
    (checked 2800 hints2800 checked2800))
    (join 2806 1 2
    (checked 2806 hints2806 checked2806)
    (join 2812 1 1
    (checked 2812 hints2812 checked2812)
    (checked 2818 hints2818 checked2818)))))
    (join 2824 5 5
    (join 2824 2 3
    (join 2824 1 1
    (checked 2824 hints2824 checked2824)
    (checked 2830 hints2830 checked2830))
    (join 2836 1 2
    (checked 2836 hints2836 checked2836)
    (join 2842 1 1
    (checked 2842 hints2842 checked2842)
    (checked 2848 hints2848 checked2848))))
    (join 2854 2 3
    (join 2854 1 1
    (checked 2854 hints2854 checked2854)
    (checked 2860 hints2860 checked2860))
    (join 2866 1 2
    (checked 2866 hints2866 checked2866)
    (join 2872 1 1
    (checked 2872 hints2872 checked2872)
    (checked 2878 hints2878 checked2878))))))

theorem group2644_40 : SectionOK 2644 40 :=
  (join 2644 20 20
    group2644_20
    group2764_20)

theorem group2404_80 : SectionOK 2404 80 :=
  (join 2404 40 40
    group2404_40
    group2644_40)

theorem group1924_160 : SectionOK 1924 160 :=
  (join 1924 80 80
    group1924_80
    group2404_80)

theorem group2884_20 : SectionOK 2884 20 :=
  (join 2884 10 10
    (join 2884 5 5
    (join 2884 2 3
    (join 2884 1 1
    (checked 2884 hints2884 checked2884)
    (checked 2890 hints2890 checked2890))
    (join 2896 1 2
    (checked 2896 hints2896 checked2896)
    (join 2902 1 1
    (checked 2902 hints2902 checked2902)
    (checked 2908 hints2908 checked2908))))
    (join 2914 2 3
    (join 2914 1 1
    (checked 2914 hints2914 checked2914)
    (checked 2920 hints2920 checked2920))
    (join 2926 1 2
    (checked 2926 hints2926 checked2926)
    (join 2932 1 1
    (checked 2932 hints2932 checked2932)
    (checked 2938 hints2938 checked2938)))))
    (join 2944 5 5
    (join 2944 2 3
    (join 2944 1 1
    (single 2944 (fun h => False.elim (h (by decide))))
    (checked 2950 hints2950 checked2950))
    (join 2956 1 2
    (checked 2956 hints2956 checked2956)
    (join 2962 1 1
    (checked 2962 hints2962 checked2962)
    (checked 2968 hints2968 checked2968))))
    (join 2974 2 3
    (join 2974 1 1
    (checked 2974 hints2974 checked2974)
    (checked 2980 hints2980 checked2980))
    (join 2986 1 2
    (checked 2986 hints2986 checked2986)
    (join 2992 1 1
    (checked 2992 hints2992 checked2992)
    (checked 2998 hints2998 checked2998))))))

theorem group3004_20 : SectionOK 3004 20 :=
  (join 3004 10 10
    (join 3004 5 5
    (join 3004 2 3
    (join 3004 1 1
    (checked 3004 hints3004 checked3004)
    (checked 3010 hints3010 checked3010))
    (join 3016 1 2
    (checked 3016 hints3016 checked3016)
    (join 3022 1 1
    (checked 3022 hints3022 checked3022)
    (checked 3028 hints3028 checked3028))))
    (join 3034 2 3
    (join 3034 1 1
    (checked 3034 hints3034 checked3034)
    (checked 3040 hints3040 checked3040))
    (join 3046 1 2
    (checked 3046 hints3046 checked3046)
    (join 3052 1 1
    (checked 3052 hints3052 checked3052)
    (checked 3058 hints3058 checked3058)))))
    (join 3064 5 5
    (join 3064 2 3
    (join 3064 1 1
    (checked 3064 hints3064 checked3064)
    (checked 3070 hints3070 checked3070))
    (join 3076 1 2
    (checked 3076 hints3076 checked3076)
    (join 3082 1 1
    (checked 3082 hints3082 checked3082)
    (checked 3088 hints3088 checked3088))))
    (join 3094 2 3
    (join 3094 1 1
    (checked 3094 hints3094 checked3094)
    (checked 3100 hints3100 checked3100))
    (join 3106 1 2
    (checked 3106 hints3106 checked3106)
    (join 3112 1 1
    (checked 3112 hints3112 checked3112)
    (checked 3118 hints3118 checked3118))))))

theorem group2884_40 : SectionOK 2884 40 :=
  (join 2884 20 20
    group2884_20
    group3004_20)

theorem group3124_20 : SectionOK 3124 20 :=
  (join 3124 10 10
    (join 3124 5 5
    (join 3124 2 3
    (join 3124 1 1
    (checked 3124 hints3124 checked3124)
    (checked 3130 hints3130 checked3130))
    (join 3136 1 2
    (single 3136 (fun h => False.elim (h (by decide))))
    (join 3142 1 1
    (checked 3142 hints3142 checked3142)
    (checked 3148 hints3148 checked3148))))
    (join 3154 2 3
    (join 3154 1 1
    (checked 3154 hints3154 checked3154)
    (checked 3160 hints3160 checked3160))
    (join 3166 1 2
    (checked 3166 hints3166 checked3166)
    (join 3172 1 1
    (checked 3172 hints3172 checked3172)
    (checked 3178 hints3178 checked3178)))))
    (join 3184 5 5
    (join 3184 2 3
    (join 3184 1 1
    (checked 3184 hints3184 checked3184)
    (checked 3190 hints3190 checked3190))
    (join 3196 1 2
    (checked 3196 hints3196 checked3196)
    (join 3202 1 1
    (checked 3202 hints3202 checked3202)
    (checked 3208 hints3208 checked3208))))
    (join 3214 2 3
    (join 3214 1 1
    (checked 3214 hints3214 checked3214)
    (checked 3220 hints3220 checked3220))
    (join 3226 1 2
    (checked 3226 hints3226 checked3226)
    (join 3232 1 1
    (checked 3232 hints3232 checked3232)
    (checked 3238 hints3238 checked3238))))))

theorem group3244_20 : SectionOK 3244 20 :=
  (join 3244 10 10
    (join 3244 5 5
    (join 3244 2 3
    (join 3244 1 1
    (checked 3244 hints3244 checked3244)
    (checked 3250 hints3250 checked3250))
    (join 3256 1 2
    (checked 3256 hints3256 checked3256)
    (join 3262 1 1
    (checked 3262 hints3262 checked3262)
    (checked 3268 hints3268 checked3268))))
    (join 3274 2 3
    (join 3274 1 1
    (checked 3274 hints3274 checked3274)
    (checked 3280 hints3280 checked3280))
    (join 3286 1 2
    (checked 3286 hints3286 checked3286)
    (join 3292 1 1
    (checked 3292 hints3292 checked3292)
    (checked 3298 hints3298 checked3298)))))
    (join 3304 5 5
    (join 3304 2 3
    (join 3304 1 1
    (checked 3304 hints3304 checked3304)
    (checked 3310 hints3310 checked3310))
    (join 3316 1 2
    (checked 3316 hints3316 checked3316)
    (join 3322 1 1
    (checked 3322 hints3322 checked3322)
    (single 3328 (fun h => False.elim (h (by decide)))))))
    (join 3334 2 3
    (join 3334 1 1
    (checked 3334 hints3334 checked3334)
    (checked 3340 hints3340 checked3340))
    (join 3346 1 2
    (checked 3346 hints3346 checked3346)
    (join 3352 1 1
    (checked 3352 hints3352 checked3352)
    (checked 3358 hints3358 checked3358))))))

theorem group3124_40 : SectionOK 3124 40 :=
  (join 3124 20 20
    group3124_20
    group3244_20)

theorem group2884_80 : SectionOK 2884 80 :=
  (join 2884 40 40
    group2884_40
    group3124_40)

theorem group3364_20 : SectionOK 3364 20 :=
  (join 3364 10 10
    (join 3364 5 5
    (join 3364 2 3
    (join 3364 1 1
    (checked 3364 hints3364 checked3364)
    (checked 3370 hints3370 checked3370))
    (join 3376 1 2
    (checked 3376 hints3376 checked3376)
    (join 3382 1 1
    (checked 3382 hints3382 checked3382)
    (checked 3388 hints3388 checked3388))))
    (join 3394 2 3
    (join 3394 1 1
    (checked 3394 hints3394 checked3394)
    (checked 3400 hints3400 checked3400))
    (join 3406 1 2
    (checked 3406 hints3406 checked3406)
    (join 3412 1 1
    (checked 3412 hints3412 checked3412)
    (checked 3418 hints3418 checked3418)))))
    (join 3424 5 5
    (join 3424 2 3
    (join 3424 1 1
    (checked 3424 hints3424 checked3424)
    (checked 3430 hints3430 checked3430))
    (join 3436 1 2
    (checked 3436 hints3436 checked3436)
    (join 3442 1 1
    (checked 3442 hints3442 checked3442)
    (checked 3448 hints3448 checked3448))))
    (join 3454 2 3
    (join 3454 1 1
    (checked 3454 hints3454 checked3454)
    (checked 3460 hints3460 checked3460))
    (join 3466 1 2
    (checked 3466 hints3466 checked3466)
    (join 3472 1 1
    (checked 3472 hints3472 checked3472)
    (checked 3478 hints3478 checked3478))))))

theorem group3484_20 : SectionOK 3484 20 :=
  (join 3484 10 10
    (join 3484 5 5
    (join 3484 2 3
    (join 3484 1 1
    (checked 3484 hints3484 checked3484)
    (checked 3490 hints3490 checked3490))
    (join 3496 1 2
    (checked 3496 hints3496 checked3496)
    (join 3502 1 1
    (checked 3502 hints3502 checked3502)
    (checked 3508 hints3508 checked3508))))
    (join 3514 2 3
    (join 3514 1 1
    (checked 3514 hints3514 checked3514)
    (single 3520 (fun h => False.elim (h (by decide)))))
    (join 3526 1 2
    (checked 3526 hints3526 checked3526)
    (join 3532 1 1
    (checked 3532 hints3532 checked3532)
    (checked 3538 hints3538 checked3538)))))
    (join 3544 5 5
    (join 3544 2 3
    (join 3544 1 1
    (checked 3544 hints3544 checked3544)
    (checked 3550 hints3550 checked3550))
    (join 3556 1 2
    (checked 3556 hints3556 checked3556)
    (join 3562 1 1
    (checked 3562 hints3562 checked3562)
    (checked 3568 hints3568 checked3568))))
    (join 3574 2 3
    (join 3574 1 1
    (checked 3574 hints3574 checked3574)
    (checked 3580 hints3580 checked3580))
    (join 3586 1 2
    (checked 3586 hints3586 checked3586)
    (join 3592 1 1
    (checked 3592 hints3592 checked3592)
    (checked 3598 hints3598 checked3598))))))

theorem group3364_40 : SectionOK 3364 40 :=
  (join 3364 20 20
    group3364_20
    group3484_20)

theorem group3604_20 : SectionOK 3604 20 :=
  (join 3604 10 10
    (join 3604 5 5
    (join 3604 2 3
    (join 3604 1 1
    (checked 3604 hints3604 checked3604)
    (checked 3610 hints3610 checked3610))
    (join 3616 1 2
    (single 3616 (fun _ => chain_sound chain3616))
    (join 3622 1 1
    (checked 3622 hints3622 checked3622)
    (checked 3628 hints3628 checked3628))))
    (join 3634 2 3
    (join 3634 1 1
    (checked 3634 hints3634 checked3634)
    (checked 3640 hints3640 checked3640))
    (join 3646 1 2
    (checked 3646 hints3646 checked3646)
    (join 3652 1 1
    (checked 3652 hints3652 checked3652)
    (checked 3658 hints3658 checked3658)))))
    (join 3664 5 5
    (join 3664 2 3
    (join 3664 1 1
    (checked 3664 hints3664 checked3664)
    (checked 3670 hints3670 checked3670))
    (join 3676 1 2
    (checked 3676 hints3676 checked3676)
    (join 3682 1 1
    (checked 3682 hints3682 checked3682)
    (checked 3688 hints3688 checked3688))))
    (join 3694 2 3
    (join 3694 1 1
    (checked 3694 hints3694 checked3694)
    (checked 3700 hints3700 checked3700))
    (join 3706 1 2
    (checked 3706 hints3706 checked3706)
    (join 3712 1 1
    (single 3712 (fun h => False.elim (h (by decide))))
    (checked 3718 hints3718 checked3718))))))

theorem group3724_20 : SectionOK 3724 20 :=
  (join 3724 10 10
    (join 3724 5 5
    (join 3724 2 3
    (join 3724 1 1
    (checked 3724 hints3724 checked3724)
    (checked 3730 hints3730 checked3730))
    (join 3736 1 2
    (checked 3736 hints3736 checked3736)
    (join 3742 1 1
    (checked 3742 hints3742 checked3742)
    (checked 3748 hints3748 checked3748))))
    (join 3754 2 3
    (join 3754 1 1
    (checked 3754 hints3754 checked3754)
    (checked 3760 hints3760 checked3760))
    (join 3766 1 2
    (checked 3766 hints3766 checked3766)
    (join 3772 1 1
    (checked 3772 hints3772 checked3772)
    (checked 3778 hints3778 checked3778)))))
    (join 3784 5 5
    (join 3784 2 3
    (join 3784 1 1
    (checked 3784 hints3784 checked3784)
    (checked 3790 hints3790 checked3790))
    (join 3796 1 2
    (checked 3796 hints3796 checked3796)
    (join 3802 1 1
    (checked 3802 hints3802 checked3802)
    (checked 3808 hints3808 checked3808))))
    (join 3814 2 3
    (join 3814 1 1
    (checked 3814 hints3814 checked3814)
    (checked 3820 hints3820 checked3820))
    (join 3826 1 2
    (checked 3826 hints3826 checked3826)
    (join 3832 1 1
    (checked 3832 hints3832 checked3832)
    (checked 3838 hints3838 checked3838))))))

theorem group3604_40 : SectionOK 3604 40 :=
  (join 3604 20 20
    group3604_20
    group3724_20)

theorem group3364_80 : SectionOK 3364 80 :=
  (join 3364 40 40
    group3364_40
    group3604_40)

theorem group2884_160 : SectionOK 2884 160 :=
  (join 2884 80 80
    group2884_80
    group3364_80)

theorem group1924_320 : SectionOK 1924 320 :=
  (join 1924 160 160
    group1924_160
    group2884_160)

theorem group4_640 : SectionOK 4 640 :=
  (join 4 320 320
    group4_320
    group1924_320)

/-- Every relevant input, with no upper limit, has either a direct witness
or valid parameters for one of the 22 rotation tests. -/
theorem sieve (n : ℕ) (hn : 36000000 < n) (h6 : n % 6 = 4)
    (hd : ¬64 ∣ n) (he : ¬ Extra n) : Covered n := by
  let a := n % 3840
  have eq : 4 + 6 * (a / 6) = a := by unfold a; omega
  have hh := group4_640 (a / 6) (by unfold a; omega)
  rw [eq] at hh
  have ha : ¬64 ∣ a := by unfold a; omega
  have hc : Even.cutoff a ≤ n := Even.threshold n hn he
  have hs : start a ≤ n := by
    unfold start
    have hm : a = n % 3840 := rfl
    omega
  have ht : start a % 3840 = n % 3840 := by
    unfold start
    have hm : a = n % 3840 := rfl
    omega
  have res := hh ha ((n - start a) / 3840)
  rwa [show start a + 3840 * ((n - start a) / 3840) = n by omega] at res

end Sun273568.Strips
