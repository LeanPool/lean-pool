/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Cell

/-! # Order and height cells for the finite cycle comparison

The numbers are targets for the shape and short-support estimates.
They are rounded outward from the cells with support
cutoff 20. The names indicate the upper order and the height.
-/

public section

namespace LiebAll.Cycles.Bands

/-- Tableau support and moment bounds for order 144 and height 12 used in the finite cycle
comparison. -/
@[expose] def cell144h12 : Cell where
  lo := 144
  hi := 144
  height := 12
  A := 840277777778
  U := 165509259260
  G := 0
  Z := 753318903274
  early :=
    [(0,0), (166,7), (125,11), (200,11), (174,12), (719,15),
     (479,16), (213,17), (452,19), (197,20), (853,22), (453,23),
     (254,24), (159,25), (108,26), (791,28), (629,29), (538,30),
     (496,31)]

/-- Tableau support and moment bounds for order 145 and height 12 used in the finite cycle
comparison. -/
@[expose] def cell145h12 : Cell where
  lo := 145
  hi := 145
  height := 12
  A := 993103543746
  U := 170083234245
  G := 11972847
  Z := 753798442387
  early :=
    [(661,9), (163,7), (140,11), (196,11), (170,12), (718,15),
     (471,16), (209,17), (447,19), (195,20), (844,22), (444,23),
     (248,24), (154,25), (104,26), (754,28), (594,29), (504,30),
     (460,31)]

/-- Tableau support and moment bounds for order 146 and height 12 used in the finite cycle
comparison. -/
@[expose] def cell146h12 : Cell where
  lo := 146
  hi := 146
  height := 12
  A := 986301528807
  U := 173437793207
  G := 47563576
  Z := 754224337955
  early :=
    [(237,8), (161,7), (183,11), (194,11), (166,12), (721,15),
     (464,16), (204,17), (441,19), (192,20), (828,22), (431,23),
     (240,24), (148,25), (986,27), (711,28), (556,29), (466,30),
     (421,31)]

/-- Tableau support and moment bounds for order 147 and height 12 used in the finite cycle
comparison. -/
@[expose] def cell147h12 : Cell where
  lo := 147
  hi := 147
  height := 12
  A := 979591942251
  U := 175713822945
  G := 106291406
  Z := 754598003890
  early :=
    [(473,8), (159,7), (244,11), (193,11), (162,12), (725,15),
     (456,16), (198,17), (432,19), (187,20), (806,22), (416,23),
     (230,24), (140,25), (929,27), (664,28), (514,29), (427,30),
     (382,31)]

/-- Tableau support and moment bounds for orders 148 through 151 and height 12 used in the finite
cycle comparison. -/
@[expose] def cell151h12 : Cell where
  lo := 148
  hi := 151
  height := 12
  A := 1315436374320
  U := 196263321785
  G := 187687551
  Z := 755597192910
  early :=
    [(288,7), (157,7), (923,11), (233,11), (164,12), (101,14),
     (556,16), (224,17), (564,19), (247,20), (109,21), (560,23),
     (314,24), (192,25), (128,26), (909,28), (701,29), (581,30),
     (516,31)]

/-- Tableau support and moment bounds for orders 152 through 155 and height 12 used in the finite
cycle comparison. -/
@[expose] def cell155h12 : Cell where
  lo := 152
  hi := 155
  height := 12
  A := 1673202851604
  U := 223808532779
  G := 730994125
  Z := 755863375718
  early :=
    [(753,7), (148,7), (230,10), (290,11), (154,12), (134,14),
     (645,16), (233,17), (650,19), (276,20), (120,21), (594,23),
     (325,24), (193,25), (124,26), (852,28), (633,29), (504,30),
     (430,31)]

/-- Tableau support and moment bounds for orders 156 through 163 and height 12 used in the finite
cycle comparison. -/
@[expose] def cell163h12 : Cell where
  lo := 156
  hi := 163
  height := 12
  A := 1806250182973
  U := 258230452675
  G := 1602557707
  Z := 759158884790
  early :=
    [(191,6), (139,7), (655,10), (447,11), (160,12), (236,14),
     (943,16), (301,17), (982,19), (395,20), (172,21), (820,23),
     (437,24), (253,25), (157,26), (105,27), (754,29), (580,30),
     (477,31)]

/-- Tableau support and moment bounds for orders 164 through 171 and height 12 used in the finite
cycle comparison. -/
@[expose] def cell171h12 : Cell where
  lo := 164
  hi := 171
  height := 12
  A := 1762195252639
  U := 268849206350
  G := 4234412508
  Z := 762303439343
  early :=
    [(284,6), (123,7), (104,9), (504,11), (148,12), (269,14),
     (947,16), (277,17), (904,19), (334,20), (138,21), (613,23),
     (302,24), (163,25), (937,27), (583,28), (388,29), (276,30),
     (209,31)]

/-- Tableau support and moment bounds for orders 169 through 171 and height 13 used in the finite
cycle comparison. -/
@[expose] def cell171h13 : Cell where
  lo := 169
  hi := 171
  height := 13
  A := 988304219120
  U := 172531719162
  G := 0
  Z := 756486395334
  early :=
    [(150,8), (120,7), (958,12), (107,11), (884,13), (279,15),
     (178,16), (699,18), (108,19), (404,21), (140,22), (556,24),
     (246,25), (118,26), (622,28), (352,29), (214,30), (140,31),
     (975,33)]

/-- Tableau support and moment bounds for orders 172 through 179 and height 12 used in the finite
cycle comparison. -/
@[expose] def cell179h12 : Cell where
  lo := 172
  hi := 179
  height := 12
  A := 1680232570594
  U := 273054564672
  G := 7913436030
  Z := 765963306167
  early :=
    [(362,6), (109,7), (140,9), (520,11), (139,12), (277,14),
     (895,16), (244,17), (778,19), (267,20), (103,21), (430,23),
     (197,24), (987,26), (530,27), (306,28), (190,29), (125,30),
     (875,32)]

/-- Tableau support and moment bounds for orders 172 through 179 and height 13 used in the finite
cycle comparison. -/
@[expose] def cell179h13 : Cell where
  lo := 172
  hi := 179
  height := 13
  A := 1614525178344
  U := 214007053463
  G := 77404640
  Z := 757884085856
  early :=
    [(432,7), (116,7), (101,10), (156,11), (880,13), (520,15),
     (250,16), (840,18), (172,19), (636,21), (227,22), (910,24),
     (410,25), (198,26), (104,27), (580,29), (350,30), (226,31),
     (155,32)]

/-- Tableau support and moment bounds for orders 180 through 187 and height 12 used in the finite
cycle comparison. -/
@[expose] def cell187h12 : Cell where
  lo := 180
  hi := 187
  height := 12
  A := 1605555762587
  U := 272407407408
  G := 12499985493
  Z := 771069857872
  early :=
    [(410,6), (950,8), (160,9), (492,11), (126,12), (255,14),
     (774,16), (198,17), (607,19), (195,20), (700,22), (275,23),
     (117,24), (549,26), (275,27), (148,28), (852,30), (522,31),
     (341,32)]

/-- Tableau support and moment bounds for orders 180 through 187 and height 13 used in the finite
cycle comparison. -/
@[expose] def cell187h13 : Cell where
  lo := 180
  hi := 187
  height := 13
  A := 2173913353187
  U := 262546827190
  G := 994407503
  Z := 759956582862
  early :=
    [(134,6), (105,7), (338,10), (243,11), (822,13), (912,15),
     (339,16), (943,18), (238,19), (805,21), (282,22), (109,23),
     (462,25), (212,26), (105,27), (556,29), (316,30), (191,31),
     (123,32)]

/-- Tableau support and moment bounds for orders 188 through 195 and height 12 used in the finite
cycle comparison. -/
@[expose] def cell195h12 : Cell where
  lo := 188
  hi := 195
  height := 12
  A := 1890052618896
  U := 323784722223
  G := 17878246639
  Z := 775943749830
  early :=
    [(604,6), (831,8), (286,9), (604,11), (179,12), (370,14),
     (114,15), (278,17), (863,19), (262,20), (903,22), (337,23),
     (136,24), (595,26), (280,27), (141,28), (760,30), (436,31),
     (266,32)]

/-- Tableau support and moment bounds for orders 188 through 195 and height 13 used in the finite
cycle comparison. -/
@[expose] def cell195h13 : Cell where
  lo := 188
  hi := 195
  height := 13
  A := 2127659636788
  U := 285645252222
  G := 2840549865
  Z := 761662581937
  early :=
    [(224,6), (942,8), (630,10), (305,11), (794,13), (123,14),
     (389,16), (982,18), (265,19), (829,21), (280,22), (102,23),
     (410,25), (178,26), (827,28), (414,29), (221,30), (125,31),
     (753,33)]

/-- Tableau support and moment bounds for orders 196 through 203 and height 12 used in the finite
cycle comparison. -/
@[expose] def cell203h12 : Cell where
  lo := 196
  hi := 203
  height := 12
  A := 1841836734694
  U := 317500000000
  G := 23951247165
  Z := 781117680118
  early :=
    [(636,6), (724,8), (303,9), (541,11), (170,12), (326,14),
     (989,16), (226,17), (679,19), (193,20), (629,22), (219,23),
     (827,25), (341,26), (150,27), (709,29), (358,30), (192,31),
     (110,32)]

/-- Tableau support and moment bounds for orders 196 through 203 and height 13 used in the finite
cycle comparison. -/
@[expose] def cell203h13 : Cell where
  lo := 196
  hi := 203
  height := 13
  A := 2040816326531
  U := 300487611693
  G := 5502052892
  Z := 765405218922
  early :=
    [(307,6), (848,8), (950,10), (343,11), (795,13), (146,14),
     (414,16), (993,18), (270,19), (791,21), (254,22), (883,24),
     (333,25), (137,26), (599,28), (282,29), (142,30), (753,32),
     (426,33)]

/-- Tableau support and moment bounds for orders 196 through 203 and height 14 used in the finite
cycle comparison. -/
@[expose] def cell203h14 : Cell where
  lo := 196
  hi := 203
  height := 14
  A := 1273631998683
  U := 188817976656
  G := 0
  Z := 759284994566
  early :=
    [(121,7), (886,8), (226,11), (699,12), (483,13), (151,15),
     (811,17), (273,18), (353,20), (117,21), (343,23), (106,24),
     (383,26), (147,27), (620,29), (280,30), (135,31), (695,33),
     (381,34)]

/-- Tableau support and moment bounds for orders 204 through 211 and height 12 used in the finite
cycle comparison. -/
@[expose] def cell211h12 : Cell where
  lo := 204
  hi := 211
  height := 12
  A := 1769608055519
  U := 309352172242
  G := 30637233575
  Z := 787361452171
  early :=
    [(649,6), (629,8), (305,9), (468,11), (156,12), (272,14),
     (828,16), (174,17), (510,19), (134,20), (417,22), (136,23),
     (483,25), (187,26), (771,28), (342,29), (162,30), (815,32),
     (435,33)]

/-- Tableau support and moment bounds for orders 204 through 211 and height 13 used in the finite
cycle comparison. -/
@[expose] def cell211h13 : Cell where
  lo := 204
  hi := 211
  height := 13
  A := 2090047406699
  U := 325172390558
  G := 8882979704
  Z := 768674023089
  early :=
    [(415,6), (760,8), (146,9), (393,11), (907,13), (183,14),
     (489,16), (114,17), (308,19), (856,21), (264,22), (873,24),
     (313,25), (122,26), (503,28), (224,29), (106,30), (530,32),
     (282,33)]

/-- Tableau support and moment bounds for orders 204 through 211 and height 14 used in the finite
cycle comparison. -/
@[expose] def cell211h14 : Cell where
  lo := 204
  hi := 211
  height := 14
  A := 1913875676141
  U := 233260708430
  G := 400157662
  Z := 759937344636
  early :=
    [(623,7), (815,8), (110,10), (107,11), (438,13), (267,15),
     (105,16), (281,18), (482,20), (146,21), (416,23), (127,24),
     (448,26), (167,27), (674,29), (292,30), (135,31), (658,33),
     (343,34)]

/-- Tableau support and moment bounds for orders 212 through 219 and height 12 used in the finite
cycle comparison. -/
@[expose] def cell219h12 : Cell where
  lo := 212
  hi := 219
  height := 12
  A := 1702830370787
  U := 299172303311
  G := 37866855109
  Z := 793339717833
  early :=
    [(648,6), (544,8), (296,9), (393,11), (140,12), (217,14),
     (667,16), (127,17), (366,19), (883,21), (264,22), (796,24),
     (268,25), (971,27), (379,28), (159,29), (705,31), (334,32),
     (168,33)]

/-- Tableau support and moment bounds for orders 212 through 219 and height 13 used in the finite
cycle comparison. -/
@[expose] def cell219h13 : Cell where
  lo := 212
  hi := 219
  height := 13
  A := 2080188901709
  U := 332933007250
  G := 12901908060
  Z := 772410836539
  early :=
    [(477,6), (680,8), (178,9), (392,11), (949,13), (187,14),
     (490,16), (109,17), (290,19), (764,21), (225,22), (706,24),
     (239,25), (878,27), (344,28), (144,29), (642,31), (304,32),
     (153,33)]

/-- Tableau support and moment bounds for orders 212 through 219 and height 14 used in the finite
cycle comparison. -/
@[expose] def cell219h14 : Cell where
  lo := 212
  hi := 219
  height := 14
  A := 2272300631198
  U := 270991013532
  G := 1540234536
  Z := 762170224026
  early :=
    [(135,6), (747,8), (268,10), (155,11), (418,13), (439,15),
     (137,16), (313,18), (654,20), (181,21), (504,23), (153,24),
     (512,26), (184,27), (708,29), (292,30), (128,31), (596,33),
     (295,34)]

end LiebAll.Cycles.Bands
