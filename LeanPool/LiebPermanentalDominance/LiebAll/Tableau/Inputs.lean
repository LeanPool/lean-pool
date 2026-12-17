/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.MomentData

/-! # Rational shape inputs for orders 144 to 528 -/

public section

namespace Lieb.Tableau.Machine

/-- Rational tableau moment bounds used by signed-character check 0 for order 144. -/
@[expose] def input0 : Data :=
  ⟨144, 144, (11, 12), (143, 864),
    (0, 1), (0, 1)⟩

/-- Rational tableau moment bounds used by signed-character check 1 for order 145. -/
@[expose] def input1 : Data :=
  ⟨145, 145, (6000000, 6020797), (3576, 21025),
    (2400000, 174603113), (249996515209, 36124782000000)⟩

/-- Rational tableau moment bounds used by signed-character check 2 for order 146. -/
@[expose] def input2 : Data :=
  ⟨146, 146, (2400000, 2416609), (3697, 21316),
    (4600000, 176412457), (79999058881, 5799861600000)⟩

/-- Rational tableau moment bounds used by signed-character check 3 for order 147. -/
@[expose] def input3 : Data :=
  ⟨147, 147, (2400000, 2424871), (3797, 21609),
    (4400000, 118818679), (119999366641, 5819690400000)⟩

/-- Rational tableau moment bounds used by signed-character check 4 for orders 148 through 151. -/
@[expose] def input4 : Data :=
  ⟨148, 151, (2800000, 2441311), (4475, 22801),
    (34000000, 371103791), (711110849, 25953120000)⟩

/-- Rational tableau moment bounds used by signed-character check 5 for orders 152 through 155. -/
@[expose] def input5 : Data :=
  ⟨152, 155, (4000000, 3092329), (5377, 24025),
    (58000000, 385946869), (499999990849, 9246621000000)⟩

/-- Rational tableau moment bounds used by signed-character check 6 for orders 156 through 163. -/
@[expose] def input6 : Data :=
  ⟨156, 163, (1700000, 1264911), (251, 972),
    (33600000, 138736309), (479999004001, 5995197600000)⟩

/-- Rational tableau moment bounds used by signed-character check 7 for orders 164 through 171. -/
@[expose] def input7 : Data :=
  ⟨164, 171, (2125000, 1600781), (271, 1008),
    (28250000, 93171459), (312499809961, 2401171500000)⟩

/-- Rational tableau moment bounds used by signed-character check 8 for orders 169 through 171. -/
@[expose] def input8 : Data :=
  ⟨169, 171, (1625000, 1634587), (5045, 29241),
    (6250000, 279514377), (0, 1)⟩

/-- Rational tableau moment bounds used by signed-character check 9 for orders 172 through 179. -/
@[expose] def input9 : Data :=
  ⟨172, 179, (17000000, 13114877), (8267, 30276),
    (17500000, 49892849), (27999998725129, 157378524000000)⟩

/-- Rational tableau moment bounds used by signed-character check 10 for orders 172 through 179. -/
@[expose] def input10 : Data :=
  ⟨172, 179, (1062500, 836193), (6857, 32041),
    (18125000, 149678547), (2999998725129, 170493401000000)⟩

/-- Rational tableau moment bounds used by signed-character check 11 for orders 180 through 187. -/
@[expose] def input11 : Data :=
  ⟨180, 187, (17000000, 13416407), (1471, 5400),
    (488000000, 1278593239), (35999976789649, 160996884000000)⟩

/-- Rational tableau moment bounds used by signed-character check 12 for orders 180 through 187. -/
@[expose] def input12 : Data :=
  ⟨180, 187, (20000000, 13564659), (9181, 34969),
    (279000000, 1278593239), (10999976789649, 174413291000000)⟩

/-- Rational tableau moment bounds used by signed-character check 13 for orders 188 through 195. -/
@[expose] def input13 : Data :=
  ⟨188, 195, (9500000, 6910137), (373, 1152),
    (1075000, 2269189), (43999994493481, 164535708000000)⟩

/-- Rational tableau moment bounds used by signed-character check 14 for orders 188 through 195. -/
@[expose] def input14 : Data :=
  ⟨188, 195, (20000000, 13711309), (10640, 37249),
    (655000, 2269189), (18999994493481, 178247017000000)⟩

/-- Rational tableau moment bounds used by signed-character check 15 for orders 196 through 203. -/
@[expose] def input15 : Data :=
  ⟨196, 203, (19, 14), (127, 400),
    (718000000, 1446152309), (13, 42)⟩

/-- Rational tableau moment bounds used by signed-character check 16 for orders 196 through 203. -/
@[expose] def input16 : Data :=
  ⟨196, 203, (10, 7), (12140, 40401),
    (499000000, 1446152309), (27, 182)⟩

/-- Rational tableau moment bounds used by signed-character check 17 for orders 196 through 203. -/
@[expose] def input17 : Data :=
  ⟨196, 203, (8000000, 7088723), (7781, 41209),
    (99000000, 1446152309), (0, 1)⟩

/-- Rational tableau moment bounds used by signed-character check 18 for orders 204 through 211. -/
@[expose] def input18 : Data :=
  ⟨204, 211, (2375000, 1785357), (6437, 20808),
    (19200000, 37497733), (104166624161, 297559500000)⟩

/-- Rational tableau moment bounds used by signed-character check 19 for orders 204 through 211. -/
@[expose] def input19 : Data :=
  ⟨204, 211, (21000000, 14525839), (14477, 44521),
    (1254000000, 3064952029), (546874617449, 2901205125000)⟩

/-- Rational tableau moment bounds used by signed-character check 20 for orders 204 through 211. -/
@[expose] def input20 : Data :=
  ⟨204, 211, (78125, 56472), (10385, 44521),
    (486000000, 3064952029), (2551012601, 63762750000)⟩

/-- Rational tableau moment bounds used by signed-character check 21 for orders 212 through 219. -/
@[expose] def input21 : Data :=
  ⟨212, 219, (19000000, 14560219), (6723, 22472),
    (11500000, 22045407), (67999977327961, 174722628000000)⟩

/-- Rational tableau moment bounds used by signed-character check 22 for orders 212 through 219. -/
@[expose] def input22 : Data :=
  ⟨212, 219, (21000000, 14560219), (15247, 45796),
    (181250000, 405112989), (42999977327961, 189282847000000)⟩

/-- Rational tableau moment bounds used by signed-character check 23 for orders 212 through 219. -/
@[expose] def input23 : Data :=
  ⟨212, 219, (22000000, 14594519), (12997, 47961),
    (96250000, 405112989), (15999977327961, 203843066000000)⟩

/-- Rational tableau moment bounds used by signed-character check 24 for orders 220 through 229. -/
@[expose] def input24 : Data :=
  ⟨220, 229, (4750000, 3708099), (6949, 24200),
    (55000000, 104766403), (819, 2050)⟩

/-- Rational tableau moment bounds used by signed-character check 25 for order 229. -/
@[expose] def input25 : Data :=
  ⟨229, 229, (4200000, 3026549), (17162, 52441),
    (336000000, 693079721), (651, 2150)⟩

/-- Rational tableau moment bounds used by signed-character check 26 for orders 220 through 228. -/
@[expose] def input26 : Data :=
  ⟨220, 228, (1750000, 1236033), (16603, 49729),
    (34500000, 71723423), (19, 90)⟩

/-- Rational tableau moment bounds used by signed-character check 27 for orders 222 through 229. -/
@[expose] def input27 : Data :=
  ⟨222, 229, (1375000, 931229), (15482, 52441),
    (216000000, 693079721), (291, 2350)⟩

/-- Rational tableau moment bounds used by signed-character check 28 for orders 220 through 221. -/
@[expose] def input28 : Data :=
  ⟨220, 221, (5500000, 3708099), (13610, 48841),
    (10000000, 39111917), (99, 2450)⟩

/-- Rational tableau moment bounds used by signed-character check 29 for orders 225 through 229. -/
@[expose] def input29 : Data :=
  ⟨225, 229, (3600000, 3026549), (9494, 52441),
    (26400000, 693079721), (0, 1)⟩

/-- Rational tableau moment bounds used by signed-character check 30 for orders 237 through 240. -/
@[expose] def input30 : Data :=
  ⟨237, 240, (4750000, 3848701), (14531, 56169),
    (8000000, 15491933), (979, 1950)⟩

/-- Rational tableau moment bounds used by signed-character check 31 for orders 230 through 236. -/
@[expose] def input31 : Data :=
  ⟨230, 236, (76000, 60663), (14331, 52900),
    (3500000, 6692649), (819, 2050)⟩

/-- Rational tableau moment bounds used by signed-character check 32 for orders 230 through 242. -/
@[expose] def input32 : Data :=
  ⟨230, 242, (28000, 20221), (2219, 6728),
    (972000000, 1870662967), (651, 2150)⟩

/-- Rational tableau moment bounds used by signed-character check 33 for order 242. -/
@[expose] def input33 : Data :=
  ⟨242, 242, (1000000, 676363), (19265, 58564),
    (755000000, 1882318229), (19, 90)⟩

/-- Rational tableau moment bounds used by signed-character check 34 for orders 230 through 241. -/
@[expose] def input34 : Data :=
  ⟨230, 241, (11500000, 7648529), (9155, 27848),
    (740000000, 1870662967), (291, 2350)⟩

/-- Rational tableau moment bounds used by signed-character check 35 for orders 235 through 242. -/
@[expose] def input35 : Data :=
  ⟨235, 242, (22000000, 15491933), (13841, 58564),
    (301000000, 1882318229), (99, 2450)⟩

/-- Rational tableau moment bounds used by signed-character check 36 for orders 230 through 234. -/
@[expose] def input36 : Data :=
  ⟨230, 234, (3500000, 2538591), (11117, 54756),
    (77500000, 894877893), (0, 1)⟩

/-- Rational tableau moment bounds used by signed-character check 37 for orders 252 through 255. -/
@[expose] def input37 : Data :=
  ⟨252, 255, (21000000, 15874507), (3257, 10584),
    (144400000, 271468223), (819, 2050)⟩

/-- Rational tableau moment bounds used by signed-character check 38 for orders 243 through 251. -/
@[expose] def input38 : Data :=
  ⟨243, 251, (21000000, 15588457), (18773, 59049),
    (2106000, 3952847), (651, 2150)⟩

/-- Rational tableau moment bounds used by signed-character check 39 for orders 243 through 255. -/
@[expose] def input39 : Data :=
  ⟨243, 255, (1000000, 677759), (22076, 65025),
    (125600000, 271468223), (19, 90)⟩

/-- Rational tableau moment bounds used by signed-character check 40 for order 255. -/
@[expose] def input40 : Data :=
  ⟨255, 255, (2000000, 1228363), (19751, 65025),
    (76400000, 271468223), (291, 2350)⟩

/-- Rational tableau moment bounds used by signed-character check 41 for orders 243 through 254. -/
@[expose] def input41 : Data :=
  ⟨243, 254, (5200000, 3149603), (19427, 64516),
    (185000000, 674682293), (99, 2450)⟩

/-- Rational tableau moment bounds used by signed-character check 42 for orders 256 through 271. -/
@[expose] def input42 : Data :=
  ⟨256, 271, (21, 16), (4943, 16384),
    (118800000, 219367447), (819, 2050)⟩

/-- Rational tableau moment bounds used by signed-character check 43 for orders 266 through 271. -/
@[expose] def input43 : Data :=
  ⟨266, 271, (11500000, 8154753), (3435, 10108),
    (2260000000, 4461222867), (651, 2150)⟩

/-- Rational tableau moment bounds used by signed-character check 44 for orders 256 through 265. -/
@[expose] def input44 : Data :=
  ⟨256, 265, (23, 16), (175, 512),
    (21360000, 43138873), (19, 90)⟩

/-- Rational tableau moment bounds used by signed-character check 45 for orders 256 through 271. -/
@[expose] def input45 : Data :=
  ⟨256, 271, (13, 8), (25347, 73441),
    (578000000, 1487074289), (291, 2350)⟩

/-- Rational tableau moment bounds used by signed-character check 46 for orders 267 through 271. -/
@[expose] def input46 : Data :=
  ⟨267, 271, (11500000, 8170067), (60, 271),
    (188000000, 1487074289), (99, 2450)⟩

/-- Rational tableau moment bounds used by signed-character check 47 for orders 256 through 266. -/
@[expose] def input47 : Data :=
  ⟨256, 266, (5750000, 4062019), (14445, 70756),
    (93500000, 1084582149), (0, 1)⟩

/-- Rational tableau moment bounds used by signed-character check 48 for orders 278 through 286. -/
@[expose] def input48 : Data :=
  ⟨278, 286, (5250000, 4168333), (21023, 77284),
    (310750000, 579398287), (979, 1950)⟩

/-- Rational tableau moment bounds used by signed-character check 49 for orders 272 through 277. -/
@[expose] def input49 : Data :=
  ⟨272, 277, (3500000, 2748737), (5173, 18496),
    (207000000, 384183211), (819, 2050)⟩

/-- Rational tableau moment bounds used by signed-character check 50 for orders 272 through 288. -/
@[expose] def input50 : Data :=
  ⟨272, 288, (62500, 41833), (39, 100),
    (312500, 519507), (651, 2150)⟩

/-- Rational tableau moment bounds used by signed-character check 51 for orders 278 through 288. -/
@[expose] def input51 : Data :=
  ⟨278, 288, (500000, 320641), (5954, 16245),
    (3968750, 8485281), (19, 90)⟩

/-- Rational tableau moment bounds used by signed-character check 52 for orders 272 through 277. -/
@[expose] def input52 : Data :=
  ⟨272, 277, (13000000, 8246211), (26360, 74529),
    (481000000, 1152549633), (291, 2350)⟩

/-- Rational tableau moment bounds used by signed-character check 53 for orders 272 through 288. -/
@[expose] def input53 : Data :=
  ⟨272, 288, (2000000, 1197361), (3115, 10368),
    (2937500, 10909647), (99, 2450)⟩

/-- Rational tableau moment bounds used by signed-character check 54 for order 323. -/
@[expose] def input54 : Data :=
  ⟨323, 323, (125000, 89861), (36161, 104329),
    (18490000, 29025103), (979, 1950)⟩

/-- Rational tableau moment bounds used by signed-character check 55 for orders 292 through 322. -/
@[expose] def input55 : Data :=
  ⟨292, 322, (25000000, 17088007), (16297, 42632),
    (225000000, 351083663), (819, 2050)⟩

/-- Rational tableau moment bounds used by signed-character check 56 for orders 289 through 323. -/
@[expose] def input56 : Data :=
  ⟨289, 323, (27000000, 17464249), (19761, 49928),
    (506000000, 827348017), (651, 2150)⟩

/-- Rational tableau moment bounds used by signed-character check 57 for orders 289 through 323. -/
@[expose] def input57 : Data :=
  ⟨289, 323, (4000000, 2543499), (36415, 91809),
    (12100000, 22085087), (19, 90)⟩

/-- Rational tableau moment bounds used by signed-character check 58 for orders 290 through 316. -/
@[expose] def input58 : Data :=
  ⟨290, 316, (14000000, 8514693), (17745, 49928),
    (21250000, 50154809), (291, 2350)⟩

/-- Rational tableau moment bounds used by signed-character check 59 for orders 289 through 323. -/
@[expose] def input59 : Data :=
  ⟨289, 323, (32000000, 17888543), (1969, 6137),
    (1356, 4913), (99, 2450)⟩

/-- Rational tableau moment bounds used by signed-character check 60 for orders 289 through 300. -/
@[expose] def input60 : Data :=
  ⟨289, 300, (24000000, 17233687), (3629, 18000),
    (1075000, 12990381), (0, 1)⟩

/-- Rational tableau moment bounds used by signed-character check 61 for orders 358 through 360. -/
@[expose] def input61 : Data :=
  ⟨358, 360, (25000000, 18920887), (38935, 128164),
    (2127000000, 3386838773), (1131, 1850)⟩

/-- Rational tableau moment bounds used by signed-character check 62 for orders 324 through 357. -/
@[expose] def input62 : Data :=
  ⟨324, 357, (25, 18), (6047, 17496),
    (47850000, 74254157), (979, 1950)⟩

/-- Rational tableau moment bounds used by signed-character check 63 for orders 335 through 360. -/
@[expose] def input63 : Data :=
  ⟨335, 360, (5400000, 3660601), (29, 76),
    (286000000, 445914151), (819, 2050)⟩

/-- Rational tableau moment bounds used by signed-character check 64 for orders 324 through 360. -/
@[expose] def input64 : Data :=
  ⟨324, 360, (906250, 582123), (50129, 125316),
    (932500000, 1526018111), (651, 2150)⟩

/-- Rational tableau moment bounds used by signed-character check 65 for orders 324 through 360. -/
@[expose] def input65 : Data :=
  ⟨324, 360, (32000000, 18894443), (4609, 11560),
    (70200000, 128719439), (19, 90)⟩

/-- Rational tableau moment bounds used by signed-character check 66 for orders 328 through 356. -/
@[expose] def input66 : Data :=
  ⟨328, 356, (3200000, 1811077), (49168, 124609),
    (378500000, 839624309), (291, 2350)⟩

/-- Rational tableau moment bounds used by signed-character check 67 for orders 324 through 360. -/
@[expose] def input67 : Data :=
  ⟨324, 360, (34000000, 18894443), (34847, 106929),
    (582000000, 1971062369), (99, 2450)⟩

/-- Rational tableau moment bounds used by signed-character check 68 for orders 324 through 337. -/
@[expose] def input68 : Data :=
  ⟨324, 337, (26000000, 18248287), (23232, 113569),
    (544000000, 6186497383), (0, 1)⟩

/-- Rational tableau moment bounds used by signed-character check 69 for orders 361 through 364. -/
@[expose] def input69 : Data :=
  ⟨361, 364, (25, 19), (39129, 130321),
    (93750, 149053), (1131, 1850)⟩

/-- Rational tableau moment bounds used by signed-character check 70 for orders 370 through 400. -/
@[expose] def input70 : Data :=
  ⟨370, 400, (3375000, 2404423), (48481, 136900),
    (1612000000, 2478941067), (979, 1950)⟩

/-- Rational tableau moment bounds used by signed-character check 71 for orders 361 through 400. -/
@[expose] def input71 : Data :=
  ⟨361, 400, (15500000, 9861541), (65982, 151321),
    (351, 500), (819, 2050)⟩

/-- Rational tableau moment bounds used by signed-character check 72 for orders 361 through 400. -/
@[expose] def input72 : Data :=
  ⟨361, 400, (32000000, 19773719), (16949, 40000),
    (57250000, 92594543), (651, 2150)⟩

/-- Rational tableau moment bounds used by signed-character check 73 for orders 361 through 400. -/
@[expose] def input73 : Data :=
  ⟨361, 400, (9, 5), (17309, 40000),
    (435400000, 770188263), (19, 90)⟩

/-- Rational tableau moment bounds used by signed-character check 74 for orders 367 through 400. -/
@[expose] def input74 : Data :=
  ⟨367, 400, (18000000, 9962429), (17309, 40000),
    (969, 2000), (291, 2350)⟩

/-- Rational tableau moment bounds used by signed-character check 75 for orders 361 through 400. -/
@[expose] def input75 : Data :=
  ⟨361, 400, (9000000, 4974937), (43459, 133956),
    (170500000, 583499343), (99, 2450)⟩

/-- Rational tableau moment bounds used by signed-character check 76 for orders 361 through 400. -/
@[expose] def input76 : Data :=
  ⟨361, 400, (3375000, 2404423), (9497, 46875),
    (1228000, 14523687), (0, 1)⟩

/-- Rational tableau moment bounds used by signed-character check 77 for orders 411 through 420. -/
@[expose] def input77 : Data :=
  ⟨411, 420, (13500000, 10136567), (52201, 168921),
    (883000000, 1388709679), (1131, 1850)⟩

/-- Rational tableau moment bounds used by signed-character check 78 for orders 401 through 440. -/
@[expose] def input78 : Data :=
  ⟨401, 440, (7750000, 5129571), (73690, 177241),
    (407000000, 561184443), (979, 1950)⟩

/-- Rational tableau moment bounds used by signed-character check 79 for orders 401 through 440. -/
@[expose] def input79 : Data :=
  ⟨401, 440, (1000000, 628377), (81331, 184900),
    (95000000, 132574507), (819, 2050)⟩

/-- Rational tableau moment bounds used by signed-character check 80 for orders 401 through 440. -/
@[expose] def input80 : Data :=
  ⟨401, 440, (18000000, 10476163), (89767, 192721),
    (1186400000, 1777116627), (651, 2150)⟩

/-- Rational tableau moment bounds used by signed-character check 81 for orders 401 through 438. -/
@[expose] def input81 : Data :=
  ⟨401, 438, (4500000, 2503123), (89623, 191844),
    (931000000, 1527776777), (19, 90)⟩

/-- Rational tableau moment bounds used by signed-character check 82 for orders 409 through 440. -/
@[expose] def input82 : Data :=
  ⟨409, 440, (38000000, 20346989), (16303, 38720),
    (6640625, 14421121), (291, 2350)⟩

/-- Rational tableau moment bounds used by signed-character check 83 for orders 401 through 440. -/
@[expose] def input83 : Data :=
  ⟨401, 440, (1187500, 653267), (13579, 41616),
    (303500000, 1030149459), (99, 2450)⟩

/-- Rational tableau moment bounds used by signed-character check 84 for orders 401 through 416. -/
@[expose] def input84 : Data :=
  ⟨401, 416, (3625000, 2531057), (8869, 43264),
    (11687500, 132574507), (0, 1)⟩

/-- Rational tableau moment bounds used by signed-character check 85 for orders 468 through 484. -/
@[expose] def input85 : Data :=
  ⟨468, 484, (31000000, 21633307), (40999, 109512),
    (23800000, 32863353), (1131, 1850)⟩

/-- Rational tableau moment bounds used by signed-character check 86 for orders 441 through 484. -/
@[expose] def input86 : Data :=
  ⟨441, 484, (2062500, 1363589), (2795, 6664),
    (10800000, 14816207), (979, 1950)⟩

/-- Rational tableau moment bounds used by signed-character check 87 for orders 441 through 484. -/
@[expose] def input87 : Data :=
  ⟨441, 484, (6000000, 3659083), (107697, 232324),
    (148680000, 207047693), (819, 2050)⟩

/-- Rational tableau moment bounds used by signed-character check 88 for orders 441 through 481. -/
@[expose] def input88 : Data :=
  ⟨441, 481, (12, 7), (98572, 208849),
    (113500000, 164830523), (651, 2150)⟩

/-- Rational tableau moment bounds used by signed-character check 89 for orders 446 through 484. -/
@[expose] def input89 : Data :=
  ⟨446, 484, (4750000, 2639839), (8240, 17797),
    (1581, 2662), (19, 90)⟩

/-- Rational tableau moment bounds used by signed-character check 90 for orders 441 through 484. -/
@[expose] def input90 : Data :=
  ⟨441, 484, (10000000, 5320949), (3940, 9261),
    (890400000, 1877457047), (291, 2350)⟩

/-- Rational tableau moment bounds used by signed-character check 91 for orders 441 through 484. -/
@[expose] def input91 : Data :=
  ⟨441, 484, (21, 11), (34923, 102152),
    (732000000, 2402412883), (99, 2450)⟩

/-- Rational tableau moment bounds used by signed-character check 92 for orders 441 through 484. -/
@[expose] def input92 : Data :=
  ⟨441, 484, (250000, 176973), (43385, 210681),
    (177200000, 1966749363), (0, 1)⟩

/-- Rational tableau moment bounds used by signed-character check 93 for orders 485 through 528. -/
@[expose] def input93 : Data :=
  ⟨485, 528, (132000, 91913), (8743, 23232),
    (2203000, 3033129), (1131, 1850)⟩

/-- Rational tableau moment bounds used by signed-character check 94 for orders 485 through 527. -/
@[expose] def input94 : Data :=
  ⟨485, 527, (200000, 133471), (19198, 47045),
    (49400000, 67749537), (979, 1950)⟩

/-- Rational tableau moment bounds used by signed-character check 95 for orders 485 through 528. -/
@[expose] def input95 : Data :=
  ⟨485, 528, (2400000, 1468181), (65771, 137288),
    (1150000000, 1499363513), (819, 2050)⟩

/-- Rational tableau moment bounds used by signed-character check 96 for orders 489 through 528. -/
@[expose] def input96 : Data :=
  ⟨489, 528, (593750, 345521), (127820, 271441),
    (683000, 1011043), (651, 2150)⟩

/-- Rational tableau moment bounds used by signed-character check 97 for orders 485 through 528. -/
@[expose] def input97 : Data :=
  ⟨485, 528, (400000, 214021), (25721, 53045),
    (404000000, 673767021), (19, 90)⟩

/-- Rational tableau moment bounds used by signed-character check 98 for orders 485 through 528. -/
@[expose] def input98 : Data :=
  ⟨485, 528, (22000000, 11445523), (116935, 278784),
    (572000000, 1216264031), (291, 2350)⟩

/-- Rational tableau moment bounds used by signed-character check 99 for orders 485 through 528. -/
@[expose] def input99 : Data :=
  ⟨485, 528, (2800000, 1468181), (85737, 249001),
    (3442000000, 11146815193), (99, 2450)⟩

/-- Rational tableau moment bounds used by signed-character check 100 for orders 485 through 503. -/
@[expose] def input100 : Data :=
  ⟨485, 503, (6400000, 4449719), (51935, 253009),
    (986000000, 11281113483), (0, 1)⟩

end Lieb.Tableau.Machine
