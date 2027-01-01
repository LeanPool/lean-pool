/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves6
public import LeanPool.SunFourSquareCubic.A273568QuadLayers6

/-! # Quad Cut6r0x8a -/

@[expose] public section

namespace Sun273568.Quad.Prune6
open Sun273568.Quad Sun273568.Quad.Lite



/-- Balanced list of cuts `cutsR0X8T0Batch` for the quad cut6r0x8a case. -/
noncomputable def cutsR0X8T0Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              2719971, 3070371, 2015715, 740579, 737603, 901443, 907587, 721223, 2838954,
              967107, 910947, 741795, 971171, 976033, 524482, 398533, 5772485])
            (.leaf [
              536773, 167462, 396838, 398886, 4723874, 4327649, 3675362, 3675365, 821761,
              827905, 799235, 2361863, 401927, 467168, 464101, 1587429, 467456, 1509895]))
          (.branch
            (.leaf [
              464391, 1516039, 1519111, 462368, 1512997, 1511975, 464423, 1519143, 570755,
              536738, 1511585, 2495013, 2930848, 471552, 471584, 3482218, 5681666, 3449347])
            (.leaf [
              1585698, 1516869, 2827589, 1784133, 3647083, 3941995, 3948139, 3646987, 2565283,
              528742, 824933, 829029, 431718, 3772641, 757985, 773345, 4458977, 4590049])))
        (.branch
          (.branch
            (.leaf [
              625121, 756193, 4596193, 631265, 762337, 635361, 766433, 773601, 634343, 765415,
              773607, 2728449, 2731527, 4463119, 4561423, 4594191, 629263, 3971599])
            (.leaf [
              631311, 634383, 635407, 839183, 3772961, 758305, 3781153, 766497, 773665,
              2724391, 758311, 2731559, 765479, 773671, 2461231, 626223, 757295, 3545647]))
          (.branch
            (.leaf [
              629295, 760367, 634415, 765487, 635439, 766511, 773679, 3545648, 2726448,
              3781168, 2722305, 626849, 4071746, 839173, 627237, 634405, 635429, 3280421])
            (.leaf [
              2728458, 4557025, 3410145, 5509345, 4563169, 1249509, 2494693, 2625765, 399589,
              530661, 2298405, 3545637, 3545639, 958496, 2015392, 823457, 2003105, 2001121]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              2003169, 2010337, 2003173, 2004197, 2011365, 265504, 527648, 532768, 830977,
              1444065, 5640417, 5647585, 199175, 367111, 399879, 3023338, 1876458])
            (.leaf [
              4995368, 436551, 794985, 336234, 5580138, 431527, 464297, 467369, 5677482,
              1745322, 958890, 1750442, 964010, 972202, 333255, 431559, 436679, 5707209]))
          (.branch
            (.leaf [
              4630986, 464333, 472525, 337482, 5580363, 805160, 2899305, 333223, 436647,
              791977, 795049, 337323, 730539, 796075, 731563, 797099, 809387, 2603465])
            (.leaf [
              333261, 436685, 436807, 337485, 435789, 436813, 436814, 4658467, 4691235,
              4101411, 3651875, 4110627, 3063075, 2007369, 5645674, 403818, 955811, 955817])))
        (.branch
          (.branch
            (.leaf [
              958889, 336298, 401834, 337322, 402858, 5678506, 959914, 403882, 436650, 960938,
              438698, 962986, 5645739, 403883, 3063235, 3053001, 2009546, 964042])
            (.leaf [
              960973, 600648, 3581514, 436810, 1447337, 1450409, 802087, 267657, 502215,
              595401, 604617, 605641, 5710153, 506211, 2861416, 2894184, 2907496, 506217]))
          (.branch
            (.leaf [
              468330, 469354, 471402, 3615178, 469451, 506315, 1750602, 2364712, 2433352,
              2598217, 2598249, 2430408, 4696522, 2434373, 2561320, 2564392, 3609859, 3740931])
            (.leaf [
              3750147, 1216640, 951425, 961665, 4074657, 361761, 951585, 634145, 961825,
              970017, 951588, 4107556, 362789, 168320, 790912, 823680, 6034816, 3970432])))))
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              5038464, 132484, 5408132, 168324, 6063497, 1892640, 1789257, 1837408, 1870176,
              1968480, 3989856, 1991008, 1992032, 1836393, 1892713, 1789417, 1854953])
            (.leaf [
              1858025, 1789418, 1858029, 132224, 1213568, 2397508, 1213824, 6030720, 2393476,
              2397572, 300426, 791008, 1684065, 1978977, 3780201, 1986154, 1683745, 525700]))
          (.branch
            (.leaf [
              722313, 842121, 809388, 3278308, 4556260, 1410537, 1770985, 1781225, 722412,
              787948, 809452, 2327584, 2327808, 4594944, 5473537, 951553, 4070657, 957697])
            (.leaf [
              979201, 826752, 233864, 561544, 564616, 400800, 630177, 269736, 400808, 401832,
              231852, 133644, 264717, 395789, 625165, 401933, 631309, 635405])))
        (.branch
          (.branch
            (.leaf [
              3976453, 827720, 197888, 820480, 235776, 826624, 361729, 367873, 132356, 263428,
              361732, 558340, 266500, 364804, 561412, 368900, 565508, 568580])
            (.leaf [
              266756, 365060, 369156, 3969416, 837000, 561676, 636483, 561736, 561740, 561744,
              640592, 563717, 201224, 268808, 367112, 563720, 5811760, 5812784]))
          (.branch
            (.leaf [
              4082849, 3040581, 2737669, 1683616, 1685664, 1887392, 1673728, 1683968, 4261344,
              3540591, 3550831, 6173153, 4070561, 1688897, 1983809, 738628, 1279361, 558465])
            (.leaf [
              564609, 558468, 564641, 738724, 1787306, 564652, 788972, 399968, 4559460,
              889444, 896612, 3543663, 235680, 400544, 826528, 4562081, 564481, 935169]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              725252, 889092, 729348, 893188, 738564, 902404, 907524, 400645, 924933, 930053,
              940360, 561540, 826757, 565668, 564648, 565672, 5131329, 722048])
            (.leaf [
              929954, 799234, 806402, 5131586, 3934735, 6041103, 6042127, 132708, 132719,
              3550832, 4559012, 2791584, 2799776, 2938016, 2787648, 2938176, 2938181, 4559457]))
          (.branch
            (.leaf [
              3976816, 5507562, 4032707, 5146819, 4116993, 4098563, 2263558, 4098566, 3053062,
              2987203, 5034241, 504066, 496008, 834952, 2263555, 4101635, 6207041, 6214209])
            (.leaf [
              2528835, 1840707, 5150275, 1848899, 2024003, 2265680, 6001232, 3511888, 6002256,
              3053136, 3911248, 3071568, 3988865, 505283, 2864705, 6017601, 5168705, 2855500])))
        (.branch
          (.branch
            (.leaf [
              131664, 361040, 950864, 4698474, 4960618, 2590851, 2591203, 2768355, 3639780,
              854504, 6130152, 911848, 872940, 2591235, 5743107, 2768387, 3639812, 2591247])
            (.leaf [
              1804815, 854543, 2768399, 1818127, 867855, 1823247, 872975, 876047, 2492899,
              1444387, 3541551, 756271, 6009314, 168450, 267778, 2957827, 398882, 887343]))
          (.branch
            (.leaf [
              897583, 3312176, 4698468, 267785, 1552900, 2494987, 3650059, 762370, 1806859,
              3912235, 3905072, 264323, 499843, 671107, 497154, 264708, 500228, 671244])
            (.leaf [
              867852, 264483, 133608, 3805704, 166409, 264713, 4854152, 3985800, 1182222,
              365128, 667208, 1479246, 4592098, 2667618, 2667906, 2667042, 2937420, 4360784]))))))

/-- Ordered certificate data `cutsR0X8T0` for the quad cut6r0x8a case. -/
noncomputable def cutsR0X8T0 : List Nat := cutsR0X8T0Batch.toList
/-- Balanced list of cuts `cutsR0X8T1Batch` for the quad cut6r0x8a case. -/
noncomputable def cutsR0X8T1Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.leaf [
            2023520, 1081921, 886337, 2702401, 5130305, 1969249, 723267, 723427, 3869162,
            2829802, 4592133, 3976719, 4734114, 1588514, 4734245, 233797, 929258])
          (.leaf [
            1413642, 634382, 5647887, 1621156, 3640613, 2624805, 3542501, 1609189, 1618405,
            943594, 2929167, 693474, 1742146, 693575, 792002, 2528711, 431431, 3577290]))
        (.branch
          (.leaf [
            3577292, 796930, 1381698, 1747266, 1845570, 1856834, 1380677, 430405, 1904965,
            436549, 1911109, 865605, 1807810, 202179, 498115, 3052995, 708143, 876802])
          (.leaf [
            5543306, 1756482, 3675530, 435756, 632364, 636460, 2733676, 636529, 2636865,
            2636961, 5746850, 2661632, 5031168, 5127425, 6176002, 1588769, 540194, 4734501])))
      (.branch
        (.branch
          (.leaf [
            2600488, 561736, 568904, 640590, 966816, 531712, 5152064, 231752, 362824, 2465096,
            4103552, 4125057, 233864, 823688, 6167946, 4103562, 4125066, 967200])
          (.leaf [
            933409, 979489, 931362, 3682853, 4108837, 363048, 526888, 2633256, 920106,
            4098602, 2502186, 929322, 4107818, 930346, 4108842, 979498, 979500, 967232]))
        (.branch
          (.leaf [
            641602, 3785285, 4112965, 3674696, 2633288, 3740236, 5149260, 3740238, 2633297,
            3059281, 4112977, 2399553, 1975617, 2792833, 4103553, 3036545, 972161, 4887116])
          (.leaf [
            972364, 597248, 3808512, 674048, 3378433, 695616, 5166400, 2792832, 972160,
            695690, 972170, 594376, 4113952, 5850688, 2804288, 5163584, 3051073, 134728]))))
    (.branch
      (.branch
        (.branch
          (.leaf [
            593480, 594504, 601672, 5942858, 5166666, 3065425, 965793, 837888, 936194,
            4734213, 3022152, 5747237, 966181, 606792, 2724430, 2671185, 3644673])
          (.leaf [
            4070657, 2328896, 4075842, 3017027, 3640577, 4066561, 3022216, 3040648, 1608160,
            1514752, 2668800, 2930944, 2833665, 4086017, 1776968, 2829640, 3037512, 1786401]))
        (.branch
          (.leaf [
            2666024, 2829864, 4933160, 2829866, 3770894, 1642080, 1148264, 99944, 99947,
            969920, 624107, 624171, 2721327, 633392, 1246765, 956577, 5166401, 401733])
          (.leaf [
            958789, 4456805, 393573, 3768677, 401765, 2728293, 635237, 836966, 401770, 696682,
            700778, 2788737, 841099, 4689345, 900550, 2788929, 3277381, 4888138])))
      (.branch
        (.branch
          (.leaf [
            3053130, 688715, 3277413, 5636709, 4096613, 4592229, 5149285, 5157477, 2496106,
            3839594, 3053162, 2798186, 5166698, 393835, 688747, 819819, 701035, 832107])
          (.leaf [
            841323, 6084204, 4085356, 5138028, 2228850, 5407346, 2785906, 4096626, 3314290,
            4887154, 5149298, 3839602, 5150322, 3544389, 3052869, 2265669, 3053125, 2758218]))
        (.branch
          (.leaf [
            2806346, 5377612, 3840609, 5151329, 5407333, 2265701, 4593253, 3053157, 5031526,
            5129830, 1741420, 1872492, 1970796, 1984066, 4066892, 4067916, 1609294, 3550533])
          (.leaf [
            2458181, 2459973, 4589893, 5146949, 5737857, 5127553, 3985664, 363781, 1547649,
            822664, 920968, 559648, 405029, 5835328, 3983936, 822860, 3983950, 559697])))))

/-- Ordered certificate data `cutsR0X8T1` for the quad cut6r0x8a case. -/
noncomputable def cutsR0X8T1 : List Nat := cutsR0X8T1Batch.toList
/-- Balanced list of cuts `cutsR0X8T2Batch` for the quad cut6r0x8a case. -/
noncomputable def cutsR0X8T2Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              791110, 3955009, 368000, 3972480, 830848, 3972481, 2928076, 5025248, 1617388,
              2928108, 1885676, 3513888, 3513900, 2661932, 2666028, 6173761, 6173793, 2667618])
            (.leaf [
              3032162, 942401, 2530689, 570754, 3716483, 2530753, 3022273, 4076993, 4076994,
              4076995, 2530764, 2534860, 2668066, 3716643, 3513902, 2530862, 1990753, 6186241]))
          (.branch
            (.leaf [
              1842471, 1849673, 1849801, 1849802, 2930124, 1892833, 1851882, 3976448, 844033,
              835845, 4766148, 3512800, 1448421, 3512808, 2665966, 2666030, 5028292, 2934212])
            (.leaf [
              2934244, 3676485, 3709381, 2527680, 3976548, 1315331, 430606, 800035, 802147,
              806249, 2602435, 493003, 6030697, 2897257, 2897513, 636393, 800233, 4785769,
              1836649])))
        (.branch
          (.branch
            (.leaf [
              1854057, 1836651, 1855087, 463008, 1512896, 2670752, 2933920, 3981632, 3981637,
              1622560, 537764, 929313, 794176, 368193, 4428366, 5127329, 3709189, 3982597])
            (.leaf [
              3031365, 925089, 3510856, 3714632, 4562510, 3714641, 725312, 737600, 842048,
              530596, 3510862, 3072163, 5023044, 5647912, 4764200, 4103200, 2024480, 965793,
              3076257]))
          (.branch
            (.leaf [
              573701, 3031301, 3685925, 536104, 573992, 799842, 942178, 2901154, 3032226,
              3039394, 942243, 4067784, 4067786, 4087873, 834689, 2625864, 1884488, 499169])
            (.leaf [
              2658786, 3546656, 4764197, 4395264, 5017856, 201024, 530752, 825664, 825669,
              201032, 825672, 2660840, 2928168, 2934312, 4731205, 5026117, 201184, 3379680,
              201192]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              3512768, 5610976, 2464238, 2660846, 1584258, 1584674, 536164, 531045, 2934304,
              836133, 1950245, 1951269, 910885, 3381408, 3677344, 3710112, 3972256, 825952])
            (.leaf [
              536177, 831089, 836209, 2295104, 558400, 563520, 558634, 198240, 820832, 198250,
              2524776, 624870, 1771750, 1750279, 1783047, 1791239, 4621929, 603753, 4621931]))
          (.branch
            (.leaf [
              2524456, 2524520, 5309801, 3574121, 697933, 538982, 639462, 526827, 2906694,
              2982081, 3005030, 737862, 460137, 964969, 634473, 622822, 1149221, 2197861])
            (.leaf [
              2163046, 524646, 526694, 98663, 3245417, 4295017, 964965, 459179, 461158,
              495019, 6194729, 6194731, 6215211, 2736710, 901702, 904774, 2426146, 4050114,
              6128930])))
        (.branch
          (.branch
            (.leaf [
              2998566, 4889003, 5768486, 1803625, 197993, 956777, 198057, 5440939, 4954539,
              198185, 956969, 5441067, 4889131, 2005547, 5441069, 4889133, 760203, 2628012])
            (.leaf [
              760236, 770476, 691559, 4099431, 972135, 970279, 972327, 874029, 5867051,
              4902443, 2018859, 656843, 671179, 2458752, 1412548, 133251, 2001027, 954499,
              2295971]))
          (.branch
            (.leaf [
              133379, 329987, 952579, 332035, 954627, 960771, 133380, 952580, 823556, 954628,
              976132, 133444, 364868, 823620, 830788, 2230600, 199011, 330083])
            (.leaf [
              952675, 334179, 956771, 960867, 3508580, 952676, 961892, 199013, 362853, 366949,
              330088, 395624, 657768, 952680, 403816, 665960, 960872, 668008, 962920])))))
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              971112, 362858, 690538, 699754, 3803656, 657931, 1247396, 1981696, 66820,
              132356, 820484, 67076, 67080, 656904, 67108, 67112, 493096, 919080])
            (.leaf [
              1542696, 1981992, 67120, 558640, 4111456, 825508, 831812, 830789, 563717,
              2929892, 267586, 496962, 500034, 1216835, 336199, 5677383, 5679431, 2599239,
              4699463]))
          (.branch
            (.leaf [
              5059911, 2866530, 2932071, 1926503, 857482, 5057931, 3580423, 5743111, 3651079,
              5062151, 434698, 3651082, 266338, 923811, 436450, 923875, 858341, 923877])
            (.leaf [
              6187237, 266562, 1478978, 5677378, 1476932, 559461, 563557, 858469, 869733,
              498023, 858471, 673154, 3705221, 869765, 4081029, 559499, 869771, 565762,
              2761218])))
        (.branch
          (.branch
            (.leaf [
              673282, 3410435, 4000261, 869893, 3410442, 2460171, 3639819, 559627, 4000267,
              3649035, 568843, 572939, 869899, 2656780, 3803660, 4000268, 2770444, 869900])
            (.leaf [
              502343, 3023074, 933090, 200931, 268515, 332103, 5673287, 3875143, 731463,
              4928839, 4020551, 3508612, 428548, 2534916, 2460172, 3022946, 1902755, 2957539,
              925923]))
          (.branch
            (.leaf [
              1902915, 1909059, 2591044, 2591076, 2591082, 1902979, 2460043, 4000259, 2957827,
              2591236, 3649028, 2591242, 4000266, 2761314, 5507690, 2361968, 2755184, 5837123])
            (.leaf [
              595267, 202115, 366987, 4004363, 825703, 3980516, 3980644, 2527552, 2602306,
              2656420, 867680, 559460, 568676, 568677, 944512, 559492, 690570, 330123, 567691]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              862603, 2656772, 5811716, 502347, 666188, 698956, 709196, 3574378, 690794,
              702058, 330347, 330348, 690796, 666220, 698988, 709228, 666226, 698994])
            (.leaf [
              709234, 2231552, 920832, 921856, 5748160, 4076992, 933312, 4065733, 4622794,
              2231872, 2526784, 2527808, 3805768, 3576394, 840296, 938600, 943720, 833130,
              3028590]))
          (.branch
            (.leaf [
              3412032, 1478720, 1970240, 4071488, 6173760, 4071520, 2929984, 834884, 1411461,
              4074885, 832960, 943552, 1968579, 2591172, 821700, 494026, 821706, 505290])
            (.leaf [
              835018, 920012, 1411628, 505418, 865866, 867914, 873036, 3651150, 873040,
              4629090, 3574382, 3574385, 4005984, 5509440, 4628800, 3580448, 3410467, 3410474,
              3580458])))
        (.branch
          (.branch
            (.leaf [
              2953792, 4011584, 1974880, 920165, 4629098, 920174, 264817, 1483377, 2012256,
              2525507, 2525635, 363022, 3541544, 5124648, 494126, 503342, 4077120, 4066888])
            (.leaf [
              4084296, 1552640, 1542403, 657668, 2591171, 1182152, 1411528, 494024, 496072,
              503240, 4327882, 2591267, 1411624, 1551912, 1552936, 3580000, 1314048, 396544,
              401664]))
          (.branch
            (.leaf [
              925952, 2924804, 366853, 926016, 931136, 2531651, 2924868, 1974600, 3028426,
              401952, 401960, 921152, 2963011, 3028554, 3576398, 3019342, 3028558, 661764])
            (.leaf [
              825604, 3648900, 434274, 921920, 943424, 922048, 4624834, 1970626, 2600396,
              3026380, 3030476, 3032450, 2768260, 2770308, 3714437, 2596300, 3022284, 3972352,
              4081027]))))))

/-- Ordered certificate data `cutsR0X8T2` for the quad cut6r0x8a case. -/
noncomputable def cutsR0X8T2 : List Nat := cutsR0X8T2Batch.toList
/-- Balanced list of cuts `cutsR0X8T3Batch` for the quad cut6r0x8a case. -/
noncomputable def cutsR0X8T3Batch_part_0000 : CutBatch := (.leaf [
              1786083, 2830566, 741795, 4916807, 1310881, 1999009, 503972, 2366757, 400677,
              401701, 4766850, 1318048, 498848, 3710112, 499872, 4759712, 572576, 1318176,
              1614112, 234789, 267557, 300325, 562469, 302373, 2661669, 303397, 5808421,
              566565])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0001 : CutBatch := (.leaf [
                3415552, 2366981, 3415561, 3412513, 267813, 1316393, 1412128, 4767104,
                3514912, 2364961, 2463265, 3514913, 298112, 4459808])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0002 : CutBatch := (.leaf [
                298272, 303392, 4459809, 303552, 500160, 501184, 3449289, 168481, 365089,
                5509280, 168097, 267425, 4760000, 565701, 3710464])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0003 : CutBatch := (.branch cutsR0X8T3Batch_part_0001
    cutsR0X8T3Batch_part_0002)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0004 : CutBatch := (.branch cutsR0X8T3Batch_part_0000
    cutsR0X8T3Batch_part_0003)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0005 : CutBatch := (.leaf [
              369198, 3246400, 5605696, 3509568, 2886977, 3935264, 4754816, 4757036, 3514928,
              360776, 3645632, 3711168, 2594182, 2594246, 2601446, 2662918, 1584456, 1585640,
              2834922, 3279168, 5607744, 2230794, 2230799, 233792, 367936, 921921, 6162890,
              6172106])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0006 : CutBatch := (.leaf [
                2230762, 233994, 3685986, 5510760, 492139, 5645608, 2467144, 2467272, 5543369,
                5543370, 3515850, 2535938, 3548680, 3548681])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0007 : CutBatch := (.leaf [
                2400782, 438818, 569890, 570914, 405032, 438832, 3580528, 3649730, 3715266,
                4766914, 565472, 565478, 5647622, 2463046, 2463174])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0008 : CutBatch := (.branch cutsR0X8T3Batch_part_0006
    cutsR0X8T3Batch_part_0007)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0009 : CutBatch := (.branch cutsR0X8T3Batch_part_0005
    cutsR0X8T3Batch_part_0008)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0010 : CutBatch := (.branch cutsR0X8T3Batch_part_0004
    cutsR0X8T3Batch_part_0009)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0011 : CutBatch := (.leaf [
              2600390, 3715586, 2466310, 1450502, 2667014, 5647880, 1311335, 5641512, 1643978,
              1650122, 570882, 437770, 437802, 437808, 570928, 265441, 789729, 794849, 402695,
              265511, 298279, 303399, 2463041, 524615, 2463169, 2889153, 796103, 1450503])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0012 : CutBatch := (.leaf [
                1618439, 573991, 536106, 5510602, 4563402, 5644584, 3449288, 605282, 2493571,
                494723, 503939, 2395427, 2493731, 2499875])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0013 : CutBatch := (.leaf [
                2364705, 365099, 4698242, 3980644, 2602594, 402724, 3678729, 2656385, 3677696,
                3719680, 2656769, 3710473, 3379360, 3513504, 922081])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0014 : CutBatch := (.branch cutsR0X8T3Batch_part_0012
    cutsR0X8T3Batch_part_0013)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0015 : CutBatch := (.branch cutsR0X8T3Batch_part_0011
    cutsR0X8T3Batch_part_0014)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0016 : CutBatch := (.leaf [
              365029, 2331141, 2661893, 2656705, 133601, 929258, 531977, 2625696, 3677344,
              2596133, 5815589, 1613856, 3051681, 967841, 297124, 566436, 532768, 501029,
              598529, 1280517, 1313285, 168485, 266789, 369193, 573961, 4080961, 1447241,
              1450313])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0017 : CutBatch := (.leaf [
                267689, 464297, 467369, 267690, 300458, 303530, 2889161, 3053002, 799012,
                1755429, 801063, 1487172, 799044, 800068])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0018 : CutBatch := (.leaf [
                435525, 801095, 795976, 2561353, 791881, 794953, 1519945, 799049, 801097,
                1746277, 497001, 693609, 5946729, 300394, 800196])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0019 : CutBatch := (.branch cutsR0X8T3Batch_part_0017
    cutsR0X8T3Batch_part_0018)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0020 : CutBatch := (.branch cutsR0X8T3Batch_part_0016
    cutsR0X8T3Batch_part_0019)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0021 : CutBatch := (.branch cutsR0X8T3Batch_part_0015
    cutsR0X8T3Batch_part_0020)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0022 : CutBatch := (.branch cutsR0X8T3Batch_part_0010
    cutsR0X8T3Batch_part_0021)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0023 : CutBatch := (.leaf [
              603589, 1250761, 1643977, 1645001, 1841609, 1853897, 1840586, 800202, 1722949,
              1755717, 1757765, 1654345, 1752649, 1755721, 1752651, 1713413, 972069, 794920,
              959813, 4101449, 962889, 2013513, 664933, 708965, 2762088, 969157, 4101577,
              1850825])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0024 : CutBatch := (.leaf [
                4111817, 975305, 1648197, 1713733, 1746501, 960069, 969285, 971333, 972357,
                2762312, 2014793, 2020937, 5613130, 5678666])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0025 : CutBatch := (.leaf [
                2008650, 4632138, 2010698, 2012746, 5744203, 2762315, 1746507, 2768459,
                1757771, 5680718, 3649102, 3747406, 2010702, 3651150, 3749454])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0026 : CutBatch := (.branch cutsR0X8T3Batch_part_0024
    cutsR0X8T3Batch_part_0025)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0027 : CutBatch := (.branch cutsR0X8T3Batch_part_0023
    cutsR0X8T3Batch_part_0026)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0028 : CutBatch := (.leaf [
              2012750, 4800078, 2014798, 2017870, 3061060, 4111818, 2534724, 4497928, 3581450,
              2568484, 5159364, 2561481, 833600, 2829441, 820512, 833824, 4556065, 4916513,
              2829601, 735522, 833826, 3878180, 787840, 820608, 844160, 820617, 833952, 833954])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0029 : CutBatch := (.leaf [
                833961, 877996, 5978562, 5978569, 2898336, 4022700, 2939340, 2934016, 961921,
                830856, 970188, 4563464, 4760072, 3059233])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0030 : CutBatch := (.leaf [
                3514916, 369192, 565800, 962092, 2016814, 3410480, 4097056, 361601, 765185,
                968128, 263684, 361988, 363016, 559624, 3409440])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0031 : CutBatch := (.branch cutsR0X8T3Batch_part_0029
    cutsR0X8T3Batch_part_0030)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0032 : CutBatch := (.branch cutsR0X8T3Batch_part_0028
    cutsR0X8T3Batch_part_0031)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0033 : CutBatch := (.branch cutsR0X8T3Batch_part_0027
    cutsR0X8T3Batch_part_0032)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0034 : CutBatch := (.leaf [
              4097568, 362017, 3048993, 3409444, 3507748, 363048, 67120, 263728, 362032,
              5168705, 771656, 3074636, 968270, 970321, 4762885, 3777072, 266368, 823616,
              1773892, 732612, 3278336, 2462212, 1774084, 729604, 3869194, 1774090, 1781262,
              2835982])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0035 : CutBatch := (.leaf [
                1617486, 1683024, 794720, 958560, 5169248, 969891, 896164, 2461956, 3805444,
                2920708, 4113792, 3985793, 2920836, 3985796])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0036 : CutBatch := (.leaf [
                4113797, 3707272, 2757000, 3985800, 264707, 133640, 657928, 2757128, 2658828,
                959011, 962085, 2999877, 2967116, 3065420, 2020384])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0037 : CutBatch := (.branch cutsR0X8T3Batch_part_0035
    cutsR0X8T3Batch_part_0036)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0038 : CutBatch := (.branch cutsR0X8T3Batch_part_0034
    cutsR0X8T3Batch_part_0037)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0039 : CutBatch := (.leaf [
                6046880, 4120736, 4120739, 1618181, 954755, 3851776, 3854849, 954947, 4854340,
                2757192, 2658892, 2019916, 806051, 3851520])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0040 : CutBatch := (.leaf [
                2755969, 2919809, 3050881, 2756097, 2797064, 2803208, 2806280, 4754956,
                2756108, 3051073, 3051084, 3510728, 2462222, 970309, 4074657])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0041 : CutBatch := (.branch cutsR0X8T3Batch_part_0039
    cutsR0X8T3Batch_part_0040)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0042 : CutBatch := (.leaf [
                3026245, 2466319, 2466351, 929217, 3279328, 3514848, 877036, 3703840, 2933824,
                571874, 831081, 4762754, 2829442, 568577])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0043 : CutBatch := (.leaf [
                470274, 568578, 571650, 565508, 5811460, 470306, 732450, 830754, 368932,
                729380, 368936, 467240, 470312, 6120832, 827785])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0044 : CutBatch := (.branch cutsR0X8T3Batch_part_0042
    cutsR0X8T3Batch_part_0043)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0045 : CutBatch := (.branch cutsR0X8T3Batch_part_0041
    cutsR0X8T3Batch_part_0044)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0046 : CutBatch := (.branch cutsR0X8T3Batch_part_0038
    cutsR0X8T3Batch_part_0045)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0047 : CutBatch := (.branch cutsR0X8T3Batch_part_0033
    cutsR0X8T3Batch_part_0046)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0048 : CutBatch := (.branch cutsR0X8T3Batch_part_0022
    cutsR0X8T3Batch_part_0047)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0049 : CutBatch := (.leaf [
              2655745, 2829826, 369161, 729609, 732681, 732706, 831010, 3988002, 3878436,
              732713, 831017, 842281, 2820656, 3878448, 3514850, 2662882, 729570, 2829794,
              3884514, 3878372, 3869162, 740846, 4563458, 2662914, 729602, 740878, 625167,
              2820623])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0050 : CutBatch := (.leaf [
                631311, 729615, 634383, 2829839, 640527, 2835983, 740879, 5605935, 854496,
                6112736, 4081121, 820736, 821760, 837120])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0051 : CutBatch := (.leaf [
                827906, 830978, 837122, 820832, 831074, 820848, 831088, 3706944, 3707008,
                2658434, 3212608, 1985857, 1682881, 1682945, 2737665])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0052 : CutBatch := (.branch cutsR0X8T3Batch_part_0050
    cutsR0X8T3Batch_part_0051)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0053 : CutBatch := (.branch cutsR0X8T3Batch_part_0049
    cutsR0X8T3Batch_part_0052)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0054 : CutBatch := (.leaf [
              2363906, 2658818, 2658820, 2164234, 1672714, 1673738, 2731534, 266304, 565312,
              568769, 568770, 2363874, 2658786, 2328896, 2329056, 3379680, 3513824, 3377642,
              2329088, 2329103, 2331151, 2366991, 2465295, 1983978, 1621482, 2623088, 691424,
              524774])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0055 : CutBatch := (.leaf [
                3178985, 3343968, 2628201, 3942465, 960577, 4120641, 565344, 4038752, 902240,
                5813346, 3945570, 4109410, 4998242, 967778])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0056 : CutBatch := (.leaf [
                3072098, 4116609, 4109442, 3064962, 2361475, 2525315, 4628611, 4759683,
                5152899, 3060867, 4113539, 4048064, 2024641, 3065026, 4048067])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0057 : CutBatch := (.branch cutsR0X8T3Batch_part_0055
    cutsR0X8T3Batch_part_0056)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0058 : CutBatch := (.branch cutsR0X8T3Batch_part_0054
    cutsR0X8T3Batch_part_0057)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0059 : CutBatch := (.branch cutsR0X8T3Batch_part_0053
    cutsR0X8T3Batch_part_0058)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0060 : CutBatch := (.leaf [
              4113603, 3075267, 3065028, 4116737, 3075331, 3068164, 897286, 962822, 978182,
              565600, 5087584, 902496, 6203745, 3582306, 5810530, 960866, 3716450, 963938,
              968034, 2361699, 2525539, 5802339, 952675, 3580259, 4759907, 2990435, 5153123,
              3716451])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0061 : CutBatch := (.leaf [
                4044131, 3061091, 4048227, 5162339, 3075427, 5507428, 3574116, 5802340,
                6195556, 3580260, 4759908, 5153124, 3716452, 3061092])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0062 : CutBatch := (.leaf [
                3065188, 2999654, 3065190, 978278, 3059048, 3071336, 3075432, 4116993,
                3065346, 2990595, 4113923, 3075587, 3065348, 3068420, 2999814])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0063 : CutBatch := (.branch cutsR0X8T3Batch_part_0061
    cutsR0X8T3Batch_part_0062)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0064 : CutBatch := (.branch cutsR0X8T3Batch_part_0060
    cutsR0X8T3Batch_part_0063)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0065 : CutBatch := (.leaf [
              3065350, 3075590, 3059208, 3068424, 3075592, 4563467, 4760075, 5087755, 5153291,
              5811723, 6204939, 2999819, 4113931, 6221323, 975425, 975426, 975427, 3068484,
              6017608, 3068488, 974408, 974411, 3068496, 3005699, 2993414, 2993670, 5168707,
              3072610])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0066 : CutBatch := (.leaf [
                5169763, 4104804, 4104816, 954499, 4118017, 954883, 954884, 6017601, 758339,
                954948, 2756172, 954960, 2016848, 5669094])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0067 : CutBatch := (.leaf [
                4863206, 1719654, 572514, 670818, 932962, 672866, 935010, 938082, 672898,
                5915779, 4865218, 2770114, 504003, 569539, 667843])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0068 : CutBatch := (.branch cutsR0X8T3Batch_part_0066
    cutsR0X8T3Batch_part_0067)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0069 : CutBatch := (.branch cutsR0X8T3Batch_part_0065
    cutsR0X8T3Batch_part_0068)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0070 : CutBatch := (.branch cutsR0X8T3Batch_part_0064
    cutsR0X8T3Batch_part_0069)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0071 : CutBatch := (.branch cutsR0X8T3Batch_part_0059
    cutsR0X8T3Batch_part_0070)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0072 : CutBatch := (.leaf [
              897219, 572611, 670915, 900291, 672963, 905411, 672964, 567522, 665826, 927970,
              2770146, 935138, 938210, 672995, 902371, 935139, 905443, 938211, 945379, 672996,
              2654438, 884966, 2770150, 902374, 905446, 502114, 764258, 572770])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0073 : CutBatch := (.leaf [
                769378, 771426, 493923, 572771, 900451, 568676, 572774, 900454, 567655,
                895335, 902503, 502242, 666082, 764386])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0074 : CutBatch := (.leaf [
                928226, 3816930, 769506, 933346, 774626, 938466, 941538, 504291, 668131,
                930275, 671203, 933347, 938467, 3813862, 3816934])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0075 : CutBatch := (.branch cutsR0X8T3Batch_part_0073
    cutsR0X8T3Batch_part_0074)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0076 : CutBatch := (.branch cutsR0X8T3Batch_part_0072
    cutsR0X8T3Batch_part_0075)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0077 : CutBatch := (.leaf [
              666087, 928231, 938471, 502251, 764395, 769515, 771586, 2654726, 885254, 885255,
              902663, 765451, 771595, 908811, 671299, 492102, 655942, 5914182, 2768463,
              2600292, 3976712, 843279, 2941480, 766511, 832047, 930351, 843311, 941615])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0078 : CutBatch := (.leaf [
                943663, 2940464, 2764994, 774402, 360804, 2765282, 766434, 930274, 774632,
                840168, 843240, 2458116, 360971, 3911208])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0079 : CutBatch := (.leaf [
                798256, 766562, 930402, 941666, 766575, 930415, 941679, 1879364, 1881412,
                2921800, 2924872, 2921928, 1250762, 1807818, 6067658])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0080 : CutBatch := (.branch cutsR0X8T3Batch_part_0078
    cutsR0X8T3Batch_part_0079)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0081 : CutBatch := (.branch cutsR0X8T3Batch_part_0077
    cutsR0X8T3Batch_part_0080)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0082 : CutBatch := (.branch cutsR0X8T3Batch_part_0076
    cutsR0X8T3Batch_part_0081)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0083 : CutBatch := (.leaf [
              1415626, 1546698, 1808842, 1874378, 1813962, 6073802, 1818058, 1883594, 1891786,
              1810954, 1816074, 2600388, 5029316, 793031, 6002120, 5037512, 2932171, 1810952,
              1883460, 503146, 1883498, 3904808, 2859304, 6008264, 2856393, 772553, 3976708,
              2925064])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0084 : CutBatch := (.leaf [
                1814024, 1891848, 1810953, 3976718, 1891854, 3911214, 1814064, 365824, 503136,
                3965444, 3976715, 1643980, 264288, 493664])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0085 : CutBatch := (.leaf [
                886880, 499808, 572512, 900192, 663683, 900288, 264544, 493920, 559456,
                887136, 500064, 572768, 900448, 500067, 368996])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0086 : CutBatch := (.branch cutsR0X8T3Batch_part_0084
    cutsR0X8T3Batch_part_0085)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0087 : CutBatch := (.branch cutsR0X8T3Batch_part_0083
    cutsR0X8T3Batch_part_0086)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0088 : CutBatch := (.leaf [
                664067, 5916163, 905731, 802370, 4458624, 4753536, 1706115, 660739, 4855363,
                1856097, 799330, 3813992, 1712752, 807538])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0089 : CutBatch := (.leaf [
                2359812, 605760, 655940, 497222, 2765423, 1721732, 1885572, 3003904, 4031056,
                1999440, 6148688, 5172816, 2994432, 5916035, 2654723])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0090 : CutBatch := (.branch cutsR0X8T3Batch_part_0088
    cutsR0X8T3Batch_part_0089)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0091 : CutBatch := (.leaf [
                2753091, 3639488, 2495682, 2593986, 2659522, 819428, 605568, 607616, 497026,
                562562, 572802, 819719, 1709644, 264384])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0092 : CutBatch := (.leaf [
                362688, 1417408, 1551552, 1617088, 493952, 559488, 166278, 493958, 559494,
                166342, 362950, 494022, 166348, 494028, 1611345])
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0093 : CutBatch := (.branch cutsR0X8T3Batch_part_0091
    cutsR0X8T3Batch_part_0092)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0094 : CutBatch := (.branch cutsR0X8T3Batch_part_0090
    cutsR0X8T3Batch_part_0093)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0095 : CutBatch := (.branch cutsR0X8T3Batch_part_0087
    cutsR0X8T3Batch_part_0094)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0096 : CutBatch := (.branch cutsR0X8T3Batch_part_0082
    cutsR0X8T3Batch_part_0095)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0097 : CutBatch := (.branch cutsR0X8T3Batch_part_0071
    cutsR0X8T3Batch_part_0096)
/-- Generated certificate helper. -/
noncomputable def cutsR0X8T3Batch_part_0098 : CutBatch := (.branch cutsR0X8T3Batch_part_0048
    cutsR0X8T3Batch_part_0097)

noncomputable def cutsR0X8T3Batch : CutBatch := cutsR0X8T3Batch_part_0098
/-- Ordered certificate data `cutsR0X8T3` for the quad cut6r0x8a case. -/
noncomputable def cutsR0X8T3 : List Nat := cutsR0X8T3Batch.toList
/-- Balanced list of cuts `cutsR0X8T4Batch` for the quad cut6r0x8a case. -/
noncomputable def cutsR0X8T4Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              2887841, 2894880, 3042721, 1774688, 4082081, 928193, 1446339, 928205, 3211791,
              2523663, 2523695, 3744262, 2700806, 3768880, 4629001, 4825609, 1647846, 2860262,
              1820902, 763334, 2394567, 756167, 763335])
            (.leaf [
              2924046, 636129, 767201, 6016225, 5879073, 963879, 970023, 435559, 819653,
              636417, 2936325, 435719, 3974670, 295109, 819397, 3974341, 4819169, 4950241,
              435430, 3912934, 2532710, 295365, 295366, 819654]))
          (.branch
            (.leaf [
              2926022, 3974661, 303622, 827910, 2532870, 2926086, 297479, 2525703, 625185,
              2525735, 4819495, 636455, 264752, 434736, 631344, 765158, 767271, 773415,
              437607, 761289, 437799, 3050024, 4109865, 6213161])
            (.leaf [
              2525704, 2525736, 592231, 2689547, 762050, 2361858, 2918914, 2853410, 2723104,
              2728448, 639495, 3542560, 538151, 526896, 5000481, 2886081, 3945921, 2907585,
              267721, 434633, 795081, 3945929, 788993, 806401])))
        (.branch
          (.branch
            (.leaf [
              795145, 806409, 789006, 795150, 844302, 4825607, 267488, 4822240, 2728160,
              6002112, 6064577, 6075841, 6086081, 2297376, 2854432, 2929960, 2930024, 2525731,
              756259, 767523, 1819183, 3476014, 2984494])
            (.leaf [
              2992686, 4928040, 4054574, 3912993, 4967713, 838945, 5037345, 2854441, 2864681,
              810273, 2772256, 3920160, 2864617, 662048, 100899, 658985, 3049733, 4491717,
              4491781, 4819461, 4819493, 2001445, 1313320, 854574]))
          (.branch
            (.leaf [
              5983461, 2820647, 3584553, 5983781, 1684009, 2831719, 4623721, 4820329, 2831911,
              4830823, 2831975, 3946087, 3886695, 2906727, 429673, 790121, 3946089, 429675,
              626283, 724587, 3880555, 3886699, 2870896, 3880561])
            (.leaf [
              3772710, 2724201, 1675718, 2724297, 3772875, 3901953, 2873889, 6075947, 2939435,
              3967534, 2853424, 3967536, 843312, 4961894, 3946091, 2907755, 635173, 3542569,
              839280, 832037, 821634, 910729, 2591266, 2866722]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              3034407, 3034471, 3034567, 6180297, 6186441, 6180299, 5609964, 4664812, 5025260,
              1814063, 3616300, 4076873, 3028330, 767466, 3508716, 3550700, 3977708, 767530,
              4088897, 5135649, 3040546, 756033, 6162753])
            (.leaf [
              941377, 941385, 3040610, 6064513, 1346953, 1680777, 1877385, 1484265, 1877481,
              1350124, 1418732, 1517036, 1877484, 763433, 756266, 2394668, 2467372, 1418799,
              4831744, 866784, 1477921, 1871137, 1149313, 1871233]))
          (.branch
            (.leaf [
              855433, 4023689, 5867914, 1882639, 764992, 928832, 941120, 369888, 632032,
              634080, 937248, 941344, 1989922, 370016, 632160, 927072, 634208, 929120, 937312,
              929122, 3515751, 370048, 402816, 468352])
            (.leaf [
              404864, 470400, 471424, 3515783, 370059, 4629899, 4631947, 763328, 927168,
              941504, 2940354, 941506, 3040706, 941513, 927179, 2394572, 405024, 765472,
              2863648, 765474, 395820, 405036, 438828, 637153])))
        (.branch
          (.branch
            (.leaf [
              2854176, 937249, 937313, 1250752, 1808832, 1968577, 1979841, 941505, 1992129,
              2864585, 4077001, 4077003, 6186443, 3344942, 2529838, 1808942, 635264, 1684873,
              2012553, 2018697, 1682827, 1684875, 2853324])
            (.leaf [
              1685004, 3515943, 5540398, 5710314, 1969441, 3509868, 538915, 2635044, 2733348,
              2900323, 2635108, 2733412, 4833636, 3881417, 1518886, 1584422, 1587494, 528515,
              921731, 934019, 2834724, 3940712, 528771, 528772]))
          (.branch
            (.leaf [
              922019, 922020, 979364, 4104616, 3580329, 3580331, 332204, 430508, 5679532,
              329159, 803363, 5781035, 3946027, 803371, 5781036, 698796, 701868, 3946029,
              963908, 3781961, 4109641, 2018633, 3940713, 2733418])
            (.leaf [
              4104617, 436650, 3058090, 964010, 3946025, 2533930, 1681962, 1685034, 4118820,
              296359, 3449259, 4629931, 329165, 2003362, 3844557, 4118821, 4106565, 4827493,
              1485162, 3781131, 5974565, 4119077, 3070505, 2009642])))))
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              2012714, 3811589, 4106501, 3481928, 3482981, 3811685, 2763112, 3887653, 2763304,
              2763307, 3815019, 3815025, 2963057, 796933, 807173, 975109, 806181, 809253,
              975141, 806245, 807269, 2904424, 3956072])
            (.leaf [
              1716747, 797221, 806437, 807461, 2894376, 2904616, 2904619, 2907495, 4632937,
              4829545, 1847657, 3781129, 3811941, 2907751, 3582571, 2763371, 4958827, 1845867,
              1823339, 2904683, 3582577, 3811953, 3058216, 5057134]))
          (.branch
            (.leaf [
              3815024, 2736422, 4018697, 4011561, 2966057, 4011568, 2970160, 868646, 1920294,
              2867750, 1917478, 1924646, 537891, 532772, 537955, 532836, 525867, 975107,
              6209827, 967011, 975203, 967012, 975208, 958825])
            (.leaf [
              967017, 868643, 4116840, 868739, 865673, 868745, 865740, 435724, 861708, 865804,
              4011564, 868908, 4011566, 5911913, 5918057, 904487, 908583, 4109867, 6213163,
              904549, 907621, 530954, 2361867, 430339])))
        (.branch
          (.branch
            (.leaf [
              921859, 931075, 2733347, 2962723, 639267, 2968867, 2525539, 2722147, 2733411,
              5376515, 4461064, 674914, 937058, 938082, 1673731, 1675779, 1986690, 675170,
              4624675, 5017896, 2768994, 659747, 856355])
            (.leaf [
              1921315, 4068706, 4461032, 3803232, 854112, 872544, 758249, 4854848, 806250,
              787850, 800171, 2164106, 623978, 1778026, 1313163, 133644, 5507596, 330252,
              266764, 332300, 336396, 940194, 940226, 940229]))
          (.branch
            (.leaf [
              675109, 3037538, 937317, 940389, 734566, 931174, 940390, 1980930, 937477,
              1968651, 1986059, 4661772, 2360648, 6076802, 5028354, 1888544, 841056, 1750507,
              1751552, 834048, 841216, 1756683, 1889803, 1745423])
            (.leaf [
              871753, 944457, 1888641, 854410, 871818, 1837578, 1843722, 1854986, 1706540,
              625258, 1673836, 3770992, 5015905, 5114209, 3016042, 4622689, 657793, 2721162,
              625194, 465187, 2529641, 2726249, 924009, 1474921]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              1671529, 1966441, 938565, 5918278, 4720934, 4819238, 66921, 2525545, 4819305,
              524583, 919913, 3006881, 3039649, 945573, 4854117, 921957, 3035493, 430507,
              3042593, 932033, 899361, 932129, 932134])
            (.leaf [
              934182, 937254, 675174, 937318, 938342, 938566, 657995, 3035723, 938337, 938561,
              900392, 1480032, 3584425, 438699, 2736646, 1574441, 3343915, 3671600, 4011497,
              2738694, 6113799, 6096399, 2962959, 2962991]))
          (.branch
            (.leaf [
              525737, 33293, 524813, 525837, 950567, 5900870, 526854, 3574379, 3574384,
              6095375, 4818214, 4818278, 4785670, 4818438, 2164239, 854543, 3769606, 2721128,
              4621800, 4621832, 2721288, 2738406, 4261222, 4261382])
            (.leaf [
              4457990, 33327, 33328, 460335, 5715503, 2916879, 3918406, 592459, 264678,
              821735, 1948961, 1981729, 2932001, 1552673, 667009, 1978785, 405089, 831777,
              930081, 624169, 624171, 3040551, 3040615, 821639])))
        (.branch
          (.branch
            (.leaf [
              1887719, 1684969, 1887721, 1684971, 1679887, 1685007, 1887759, 1685039, 1686063,
              2928007, 4074919, 6174121, 1814125, 2491785, 2492009, 3540588, 3550828, 918857,
              562272, 558275, 5909037, 4100676, 4002381])
            (.leaf [
              4100685, 665990, 2763174, 666028, 4116964, 2763238, 4106726, 4116966, 666092,
              4860397, 971300, 971302, 971311, 3072591, 4106733, 4116973, 2732454, 1716646,
              897446, 1723814, 904614, 905638, 895462, 905702]))
          (.branch
            (.leaf [
              905709, 1723910, 904710, 905734, 1723917, 904717, 905741, 905743, 909871,
              660036, 905798, 660045, 889421, 905805, 807503, 905807, 909903, 905808, 909905,
              2663938, 3641867, 2724361, 1621515, 954564])
            (.leaf [
              397666, 2429478, 397377, 2887745, 798785, 397729, 3942881, 397857, 2888257,
              3576361, 397867, 3576363, 3584555, 2231657, 2724265, 627115, 2894318, 2995793,
              640353, 1618274, 923074, 1878472, 3312206, 3934798]))))))

/-- Ordered certificate data `cutsR0X8T4` for the quad cut6r0x8a case. -/
noncomputable def cutsR0X8T4 : List Nat := cutsR0X8T4Batch.toList
/-- Balanced list of cuts `cutsR0X8T5Batch` for the quad cut6r0x8a case. -/
noncomputable def cutsR0X8T5Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              3683852, 2635312, 2569606, 761282, 236130, 2562668, 466542, 1808642, 1513864,
              1521032, 1816968, 1817032, 1521128, 1817064, 6010348, 3914220, 3914222, 4961800,
              1477001, 2853257, 1804745, 767330, 769378, 3913062, 3913065])
            (.leaf [
              2525570, 2591106, 2864523, 2866571, 2525730, 301251, 500963, 505061, 6075621,
              834789, 300262, 955622, 959718, 6010149, 300326, 2860326, 5543207, 4629799,
              959846, 959847, 3976551, 961895, 2398595, 2595203, 501123]))
          (.branch
            (.leaf [
              301446, 2860422, 370055, 501127, 4631943, 503175, 505223, 402825, 370059,
              3511815, 1879559, 2928139, 837168, 2598283, 832738, 435430, 963814, 435494,
              832866, 963942, 435590, 763334, 3909065, 3909068, 833058])
            (.leaf [
              1815814, 2394504, 2398600, 1484168, 2394664, 1477160, 1484328, 2398824, 1804546,
              2871813, 2871909, 2871920, 2398760, 2865542, 1517004, 1517166, 3978434, 910566,
              898342, 890151, 3988994, 898598, 898601, 1684707, 603491, 636259])))
        (.branch
          (.branch
            (.leaf [
              432515, 596355, 1652099, 603531, 753953, 2723108, 6010305, 2722244, 3738060,
              838787, 433441, 2858273, 767265, 636195, 590179, 1671523, 819555, 837987,
              839011, 839012, 2858369, 1684867, 1881475, 641411, 838019])
            (.leaf [
              839043, 1673604, 839044, 433545, 1645963, 1886603, 1677763, 6068675, 5879235,
              1881539, 839107, 839108, 636361, 1816009, 3984843, 2930124, 3984844, 843212,
              839171, 1689092, 837124, 839172, 824846, 2936334, 4628001, 433705]))
          (.branch
            (.leaf [
              1247790, 1481262, 2526689, 2821601, 4935147, 3771649, 2821377, 3886337, 5884256,
              4935009, 2837864, 3918284, 3782112, 3771873, 3782113, 4935137, 2723304, 2837992,
              2523361, 2818273, 98561, 721153, 721159, 2529825, 2824737])
            (.leaf [
              5977639, 622881, 3904905, 2692556, 2856396, 2818241, 5996737, 2873537, 2525569,
              2523617, 2818529, 721382, 2525729, 2820641, 1804833, 1816097, 1825313, 2723076,
              562692, 1481825, 1482049, 1247555, 1280323, 1476931, 1902915, 1284419]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              1481027, 1907011, 1482051, 1908035, 1914179, 1809737, 1280387, 2525571, 1482115,
              1280394, 1477002, 1804682, 1482122, 1809802, 4961674, 1247683, 2525635, 1903043,
              1914307, 1247690, 1477066, 1903050, 1481162, 1907146, 1914314])
            (.leaf [
              1914339, 1483242, 1909226, 1914346, 669166, 872942, 2662927, 663081, 1280554,
              657966, 1710694, 1823334, 1812016, 763504, 4959753, 767529, 771696, 4948162,
              3935528, 2666032, 4948578, 197222, 2898536, 2907753, 3911281, 4622885]))
          (.branch
            (.leaf [
              3899906, 734758, 1814064, 757029, 1474914, 426343, 1671527, 625166, 4632103,
              563814, 771686, 2666096, 5610097, 634379, 560677, 5813797, 437803, 363052,
              437804, 1881185, 761123, 1875235, 843043, 1881409, 756035])
            (.leaf [
              1870147, 761155, 1875267, 767299, 1881411, 843075, 875843, 1926467, 1875273,
              1973577, 1891657, 1989961, 1992009, 1887593, 2930049, 756099, 2918787, 761219,
              2923907, 767363, 843139, 1875337, 1887625, 1891721, 1870218, 1875338])))
        (.branch
          (.branch
            (.leaf [
              1881482, 1891722, 2930113, 2918851, 2975171, 1887689, 1870282, 1874378, 1881546,
              1926602, 1619427, 4015587, 2934275, 1887753, 1876490, 760929, 3972193, 842849,
              2933891, 3022115, 941347, 5137763, 6180201, 2940289, 2930145])
            (.leaf [
              2934243, 2975203, 2934244, 2930156, 2930158, 4023790, 4826407, 927081, 3777927,
              3777929, 3781001, 3777931, 5769666, 4964802, 302539, 630219, 2729420, 5030402,
              398857, 923145, 635401, 930313, 937481, 6180363, 6186507, 2732556]))
          (.branch
            (.leaf [
              529934, 639502, 5769762, 5030434, 5769774, 537136, 5026352, 431329, 433505,
              826721, 832865, 826723, 925027, 925033, 235907, 825731, 433547, 3978635, 431553,
              759233, 824769, 843201, 636363, 832971, 199116])
            (.leaf [
              629196, 760268, 825804, 1873409, 3378729, 3546668, 2933923, 232741, 433445,
              2530661, 2923877, 433513, 592258, 772482, 433541, 499077, 3779975, 368011,
              601483, 634251, 405004, 2731532, 2934307, 232997, 822821, 433701])))))
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              564773, 826917, 5031461, 826923, 737862, 2886060, 924104, 924168, 920077,
              927245, 931341, 924174, 791084, 931373, 942637, 931376, 828941, 2427269,
              2533765, 2427301, 5671333, 2533797, 5671340, 5679532, 2434597])
            (.leaf [
              2533925, 3578380, 3578382, 2894380, 6043180, 337453, 435757, 199173, 1640965,
              6064645, 301573, 596485, 825861, 599557, 3974661, 1886725, 2394626, 1247621,
              2431365, 2828709, 2831781, 701901, 2427429, 1477165, 4491813]))
          (.branch
            (.leaf [
              6019333, 1385861, 432582, 1481222, 3447308, 1813029, 3941925, 2894373, 2296198,
              669190, 4622886, 756262, 709128, 741896, 742920, 5984872, 742000, 2626084,
              528740, 790884, 803172, 528772, 790916, 1851780, 528779])
            (.leaf [
              790923, 803211, 2888100, 430507, 790955, 800171, 790956, 430635, 528939, 538155,
              528940, 430637, 297388, 435628, 796204, 432748, 3574248, 3574252, 2766344,
              2766440, 1783400, 6013316, 2866566, 3581388, 4491756, 4950508])))
        (.branch
          (.branch
            (.leaf [
              6006252, 2532846, 1818118, 1553932, 1818124, 2532910, 1546860, 1579628, 1588844,
              1719920, 1579633, 666216, 2434440, 2434600, 2394600, 1484264, 774664, 2562434,
              2865538, 2865602, 2561506, 606824, 606829, 604192, 592928])
            (.leaf [
              593152, 593153, 462432, 593504, 604768, 593505, 593512, 2559008, 558666,
              2898016, 4733280, 2016839, 1512678, 5703078, 2013639, 2865613, 5782029, 2865677,
              4964877, 3914254, 3671597, 2655825, 1508838, 5977582, 721348, 6052324]))
          (.branch
            (.leaf [
              755014, 2130342, 66982, 2196941, 776678, 842214, 843238, 885030, 2916966,
              6086246, 2787945, 3853641, 721254, 754022, 819558, 852326, 885094, 1825126,
              1890662, 1923430, 1956198, 1891686, 1924454, 4054374, 1926502])
            (.leaf [
              1959270, 1960294, 688489, 885097, 1756521, 904553, 906601, 1683818, 1749354,
              1782122, 1756522, 1789290, 1791338, 5964198, 2916774, 2939302, 4927914, 393643,
              721323, 819627, 1782187, 1880491, 1890731, 878022, 878027, 822733]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              2939494, 875110, 5072486, 5985898, 688747, 721515, 754283, 819819, 852587,
              743019, 1824363, 1889899, 1922667, 776811, 842347, 875115, 1891947, 1924715,
              1926763, 2130541, 6062701, 4261485, 722541, 1869421, 6064749])
            (.leaf [
              842349, 1756453, 1749317, 1683813, 1749349, 1945957, 1756517, 3001701, 1955173,
              1946021, 1180070, 3703206, 1610150, 725414, 1937830, 1787302, 1951142, 907686,
              1946027, 1956267, 875974, 693865, 3244653, 2197101, 757358, 1904238]))
          (.branch
            (.leaf [
              2973294, 1412515, 1740195, 1748387, 1412547, 65732, 557252, 721092, 559300,
              723140, 738500, 5308708, 3901734, 809450, 2785574, 2787622, 2872614, 1902980,
              2787718, 100745, 2787721, 3837321, 2785702, 2787750, 2787753])
            (.leaf [
              2788780, 1923556, 1904108, 1773038, 590436, 2785894, 6128230, 2872934, 906854,
              4054630, 810602, 1114530, 559622, 4260365, 360973, 688321, 742593, 775361,
              691489, 4951329, 775457, 2526593, 3902849, 3902857, 688545, 2526700])))
        (.branch
          (.branch
            (.leaf [
              754177, 3899910, 5997153, 2851440, 5605933, 2197889, 756225, 5309030, 4950630,
              2971244, 690797, 3309862, 4063526, 6165798, 2823494, 693577, 921990, 3017097,
              939401, 3277414, 4362854, 3871334, 3904102, 2823782, 2261609])
            (.leaf [
              2263657, 693866, 2823786, 133740, 692844, 856684, 824942, 2954862, 843374,
              166182, 693542, 65926, 688518, 65929, 98697, 688521, 65964, 98732, 688556,
              2823622, 167369, 2823626, 742886, 166502, 690790, 693862]))
          (.branch
            (.leaf [
              2853481, 4953706, 66156, 688748, 852588, 3922374, 5800550, 4063846, 561766,
              4067942, 562790, 4068966, 738918, 935526, 3037798, 6184550, 918121, 920169,
              923241, 4065900, 3041900, 5969518, 776814, 2967584, 1920032])
            (.leaf [
              869664, 1789249, 1902976, 2197888, 2526592, 592480, 592484, 756332, 6184130,
              6184230, 6184322, 3904902, 4068742, 2263433, 4068745, 6184329, 3904906, 4063654,
              3015081, 3017129, 4030694, 98593, 4053542, 3708194, 4068738, 3922378]))))))

/-- Ordered certificate data `cutsR0X8T5` for the quad cut6r0x8a case. -/
noncomputable def cutsR0X8T5 : List Nat := cutsR0X8T5Batch.toList
/-- Balanced list of cuts `cutsR0X8T6Batch` for the quad cut6r0x8a case. -/
noncomputable def cutsR0X8T6Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              1846469, 1649189, 954919, 4108871, 954961, 3069511, 3877091, 2823398, 2261519,
              3071268, 3071332, 4462192, 4724336, 4953712, 3071204, 1671527, 1802599, 1999207,
              1114631, 1802759, 5999111, 5773928, 3380673])
            (.leaf [
              2936267, 3380737, 3377678, 2332174, 3071524, 6217257, 6217259, 5474862, 2329136,
              2523494, 2529670, 3736006, 603654, 1480201, 4822537, 1685001, 1685003, 1979915,
              1986059, 1685004, 592398, 595470, 641550, 2918960]))
          (.branch
            (.leaf [
              4631745, 537825, 963879, 2916710, 4830567, 5027175, 963943, 3984743, 5170535,
              4626817, 2359750, 2916806, 2916811, 1417766, 1876518, 6073894, 5999143, 2001447,
              6016551, 2018855, 5037607, 2022951, 976423, 4116009])
            (.leaf [
              2936363, 4116011, 976427, 2361902, 3777070, 1876526, 234689, 431297, 433345,
              824516, 955588, 976068, 3380513, 955684, 234790, 431398, 955686, 433446, 957734,
              963878, 2024804, 963942, 976230, 824772])))
        (.branch
          (.branch
            (.leaf [
              595398, 824774, 2935238, 235014, 529926, 595462, 531974, 597510, 606726, 235017,
              4824585, 2940452, 976420, 826918, 957990, 976422, 957993, 5671432, 655883,
              3920395, 1819244, 6085991, 5780870])
            (.leaf [
              672358, 821511, 6195463, 976135, 976232, 821704, 826827, 1278475, 1482251,
              1809931, 1678955, 1810027, 1283694, 1283696, 1318512, 1580656, 1810032, 3061025,
              3067176, 3061089, 3067240, 839112, 839272, 3312240]))
          (.branch
            (.leaf [
              3741296, 3918448, 2296196, 2853252, 2918852, 756228, 2627086, 3061281, 6207017,
              6207019, 1873518, 2656708, 2934212, 775691, 603491, 2864515, 772547, 3736011,
              3787211, 3901900, 2853422, 2903329, 4620649, 4817257])
            (.leaf [
              2903489, 767468, 6016457, 3984416, 2858080, 4622561, 5015777, 6075617, 2727200,
              2727296, 2858368, 2722177, 3906947, 2722241, 5033440, 3886571, 3582313, 3582505,
              2533931, 3886569, 2939369, 3967367, 2941383, 2907593]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              2918860, 843212, 3582304, 1485344, 5879265, 3945953, 3886561, 2903521, 2906593,
              426473, 623081, 786921, 3945961, 3952105, 623083, 721387, 2930156, 3952110,
              4622785, 1652171, 6043075, 6042721, 2886081])
            (.leaf [
              3017027, 4426115, 4622723, 4622787, 1968579, 1247690, 3017162, 6174155, 4083147,
              4426275, 657966, 2962790, 4023654, 65989, 860614, 852427, 2936427, 4928871,
              842087, 767335, 2820647, 2939431, 2787886, 2938414]))
          (.branch
            (.leaf [
              4999626, 2230830, 2789934, 2722245, 821701, 839109, 1882734, 3919177, 2870634,
              366785, 3578049, 723335, 734599, 4626827, 727435, 734603, 3886631, 367147,
              629291, 727595, 3886635, 723500, 727596, 776748])
            (.leaf [
              636129, 472449, 637377, 461260, 3545472, 825472, 395553, 2492809, 3575244,
              1448992, 2923552, 1880096, 2732416, 2722186, 2722250, 231809, 2858528, 2329121,
              2858540, 824352, 628001, 832865, 839009, 628161])))
        (.branch
          (.branch
            (.leaf [
              826913, 828971, 2860588, 629792, 232544, 756832, 630049, 931169, 937313, 235904,
              760192, 630145, 636353, 428487, 199116, 432588, 629196, 232992, 757280, 232995,
              757283, 838881, 636295])
            (.leaf [
              826912, 821793, 4823435, 2198124, 3772012, 3772014, 701731, 808227, 467336,
              2296201, 2525477, 2722085, 2733349, 633157, 960837, 970053, 472421, 2733413,
              2766181, 637285, 670053, 2772325, 5572997, 5577098]))
          (.branch
            (.leaf [
              865444, 963748, 977060, 1476997, 1485189, 2025602, 865572, 4827493, 4958570,
              2963620, 4107556, 665957, 862565, 1921381, 5577322, 657605, 2951365, 872645,
              830059, 5057732, 734504, 722440, 740937, 2164232])
            (.leaf [
              427304, 1841448, 1247753, 133644, 5442060, 330252, 201228, 332300, 334348,
              974944, 974976, 974979, 806176, 970016, 975136, 963875, 975139, 3072292, 865635,
              963971, 2015620, 2001289, 2012553, 4725260])))))
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              3343688, 4964740, 6013444, 908582, 1924454, 770438, 1950086, 908678, 1947017,
              1957257, 1953385, 1940076, 669032, 971112, 1771912, 1776008, 1783176, 428520,
              3574252, 1924615, 657928, 669192, 1903118])
            (.leaf [
              1477135, 4950311, 5146919, 3048744, 4819239, 428488, 854535, 2524680, 5715234,
              2733346, 2734370, 2832677, 2733410, 2734434, 538981, 3949099, 1512800, 1578336,
              1587552, 469154, 960674, 964770, 2824521, 2898274]))
          (.branch
            (.leaf [
              735685, 4831689, 735689, 3886537, 469506, 469509, 4831758, 132641, 961090,
              979522, 961093, 3775049, 4069962, 3775051, 332368, 5870160, 633424, 2838094,
              889424, 904784, 937218, 2733352, 2733416, 1979752])
            (.leaf [
              3034472, 2824553, 1479112, 2724296, 1684936, 3886539, 627272, 3019336, 937544,
              4069963, 4088162, 230977, 3381833, 4824649, 132689, 1976900, 2986577, 4088163,
              4067587, 4624675, 1675560, 3749257, 6033859, 4088259])))
        (.branch
          (.branch
            (.leaf [
              1970632, 1985992, 3039691, 3379491, 4002083, 4002115, 4067651, 2298184, 2953545,
              4022723, 2953673, 2953674, 4017641, 2772462, 4017646, 734499, 874787, 725315,
              874819, 940355, 2939209, 2971977, 734563])
            (.leaf [
              809315, 940387, 1919369, 725443, 734659, 874947, 2972105, 2822602, 2972106,
              2939169, 5846377, 4835689, 1788265, 3749259, 2939361, 4002275, 3772905, 1774057,
              5018089, 2953705, 2972137, 1926633, 3772910, 4002286]))
          (.branch
            (.leaf [
              3019210, 4017644, 4854319, 2569568, 4018571, 2767307, 3821003, 3821004, 2970060,
              1717600, 670048, 1718720, 2931136, 1888704, 465186, 637221, 465250, 460233,
              932130, 932133, 940325, 940357, 940361, 6175077])
            (.leaf [
              924009, 932201, 3041609, 670213, 670219, 675339, 630284, 663052, 675340, 670222,
              2772494, 2772526, 675376, 6108521, 6114665, 701793, 841057, 6174153, 4083145,
              972355, 2840135, 3070535, 1682726, 641609]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              3787339, 705898, 3069287, 5056803, 960803, 3074339, 633417, 977191, 977319,
              854441, 3074473, 966880, 865568, 963872, 977184, 963936, 964960, 967008, 704871,
              967015, 977312, 1477993, 1674601])
            (.leaf [
              2002281, 6108576, 977315, 532837, 3580265, 3776873, 958825, 4622688, 4655456,
              462177, 4622697, 3770729, 952681, 66921, 1656167, 595431, 857607, 2017863,
              2868583, 772455, 969063, 2016615, 1754471, 2688527]))
          (.branch
            (.leaf [
              2692623, 2688491, 2688523, 951656, 3071265, 3071329, 427465, 427467, 2856449,
              4101697, 6213195, 1873487, 756225, 1816161, 1685097, 1685099, 1816171, 1481324,
              1685100, 1816172, 1586798, 1685102, 4833902, 920929])
            (.leaf [
              6097312, 2569600, 460363, 99916, 460364, 462412, 3770857, 3770860, 461184,
              3605964, 3409353, 1508811, 2535808, 5910913, 3821163, 5899884, 3821164, 2772590,
              4261152, 4621600, 4621664, 525934, 4261248, 4392320])))
        (.branch
          (.branch
            (.leaf [
              4621696, 99788, 99950, 199264, 756321, 3977632, 395689, 2854508, 4588928,
              3212908, 658028, 5901932, 2535456, 3573056, 3573065, 2524554, 4818314, 4818538,
              492704, 502981, 962084, 1806890, 2460205])
            (.leaf [
              2820653, 1654052, 505127, 3779019, 2805197, 2822769, 4073890, 944576, 944578,
              856576, 2953792, 856656, 2953824, 4067936, 4090464, 4090466, 4086381, 944750,
              856688, 5050994, 701824, 1914240, 873856, 873888]))
          (.branch
            (.leaf [
              862626, 873900, 742861, 2700864, 702016, 1914432, 707136, 1919552, 874048,
              702028, 1914444, 874060, 698957, 862797, 874061, 692832, 874080, 874092, 743021,
              874093, 875117, 743022, 874098, 3025485])
            (.leaf [
              4067954, 4090482, 2763341, 6099534, 600292, 3877092, 739556, 2828711, 600519,
              600647, 3871335, 927808, 600356, 2429376, 2425193, 3779017, 436809, 2533963,
              600521, 3787209, 2596228, 3713417, 1621385, 2533771]))))))

/-- Ordered certificate data `cutsR0X8T6` for the quad cut6r0x8a case. -/
noncomputable def cutsR0X8T6 : List Nat := cutsR0X8T6Batch.toList
/-- Balanced list of cuts `cutsR0X8T7Batch` for the quad cut6r0x8a case. -/
noncomputable def cutsR0X8T7Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              3914915, 2729251, 2860323, 295267, 632163, 632169, 3511681, 431497, 2856329,
              295363, 491971, 754115, 501187, 632259, 763331, 4832707, 4963779, 2866629,
              763337, 3441099, 632267, 4966860, 3577345, 4822529, 566787])
            (.leaf [
              632323, 395780, 832004, 300553, 398857, 431625, 1451529, 632329, 635401, 632331,
              3577356, 595468, 3749388, 2696718, 634081, 2860261, 763173, 959781, 5168421,
              632103, 763175, 773415, 3056997, 2925927, 959849]))
          (.branch
            (.leaf [
              6206825, 1813895, 6206857, 6217097, 963979, 4826567, 303621, 762373, 2860549,
              2926087, 2870791, 2940423, 3919369, 6005285, 634407, 765479, 831015, 2870823,
              6082087, 843303, 636457, 3913257, 773673, 765484, 3913260])
            (.leaf [
              264752, 434736, 762416, 827952, 3913264, 2870832, 843312, 4562273, 4627809,
              957801, 4962692, 601483, 961931, 603531, 969099, 5704132, 4962756, 604620,
              3579393, 3579401, 3579403, 597515, 3749387, 5704228, 5028388, 302633])))
        (.branch
          (.branch
            (.leaf [
              435753, 3972651, 470572, 472620, 5704238, 2530864, 3972656, 2866338, 828645,
              842981, 828773, 976229, 769410, 2866565, 828933, 843269, 2871845, 2866786,
              3817061, 2866789, 2871909, 2870887, 2870896, 2870897, 3920497])
            (.leaf [
              1821925, 1345797, 1673477, 1706245, 1804549, 821509, 1680645, 1713413, 1811717,
              828677, 1723653, 1821957, 838917, 1822981, 839941, 843013, 1821959, 1811813,
              843109, 1811816, 1877352, 2008424, 1891688, 2022760, 2024808, 1815913]))
          (.branch
            (.leaf [
              1808776, 1815947, 1345992, 1346053, 2722309, 2853381, 821765, 1680901, 1822213,
              839173, 1346056, 1673736, 1804808, 1870344, 1680904, 1811976, 1877512, 1822216,
              5033480, 1891848, 1811979, 1816075, 1891851, 2722341, 1706533])
            (.leaf [
              2853413, 1723941, 1822245, 1313320, 1673768, 1706536, 1804840, 1679912, 1712680,
              1810984, 1723944, 1822248, 1823272, 1816107, 1687141, 1724005, 1677928, 1710696,
              1724008, 3644012, 4822465, 2722244, 628169, 2594252, 2722308, 166414]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              628238, 500192, 835040, 2594284, 4462062, 3970542, 5016704, 1477921, 625953,
              1674532, 428588, 819555, 3968388, 1873356, 806336, 4819395, 6049217, 265696,
              5017060, 3935456, 3935457, 2883911, 2722247, 2886087, 2722311])
            (.leaf [
              3866986, 2834922, 2939371, 6081891, 5019019, 839115, 835052, 2366986, 1875404,
              826860, 2366922, 1909216, 1926624, 2366954, 1680613, 1313029, 1351941, 1679621,
              1712389, 1680647, 861643, 1313317, 854574, 872049, 873073, 1684997]))
          (.branch
            (.leaf [
              4830757, 503170, 1313326, 1679918, 2523458, 3977776, 2720359, 2884199, 2723431,
              2887271, 6065376, 3989728, 1870279, 1887687, 1892807, 790112, 429415, 3976715,
              2502192, 2928176, 3782246, 3572327, 3782247, 4994663, 3771617])
            (.leaf [
              789825, 98631, 789831, 2728391, 2892231, 3541552, 3572039, 3945799, 2523754,
              2897514, 5681446, 4994343, 3945801, 4994665, 1684641, 767138, 767266, 396581,
              1477925, 757029, 766245, 767269, 2523490, 636261, 632167, 839015])))
        (.branch
          (.branch
            (.leaf [
              1553794, 767362, 767365, 1477122, 767490, 438789, 1683973, 766469, 767493,
              1815049, 2525730, 767522, 1483301, 767525, 636459, 1887787, 822631, 635173,
              636197, 401925, 631301, 775200, 2870400, 707936, 699745])
            (.leaf [
              3988868, 708032, 708043, 3984672, 836900, 2936169, 2736640, 2933248, 2656772,
              2934281, 2936329, 3678735, 1580591, 1580592, 2329034, 2975212, 2329098, 1870148,
              2975107, 2975203, 1887552, 1673674, 1678794, 1678858, 629792, 924704]))
          (.branch
            (.leaf [
              936992, 773249, 937248, 773412, 630112, 2923872, 4824417, 773572, 630272,
              2924032, 826912, 2661897, 367648, 928800, 640097, 771169, 6016097, 269472,
              564385, 924960, 3904801, 922913, 924961, 367968, 1807745])
            (.leaf [
              769484, 269824, 235009, 562689, 564737, 640513, 2366981, 564741, 2662917,
              235017, 838948, 1673739, 2918923, 1870379, 1876292, 5033354, 1581578, 1688074,
              1884682, 1884714, 1688170, 1884778, 3981936, 6082160, 3981937, 303588])))))
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              828964, 534063, 2734540, 2734604, 801184, 958858, 970188, 731662, 959018,
              959020, 952908, 958028, 970316, 970318, 973390, 2820688, 761420, 2331075,
              2724291, 2230787, 2724355, 2230851, 5868099, 2724419, 5868112])
            (.leaf [
              5870160, 2728460, 3871246, 5983758, 2728492, 234062, 630350, 264579, 1444227,
              5998979, 269699, 400771, 3906947, 401795, 762243, 1814915, 2328964, 1313283,
              2363907, 2888259, 2903619, 904785, 2230723, 1673806, 4426179]))
          (.branch
            (.leaf [
              6086979, 1679744, 1872323, 1282563, 2366988, 631328, 2822595, 3874243, 871808,
              4819392, 821696, 2361856, 876938, 909706, 911754, 5071338, 877036, 2566594,
              469282, 731426, 735522, 469449, 633289, 637385, 469506])
            (.leaf [
              731650, 1784322, 469513, 731657, 735753, 469518, 2828866, 633417, 731721,
              740937, 633422, 731728, 728590, 631311, 232016, 630352, 2968970, 1854954,
              2969066, 3770986, 3770992, 1885568, 1918444, 1516014, 2934272, 6076930])))
        (.branch
          (.branch
            (.leaf [
              1689100, 1885708, 1516047, 1614351, 1620495, 3776046, 3776048, 4426352, 5016176,
              6069872, 2727537, 856554, 2331082, 2331146, 877962, 2329194, 1678954, 2630148,
              2933252, 2933284, 2633316, 2834629, 4733222, 536806, 2621670])
            (.leaf [
              393446, 393542, 393543, 393702, 524774, 537062, 393703, 393706, 471530, 471631,
              492968, 1584160, 2590157, 1983009, 2933292, 5768768, 4733516, 5028428, 2933324,
              2557518, 3981905, 1981857, 1574496, 1952003, 1856800, 3986720]))
          (.branch
            (.leaf [
              1892640, 1652003, 2798883, 1946915, 1755427, 1952035, 1955107, 1853736, 1952040,
              1958184, 1946979, 1946985, 1959401, 896491, 840224, 1704495, 819759, 3985967,
              1379904, 3640896, 6032960, 1550912, 1747520, 797248, 1752640])
            (.leaf [
              1850944, 808512, 1755715, 4999752, 1755721, 1854025, 1857097, 3179087, 2196047,
              4261455, 3245647, 658720, 691488, 757024, 789792, 822560, 1757472, 1823008,
              1855776, 1888544, 1824032, 1858848, 1891616, 1652008, 1848616, 1946920]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              691552, 2995560, 691561, 888169, 701801, 906601, 2854368, 6017504, 807392,
              2907616, 5037536, 5104104, 658921, 757225, 789993, 822761, 888297, 1823209,
              807401, 1888745, 1954281, 810473, 1891817, 1957353, 844265])
            (.leaf [
              909801, 2984427, 774688, 774697, 2854464, 2907712, 593481, 757321, 790089,
              1821257, 1859145, 1803855, 788047, 5999183, 6000207, 810575, 754257, 2197056,
              2130513, 820480, 67136, 810592, 843360, 844384, 790050, 5003874]))
          (.branch
            (.leaf [
              6049393, 2765030, 1717478, 1848583, 671078, 1706502, 2895104, 3509600, 4099424,
              6204768, 896360, 3476960, 4565472, 3942880, 3975648, 2895328, 2895336, 896488,
              2460139, 2461163, 961024, 2984459, 3049995, 978443, 330255])
            (.leaf [
              666127, 895503, 4051471, 3812911, 765487, 843311, 4295136, 5016032, 2984523,
              887375, 5737952, 4099552, 502240, 4106720, 503264, 4107744, 802272, 966112,
              3072480, 6219232, 952811, 953835, 962027, 3049999, 3068431, 2895392])))
        (.branch
          (.branch
            (.leaf [
              3990048, 2895400, 6041135, 844335, 362848, 3967328, 2984288, 2985312, 896352,
              3007840, 362976, 887264, 2985440, 896480, 3007968, 5025256, 2918891, 100864,
              2984448, 888320, 66059, 98827, 4030987, 100875, 888331])
            (.leaf [
              100879, 658959, 888335, 361003, 2984512, 2985536, 98896, 2982480, 100944,
              888400, 909920, 3648868, 4107780, 3990056, 6219268, 6218880, 6219104, 3976704,
              4107776, 3976712, 2460171, 4107787, 6219275, 4099648, 3050059, 3051083]))
          (.branch
            (.leaf [
              5934560, 3986912, 395746, 395750, 2163206, 2720262, 3965451, 821775, 3836960,
              98663, 3954112, 2720263, 2720368, 100416, 493632, 788544, 494656, 789568,
              801856, 4295010, 906720, 396770, 842216, 1706498, 1856098])
            (.leaf [
              809576, 1704560, 1835633, 1212965, 1212997, 1933893, 1939013, 888032, 909536,
              910560, 5013863, 885095, 910695, 3968384, 822663, 6065639, 2919916, 3965447,
              888391, 5343820, 493952, 167500, 821639, 2163207, 5409358, 1149508]))))))

/-- Ordered certificate data `cutsR0X8T7` for the quad cut6r0x8a case. -/
noncomputable def cutsR0X8T7 : List Nat := cutsR0X8T7Batch.toList

theorem ok_r0_x8_t0 :
    validCell 20 30 moves L0 L1 8 0 cutsR0X8T0 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 8 0
    cutsR0X8T0Batch (by decide +kernel)
theorem ok_r0_x8_t1 :
    validCell 20 30 moves L0 L1 8 1 cutsR0X8T1 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 8 1
    cutsR0X8T1Batch (by decide +kernel)
theorem ok_r0_x8_t2 :
    validCell 20 30 moves L0 L1 8 2 cutsR0X8T2 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 8 2
    cutsR0X8T2Batch (by decide +kernel)
theorem ok_r0_x8_t3 :
    validCell 20 30 moves L0 L1 8 3 cutsR0X8T3 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 8 3
    cutsR0X8T3Batch (by decide +kernel)
theorem ok_r0_x8_t4 :
    validCell 20 30 moves L0 L1 8 4 cutsR0X8T4 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 8 4
    cutsR0X8T4Batch (by decide +kernel)
theorem ok_r0_x8_t5 :
    validCell 20 30 moves L0 L1 8 5 cutsR0X8T5 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 8 5
    cutsR0X8T5Batch (by decide +kernel)
theorem ok_r0_x8_t6 :
    validCell 20 30 moves L0 L1 8 6 cutsR0X8T6 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 8 6
    cutsR0X8T6Batch (by decide +kernel)
theorem ok_r0_x8_t7 :
    validCell 20 30 moves L0 L1 8 7 cutsR0X8T7 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 8 7
    cutsR0X8T7Batch (by decide +kernel)

end Sun273568.Quad.Prune6
