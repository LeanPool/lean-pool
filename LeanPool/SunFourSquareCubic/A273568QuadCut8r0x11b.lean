/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves8
public import LeanPool.SunFourSquareCubic.A273568QuadLayers8

/-! # Quad Cut8r0x11b -/

@[expose] public section

namespace Sun273568.Quad.Prune8
open Sun273568.Quad Sun273568.Quad.Lite



/-- Balanced list of cuts `cutsR0X11T8Batch` for the quad cut8r0x11b case. -/
noncomputable def cutsR0X11T8Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              2535746, 2637258, 3651242, 2799298, 540394, 2598638, 534254, 540398, 437602,
              1781090, 734562, 1781218, 1519083, 1584619, 1781227, 734882, 2832043, 3878626,
              1781483, 3878639, 2434754, 4656837, 461922, 468163, 4665830])
            (.leaf [
              5645894, 1906023, 857449, 601671, 601673, 462438, 167169, 4560161, 857384,
              824865, 562729, 4665536, 402982, 1348144, 5647913, 2857383, 399853, 2857479,
              4954637, 5644841, 6201891, 956995, 262435, 393705, 262691, 262697]))
          (.branch
            (.leaf [
              393769, 918057, 926249, 930345, 393775, 4104771, 4104777, 4104785, 1808902,
              1913391, 602340, 965218, 5714538, 964969, 4658538, 4665956, 461954, 5150051,
              5159531, 3902562, 4665472, 2494628, 4951266, 298211, 2854115, 2860259])
            (.leaf [
              2231555, 2560292, 298339, 298343, 2855427, 3914253, 2855555, 3911744, 2863330,
              3051811, 768512, 471204, 4731072, 1447136, 1348835, 5645542, 961827, 470308,
              1348963, 365923, 370019, 3056995, 961891, 1348967, 961897, 300611])))
        (.branch
          (.branch
            (.leaf [
              366147, 2004547, 5613123, 3057219, 962115, 300615, 962121, 300619, 366155,
              2004555, 370251, 5154379, 962123, 5028452, 4665958, 4731494, 5026406, 4733542,
              5028454, 5159529, 471104, 536736, 833700, 471237, 536773, 831685])
            (.leaf [
              538821, 833733, 835781, 462146, 833956, 539045, 833957, 836005, 539046, 833958,
              836006, 471653, 537189, 832101, 539237, 834149, 836197, 539245, 834157, 836205,
              828998, 832070, 4599375, 5714511, 5026377, 2963649]))
          (.branch
            (.leaf [
              2567457, 1882401, 2963745, 2567425, 862438, 768518, 866534, 866599, 405153,
              470697, 1520303, 5707969, 5714209, 1874625, 1913025, 468483, 3651236, 3843810,
              5979876, 3843830, 1444994, 5672066, 1486978, 1552708, 3685700, 536706])
            (.leaf [
              803426, 3548866, 5769572, 5966180, 4931940, 526826, 461291, 526827, 526954,
              2624111, 528746, 2822827, 2622818, 2622946, 3671531, 427362, 537954, 397930,
              3576427, 2527891, 791187, 2897555, 5673643, 2527923, 3846273, 3837058]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              4918564, 3031524, 3017316, 3031652, 3037796, 3949163, 2689646, 1985135, 527650,
              1852579, 1617347, 5834341, 6030949, 4999781, 804001, 468261, 197989, 460133,
              3736933, 787813, 465253, 596325, 792933, 604517, 801125, 805221])
            (.leaf [
              1653098, 566725, 596453, 924133, 936421, 919141, 936549, 942693, 2688619,
              1508677, 1639749, 3736938, 805349, 799343, 805487, 705986, 2688491, 2884233,
              99810, 558562, 2671074, 100846, 4754926, 593390, 2699873, 2689518]))
          (.branch
            (.leaf [
              1771179, 166382, 592489, 2230894, 3945171, 3885515, 604613, 604618, 1849669,
              2800071, 2888329, 602407, 2636135, 2561479, 602729, 2561735, 2636487, 4799175,
              2704071, 595170, 602338, 2834791, 3544770, 595650, 602818, 3544775])
            (.leaf [
              4666055, 4797127, 1585511, 538981, 4665706, 539333, 1788199, 3617290, 537287,
              398727, 464263, 471431, 471434, 464332, 464588, 5609159, 536263, 462080,
              2927168, 6171200, 5137984, 724704, 3018464, 940768, 4361960, 740081])))
        (.branch
          (.branch
            (.leaf [
              969457, 2022129, 3809537, 2767336, 2760172, 2924079, 167560, 462472, 464520,
              469647, 3020522, 3022208, 1518048, 1878496, 300616, 398922, 824906, 2927183,
              923378, 2264320, 2755840, 464128, 2757888, 669952, 3020096, 3808640])
            (.leaf [
              6181248, 466400, 3972576, 3020512, 735558, 874822, 4823462, 727462, 5052838,
              1789350, 4017574, 874918, 2011559, 806312, 809386, 874922, 1925546, 870886,
              532968, 731686, 955943, 726570, 738861, 2016813, 973357, 4090438]))
          (.branch
            (.leaf [
              639560, 803400, 806472, 399949, 1677901, 1841741, 1907277, 635469, 799309,
              864845, 1855053, 2969165, 1925709, 537167, 864847, 868943, 400077, 1612493,
              570061, 402127, 562897, 400082, 265475, 563619, 5085709, 562723])
            (.leaf [
              3715629, 867018, 858829, 870093, 858834, 2299075, 932134, 2299203, 1250630,
              2561350, 2954566, 1513798, 1907014, 1250851, 398883, 399907, 563747, 569891,
              1250854, 693798, 694822, 1250858, 399011, 562851, 570019, 464550])))))
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              628390, 693926, 923302, 637606, 703142, 932518, 708262, 937638, 939686, 932521,
              464554, 635567, 399025, 562865, 693937, 570033, 701105, 706225, 202147, 202154,
              4057576, 2994669, 4057581, 3005965, 398893])
            (.leaf [
              562733, 759341, 3912237, 4054543, 4120105, 3912239, 2988451, 2988547, 977480,
              2969162, 530854, 639398, 868774, 868838, 537069, 868845, 530950, 530957, 901645,
              2926784, 1878502, 959016, 3975494, 2936136, 2936392, 943334]))
          (.branch
            (.leaf [
              831815, 2929223, 604646, 838118, 836175, 3706184, 4008486, 2657834, 1904170,
              2967082, 869073, 1674568, 3968328, 1382918, 4008490, 877895, 4087372, 4968838,
              4968972, 1723976, 4969036, 2831489, 2832033, 298690, 691906, 504961])
            (.leaf [
              736385, 2602657, 2834081, 637381, 4066465, 3843682, 471749, 2795251, 730724,
              2795219, 5715620, 2806518, 3813760, 570753, 569772, 571041, 571052, 2766508,
              673452, 572077, 673484, 673493, 1619681, 571116, 2766572, 673516])))
        (.branch
          (.branch
            (.leaf [
              571125, 673525, 673526, 3035297, 3076289, 4064453, 3617189, 3886701, 2766529,
              3880653, 2827987, 462245, 5967565, 1771251, 4071148, 3055345, 4098305, 395649,
              397740, 397868, 397869, 3246785, 133836, 658124, 920268, 660172])
            (.leaf [
              922316, 4084428, 134861, 2027712, 4104385, 668204, 4084416, 3056358, 3055878,
              1711808, 1973952, 2760396, 4071116, 958176, 5153512, 3022560, 3022582, 268008,
              956136, 401473, 398658, 267874, 693858, 696930, 1712802, 5714277]))
          (.branch
            (.leaf [
              569669, 701002, 402017, 3544682, 693866, 701034, 701042, 562922, 4462323,
              3584161, 569505, 570529, 1487393, 569889, 1619489, 1487397, 569893, 570917,
              572101, 673486, 706259, 571109, 3819246, 2668273, 706291, 706294])
            (.leaf [
              438661, 668076, 670157, 670414, 2532065, 2961765, 4798891, 2961989, 4665931,
              4797003, 5059147, 4799051, 5061195, 5065291, 4799053, 2794086, 4897490, 2794214,
              3842803, 3550369, 2465985, 2466529, 2466534, 5644907, 5778625, 3845734]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              4894438, 2797299, 4664806, 4897350, 2568781, 2012417, 1487265, 472484, 438700,
              971456, 3062017, 470504, 2568685, 505985, 933622, 4078048, 1874182, 966369,
              703048, 701004, 5124681, 798147, 804291, 795246, 1846435, 1413573])
            (.leaf [
              3707333, 1617349, 2895331, 1846757, 2396615, 3609034, 365038, 196706, 393314,
              589922, 399458, 596066, 1742946, 602210, 700514, 706658, 399490, 399491, 399586,
              694498, 399587, 694499, 700643, 399588, 688450, 706882]))
          (.branch
            (.leaf [
              33091, 360771, 590147, 688451, 361795, 591171, 689475, 601411, 699715, 706883,
              467268, 361923, 467396, 565700, 571844, 263626, 361930, 460234, 369098, 467402,
              470474, 2884227, 2883747, 468423, 3936549, 566727])
            (.leaf [
              571847, 705991, 1835299, 3277093, 3932453, 2228873, 2805191, 627335, 798947,
              1382979, 3709220, 3843427, 3843431, 2794955, 2905445, 2855568, 200832, 397440,
              462976, 757888, 399488, 465024, 759936, 766080, 768128, 792707])))
        (.branch
          (.branch
            (.leaf [
              397536, 626912, 692448, 757984, 635104, 700640, 707808, 773344, 775392, 802019,
              132324, 394468, 754916, 787684, 397540, 757988, 790756, 1814756, 798948, 810212,
              200992, 626976, 758048, 629024, 760096, 773408])
            (.leaf [
              132388, 197924, 263460, 754980, 200996, 266532, 758052, 268580, 3905828, 762148,
              132391, 558375, 623911, 754983, 626983, 2855207, 1688871, 2868519, 773415,
              334176, 694624, 698720, 3344740, 788836, 792932, 2905447]))
          (.branch
            (.leaf [
              698816, 764352, 775616, 263620, 656836, 755140, 664004, 762308, 774596, 689607,
              755143, 1824199, 263625, 755145, 762313, 698827, 334400, 3344964, 264772,
              789060, 268868, 793156, 795204, 2366025, 199243, 330315])
            (.leaf [
              789067, 334411, 797259, 336462, 569472, 561376, 3936480, 3949792, 561440,
              3942752, 909571, 570592, 472320, 472576, 198151, 427527, 755207, 432647, 767495,
              472584, 460297, 2360873, 4038915, 891107, 2988551, 3005959]))))))

/-- Ordered certificate data `cutsR0X11T8` for the quad cut8r0x11b case. -/
noncomputable def cutsR0X11T8 : List Nat := cutsR0X11T8Batch.toList
/-- Balanced list of cuts `cutsR0X11T9Batch` for the quad cut8r0x11b case. -/
noncomputable def cutsR0X11T9Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.leaf [
            2806146, 5127910, 5902018, 3837634, 2806466, 800931, 4859586, 801475, 801477,
            807628, 768724, 933603, 5063105, 1622606, 1648836, 469318, 2432420, 604646,
            1183210, 462314, 1674730, 463338, 1675754, 637418, 2924100, 626346, 593583, 626351])
          (.branch
            (.leaf [
              641711, 134858, 2723530, 627402, 134863, 626383, 627407, 626389, 604678, 600742,
              607684, 564804, 597572, 607812])
            (.leaf [
              837188, 838212, 5850702, 3479978, 2399824, 773642, 819753, 760362, 3965513,
              2654801, 2916945, 2934353, 2661073, 360743, 3776009])))
        (.branch
          (.branch
            (.leaf [
              2687527, 2720297, 2490926, 2738736, 2935344, 2936368, 590407, 2935376, 590417,
              3539497, 3743280, 3539529, 5026377, 2490961])
            (.leaf [
              1114663, 2689575, 754217, 1815081, 2870825, 199213, 772656, 1891888, 1678033,
              3381802, 3776042, 3779274, 3480266, 1442313, 1868368]))
          (.branch
            (.leaf [
              2955681, 1815049, 1804841, 1612481, 5059616, 1902816, 4426144, 5048736, 2951591,
              4627968, 5021184, 1881600, 2870793, 6064672])
            (.leaf [
              4590121, 1673769, 5072448, 231712, 624928, 630048, 231849, 630272, 636416,
              839168, 133673, 397865, 569902, 1875520, 1908288]))))
      (.branch
        (.branch
          (.leaf [
            234057, 1908301, 566862, 5021264, 2926160, 561745, 1872465, 636608, 432833,
            636624, 134698, 1444397, 832046, 829006, 1248970, 4459714, 2769506, 3810690,
            6166242, 4068962, 3020531, 4005025, 366183, 598659, 2563525, 5713518, 1449185,
            1580609])
          (.branch
            (.leaf [
              1646151, 5478087, 1416775, 1650247, 3778755, 3844291, 2828483, 4902083, 2837699,
              2839747, 5571907, 3769667, 2819395, 4827459])
            (.leaf [
              2828611, 2837827, 2730310, 2828614, 2837830, 3769763, 2819491, 2837923, 951716,
              2837926, 773542, 1825190, 2721194, 3868074, 2837930])))
        (.branch
          (.branch
            (.leaf [
              974349, 2798115, 2000291, 2021795, 635427, 733731, 708131, 740899, 742947,
              740906, 2497059, 629283, 2021797, 3907120])
            (.leaf [
              887488, 891591, 858829, 3817121, 1818273, 1823393, 2854593, 2872001, 4859605,
              1812181, 1823445, 2871361, 4001377, 2860738, 4969154]))
          (.branch
            (.leaf [
              2887379, 2952915, 4022995, 675426, 6175937, 3804545, 2756300, 938721, 6180929,
              1348706, 1720929, 2762348, 1988322, 3031201])
            (.leaf [
              4090017, 3684709, 1582112, 1713184, 2768928, 1348672, 2757696, 1713216, 2761793,
              3023937, 1418624, 1713536, 2762113, 303490, 3842434])))))
    (.branch
      (.branch
        (.branch
          (.leaf [
            1582688, 1713760, 1720928, 1582689, 2762337, 3024481, 3031649, 1746530, 3024482,
            1757794, 1988194, 3031653, 1746540, 1757804, 1418912, 1713824, 3813024, 2762401,
            303788, 369324, 664236, 2762412, 3813036, 5711539, 4864691, 336961, 5122113,
            5122273])
          (.branch
            (.leaf [
              2762978, 337281, 2433410, 337282, 2763138, 337569, 2433698, 2434722, 2763426,
              336556, 337580, 1419948, 2599649, 5122786])
            (.leaf [
              330881, 855169, 862337, 331137, 665985, 331140, 3778146, 4084385, 3449026,
              2598084, 730468, 730724, 861796, 875108, 730731])))
        (.branch
          (.branch
            (.leaf [
              741011, 1680034, 1681058, 303782, 1681075, 3074753, 4121291, 3933888, 3071681,
              3945163, 5156993, 809120, 4042977, 4108513])
            (.leaf [
              4123873, 885986, 4108516, 3060071, 886498, 755431, 886503, 4054759, 793760,
              335493, 864385, 5506274, 396705, 729510, 926118]))
          (.branch
            (.leaf [
              940454, 401836, 396993, 4010689, 5157569, 4010692, 729798, 959174, 973510,
              4006599, 402124, 265933, 397005, 724685])
            (.leaf [
              4596429, 729805, 733901, 3008737, 5070535, 2861814, 911425, 491716, 911586,
              1376612, 335205, 229734, 950630, 957798, 2599620]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              966342, 332491, 955083, 2009803, 2989794, 335589, 230118, 918246, 925414,
              230123, 1377003, 335595, 2018859, 871751])
            (.leaf [
              773671, 862922, 810705, 470707, 598708, 3514988, 2794092, 3845740, 5776019,
              1583745, 3514828, 1516142, 2663026, 2630290, 2695826]))
          (.branch
            (.leaf [
              3613331, 3276962, 768258, 262437, 721189, 729381, 3609026, 758210, 768450,
              1216965, 1315269, 725445, 1316293, 726469])
            (.leaf [
              729541, 3610056, 759240, 768456, 729545, 463330, 594402, 692706, 1653218,
              702946, 707042, 725477, 463342, 725486, 735726])))
        (.branch
          (.branch
            (.leaf [
              759432, 759438, 1316517, 1316526, 1876709, 3852514, 1882370, 843010, 707047,
              1513960, 1886818, 775810, 3839623, 2299528])
            (.leaf [
              760456, 694927, 2922216, 3973875, 201988, 824580, 955652, 825604, 956676,
              976132, 1742087, 590114, 595239, 202372, 1840775]))
          (.branch
            (.leaf [
              825060, 4882530, 3834018, 2789538, 3834019, 2799842, 2692325, 2790629, 3970277,
              2803941, 2935013, 5035237, 1512711, 2687301])
            (.leaf [
              1653063, 2692549, 1512903, 2692551, 2701767, 3750346, 2935397, 2935399, 2938082,
              1513730, 1874178, 2921735, 6076930, 834056, 2922215]))))))

/-- Ordered certificate data `cutsR0X11T9` for the quad cut8r0x11b case. -/
noncomputable def cutsR0X11T9 : List Nat := cutsR0X11T9Batch.toList
/-- Balanced list of cuts `cutsR0X11T10Batch` for the quad cut8r0x11b case. -/
noncomputable def cutsR0X11T10Batch_part_0000 : CutBatch := (.leaf [
                1676608, 2963904, 1520238, 337223, 632135, 963019, 5410509, 2920141, 5019341,
                232608, 625824, 629920, 6067616, 6100384, 5072288])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0001 : CutBatch := (.leaf [
                1882176, 370852, 634020, 567716, 708298, 2726019, 3786915, 596163, 597189,
                2738405, 632131, 2693539, 596390, 2693347, 3774692, 1644867])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0002 : CutBatch := (.branch cutsR0X11T10Batch_part_0000
    cutsR0X11T10Batch_part_0001)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0003 : CutBatch := (.leaf [
                4823364, 3742023, 2726215, 2923977, 2294221, 629923, 301283, 628963, 432384,
                301315, 497923, 596227, 500995, 599299, 2702595])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0004 : CutBatch := (.leaf [
                301319, 596231, 599303, 630051, 630053, 629059, 596296, 432544, 432552,
                302659, 499267, 501315, 501320, 2728231, 2924839, 2936103])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0005 : CutBatch := (.branch cutsR0X11T10Batch_part_0003
    cutsR0X11T10Batch_part_0004)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0006 : CutBatch := (.branch cutsR0X11T10Batch_part_0002
    cutsR0X11T10Batch_part_0005)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0007 : CutBatch := (.leaf [
                2935111, 2936135, 2923849, 2924041, 6201639, 3067175, 2869767, 2935303,
                6086151, 3056195, 4791622, 4824390, 6068551, 3774885, 3774890])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0008 : CutBatch := (.leaf [
                5840390, 596487, 3971591, 5014025, 2294282, 4424202, 4784650, 5014026,
                2333194, 2693642, 3971594, 2754816, 819495, 196935, 819527, 6166954])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0009 : CutBatch := (.branch cutsR0X11T10Batch_part_0007
    cutsR0X11T10Batch_part_0008)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0010 : CutBatch := (.leaf [
                6180266, 2723971, 633060, 2724131, 594179, 332068, 633124, 4827431, 3066179,
                3067203, 2738501, 2434278, 2729190, 830754, 363811])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0011 : CutBatch := (.leaf [
                4099363, 3058979, 634148, 600358, 633126, 641318, 404834, 370019, 533862,
                298403, 337318, 599462, 300455, 337319, 331177, 593321])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0012 : CutBatch := (.branch cutsR0X11T10Batch_part_0010
    cutsR0X11T10Batch_part_0011)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0013 : CutBatch := (.branch cutsR0X11T10Batch_part_0009
    cutsR0X11T10Batch_part_0012)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0014 : CutBatch := (.branch cutsR0X11T10Batch_part_0006
    cutsR0X11T10Batch_part_0013)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0015 : CutBatch := (.leaf [
                600489, 402859, 822985, 641283, 3772676, 641285, 641287, 332064, 823584,
                2926880, 3067171, 2724136, 641352, 2008643, 626884])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0016 : CutBatch := (.leaf [
                1549539, 1419589, 634181, 2328896, 2727232, 199074, 330154, 1382853, 1382861,
                337060, 631972, 337124, 337125, 2726048, 632133, 2296224])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0017 : CutBatch := (.branch cutsR0X11T10Batch_part_0015
    cutsR0X11T10Batch_part_0016)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0018 : CutBatch := (.leaf [
                591936, 821312, 837696, 596064, 601186, 597154, 362818, 298307, 363843,
                4564291, 592288, 596384, 592290, 592544, 232098])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0019 : CutBatch := (.leaf [
                363170, 592546, 368290, 597666, 601762, 364195, 593571, 601763, 597669,
                101034, 363178, 364202, 592557, 4064672, 4073892, 2983338])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0020 : CutBatch := (.branch cutsR0X11T10Batch_part_0018
    cutsR0X11T10Batch_part_0019)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0021 : CutBatch := (.branch cutsR0X11T10Batch_part_0017
    cutsR0X11T10Batch_part_0020)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0022 : CutBatch := (.leaf [
                4041130, 1976450, 333986, 334242, 825762, 1878434, 3921345, 3548618, 4662730,
                3909066, 3912138, 3914186, 3881419, 370124, 298466])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0023 : CutBatch := (.leaf [
                763370, 763374, 927214, 941550, 3846670, 2800142, 808545, 808546, 298722,
                370412, 370414, 730862, 732910, 1216239, 298735, 300783])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0024 : CutBatch := (.branch cutsR0X11T10Batch_part_0022
    cutsR0X11T10Batch_part_0023)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0025 : CutBatch := (.leaf [
                470475, 3020262, 464555, 735915, 3878635, 938310, 857446, 874854, 670154,
                774602, 941546, 366059, 930314, 932362, 470539, 405004])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0026 : CutBatch := (.leaf [
                929295, 166511, 661158, 726694, 742054, 670378, 670382, 395393, 690305,
                700545, 298114, 691330, 697474, 468260, 730404, 735524])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0027 : CutBatch := (.branch cutsR0X11T10Batch_part_0025
    cutsR0X11T10Batch_part_0026)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0028 : CutBatch := (.branch cutsR0X11T10Batch_part_0024
    cutsR0X11T10Batch_part_0027)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0029 : CutBatch := (.branch cutsR0X11T10Batch_part_0021
    cutsR0X11T10Batch_part_0028)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0030 : CutBatch := (.branch cutsR0X11T10Batch_part_0014
    cutsR0X11T10Batch_part_0029)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0031 : CutBatch := (.leaf [
                402756, 468292, 471364, 4662601, 464228, 726372, 735588, 370052, 395713,
                4884929, 3901889, 3912129, 297412, 395716, 461252])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0032 : CutBatch := (.leaf [
                690628, 723396, 402884, 468420, 697796, 730564, 471492, 700868, 733636,
                702916, 735684, 742852, 2827721, 3881417, 3846657, 5934594])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0033 : CutBatch := (.branch cutsR0X11T10Batch_part_0031
    cutsR0X11T10Batch_part_0032)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0034 : CutBatch := (.leaf [
                364036, 396804, 691716, 855556, 404996, 699908, 863748, 700932, 864772,
                873988, 2886241, 166500, 366308, 726756, 732900])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0035 : CutBatch := (.leaf [
                766017, 3944513, 775233, 810049, 3944641, 2764994, 2896066, 807106, 2393378,
                2753826, 2762018, 3614089, 665026, 763330, 709058, 774594])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0036 : CutBatch := (.branch cutsR0X11T10Batch_part_0034
    cutsR0X11T10Batch_part_0035)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0037 : CutBatch := (.branch cutsR0X11T10Batch_part_0033
    cutsR0X11T10Batch_part_0036)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0038 : CutBatch := (.leaf [
                775618, 665033, 670153, 741833, 2565580, 3846658, 1775179, 3979852, 2832974,
                2865742, 776782, 395873, 2896482, 799334, 1346850])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0039 : CutBatch := (.leaf [
                2961926, 700577, 798881, 808097, 296098, 394402, 459938, 689314, 787618,
                402594, 468130, 697506, 795810, 471202, 700578, 798882])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0040 : CutBatch := (.branch cutsR0X11T10Batch_part_0038
    cutsR0X11T10Batch_part_0039)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0041 : CutBatch := (.leaf [
                702626, 800930, 808098, 365731, 791715, 797859, 460066, 2767138, 296229,
                460069, 722213, 468261, 730405, 735525, 5943617, 2765122])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0042 : CutBatch := (.leaf [
                5943618, 2767170, 2799938, 2806082, 471365, 700741, 702789, 165221, 722277,
                726373, 3614082, 370053, 468357, 566661, 828805, 470405])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0043 : CutBatch := (.branch cutsR0X11T10Batch_part_0041
    cutsR0X11T10Batch_part_0042)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0044 : CutBatch := (.branch cutsR0X11T10Batch_part_0040
    cutsR0X11T10Batch_part_0043)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0045 : CutBatch := (.branch cutsR0X11T10Batch_part_0037
    cutsR0X11T10Batch_part_0044)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0046 : CutBatch := (.leaf [
                568709, 830853, 571781, 833925, 836997, 468418, 702914, 468421, 566725,
                697797, 730565, 571845, 702917, 735685, 705989])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0047 : CutBatch := (.leaf [
                738757, 742853, 1751498, 1620428, 699909, 398949, 792165, 799333, 2499970,
                1885571, 2299471, 1214059, 2796642, 1715490, 797987, 824675])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0048 : CutBatch := (.branch cutsR0X11T10Batch_part_0046
    cutsR0X11T10Batch_part_0047)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0049 : CutBatch := (.leaf [
                1715682, 699874, 2806242, 366051, 5936611, 699875, 1715689, 3311083, 1611343,
                1612367, 3944035, 798313, 1749634, 1742467, 1840771])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0050 : CutBatch := (.leaf [
                1857155, 1742479, 5984550, 774466, 2765126, 470411, 741830, 756206, 470540,
                6053441, 810562, 3914314, 1807951, 2496102, 2889330, 766274])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0051 : CutBatch := (.branch cutsR0X11T10Batch_part_0049
    cutsR0X11T10Batch_part_0050)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0052 : CutBatch := (.branch cutsR0X11T10Batch_part_0048
    cutsR0X11T10Batch_part_0051)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0053 : CutBatch := (.leaf [
                399754, 465290, 661994, 367084, 760394, 2502252, 3511919, 824946, 844402,
                766594, 766602, 759442, 2889362, 810642, 5641875])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0054 : CutBatch := (.leaf [
                4993683, 328000, 5112128, 3746113, 3649857, 2699585, 605505, 401733, 532805,
                1585477, 3649953, 2294186, 393642, 491946, 5740970, 2601386])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0055 : CutBatch := (.branch cutsR0X11T10Batch_part_0053
    cutsR0X11T10Batch_part_0054)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0056 : CutBatch := (.leaf [
                1585733, 2726477, 3781197, 4050513, 504545, 504554, 504557, 635629, 638701,
                635634, 3645761, 4006209, 4013377, 1318241, 1449313, 1908065])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0057 : CutBatch := (.leaf [
                2006369, 3547489, 1909089, 1913185, 2025825, 3547498, 1909098, 1913194,
                3546753, 3682954, 1278603, 1442443, 1704587, 1449611, 1711755, 1716875])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0058 : CutBatch := (.branch cutsR0X11T10Batch_part_0056
    cutsR0X11T10Batch_part_0057)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0059 : CutBatch := (.branch cutsR0X11T10Batch_part_0055
    cutsR0X11T10Batch_part_0058)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0060 : CutBatch := (.branch cutsR0X11T10Batch_part_0052
    cutsR0X11T10Batch_part_0059)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0061 : CutBatch := (.branch cutsR0X11T10Batch_part_0045
    cutsR0X11T10Batch_part_0060)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0062 : CutBatch := (.branch cutsR0X11T10Batch_part_0030
    cutsR0X11T10Batch_part_0061)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0063 : CutBatch := (.leaf [
                4010721, 4010730, 3900139, 1901291, 1815275, 1913579, 1924843, 2491124,
                1868532, 1880820, 2634056, 5059137, 396872, 527944, 659016])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0064 : CutBatch := (.leaf [
                888392, 2634312, 3813960, 858698, 6107722, 6111818, 3912429, 1913586, 3549441,
                2500936, 4866440, 5095816, 2896616, 4594410, 4004586, 3990257])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0065 : CutBatch := (.branch cutsR0X11T10Batch_part_0063
    cutsR0X11T10Batch_part_0064)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0066 : CutBatch := (.leaf [
                764096, 4073664, 768192, 941248, 262368, 458976, 753888, 917728, 3612896,
                762080, 925920, 768224, 932064, 941280, 506086])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0067 : CutBatch := (.leaf [
                768230, 932070, 769254, 933094, 941286, 2432262, 462112, 2556224, 464198,
                496966, 595270, 922950, 506182, 6175046, 605510, 933190])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0068 : CutBatch := (.branch cutsR0X11T10Batch_part_0066
    cutsR0X11T10Batch_part_0067)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0069 : CutBatch := (.branch cutsR0X11T10Batch_part_0065
    cutsR0X11T10Batch_part_0068)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0070 : CutBatch := (.leaf [
                6179142, 459079, 491847, 917831, 950599, 3610951, 497991, 923975, 956743,
                506183, 932167, 964935, 933191, 965959, 979271])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0071 : CutBatch := (.leaf [
                2636105, 3782985, 3785033, 769446, 498087, 760231, 2005415, 769447, 966055,
                974247, 956842, 638378, 966058, 970154, 532008, 3785257])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0072 : CutBatch := (.branch cutsR0X11T10Batch_part_0070
    cutsR0X11T10Batch_part_0071)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0073 : CutBatch := (.leaf [
                2703914, 2736682, 2870829, 772292, 6211908, 3604809, 524617, 6015524, 3612198,
                3750438, 2865702, 3750442, 597188, 761028, 772324, 6211812])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0074 : CutBatch := (.leaf [
                974052, 772326, 2763008, 2564391, 4798791, 597540, 761380, 2869799, 1554528,
                3815520, 1980512, 1719392, 1981536, 1986656, 1718528, 1718531])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0075 : CutBatch := (.branch cutsR0X11T10Batch_part_0073
    cutsR0X11T10Batch_part_0074)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0076 : CutBatch := (.branch cutsR0X11T10Batch_part_0072
    cutsR0X11T10Batch_part_0075)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0077 : CutBatch := (.branch cutsR0X11T10Batch_part_0069
    cutsR0X11T10Batch_part_0076)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0078 : CutBatch := (.leaf [
                1784067, 2838787, 1311008, 2556192, 1784131, 6175043, 1890627, 1988931,
                2021699, 3040579, 2024771, 2027843, 1784136, 4096329, 1620512])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0079 : CutBatch := (.leaf [
                1817120, 1820192, 1555104, 1817248, 1818272, 3652259, 4045481, 3750570,
                1653425, 1817265, 1821361, 2971907, 1992195, 1985034, 1992202, 2832931])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0080 : CutBatch := (.branch cutsR0X11T10Batch_part_0078
    cutsR0X11T10Batch_part_0079)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0081 : CutBatch := (.leaf [
                3783209, 2734634, 5840432, 6004272, 4966960, 591370, 820746, 6201961, 4110953,
                965226, 6012528, 3414245, 2930918, 837862, 5873957])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0082 : CutBatch := (.leaf [
                2930982, 2990375, 2931014, 4012358, 6080838, 4016454, 5072198, 5028167,
                5032454, 663048, 6102566, 1919526, 1919530, 2969130, 2963651, 2963779])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0083 : CutBatch := (.branch cutsR0X11T10Batch_part_0081
    cutsR0X11T10Batch_part_0082)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0084 : CutBatch := (.branch cutsR0X11T10Batch_part_0080
    cutsR0X11T10Batch_part_0083)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0085 : CutBatch := (.leaf [
                538950, 606534, 835910, 868678, 639402, 2734374, 2734406, 3549761, 1911361,
                3549770, 1878602, 1911370, 2929226, 2933322, 6121034])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0086 : CutBatch := (.leaf [
                5063244, 5096012, 2929386, 1926890, 3977970, 1926898, 910929, 3546817, 499393,
                4103873, 504513, 966337, 537288, 668360, 3818184, 504522])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0087 : CutBatch := (.branch cutsR0X11T10Batch_part_0085
    cutsR0X11T10Batch_part_0086)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0088 : CutBatch := (.leaf [
                4731594, 540362, 3818188, 5154945, 960769, 960772, 1452321, 5024040, 5089576,
                6153512, 3975496, 3975497, 5122377, 4091273, 4090250, 976296])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0089 : CutBatch := (.leaf [
                2929065, 908844, 910920, 1880649, 1946185, 1959497, 1880653, 3027657, 5139146,
                3041996, 6107858, 5062017, 2637194, 2964874, 4078986, 3031434])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0090 : CutBatch := (.branch cutsR0X11T10Batch_part_0088
    cutsR0X11T10Batch_part_0089)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0091 : CutBatch := (.branch cutsR0X11T10Batch_part_0087
    cutsR0X11T10Batch_part_0090)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0092 : CutBatch := (.branch cutsR0X11T10Batch_part_0084
    cutsR0X11T10Batch_part_0091)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0093 : CutBatch := (.branch cutsR0X11T10Batch_part_0077
    cutsR0X11T10Batch_part_0092)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0094 : CutBatch := (.leaf [
                868033, 5059274, 5124810, 868042, 933578, 6111946, 3031754, 540364, 868044,
                933580, 6111948, 934604, 5914885, 901381, 905477])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0095 : CutBatch := (.leaf [
                672325, 901701, 905797, 664261, 672453, 2765522, 672466, 596289, 3746120,
                3752264, 606760, 664128, 904777, 629322, 1688138, 3807821])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0096 : CutBatch := (.branch cutsR0X11T10Batch_part_0094
    cutsR0X11T10Batch_part_0095)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0097 : CutBatch := (.leaf [
                675405, 639569, 3614752, 2963488, 2562273, 2935047, 6105408, 5138752, 2935112,
                1874343, 2024871, 4014634, 4827465, 2732457, 635465])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0098 : CutBatch := (.leaf [
                839241, 839242, 872010, 839245, 872017, 4005569, 2966225, 402130, 860882,
                5871937, 5876033, 4017473, 3774881, 925984, 4824609, 5053985])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0099 : CutBatch := (.branch cutsR0X11T10Batch_part_0097
    cutsR0X11T10Batch_part_0098)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0100 : CutBatch := (.branch cutsR0X11T10Batch_part_0096
    cutsR0X11T10Batch_part_0099)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0101 : CutBatch := (.leaf [
                235841, 630081, 859457, 3381761, 840200, 937284, 334149, 5089609, 910665,
                945481, 6154634, 4091274, 436897, 469668, 436901])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0102 : CutBatch := (.leaf [
                633509, 636581, 633557, 436981, 2985217, 5094658, 2854241, 100961, 887393,
                888417, 461412, 888424, 3244651, 2884203, 2887275, 754315])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0103 : CutBatch := (.branch cutsR0X11T10Batch_part_0101
    cutsR0X11T10Batch_part_0102)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0104 : CutBatch := (.leaf [
                3605139, 4653811, 2556660, 901185, 539266, 463586, 459396, 331457, 954049,
                4106945, 3056326, 329857, 540290, 965826, 1311462, 1999590])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0105 : CutBatch := (.leaf [
                3056358, 2007798, 2003650, 1583813, 1941761, 5898635, 774795, 4719244, 656012,
                672396, 754420, 1941825, 6144394, 3482305, 1385162, 1581770])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0106 : CutBatch := (.branch cutsR0X11T10Batch_part_0104
    cutsR0X11T10Batch_part_0105)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0107 : CutBatch := (.branch cutsR0X11T10Batch_part_0103
    cutsR0X11T10Batch_part_0106)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0108 : CutBatch := (.branch cutsR0X11T10Batch_part_0100
    cutsR0X11T10Batch_part_0107)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0109 : CutBatch := (.leaf [
                6095596, 632993, 636065, 2632004, 5876417, 434913, 2632420, 538353, 2663137,
                636321, 865697, 871841, 3582497, 2632228, 3582501])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0110 : CutBatch := (.leaf [
                3680810, 639680, 2632388, 535249, 2632433, 3708128, 1676512, 1688800, 2966752,
                1920224, 1622592, 1689152, 1689159, 3784736, 2468001, 2960833])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0111 : CutBatch := (.branch cutsR0X11T10Batch_part_0109
    cutsR0X11T10Batch_part_0110)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0112 : CutBatch := (.leaf [
                2802240, 2805312, 2632257, 3779137, 2736705, 4664942, 2805440, 2730706,
                2796242, 2805458, 4900576, 2466529, 4894451, 3030080, 979136])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0113 : CutBatch := (.leaf [
                933408, 933410, 918054, 979648, 4074181, 979654, 3031761, 918246, 3670769,
                918257, 3031793, 4080374, 1976480, 1977024, 922306, 2028226])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0114 : CutBatch := (.branch cutsR0X11T10Batch_part_0112
    cutsR0X11T10Batch_part_0113)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0115 : CutBatch := (.branch cutsR0X11T10Batch_part_0111
    cutsR0X11T10Batch_part_0114)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0116 : CutBatch := (.leaf [
                895105, 922157, 3036881, 895713, 895716, 901860, 4074213, 688881, 5948145,
                3036913, 3025654, 3036918, 4074186, 872833, 905601])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0117 : CutBatch := (.leaf [
                1714881, 4008641, 1921729, 2020033, 4008650, 5067468, 1915969, 900161, 965697,
                3030336, 1948994, 2026178, 4528448, 5118272, 5094794, 2852397])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0118 : CutBatch := (.branch cutsR0X11T10Batch_part_0116
    cutsR0X11T10Batch_part_0117)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0119 : CutBatch := (.leaf [
                6138442, 6144586, 3031616, 901700, 3031776, 4080370, 700138, 3649891, 3540325,
                3376489, 558441, 564585, 2535875, 1450437, 1449419, 2661929])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0120 : CutBatch := (.leaf [
                564779, 4424238, 2770537, 573035, 2834027, 738923, 3650211, 2601643, 3817139,
                2694601, 2768483, 565543, 4104775, 2601637, 230693, 3751600])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0121 : CutBatch := (.branch cutsR0X11T10Batch_part_0119
    cutsR0X11T10Batch_part_0120)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0122 : CutBatch := (.branch cutsR0X11T10Batch_part_0118
    cutsR0X11T10Batch_part_0121)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0123 : CutBatch := (.branch cutsR0X11T10Batch_part_0115
    cutsR0X11T10Batch_part_0122)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0124 : CutBatch := (.branch cutsR0X11T10Batch_part_0108
    cutsR0X11T10Batch_part_0123)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0125 : CutBatch := (.branch cutsR0X11T10Batch_part_0093
    cutsR0X11T10Batch_part_0124)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T10Batch_part_0126 : CutBatch := (.branch cutsR0X11T10Batch_part_0062
    cutsR0X11T10Batch_part_0125)

noncomputable def cutsR0X11T10Batch : CutBatch := cutsR0X11T10Batch_part_0126
/-- Ordered certificate data `cutsR0X11T10` for the quad cut8r0x11b case. -/
noncomputable def cutsR0X11T10 : List Nat := cutsR0X11T10Batch.toList
/-- Balanced list of cuts `cutsR0X11T11Batch` for the quad cut8r0x11b case. -/
noncomputable def cutsR0X11T11Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.leaf [
            4003363, 2954961, 3074403, 3020465, 2004675, 2015947, 2397909, 2959054, 370982,
            600358, 331494, 2017474, 5032226, 362790, 592166, 527718, 953702, 967014, 2010630,
            2017954, 3066534, 537259, 4108971])
          (.leaf [
            967339, 978114, 639654, 970406, 904902, 6133447, 3673250, 2624709, 2952389,
            2985157, 2965701, 2998469, 4050080, 873669, 906437, 2994306, 3059202, 5647714,
            4105739, 3768611, 2693412, 2693476, 2693481]))
        (.branch
          (.leaf [
            3904973, 3911181, 2870798, 3067406, 2857678, 2870990, 2922788, 2935076, 1947680,
            472321, 3713351, 885792, 4654337, 4089120, 921895, 332167, 3966656, 2626690,
            2634050, 2637124, 868708, 3581380, 2598340])
          (.leaf [
            2602436, 2496034, 2627266, 2397892, 5772996, 2631364, 4007620, 2966212, 2598628,
            501486, 2888834, 2535874, 2299339, 5445059, 1643979, 3918283, 595301, 2856395,
            3921422, 3347811, 3905995, 2860558, 3921550, 2872976])))
      (.branch
        (.branch
          (.leaf [
            1824494, 1824496, 1749748, 1815284, 1824500, 3840361, 2872681, 2869673, 5937609,
            3905993, 2872777, 2791883, 2872841, 3921419, 4105742, 4118030, 2872969, 2863755,
            3921547, 3911309, 5942928, 2862736, 6205072])
          (.leaf [
            3069584, 6217360, 1999540, 3007780, 2427200, 2885952, 2894144, 2894400, 661061,
            1349192, 792136, 796232, 3779146, 3942986, 3952202, 2427616, 2886368, 2894560,
            2565864, 796392, 801512, 2427626, 3934954, 3952362]))
        (.branch
          (.leaf [
            3483378, 2729714, 2893554, 2730738, 2894578, 2903794, 801519, 1311872, 469736,
            928488, 4078312, 943328, 99591, 1888544, 1986848, 943399, 829767, 3002760, 820647,
            1934760, 919239, 2998664, 2623176])
          (.leaf [
            2634434, 1913548, 2500302, 1913553, 6107596, 1585868, 1917644, 1913550, 1582838,
            436711, 438762, 3640582, 4001030, 2964742, 1554497, 3651777, 5060801, 4013249,
            506050, 3647745, 3651841, 2603266, 2603270, 1550657]))))
    (.branch
      (.branch
        (.branch
          (.leaf [
            2730311, 1550664, 2992456, 1949000, 1981768, 3042632, 3034439, 3034432, 4052358,
            4014342, 429319, 436487, 1753478, 1950086, 4019590, 2959752, 2965896, 2970818,
            2637062, 3811713, 1943946, 2637510, 2637512])
          (.leaf [
            3811585, 4031904, 5018025, 5083564, 6120870, 2950568, 6154668, 2663879, 2860487,
            6014407, 763399, 1410659, 1246851, 741604, 776711, 1081987, 668324, 4928228,
            1778407, 3065422, 3059378, 4391491, 1409603]))
        (.branch
          (.leaf [
            1415747, 1617477, 3900041, 843111, 2872775, 775815, 3343075, 197362, 1245940,
            741668, 3818791, 738599, 6014247, 741671, 2871591, 3985703, 776487, 842023,
            5037351, 2835815, 3982695, 2939239, 738665])
          (.leaf [
            3982697, 842089, 2806215, 2871751, 2871753, 733828, 776848, 393972, 721652,
            733940, 760099, 771591, 1650085, 4823491, 1822153, 2870793, 1822345, 2805390,
            2870926, 3067534, 3919504, 1822409, 2870996, 1445220])))
      (.branch
        (.branch
          (.leaf [
            5845604, 641641, 1445508, 1445515, 1740427, 593572, 954036, 2795979, 4391497,
            3906185, 841061, 688709, 4118094, 460004, 722148, 735460, 760096, 263463, 558375,
            754983, 820519, 762151, 3973415])
          (.leaf [
            722276, 558439, 722279, 820583, 1081705, 1605993, 1868137, 1607017, 1869161,
            756135, 460388, 722532, 735844, 67175, 263783, 460391, 722535, 264807, 461415,
            723559, 729703, 735847, 1312361, 1771115]))
        (.branch
          (.leaf [
            3809575, 2820519, 690631, 466211, 467237, 2906532, 5710437, 466627, 2760387,
            670403, 3613381, 270025, 3612361, 467657, 232142, 3613395, 1312037, 826857,
            892393, 1959401, 1312357, 1855140, 1958573])
          (.leaf [
            1953455, 571616, 800992, 5159136, 804064, 967904, 975072, 833765, 571680, 833829,
            5710119, 571687, 2930983, 4110848, 4110855, 3073735, 3050190, 4700773, 957138,
            4817125, 827081, 2772195, 4038083, 5034695])))))

/-- Ordered certificate data `cutsR0X11T11` for the quad cut8r0x11b case. -/
noncomputable def cutsR0X11T11 : List Nat := cutsR0X11T11Batch.toList
/-- Balanced list of cuts `cutsR0X11T12Batch` for the quad cut8r0x11b case. -/
noncomputable def cutsR0X11T12Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              437570, 3747138, 603458, 2703808, 603586, 3749322, 3949284, 3685102, 4590084,
              3514084, 2761986, 3817856, 1713538, 1451400, 1484168, 1713544, 672480, 2762466,
              1713896, 534252, 1713900, 672492, 5713543, 5714568, 405137])
            (.leaf [
              396017, 762349, 4498029, 264815, 501159, 762284, 501319, 1811020, 395905,
              631203, 893539, 470659, 4666036, 5711267, 1415331, 5050661, 463144, 5707171,
              4002373, 4002377, 6166051, 460035, 165283, 460195, 951715, 955811]))
          (.branch
            (.leaf [
              965027, 460200, 165411, 165421, 922151, 1816835, 1905285, 4068579, 3020199,
              3020327, 4665607, 5093799, 3548781, 3912301, 3548783, 2863763, 1946221, 864901,
              761490, 1519872, 402848, 766541, 468576, 766610, 1938020, 4665965])
            (.leaf [
              5640851, 405029, 1817235, 4665793, 506578, 930529, 930220, 4596172, 5124481,
              5120556, 396022, 4666049, 363052, 2296367, 363084, 363089, 2951761, 2960977,
              3545805, 3611344, 4666069, 2951921, 5049074, 2961701, 2955813, 4069933])))
        (.branch
          (.branch
            (.leaf [
              864933, 4012786, 4012789, 4004390, 303495, 369031, 1974663, 370055, 927111,
              5123463, 5124513, 927143, 927148, 303655, 369191, 1974823, 4564519, 927271,
              4075047, 303660, 1417772, 370220, 927276, 4075052, 927277, 369223])
            (.leaf [
              1417804, 1417809, 4633217, 4665985, 5091969, 5715585, 5094017, 5713554, 1516210,
              5715636, 5092033, 403149, 471797, 4662535, 896647, 899719, 438561, 897313,
              898337, 438785, 471553, 897537, 472577, 898561, 899585, 438793]))
          (.branch
            (.leaf [
              897545, 898569, 438921, 897673, 898697, 438928, 471696, 897680, 472720, 898704,
              899728, 472752, 897737, 897744, 396014, 471760, 2894978, 2704064, 5917378,
              2895586, 2703968, 3818080, 3820128, 606931, 2769619, 674515])
            (.leaf [
              363236, 789220, 3050096, 569866, 2894913, 2894977, 667329, 639040, 740416,
              740480, 740482, 635168, 639328, 3883360, 740704, 639330, 3883362, 740706,
              740708, 637289, 639584, 1688162, 639595, 2833067, 4731584, 2906242]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              2567908, 471556, 2895585, 2763905, 2770209, 2769188, 2568713, 2835044, 4119152,
              4096656, 3076755, 1704001, 5900580, 395785, 4073570, 3058018, 267746, 5117410,
              926178, 3056290, 2828971, 4106923, 6216363, 3057794, 3058020, 3058338])
            (.leaf [
              2009764, 465187, 198948, 465251, 200036, 724324, 953700, 727396, 956772,
              3070308, 465257, 2198116, 462443, 3018351, 2828644, 4068994, 4069007, 4069011,
              928418, 1780388, 3070628, 2028212, 735587, 538985, 1587817, 1983087]))
          (.branch
            (.leaf [
              940708, 537289, 4076143, 968834, 602835, 3617064, 402920, 3060392, 1938063,
              936546, 5159335, 3617063, 801127, 799207, 1775328, 268001, 792289, 795361,
              467694, 464627, 5510209, 800993, 2564545, 795073, 801217, 631234])
            (.leaf [
              801223, 637454, 464481, 5714380, 4665868, 805953, 3784802, 806017, 806018,
              2837826, 740676, 639490, 1587715, 637443, 639491, 635396, 1587811, 637539,
              1688163, 2636400, 637552, 639600, 733508, 733513, 735593, 539147])))
        (.branch
          (.branch
            (.leaf [
              3675746, 3446370, 2565744, 3446402, 2397843, 3937345, 4993252, 4698407, 4665735,
              4698503, 4960647, 4700551, 4962695, 4963719, 4698505, 3914247, 3914252, 3937921,
              2889346, 2892865, 2893441, 4990594, 4993671, 4597384, 5707137, 5678739])
            (.leaf [
              164298, 295370, 393674, 300490, 398794, 402890, 3835430, 295466, 33326, 295470,
              492078, 786990, 296494, 493102, 788014, 501294, 796206, 802350, 463441, 791121,
              801361, 399050, 628426, 635594, 399054, 463569]))
          (.branch
            (.leaf [
              463570, 788206, 802542, 132849, 460529, 493297, 463601, 496369, 1839857, 506609,
              801521, 802545, 463602, 791282, 463606, 693569, 1680938, 697898, 708138, 301384,
              2496970, 2464330, 1746440, 1350154, 2726410, 1680906])
            (.leaf [
              2795048, 1746480, 234823, 134535, 232839, 691591, 233863, 695687, 793994,
              2265511, 164266, 852394, 857514, 787018, 852554, 1925706, 2905676, 197197,
              557645, 623181, 852557, 563789, 2955853, 1689165, 869965, 4017741])))))
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              707153, 234151, 794282, 859818, 877226, 234156, 791212, 794284, 201389, 561837,
              856749, 563885, 858797, 870061, 465586, 563890, 793266, 858802, 572082, 801458,
              804530, 870066, 877234, 2232007, 167623])
            (.leaf [
              691911, 168647, 692935, 693959, 164554, 721610, 852682, 726730, 857802, 875210,
              2232012, 691916, 692940, 131789, 164557, 197325, 852685, 168653, 201421,
              2953933, 202445, 857805, 858829, 692945, 197330, 459474]))
          (.branch
            (.leaf [
              688850, 852690, 465618, 694994, 858834, 703186, 1915602, 874194, 201429, 398037,
              463573, 856789, 400085, 465621, 858837, 864981, 867029, 2793132, 629421, 629426,
              2792114, 2805426, 2724557, 637653, 841263, 3309987])
            (.leaf [
              3969573, 2922031, 3969605, 2975301, 823889, 393637, 537061, 131653, 524869,
              852549, 528965, 868933, 537253, 537263, 639666, 3835440, 405066, 3945034,
              3343782, 3835302, 3840422, 2295309, 2786829, 2791949, 1738285, 634442])))
        (.branch
          (.branch
            (.leaf [
              635466, 806474, 563782, 2901578, 1282599, 703057, 2905612, 2955461, 3943818,
              2895404, 2895436, 2701006, 1653454, 1510134, 5769974, 1587958, 702177, 472822,
              5672652, 5902028, 4863692, 3575041, 396680, 429448, 429505, 429512])
            (.leaf [
              3807616, 432588, 2523528, 2523880, 3572460, 3676192, 2627777, 694465, 2801857,
              5773696, 2627969, 465345, 525036, 538348, 2798977, 4099777, 4110017, 4117185,
              4110024, 4852429, 3947219, 2886390, 428781, 2014465, 3640641, 3637633]))
          (.branch
            (.leaf [
              1552844, 5734913, 5931521, 950785, 4898305, 966145, 972289, 496136, 954888,
              966152, 634378, 131596, 393740, 2589196, 688652, 397836, 496140, 692748, 504332,
              700940, 704012, 405005, 708208, 1756720, 100680, 4819272])
            (.leaf [
              66280, 623336, 2733800, 493896, 3652193, 3640648, 1704320, 2589064, 806634,
              702721, 703745, 2589132, 704008, 1442318, 1540622, 3547716, 2564676, 4665924,
              4698692, 4700740, 3584588, 3814988, 2564836, 500452, 506596, 500466]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              506610, 438788, 438796, 3651140, 1521228, 1719885, 2568645, 472644, 401764,
              401770, 471499, 3584580, 3547722, 401995, 467531, 471627, 5546564, 435780,
              2297153, 265544, 495009, 3848321, 2768266, 504266, 504330, 1749518])
            (.leaf [
              506273, 506445, 4040963, 400646, 3877224, 3056066, 264678, 395750, 401894,
              3879400, 2823791, 404136, 2992808, 3056302, 3410607, 395951, 2820783, 402095,
              2826927, 733871, 958690, 4037895, 467399, 893383, 4458978, 369127]))
          (.branch
            (.leaf [
              3050146, 4038311, 6200999, 5172903, 1449640, 1941160, 670818, 932962, 1986658,
              658082, 971426, 923107, 1941128, 4038324, 4048359, 4048366, 2989710, 4045383,
              899662, 978578, 898311, 504456, 900744, 1608174, 2984430, 767107])
            (.leaf [
              3770819, 1804739, 3919299, 2722286, 2858627, 774798, 3074407, 5069157, 5069159,
              1787367, 5069451, 1282693, 2858435, 908878, 630915, 463076, 464132, 472327,
              767239, 768263, 675107, 1985827, 938275, 463140, 1675556, 637220])))
        (.branch
          (.branch
            (.leaf [
              463143, 1610023, 1741095, 1806631, 571687, 702759, 768295, 1754407, 3917095,
              1824039, 664003, 709065, 774601, 1824201, 570855, 701927, 706023, 431592,
              706025, 926275, 1981001, 663171, 3071623, 769672, 4756105, 660105])
            (.leaf [
              4952713, 1721993, 2868873, 774793, 668302, 757988, 758052, 773412, 766404,
              2734371, 5017893, 631331, 627241, 166447, 467040, 630880, 794720, 637024,
              800864, 805984, 571648, 962976, 401856, 1315267, 467488, 631328]))
          (.branch
            (.leaf [
              637472, 1315363, 463395, 627235, 467491, 637475, 3412526, 402048, 565888,
              795264, 959104, 569984, 799360, 963200, 804480, 968320, 975488, 1315459, 791171,
              795267, 963213, 1315470, 1446542, 1806990, 3547790, 3908238])
            (.leaf [
              2364049, 3917255, 430373, 832805, 472360, 767272, 430725, 767624, 430729,
              571017, 767625, 467235, 631075, 860451, 2963747, 2975013, 2930984, 2940200,
              266697, 2940392, 266793, 2963715, 2974981, 3041699, 941543, 3969577]))))))

/-- Ordered certificate data `cutsR0X11T12` for the quad cut8r0x11b case. -/
noncomputable def cutsR0X11T12 : List Nat := cutsR0X11T12Batch.toList
/-- Balanced list of cuts `cutsR0X11T13Batch` for the quad cut8r0x11b case. -/
noncomputable def cutsR0X11T13Batch_part_0000 : CutBatch := (.leaf [
                1519937, 3912362, 1614510, 368206, 568910, 6005417, 6136489, 5103273, 330416,
                559792, 567984, 5507364, 4032804, 5087524, 932234])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0001 : CutBatch := (.leaf [
                1946357, 630473, 302800, 566992, 804292, 2593321, 568878, 2670128, 2670160,
                496265, 502416, 496273, 2659025, 2229577, 4041130, 1544750])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0002 : CutBatch := (.branch cutsR0X11T13Batch_part_0000
    cutsR0X11T13Batch_part_0001)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0003 : CutBatch := (.leaf [
                2593358, 3707470, 2593361, 4756174, 2659026, 601575, 528873, 496110, 567821,
                371239, 600615, 601639, 567853, 561710, 365103])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0004 : CutBatch := (.leaf [
                496175, 594479, 503343, 601647, 3751471, 567856, 365135, 496207, 503375,
                365137, 561745, 529065, 529071, 2992589, 3708493, 4036173])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0005 : CutBatch := (.branch cutsR0X11T13Batch_part_0003
    cutsR0X11T13Batch_part_0004)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0006 : CutBatch := (.branch cutsR0X11T13Batch_part_0002
    cutsR0X11T13Batch_part_0005)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0007 : CutBatch := (.leaf [
                4048461, 4046414, 4048462, 4041125, 4013637, 4046405, 6154821, 6166093,
                4081229, 5080485, 2229701, 4523461, 4687301, 5080517, 2429381])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0008 : CutBatch := (.leaf [
                2593221, 2986437, 2658761, 2658825, 496197, 2986565, 6132302, 5745285,
                4696718, 4762254, 6197705, 6211017, 886349, 132686, 886350, 3870383])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0009 : CutBatch := (.branch cutsR0X11T13Batch_part_0007
    cutsR0X11T13Batch_part_0008)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0010 : CutBatch := (.leaf [
                3020327, 1351182, 566798, 1282377, 232905, 1282570, 2428590, 3713710, 134889,
                2916809, 2923977, 3048105, 3055305, 234217, 889577])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0011 : CutBatch := (.leaf [
                1941225, 234224, 2006774, 368208, 368336, 569040, 368338, 568846, 3280553,
                3707568, 494880, 100800, 297408, 298432, 502272, 297504])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0012 : CutBatch := (.branch cutsR0X11T13Batch_part_0010
    cutsR0X11T13Batch_part_0011)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0013 : CutBatch := (.branch cutsR0X11T13Batch_part_0009
    cutsR0X11T13Batch_part_0012)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0014 : CutBatch := (.branch cutsR0X11T13Batch_part_0006
    cutsR0X11T13Batch_part_0013)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0015 : CutBatch := (.leaf [
                494112, 501280, 297518, 363054, 5613102, 495264, 495273, 496297, 496305,
                298720, 331488, 495328, 337632, 501472, 502496])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0016 : CutBatch := (.leaf [
                495337, 298734, 502512, 501489, 495349, 888565, 900853, 3709485, 2661073,
                564946, 3718670, 4079150, 4081198, 498223, 4759117, 236237])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0017 : CutBatch := (.branch cutsR0X11T13Batch_part_0015
    cutsR0X11T13Batch_part_0016)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0018 : CutBatch := (.leaf [
                564941, 470409, 887204, 231849, 493993, 499113, 363049, 370220, 297517,
                3017261, 3024429, 368201, 369225, 368265, 503433])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0019 : CutBatch := (.leaf [
                437900, 499341, 564877, 573069, 3514002, 3714706, 566989, 468716, 894701,
                3709421, 572910, 572943, 1977895, 4081197, 572975, 573007])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0020 : CutBatch := (.branch cutsR0X11T13Batch_part_0018
    cutsR0X11T13Batch_part_0019)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0021 : CutBatch := (.branch cutsR0X11T13Batch_part_0017
    cutsR0X11T13Batch_part_0020)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0022 : CutBatch := (.leaf [
                236205, 891565, 4038317, 2661071, 1650257, 563924, 531520, 564352, 531968,
                564736, 573952, 532064, 401088, 4588609, 3540161])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0023 : CutBatch := (.leaf [
                3540162, 2164097, 3835265, 2787713, 853382, 821729, 100961, 821857, 822881,
                4000364, 3967599, 396993, 5032687, 2950530, 400098, 439014])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0024 : CutBatch := (.branch cutsR0X11T13Batch_part_0022
    cutsR0X11T13Batch_part_0023)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0025 : CutBatch := (.leaf [
                833267, 853186, 4621670, 722278, 734566, 1770886, 874886, 5965195, 1873519,
                1915266, 5027307, 2561644, 5997922, 2865602, 2865762, 2831716])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0026 : CutBatch := (.leaf [
                1283524, 1480132, 6075851, 6086091, 2332260, 3022436, 2856558, 1873518,
                232036, 920164, 4068996, 394950, 233171, 603878, 1482244, 1972964])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0027 : CutBatch := (.branch cutsR0X11T13Batch_part_0025
    cutsR0X11T13Batch_part_0026)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0028 : CutBatch := (.branch cutsR0X11T13Batch_part_0024
    cutsR0X11T13Batch_part_0027)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0029 : CutBatch := (.branch cutsR0X11T13Batch_part_0021
    cutsR0X11T13Batch_part_0028)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0030 : CutBatch := (.branch cutsR0X11T13Batch_part_0014
    cutsR0X11T13Batch_part_0029)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0031 : CutBatch := (.leaf [
                1971330, 1214082, 1967746, 3020418, 936692, 2524258, 951394, 3060834, 3060866,
                3060867, 3055108, 951938, 951939, 979588, 969379])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0032 : CutBatch := (.leaf [
                979620, 979636, 969443, 3066613, 2006692, 2006704, 957156, 2028260, 3055044,
                4109764, 787554, 6042722, 3072098, 3054722, 3072130, 3072131])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0033 : CutBatch := (.branch cutsR0X11T13Batch_part_0031
    cutsR0X11T13Batch_part_0032)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0034 : CutBatch := (.leaf [
                956707, 3055106, 826978, 3579586, 827074, 833218, 3579588, 3579598, 827091,
                6010212, 4970852, 2858436, 6010308, 1777252, 2858596])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0035 : CutBatch := (.leaf [
                1825380, 1989220, 776811, 842347, 2701934, 2869870, 3997987, 963940, 4119908,
                5027175, 5168580, 6069703, 6075847, 3749323, 3061195, 3918283])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0036 : CutBatch := (.branch cutsR0X11T13Batch_part_0034
    cutsR0X11T13Batch_part_0035)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0037 : CutBatch := (.branch cutsR0X11T13Batch_part_0033
    cutsR0X11T13Batch_part_0036)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0038 : CutBatch := (.leaf [
                5032395, 3066315, 3071435, 3073483, 4967019, 4428462, 5149358, 4115118,
                1990372, 1886958, 1821427, 838387, 936691, 3060962, 3061410])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0039 : CutBatch := (.leaf [
                4109991, 833223, 796098, 537698, 530018, 5807716, 564848, 574064, 3578978,
                433283, 2530755, 2629123, 2629219, 574057, 770665, 771689])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0040 : CutBatch := (.branch cutsR0X11T13Batch_part_0038
    cutsR0X11T13Batch_part_0039)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0041 : CutBatch := (.leaf [
                571044, 2531011, 2725474, 4990017, 3710180, 3939556, 3949796, 4597057,
                2397794, 3579495, 2661991, 3716711, 3909226, 3448432, 5000866, 3950244])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0042 : CutBatch := (.leaf [
                3946151, 2901671, 2668211, 2728626, 3919538, 1689159, 1685159, 1689255,
                1614514, 1689266, 1820338, 2836512, 4523331, 2701696, 641409, 2771329])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0043 : CutBatch := (.branch cutsR0X11T13Batch_part_0041
    cutsR0X11T13Batch_part_0042)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0044 : CutBatch := (.branch cutsR0X11T13Batch_part_0040
    cutsR0X11T13Batch_part_0043)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0045 : CutBatch := (.branch cutsR0X11T13Batch_part_0037
    cutsR0X11T13Batch_part_0044)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0046 : CutBatch := (.leaf [
                675201, 633219, 1517962, 3886497, 3778979, 2425260, 623020, 633260, 1512970,
                2556428, 2701856, 3684906, 2701868, 3647914, 3885601])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0047 : CutBatch := (.leaf [
                2702496, 6113441, 2701824, 3020359, 628301, 328205, 1313026, 362754, 368898,
                369986, 664898, 666946, 3944773, 2898245, 863560, 961864])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0048 : CutBatch := (.branch cutsR0X11T13Batch_part_0046
    cutsR0X11T13Batch_part_0047)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0049 : CutBatch := (.leaf [
                977224, 370018, 370026, 2765194, 863688, 4599242, 2567626, 2960842, 2961866,
                2963914, 808545, 2974314, 808673, 363234, 363240])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0050 : CutBatch := (.leaf [
                401792, 668032, 2762114, 402826, 3056264, 265473, 959749, 733504, 468325,
                402821, 303496, 733632, 963013, 965061, 977352, 733642])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0051 : CutBatch := (.branch cutsR0X11T13Batch_part_0049
    cutsR0X11T13Batch_part_0050)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0052 : CutBatch := (.branch cutsR0X11T13Batch_part_0048
    cutsR0X11T13Batch_part_0051)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0053 : CutBatch := (.leaf [
                874954, 664192, 729728, 742016, 762508, 774796, 973454, 3812778, 2765226,
                4599245, 3837537, 2898533, 462442, 4984426, 2952810])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0054 : CutBatch := (.leaf [
                2964074, 265921, 303810, 664258, 665282, 297669, 461509, 756421, 789189,
                468677, 763589, 796357, 768709, 801477, 810693, 364234])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0055 : CutBatch := (.branch cutsR0X11T13Batch_part_0053
    cutsR0X11T13Batch_part_0054)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0056 : CutBatch := (.leaf [
                397002, 462538, 659146, 790218, 405194, 470730, 667338, 798410, 471754,
                668362, 799434, 670410, 801482, 807626, 370379, 402124])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0057 : CutBatch := (.leaf [
                664268, 668364, 405197, 667341, 668365, 405198, 470734, 471758, 462547,
                790227, 801491, 6032101, 363254, 789238, 798454, 3914373])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0058 : CutBatch := (.branch cutsR0X11T13Batch_part_0056
    cutsR0X11T13Batch_part_0057)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0059 : CutBatch := (.branch cutsR0X11T13Batch_part_0055
    cutsR0X11T13Batch_part_0058)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0060 : CutBatch := (.branch cutsR0X11T13Batch_part_0052
    cutsR0X11T13Batch_part_0059)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0061 : CutBatch := (.branch cutsR0X11T13Batch_part_0045
    cutsR0X11T13Batch_part_0060)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0062 : CutBatch := (.branch cutsR0X11T13Batch_part_0030
    cutsR0X11T13Batch_part_0061)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0063 : CutBatch := (.leaf [
                1411821, 3813703, 2961735, 872775, 2994535, 3550570, 1712519, 732586, 733610,
                741802, 2502059, 462433, 703105, 3848851, 3848929])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0064 : CutBatch := (.leaf [
                2898661, 732906, 863978, 809706, 875242, 877290, 3506925, 2818797, 3878637,
                3848947, 867059, 874227, 877299, 2800372, 2833140, 743156])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0065 : CutBatch := (.branch cutsR0X11T13Batch_part_0063
    cutsR0X11T13Batch_part_0064)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0066 : CutBatch := (.leaf [
                1683818, 1847754, 467457, 696833, 702977, 796165, 405002, 634378, 667146,
                798218, 635402, 668170, 799242, 675338, 806410])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0067 : CutBatch := (.leaf [
                807434, 370187, 402955, 632331, 894475, 405003, 634379, 896523, 635403,
                897547, 904715, 262668, 655884, 664076, 360973, 393741])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0068 : CutBatch := (.branch cutsR0X11T13Batch_part_0066
    cutsR0X11T13Batch_part_0067)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0069 : CutBatch := (.branch cutsR0X11T13Batch_part_0065
    cutsR0X11T13Batch_part_0068)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0070 : CutBatch := (.leaf [
                655885, 405005, 667149, 668173, 471566, 799246, 801294, 303664, 696880,
                697904, 6044270, 703088, 801392, 808560, 405226])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0071 : CutBatch := (.leaf [
                799466, 2502379, 393965, 3879661, 3879662, 3945198, 3881710, 6044398, 3955438,
                361200, 393968, 459504, 688880, 787184, 405232, 470768])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0072 : CutBatch := (.branch cutsR0X11T13Batch_part_0070
    cutsR0X11T13Batch_part_0071)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0073 : CutBatch := (.leaf [
                700144, 798448, 471792, 701168, 799472, 703216, 801520, 808688, 3842273,
                1908999, 855368, 402789, 402827, 2961863, 5068391, 3613313])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0074 : CutBatch := (.leaf [
                742026, 4936333, 3881614, 874215, 875246, 5710017, 4896961, 893153, 906465,
                3842278, 860390, 873702, 2400513, 3412231, 2565473, 299368])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0075 : CutBatch := (.branch cutsR0X11T13Batch_part_0073
    cutsR0X11T13Batch_part_0074)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0076 : CutBatch := (.branch cutsR0X11T13Batch_part_0072
    cutsR0X11T13Batch_part_0075)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0077 : CutBatch := (.branch cutsR0X11T13Batch_part_0069
    cutsR0X11T13Batch_part_0076)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0078 : CutBatch := (.leaf [
                2359688, 866758, 856519, 725448, 397771, 463307, 867046, 867054, 1311105,
                1953323, 3616491, 1843462, 1675527, 1679623, 697761])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0079 : CutBatch := (.leaf [
                1779112, 2795041, 1745446, 1843750, 1857062, 303656, 6038056, 796200, 893484,
                697901, 1850086, 1779432, 796392, 3955432, 1779437, 2893553])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0080 : CutBatch := (.branch cutsR0X11T13Batch_part_0078
    cutsR0X11T13Batch_part_0079)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0081 : CutBatch := (.leaf [
                3605698, 1934530, 1947842, 1803650, 1816962, 1924482, 1377670, 1508742,
                1517958, 1780102, 1784198, 2569670, 2561484, 1807820, 1817036])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0082 : CutBatch := (.leaf [
                2566758, 1381996, 1807980, 1518188, 1813100, 1976940, 1817196, 1990252,
                2692718, 3003490, 4657602, 2855362, 3848674, 4929003, 3612142, 3618286])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0083 : CutBatch := (.branch cutsR0X11T13Batch_part_0081
    cutsR0X11T13Batch_part_0082)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0084 : CutBatch := (.branch cutsR0X11T13Batch_part_0080
    cutsR0X11T13Batch_part_0083)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0085 : CutBatch := (.leaf [
                2563695, 1816802, 2963746, 758215, 6010311, 6011335, 428519, 461287, 723431,
                821735, 3618279, 2832871, 4962919, 571618, 3982563])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0086 : CutBatch := (.leaf [
                571682, 604450, 607522, 3707175, 2668839, 604610, 2229705, 460233, 591305,
                5837257, 2701769, 1521159, 431630, 464398, 1521166, 604770])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0087 : CutBatch := (.branch cutsR0X11T13Batch_part_0085
    cutsR0X11T13Batch_part_0086)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0088 : CutBatch := (.leaf [
                2701929, 2596462, 3652206, 605806, 231086, 5146286, 2996450, 1957090, 4961639,
                2996674, 1957314, 2563527, 1809863, 1940935, 4044231, 4045255])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0089 : CutBatch := (.leaf [
                5103047, 2563687, 1810023, 910563, 5715396, 603588, 604612, 472548, 2831844,
                735716, 2566756, 600676, 3025508, 604772, 936548, 603492])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0090 : CutBatch := (.branch cutsR0X11T13Batch_part_0088
    cutsR0X11T13Batch_part_0089)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0091 : CutBatch := (.branch cutsR0X11T13Batch_part_0087
    cutsR0X11T13Batch_part_0090)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0092 : CutBatch := (.branch cutsR0X11T13Batch_part_0084
    cutsR0X11T13Batch_part_0091)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0093 : CutBatch := (.branch cutsR0X11T13Batch_part_0077
    cutsR0X11T13Batch_part_0092)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0094 : CutBatch := (.leaf [
                772452, 969060, 4962756, 5159364, 772548, 969156, 772708, 6011108, 1947943,
                877923, 4110756, 1882535, 1948071, 1959335, 4045225])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0095 : CutBatch := (.leaf [
                3073451, 4038093, 5152205, 910823, 945641, 5021165, 5086701, 5105133, 2989550,
                1515117, 925295, 925391, 5119699, 734436, 2832612, 4015395])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0096 : CutBatch := (.branch cutsR0X11T13Batch_part_0094
    cutsR0X11T13Batch_part_0095)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0097 : CutBatch := (.leaf [
                726532, 734724, 734727, 833031, 842247, 5977615, 833039, 842255, 3874479,
                570595, 2822439, 738599, 837031, 2602435, 2667971])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0098 : CutBatch := (.leaf [
                561607, 1619399, 505315, 2596334, 2602478, 496238, 726695, 2864259, 771299,
                464100, 759012, 902439, 571815, 902567, 3717545, 2864579])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0099 : CutBatch := (.branch cutsR0X11T13Batch_part_0097
    cutsR0X11T13Batch_part_0098)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0100 : CutBatch := (.branch cutsR0X11T13Batch_part_0096
    cutsR0X11T13Batch_part_0099)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0101 : CutBatch := (.leaf [
                3917251, 771527, 902599, 4758989, 2861668, 4046318, 1937993, 1970761, 1994313,
                2997839, 3543666, 6004398, 5168814, 2498227, 2863795])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0102 : CutBatch := (.leaf [
                5021133, 910797, 976333, 2658921, 5804654, 5807726, 2868846, 5805581, 4762211,
                4958819, 956077, 233998, 968398, 907749, 2429541, 332398])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0103 : CutBatch := (.branch cutsR0X11T13Batch_part_0101
    cutsR0X11T13Batch_part_0102)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0104 : CutBatch := (.leaf [
                567918, 764526, 2667939, 922057, 607689, 935369, 936393, 2535885, 3715533,
                3716557, 436707, 594505, 856649, 870985, 936521, 944713])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0105 : CutBatch := (.leaf [
                394830, 591438, 919118, 951886, 2495054, 594510, 922190, 954958, 602702,
                930382, 963150, 936526, 969294, 979534, 871049, 402062])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0106 : CutBatch := (.branch cutsR0X11T13Batch_part_0104
    cutsR0X11T13Batch_part_0105)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0107 : CutBatch := (.branch cutsR0X11T13Batch_part_0103
    cutsR0X11T13Batch_part_0106)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0108 : CutBatch := (.branch cutsR0X11T13Batch_part_0100
    cutsR0X11T13Batch_part_0107)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0109 : CutBatch := (.leaf [
                500366, 598670, 959118, 602766, 6206094, 605838, 6209166, 969358, 3481231,
                602770, 864914, 963218, 871058, 969362, 977554])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0110 : CutBatch := (.leaf [
                395949, 2492078, 165554, 394930, 853682, 951986, 2496178, 857778, 956082,
                864946, 963250, 977586, 859828, 3055284, 864948, 977588])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0111 : CutBatch := (.branch cutsR0X11T13Batch_part_0109
    cutsR0X11T13Batch_part_0110)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0112 : CutBatch := (.leaf [
                4013635, 3544653, 4698702, 867986, 502467, 862915, 6110915, 868050, 6176466,
                944850, 502484, 862932, 868052, 2601411, 3540429])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0113 : CutBatch := (.leaf [
                427469, 2501251, 2601603, 2962051, 6176462, 1552480, 1912928, 1916000,
                2929056, 2601408, 4064717, 1716718, 2699808, 1716782, 6205998, 1954350])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0114 : CutBatch := (.branch cutsR0X11T13Batch_part_0112
    cutsR0X11T13Batch_part_0113)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0115 : CutBatch := (.branch cutsR0X11T13Batch_part_0111
    cutsR0X11T13Batch_part_0114)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0116 : CutBatch := (.leaf [
                1987118, 2019886, 1994286, 4124206, 2028078, 1716783, 1782319, 3887663,
                1651360, 1913504, 1919648, 1684131, 1913507, 1920675, 1214125])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0117 : CutBatch := (.leaf [
                3540653, 1782447, 1651377, 2831025, 2011825, 1788593, 2017969, 2022065,
                5744803, 6105251, 5061795, 1818051, 731621, 3970637, 5091918, 3314256])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0118 : CutBatch := (.branch cutsR0X11T13Batch_part_0116
    cutsR0X11T13Batch_part_0117)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0119 : CutBatch := (.leaf [
                6007427, 1818243, 5095045, 4043405, 2863758, 4043406, 2866830, 6143630,
                6151822, 4043410, 900754, 2666915, 2666947, 570825, 2863662, 438926])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0120 : CutBatch := (.leaf [
                505486, 767630, 898702, 2863761, 3715725, 2667150, 2014661, 2026949, 2765347,
                2027045, 3920431, 6165921, 3027361, 930241, 491973, 885189])
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0121 : CutBatch := (.branch cutsR0X11T13Batch_part_0119
    cutsR0X11T13Batch_part_0120)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0122 : CutBatch := (.branch cutsR0X11T13Batch_part_0118
    cutsR0X11T13Batch_part_0121)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0123 : CutBatch := (.branch cutsR0X11T13Batch_part_0115
    cutsR0X11T13Batch_part_0122)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0124 : CutBatch := (.branch cutsR0X11T13Batch_part_0108
    cutsR0X11T13Batch_part_0123)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0125 : CutBatch := (.branch cutsR0X11T13Batch_part_0093
    cutsR0X11T13Batch_part_0124)
/-- Generated certificate helper. -/
noncomputable def cutsR0X11T13Batch_part_0126 : CutBatch := (.branch cutsR0X11T13Batch_part_0062
    cutsR0X11T13Batch_part_0125)

noncomputable def cutsR0X11T13Batch : CutBatch := cutsR0X11T13Batch_part_0126
/-- Ordered certificate data `cutsR0X11T13` for the quad cut8r0x11b case. -/
noncomputable def cutsR0X11T13 : List Nat := cutsR0X11T13Batch.toList
/-- Balanced list of cuts `cutsR0X11T14Batch` for the quad cut8r0x11b case. -/
noncomputable def cutsR0X11T14Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.leaf [
            5163650, 3955435, 5966564, 2886372, 3955428, 864452, 742756, 700932, 969250,
            700964, 700976, 4927204, 1684807, 4961898, 559232, 493824, 559360, 572672, 198916,
            559364, 563460, 559552, 199108, 3705284, 563652, 1247688, 395720, 1608136])
          (.branch
            (.leaf [
              399816, 1612232, 569800, 504456, 401038, 4041415, 3481289, 1547988, 4832583,
              502471, 633543, 638663, 900807, 904903])
            (.leaf [
              638666, 499328, 504453, 2468069, 2331081, 2723971, 2720995, 2983139, 3001571,
              886179, 2983335, 856515, 869829, 2669731, 4045987])))
        (.branch
          (.branch
            (.leaf [
              2999459, 492771, 2997477, 2557251, 2655651, 2664869, 2590275, 493127, 296525,
              2599075, 2557155, 2557347, 2557351, 5093799])
            (.leaf [
              1609859, 867491, 1960099, 134435, 853411, 1915299, 2966947, 1148483, 2592323,
              2429379, 2664899, 2661828, 1934565, 1508773, 2331076]))
          (.branch
            (.leaf [
              1904035, 1915301, 1675876, 3904105, 4656547, 1609123, 2966949, 3903049, 6131363,
              4729509, 5089957, 1950373, 6151847, 4525737])
            (.leaf [
              4951721, 1806002, 4965043, 573604, 628963, 1939683, 5089509, 2993381, 1812775,
              637251, 634183, 200099, 465315, 334247, 331177]))))
      (.branch
        (.branch
          (.leaf [
            528996, 574116, 567973, 574117, 902821, 1813159, 1944231, 331437, 560813, 567981,
            1510691, 899395, 896327, 199107, 1182148, 2837088, 4926592, 1911936, 1923200,
            1919584, 1923680, 4000356, 4020836, 2787457, 2852993, 3921025, 2853473, 2961124])
          (.branch
            (.leaf [
              5069540, 2972403, 3869028, 973410, 2820715, 6212243, 739041, 5647392, 3070560,
              3743330, 232043, 728683, 232139, 232147])
            (.leaf [
              756435, 761555, 2666209, 1616928, 672961, 667009, 366208, 667329, 765633,
              774849, 667340, 2698964, 1611488, 1617632, 2463476])))
        (.branch
          (.branch
            (.leaf [
              3878241, 1783393, 2024162, 2830059, 1417969, 6216435, 2535948, 3061360, 3071600,
              234848, 300384, 365920, 726368, 1351008])
            (.leaf [
              367968, 2827616, 3878240, 4109825, 368224, 1486433, 4107873, 4109921, 368235,
              5152370, 2827936, 3380960, 3514080, 3874528, 4108001]))
          (.branch
            (.leaf [
              5152482, 3380971, 366315, 368363, 3874539, 3874546, 368371, 5152499, 3059443,
              4927520, 1846625, 1857889, 3878496, 3878497])
            (.leaf [
              2829931, 1418912, 1781408, 1486497, 1781409, 1783457, 1418923, 1781419, 1486515,
              1781427, 2832051, 1847009, 1858273, 2024161, 2889451])))))
    (.branch
      (.branch
        (.branch
          (.leaf [
            2830067, 1417973, 2826997, 1781493, 3036548, 3038820, 819778, 852546, 2975298,
            4078156, 2931314, 3029618, 3040882, 709296, 3029714, 5126867, 819938, 819954,
            2800004, 4090468, 2785956, 335366, 699056, 1983875, 873603, 761284, 869955,
            6118980])
          (.branch
            (.leaf [
              771662, 2694852, 166180, 461092, 657700, 4658468, 660772, 669988, 464228,
              464233, 2856516, 461412, 2865764, 5126756])
            (.leaf [
              461417, 661124, 923268, 938628, 661129, 956041, 971401, 2865860, 768723,
              5407474, 2956418, 3989106, 1279362, 329090, 335234])))
        (.branch
          (.branch
            (.leaf [
              235908, 924036, 1973636, 335362, 335372, 329346, 951938, 961154, 936580, 329356,
              919180, 928396, 1279692, 591572])
            (.leaf [
              2927330, 843506, 843507, 402464, 496832, 5674177, 2397537, 3937633, 2893153,
              5645633, 1482342, 1447233, 2397546, 3544257, 2725089]))
          (.branch
            (.leaf [
              3577062, 3642598, 4039138, 3412454, 1745478, 500301, 1843791, 893634, 266950,
              266959, 889551, 922319, 893647, 926415])
            (.leaf [
              945871, 493293, 2899698, 4035649, 790790, 856550, 860646, 1446376, 2892358,
              802376, 1949409, 877286, 1553128, 799464, 802536]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              865007, 1946351, 912111, 1316160, 860486, 399688, 661832, 667976, 660906,
              2499050, 860650, 864746, 1316352, 1938946])
            (.leaf [
              662024, 1250826, 1316362, 661002, 1317386, 662026, 664074, 165389, 656909,
              661005, 400104, 498408, 793320, 2497258, 858858]))
          (.branch
            (.leaf [
              865002, 2295536, 2601418, 4046337, 2597386, 2590222, 2885168, 4046401, 1450570,
              2597450, 2601546, 1552974, 1450575, 2597456])
            (.leaf [
              2892368, 4039248, 2899536, 2997840, 5104208, 2885360, 3939056, 4982513, 2896626,
              897509, 4039234, 2990671, 6140645, 1446639, 1938159])))
        (.branch
          (.branch
            (.leaf [
              4055794, 4360948, 3880673, 6202082, 3055681, 3056353, 2861680, 303681, 2501130,
              497190, 5579332, 1550919, 1485415, 1518194])
            (.leaf [
              1386055, 1549895, 944421, 2654665, 2752969, 2770377, 2898467, 2654761, 2753065,
              2770473, 5472814, 2654766, 3801646, 4759086, 3808814]))
          (.branch
            (.leaf [
              2770478, 2770569, 870025, 1921673, 3710606, 3808910, 2770574, 3710609, 2760337,
              3939985, 2770577, 4998801, 2904721, 918217])
            (.leaf [
              673219, 571939, 670243, 673315, 804387, 807459, 1966633, 1987113, 2959523,
              758052, 823876, 822948, 3609123, 561699, 1987081]))))))

/-- Ordered certificate data `cutsR0X11T14` for the quad cut8r0x11b case. -/
noncomputable def cutsR0X11T14 : List Nat := cutsR0X11T14Batch.toList
/-- Balanced list of cuts `cutsR0X11T15Batch` for the quad cut8r0x11b case. -/
noncomputable def cutsR0X11T15Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.leaf [
            2859139, 2859555, 4104288, 2465920, 1979780, 1974820, 3038764, 2862404, 232066,
            302733, 499341, 2525840, 2853520, 2919056, 2864784, 2930320, 2525936, 810640,
            844432, 2934448, 472448, 931200, 3029376])
          (.leaf [
            4079232, 1975941, 428684, 920204, 931468, 298637, 495245, 1982176, 5095149,
            1982196, 6070852, 571008, 935552, 837252, 943860, 2727502, 537199, 1880755,
            236107, 957005, 4588143, 2982564, 3075757]))
        (.branch
          (.leaf [
            819891, 4073189, 2931446, 3026309, 5711596, 2655789, 3641772, 3642060, 2593485,
            4035277, 4046541, 2958629, 4002116, 4015428, 4015429, 3032389, 4006217, 1816707,
            2567492, 1816932, 2698946, 3583684, 2862788])
          (.leaf [
            3913412, 2569956, 1485954, 1816900, 1520996, 1815908, 6011242, 2689679, 2853519,
            2869903, 1646062, 3972590, 1886702, 2017774, 4122094, 3710542, 1646190, 2694767,
            2699887, 2699919, 3748499, 4960915, 3918483, 2700015])))
      (.branch
        (.branch
          (.leaf [
            1651443, 602868, 3978731, 4113998, 1875403, 2700772, 2858475, 3913195, 2825835,
            2700932, 2700943, 2864783, 2825839, 6085993, 3899881, 5103241, 5020009, 5085609,
            2917033, 2941579, 4114094, 526927, 532047])
          (.leaf [
            1848971, 1881739, 2907787, 3956468, 539080, 532040, 1344033, 1081894, 1180198,
            1709634, 873029, 735936, 4864706, 742098, 4009285, 863813, 3780170, 2960970,
            6114890, 1704321, 1212833, 1081772, 1671596, 1933740]))
        (.branch
          (.leaf [
            1672620, 1934764, 3001772, 98881, 164417, 393793, 655937, 167489, 396865, 659009,
            661057, 668225, 855625, 2906698, 2972234, 4022858, 623180, 655948, 885324,
            2772556, 3001932, 4051532, 164429])
          (.leaf [
            623181, 852557, 885325, 857677, 2987597, 6114893, 5106253, 856749, 393921, 656065,
            668353, 656076, 393938, 656082, 668370, 3544193, 331076, 333220, 398756, 2501028,
            5641729, 2496004, 398861, 404004]))))
    (.branch
      (.branch
        (.branch
          (.leaf [
            3877412, 733732, 404013, 3855049, 3804745, 790090, 2823757, 2838093, 3005005,
            1885440, 1889568, 829864, 895400, 1959336, 1212929, 1212941, 1754816, 2927146,
            5102148, 2836049, 4066628, 897549, 4091460])
          (.leaf [
            3027525, 5641805, 635469, 4043341, 897616, 3027621, 635565, 635570, 701106,
            5124786, 708274, 937650, 939698, 4796929, 895396, 4752976, 921828, 3024096,
            4083015, 4326951, 1345063, 1348135, 2950566]))
        (.branch
          (.leaf [
            1680903, 1180866, 132322, 2974022, 2229794, 877126, 911948, 2972074, 675244,
            905644, 675405, 741965, 873037, 905805, 2972237, 742093, 856621, 872005, 459970,
            656578, 669890, 872645, 670406])
          (.leaf [
            3939722, 2953638, 4326823, 3039559, 787975, 909836, 1549833, 2974086, 919744,
            1509766, 1837446, 572833, 494272, 5749441, 1510086, 1510092, 4015300, 4015301,
            2958630, 3949894, 2966854, 4080966, 1918372, 4015525])))
      (.branch
        (.branch
          (.leaf [
            1918374, 4013481, 2953642, 1918378, 4756010, 601410, 3515076, 5677764, 2633418,
            3747530, 3752650, 767692, 2701006, 2564835, 3580644, 2569966, 3580662, 3685098,
            2794230, 3412362, 1548682, 4461098, 2964874])
          (.leaf [
            2363948, 2974021, 2957706, 500236, 4056781, 1925282, 1849538, 1915074, 1925314,
            2973893, 1925442, 2953610, 1967296, 6038725, 2958533, 6169797, 3039429, 6187205,
            3026245, 3039557, 2974085, 4012422, 3936650, 2974117]))
        (.branch
          (.leaf [
            2974118, 6033834, 4022698, 2888108, 4022700, 400866, 957922, 3060194, 1213141,
            2464994, 3710178, 3841250, 2665698, 2796770, 2802914, 700674, 3378626, 2788802,
            2803138, 2661831, 2792903, 2803143, 2502114])
          (.leaf [
            3378850, 2789026, 3841698, 2793127, 2330286, 3837614, 3841710, 699874, 700898,
            1417703, 696807, 699879, 729607, 2523620, 1868265, 2939371, 950852, 885321,
            978509, 892494, 66127, 1956525, 2022061, 978610])))))

/-- Ordered certificate data `cutsR0X11T15` for the quad cut8r0x11b case. -/
noncomputable def cutsR0X11T15 : List Nat := cutsR0X11T15Batch.toList

theorem ok_r0_x11_t8 :
    validCell 24 30 moves L0 L1 11 8 cutsR0X11T8 = true := by
  exact validCell_of_batch 24 30 moves L0 L1 11 8
    cutsR0X11T8Batch (by decide +kernel)
theorem ok_r0_x11_t9 :
    validCell 24 30 moves L0 L1 11 9 cutsR0X11T9 = true := by
  exact validCell_of_batch 24 30 moves L0 L1 11 9
    cutsR0X11T9Batch (by decide +kernel)
theorem ok_r0_x11_t10 :
    validCell 24 30 moves L0 L1 11 10 cutsR0X11T10 = true := by
  exact validCell_of_batch 24 30 moves L0 L1 11 10
    cutsR0X11T10Batch (by decide +kernel)
theorem ok_r0_x11_t11 :
    validCell 24 30 moves L0 L1 11 11 cutsR0X11T11 = true := by
  exact validCell_of_batch 24 30 moves L0 L1 11 11
    cutsR0X11T11Batch (by decide +kernel)
theorem ok_r0_x11_t12 :
    validCell 24 30 moves L0 L1 11 12 cutsR0X11T12 = true := by
  exact validCell_of_batch 24 30 moves L0 L1 11 12
    cutsR0X11T12Batch (by decide +kernel)
theorem ok_r0_x11_t13 :
    validCell 24 30 moves L0 L1 11 13 cutsR0X11T13 = true := by
  exact validCell_of_batch 24 30 moves L0 L1 11 13
    cutsR0X11T13Batch (by decide +kernel)
theorem ok_r0_x11_t14 :
    validCell 24 30 moves L0 L1 11 14 cutsR0X11T14 = true := by
  exact validCell_of_batch 24 30 moves L0 L1 11 14
    cutsR0X11T14Batch (by decide +kernel)
theorem ok_r0_x11_t15 :
    validCell 24 30 moves L0 L1 11 15 cutsR0X11T15 = true := by
  exact validCell_of_batch 24 30 moves L0 L1 11 15
    cutsR0X11T15Batch (by decide +kernel)

end Sun273568.Quad.Prune8
