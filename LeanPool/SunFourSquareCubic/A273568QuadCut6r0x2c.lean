/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves6
public import LeanPool.SunFourSquareCubic.A273568QuadLayers6

/-! # Quad Cut6r0x2c -/

@[expose] public section

namespace Sun273568.Quad.Prune6
open Sun273568.Quad Sun273568.Quad.Lite



/-- Balanced list of cuts `cutsR0X2T16Batch` for the quad cut6r0x2c case. -/
noncomputable def cutsR0X2T16Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.leaf [
            770409, 835945, 2940265, 756104, 854408, 875912, 534921, 2861449, 770441, 770443,
            2957836, 756328, 4120995, 1912136, 2465160, 2956680, 2960776, 1912202, 1519210,
            469353, 1812841, 2926953, 768361, 833897, 829865, 3975595, 2460264])
          (.leaf [
            469609, 2861673, 768617, 2599274, 2866538, 5029226, 2940266, 2857386, 2922922,
            2940330, 502085, 5744997, 329066, 492906, 755050, 820586, 4949386, 820650,
            1508779, 5749098, 3377448, 2862475, 2467339, 830987, 369164, 2960908, 2862699]))
        (.branch
          (.leaf [
            2468460, 231816, 756106, 1902986, 875914, 861706, 334442, 760426, 1813098, 503146,
            1879402, 1912330, 2468459, 1870153, 1411466, 765322, 1879562, 2975242, 765546,
            856289, 902368, 967904, 978144, 5104869, 6094912, 3718338, 667746])
          (.leaf [
            393378, 4105312, 1837187, 4055200, 6038691, 3056803, 5169315, 5144864, 2729349,
            5901705, 5165449, 5169280, 5505319, 4661543, 5508647, 5120551, 458912, 262432,
            4653344, 3607847, 167305, 4101513, 979552, 3885671, 4117100, 3739015, 959904])))
      (.branch
        (.branch
          (.leaf [
            593319, 724391, 920999, 739751, 936359, 940455, 98732, 295340, 590252, 298412,
            593324, 599468, 739949, 936557, 969325, 940653, 973421, 979565, 964736, 921191,
            3804780, 5701861, 4110400, 2865378, 2561314, 3052834, 3062050])
          (.leaf [
            789888, 5148032, 3052930, 3773833, 4115849, 2017408, 5701794, 622754, 637090,
            1641696, 1652960, 1671394, 637154, 773346, 4831461, 604448, 968992, 1212706,
            1671458, 628002, 637218, 2018594, 3066148, 133504, 362880, 364928, 133632]))
        (.branch
          (.leaf [
            821760, 823808, 821763, 2230796, 4023456, 877824, 2935043, 877829, 3970144,
            3984643, 952844, 954892, 133612, 657900, 659948, 5309964, 756236, 758284, 2230799,
            165984, 624736, 627808, 838752, 657795, 839168, 839171, 657506])
          (.leaf [
            886882, 905314, 897187, 3820803, 2861413, 2327976, 843171, 765411, 830947, 843235,
            3988973, 765443, 765455, 4663786, 4958698, 6011370, 6007275, 3975659, 6011371,
            3988971, 3972589, 460138, 132522, 460202, 463274, 1872298, 3975658]))))
    (.branch
      (.branch
        (.branch
          (.leaf [
            2940394, 1817069, 1882605, 99850, 99690, 132490, 2426378, 1379850, 4958730,
            1379851, 3481103, 4955663, 6007311, 394667, 471467, 766379, 394795, 460331,
            471595, 3540525, 460333, 1520173, 5145994, 2863523, 2360746, 4104618, 1450403])
          (.leaf [
            467498, 4596269, 1479043, 2000332, 957901, 957933, 2006510, 2564653, 919088,
            1478947, 3736969, 5837193, 3737033, 591308, 969164, 663055, 774671, 658992,
            664112, 266819, 3740233, 2688588, 3740236, 969292, 2688590, 951886, 958030]))
        (.branch
          (.leaf [
            969294, 663119, 5152335, 971343, 3409488, 656976, 663120, 664144, 3744337, 664145,
            674385, 656907, 400811, 466347, 794027, 826795, 799147, 801195, 844203, 662987,
            826827, 840139, 3972557, 976333, 663051, 794123, 807435])
          (.leaf [
            1842701, 656905, 668208, 4120997, 790947, 1705417, 794093, 801261, 663022,
            1809902, 774638, 1838605, 794127, 666127, 797199, 807439, 656937, 2688558,
            1705518, 674350, 670255, 394800, 1705520, 401923, 396848, 401968, 930352])))
      (.branch
        (.branch
          (.leaf [
            466511, 965199, 604753, 598535, 3739145, 598567, 2690608, 3932256, 2130211,
            393280, 919045, 263689, 266825, 2986371, 897539, 3005964, 400911, 766479, 263753,
            427593, 430665, 954953, 434761, 959049, 964169, 1284544, 858560])
          (.leaf [
            859584, 869856, 2729442, 730594, 740834, 3846627, 4010467, 2838018, 740879,
            859712, 2724418, 3838531, 3846723, 4019779, 1908302, 3781199, 2798159, 2961999,
            3853903, 4019791, 3776080, 632295, 2794983, 708071, 302574, 859630, 861678]))
        (.branch
          (.leaf [
            904711, 630287, 635439, 708167, 433742, 400975, 630351, 695887, 635473, 1778914,
            1785351, 1673794, 1772098, 1789506, 1752647, 1785415, 1791559, 1280590, 1903182,
            1547856, 1777232, 1687120, 1785424, 1789520, 266531, 3412291, 134473])
          (.leaf [
            265545, 331081, 266569, 332105, 336201, 598473, 961001, 6136323, 265737, 598537,
            2362890, 597518, 5841422, 265769, 598569, 2362922, 463170, 2887168, 462378,
            1512002, 954946, 965186, 463434, 624009, 3739143, 3066372, 4114953])))))

/-- Ordered certificate data `cutsR0X2T16` for the quad cut6r0x2c case. -/
noncomputable def cutsR0X2T16 : List Nat := cutsR0X2T16Batch.toList
/-- Balanced list of cuts `cutsR0X2T17Batch` for the quad cut6r0x2c case. -/
noncomputable def cutsR0X2T17Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              3972258, 957602, 976034, 957698, 2330885, 954629, 957701, 2940226, 397637,
              823621, 1880389, 337250, 959842, 960866, 976226, 2924901, 958821, 976229])
            (.leaf [
              571754, 6076778, 836970, 335234, 2858370, 764290, 269701, 2497925, 2498949,
              1520010, 1618314, 1814922, 3717514, 4962698, 3917194, 2433419, 467339, 532875]))
          (.branch
            (.leaf [
              565643, 663947, 3615115, 5777803, 567691, 2763147, 2636171, 571787, 2767243,
              573835, 2769291, 673163, 2940322, 3717546, 6076842, 3917226, 5031338, 6086058])
            (.leaf [
              2636203, 571819, 573867, 2933163, 837035, 2636204, 2668972, 2671020, 3916204,
              2868652, 266757, 2920965, 827909, 791050, 823818, 5038602, 664075, 827915])))
        (.branch
          (.branch
            (.leaf [
              2937355, 664076, 3481154, 2858562, 764482, 2907722, 3680843, 2432588, 2629196,
              2858572, 3680844, 3916364, 2867789, 794786, 827554, 843938, 1858818, 2887941])
            (.leaf [
              771394, 836930, 565634, 762242, 771458, 1924488, 795138, 827906, 791045, 795141,
              844293, 2888200, 1859138, 3613029, 3483051, 2956450, 876706, 2956546]))
          (.branch
            (.leaf [
              2973954, 2956549, 876805, 3513922, 3939906, 3939909, 3939912, 859522, 859528,
              1814093, 2327810, 2426210, 2328130, 362050, 2426434, 2960642, 3976546, 2931045])
            (.leaf [
              829858, 2931109, 3975595, 828930, 3516994, 3513928, 3517003, 498240, 760384,
              334402, 400965, 877730, 826626, 830722, 877826, 826629, 877829, 830824, 670057]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              843176, 834053, 670217, 670219, 834059, 834061, 761416, 765512, 2922982,
              2923046, 2930150, 2936294, 2936358, 2936367, 1875558, 2789606, 1745190, 1756486])
            (.leaf [
              3379558, 2789734, 1675814, 2366890, 2726378, 268746, 631274, 268782, 630086,
              957766, 794022, 1750342, 2020678, 430438, 1904998, 701798, 865638, 1922406]))
          (.branch
            (.leaf [
              701802, 2527718, 2724326, 134635, 429547, 430571, 1872422, 856614, 871974,
              878118, 856619, 2724399, 823855, 2527494, 2724102, 3781894, 2527720, 2724328])
            (.leaf [
              2733544, 5607879, 2724391, 1905191, 1920551, 2494823, 3740203, 404674, 568514,
              569538, 569570, 569574, 700774, 706921, 404930, 404934, 400843, 597611])))
        (.branch
          (.branch
            (.leaf [
              834723, 834979, 769445, 802213, 1883557, 3956133, 843173, 1892773, 1883651,
              835077, 835085, 810145, 844005, 1858977, 5038503, 1835432, 908749, 819757])
            (.leaf [
              791777, 2594343, 835111, 2563234, 2898082, 336224, 886114, 899426, 2433440,
              2859424, 2433451, 2859168, 2858405, 500133, 2566498, 2907299, 801027, 2898083]))
          (.branch
            (.leaf [
              792739, 6165991, 2333189, 230949, 427562, 267823, 229936, 426544, 433712,
              2534894, 3512846, 891406, 2534926, 896526, 898574, 367119, 3583503, 3342896])
            (.leaf [
              2366000, 198117, 236069, 434730, 268847, 722405, 3514663, 2359815, 2359847,
              1351975, 2826759, 3611151, 1279530, 5677482, 565674, 570794, 898509, 1246698,
              2529770])))))
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              434669, 827885, 833005, 1213999, 1246767, 1869359, 826791, 433578, 3380775,
              826919, 3381802, 3580362, 892327, 432586, 4004298, 890343, 893421, 890407])
            (.leaf [
              892455, 1881582, 2668640, 558272, 2669763, 1245571, 2589059, 557443, 2720131,
              1546627, 563587, 1677699, 572803, 2735491, 640387, 572806, 164259, 2294179]))
          (.branch
            (.leaf [
              1671587, 202147, 628131, 1677731, 1245612, 1671596, 1677740, 296384, 460224,
              558528, 3614144, 2663872, 2668992, 267715, 464323, 562627, 1515971, 1614275])
            (.leaf [
              2668995, 558534, 3974720, 98883, 131651, 134723, 4358755, 2294371, 202339,
              2294380, 2261613, 2294381, 950893, 956013, 957037, 3979360, 836704, 497859])))
        (.branch
          (.branch
            (.leaf [
              563395, 2556291, 1802627, 2734467, 1816963, 773507, 295340, 833984, 837056,
              465347, 563651, 629187, 760259, 825795, 858563, 637379, 768451, 833987])
            (.leaf [
              866755, 640451, 771523, 837059, 869827, 773571, 839107, 871875, 843203, 875971,
              878019, 563654, 468428, 632268, 763340, 637388, 768460, 773580]))
          (.branch
            (.leaf [
              837088, 559587, 756195, 821731, 771555, 837091, 1891811, 2835950, 771566,
              837102, 776686, 842222, 843246, 2916931, 3998275, 4023875, 295500, 295501])
            (.leaf [
              829006, 861774, 878158, 2556515, 623203, 852579, 2562659, 629347, 858723,
              637539, 2964067, 872035, 3605100, 623212, 637548, 465518, 629358, 858734, 637550]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              866926, 872046, 852594, 4012128, 931936, 943200, 944224, 3614080, 828800,
              833920, 819587, 3651971, 833923, 834947, 1877440, 861632, 927168, 878016])
            (.leaf [
              943552, 944576, 1214915, 1411523, 494019, 1771971, 1870275, 854467, 920003,
              2463171, 497091, 2823619, 1873347, 857539, 923075, 503235, 2829763, 1879491]))
          (.branch
            (.leaf [
              863683, 929219, 736707, 835011, 867779, 933315, 1890755, 874947, 940483, 943555,
              944579, 501196, 828876, 835020, 4023872, 943680, 944704, 918083])
            (.leaf [
              943683, 944707, 819788, 943694, 944718, 932448, 944736, 2458211, 918115,
              2463331, 5707363, 857699, 923235, 3616355, 863843, 929379, 932451, 944739,
              2463342])))
        (.branch
          (.branch
            (.leaf [
              857710, 923246, 863854, 929390, 944750, 918130, 944754, 360643, 298562, 361062,
              927136, 726509, 923117, 940525, 1587776, 1983040, 1969741, 945743])
            (.leaf [
              5782112, 1587826, 539008, 693665, 693825, 464460, 529996, 539212, 167501,
              691789, 693837, 923213, 939597, 464492, 530028, 1587820, 464498, 530034]))
          (.branch
            (.leaf [
              538912, 932128, 934176, 939497, 462407, 703049, 932425, 939593, 939599, 200301,
              973920, 974400, 974403, 1817003, 702955, 768491, 775659, 670189])
            (.leaf [
              1817069, 774637, 2983494, 671311, 5899856, 296131, 853187, 885955, 861379,
              894147, 911555, 763363, 796131, 810467, 853571, 886339, 911939, 853574, 911942]))))))

/-- Ordered certificate data `cutsR0X2T17` for the quad cut6r0x2c case. -/
noncomputable def cutsR0X2T17 : List Nat := cutsR0X2T17Batch.toList
/-- Balanced list of cuts `cutsR0X2T18Batch` for the quad cut6r0x2c case. -/
noncomputable def cutsR0X2T18Batch_part_0000 : CutBatch := (.leaf [
                493989, 429450, 1871242, 832906, 3836259, 2918755, 3051939, 6083051, 2229827,
                6079045, 5030475, 5018191, 3999142, 1450561, 2950733, 827585])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0001 : CutBatch := (.leaf [
                4006081, 5034465, 4657645, 2787851, 2918923, 4654605, 834063, 6070849, 832065,
                840097, 840107, 659949, 670189, 4426251, 1744395, 2924043, 5015053])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0002 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0000 cutsR0X2T18Batch_part_0001)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0003 : CutBatch := (.leaf [
                5034561, 1711691, 2924107, 656973, 660045, 840269, 660047, 1815947, 1377706,
                3914221, 830027, 844368, 5573994, 1869320, 788040, 802405])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0004 : CutBatch := (.leaf [
                835179, 767596, 826629, 2956549, 831749, 2961669, 877829, 877861, 821544,
                854312, 877864, 823621, 877893, 821576, 2951496, 877896, 821577])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0005 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0003 cutsR0X2T18Batch_part_0004)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0006 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0002 cutsR0X2T18Batch_part_0005)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0007 : CutBatch := (.leaf [
                854345, 877897, 843112, 864645, 766344, 864648, 133546, 2940523, 821610,
                756107, 823818, 843176, 4002309, 2975240, 134666, 855562])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0008 : CutBatch := (.leaf [
                4002314, 865804, 823821, 429680, 822896, 833136, 833829, 833893, 774504,
                840040, 833897, 463269, 461227, 463365, 823813, 834053, 1882633])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0009 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0007 cutsR0X2T18Batch_part_0008)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0010 : CutBatch := (.leaf [
                834059, 834149, 774760, 840296, 834153, 670315, 768619, 834155, 774763,
                1888875, 834160, 2295105, 757890, 889092, 892200, 758114])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0011 : CutBatch := (.leaf [
                2003298, 974178, 758116, 761191, 233832, 299368, 430440, 302440, 433512,
                435560, 767338, 302536, 433608, 435656, 302539, 433611, 957899])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0012 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0010 cutsR0X2T18Batch_part_0011)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0013 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0009 cutsR0X2T18Batch_part_0012)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0014 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0006 cutsR0X2T18Batch_part_0013)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0015 : CutBatch := (.leaf [
                435659, 959947, 964043, 234088, 430696, 433768, 2596457, 2602602, 2331243,
                1479275, 1482347, 3579502, 3939943, 2530922, 430703, 892456])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0016 : CutBatch := (.leaf [
                892457, 4044269, 2530762, 1481198, 5872073, 1882735, 2728297, 2728425, 563488,
                629024, 2737440, 2296103, 2737504, 3410281, 2656617, 2722153, 2737513])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0017 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0015 cutsR0X2T18Batch_part_0016)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0018 : CutBatch := (.leaf [
                3410282, 694729, 2805225, 3312069, 5605832, 3574216, 437704, 810081, 797955,
                810465, 765411, 798179, 810467, 4992488, 765422, 5027140])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0019 : CutBatch := (.leaf [
                570696, 3577284, 2884770, 2884866, 492901, 820834, 755307, 363112, 6063464,
                2885218, 4982373, 1410664, 3976808, 5015147, 2906274, 2829570, 797954])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0020 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0018 cutsR0X2T18Batch_part_0019)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0021 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0017 cutsR0X2T18Batch_part_0020)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0022 : CutBatch := (.leaf [
                2906370, 2829762, 4926920, 2010570, 798306, 2819234, 2459074, 2819522,
                4916677, 3965451, 4393317, 2163147, 4393419, 723205, 2820552, 6035944])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0023 : CutBatch := (.leaf [
                4102638, 2295969, 2922657, 2296065, 366851, 367075, 367080, 962030, 267525,
                268549, 3380677, 956897, 268776, 465384, 467432, 235045, 267813])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0024 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0022 cutsR0X2T18Batch_part_0023)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0025 : CutBatch := (.leaf [
                269861, 267816, 164398, 229934, 235054, 924130, 268779, 825835, 924139,
                2925035, 3040747, 4069666, 467435, 5126635, 268449, 827553, 268577])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0026 : CutBatch := (.leaf [
                268769, 2922977, 827873, 3971557, 268777, 924137, 729573, 629989, 925988,
                2728229, 937255, 926052, 1677669, 2728293, 937319, 3034473, 2727365])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0027 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0025 cutsR0X2T18Batch_part_0026)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0028 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0024 cutsR0X2T18Batch_part_0027)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0029 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0021 cutsR0X2T18Batch_part_0028)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0030 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0014 cutsR0X2T18Batch_part_0029)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0031 : CutBatch := (.leaf [
                630215, 2726347, 926180, 2728421, 937447, 3034601, 5871909, 4017646, 740839,
                5478561, 2975214, 1926766, 1915503, 1926767, 269669, 630219])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0032 : CutBatch := (.leaf [
                637419, 2936302, 164292, 268778, 1284417, 4103585, 1482154, 1482189, 4023777,
                2922990, 2295265, 2917857, 3999201, 4102433, 5152960, 3048644, 4104448])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0033 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0031 cutsR0X2T18Batch_part_0032)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0034 : CutBatch := (.leaf [
                3744006, 4104454, 4114694, 197187, 4006496, 893536, 911968, 2663016, 3956164,
                2689507, 3753507, 2868771, 2869795, 2907694, 2954848, 3753571])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0035 : CutBatch := (.leaf [
                2868835, 2869859, 6002276, 2705009, 6014577, 3918449, 4016753, 5070449,
                671270, 1721903, 558211, 754819, 2868355, 5800483, 6014564, 4123776, 5800488])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0036 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0034 cutsR0X2T18Batch_part_0035)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0037 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0033 cutsR0X2T18Batch_part_0036)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0038 : CutBatch := (.leaf [
                2687528, 2704936, 950563, 2949673, 5072161, 4121889, 3074337, 2785795,
                2654500, 6193444, 5162276, 2687523, 2654756, 2884132, 4965924, 4998692])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0039 : CutBatch := (.leaf [
                5064297, 592492, 3211360, 1212544, 360576, 1998976, 2462848, 5155968, 852256,
                950560, 977184, 2460128, 4992484, 5046816, 2902575, 166496, 854624])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0040 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0038 cutsR0X2T18Batch_part_0039)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0041 : CutBatch := (.leaf [
                592483, 756323, 592495, 4009440, 877103, 1879464, 1449381, 2491883, 3900943,
                2596421, 3977643, 3912173, 4227659, 2295244, 2491882, 1344906, 1344970])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0042 : CutBatch := (.leaf [
                5539276, 755214, 5998126, 1821230, 2852400, 3744323, 5506634, 1345098,
                1352266, 4530762, 1386058, 5539406, 3745358, 1640017, 1647185, 2491786, 201132])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0043 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0041 cutsR0X2T18Batch_part_0042)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0044 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0040 cutsR0X2T18Batch_part_0043)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0045 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0037 cutsR0X2T18Batch_part_0044)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0046 : CutBatch := (.leaf [
                33226, 1081673, 663907, 33129, 262506, 655722, 656746, 663914, 5375369,
                591305, 656874, 525803, 672235, 770541, 656906, 774671])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0047 : CutBatch := (.leaf [
                794785, 1836460, 2596357, 4988421, 1836557, 795173, 1181229, 1508909, 1836589,
                2950701, 1511981, 1839661, 1872429, 1905197, 1849901, 1882669, 1915437])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0048 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0046 cutsR0X2T18Batch_part_0047)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0049 : CutBatch := (.leaf [
                2974253, 6030896, 6063664, 5038640, 5907009, 269893, 500293, 1181265, 6063697,
                1315409, 1872465, 6070865, 2969697, 4496547, 4988067, 5474659])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0050 : CutBatch := (.leaf [
                2760035, 3841379, 3972451, 2886019, 4022689, 1836451, 3999139, 4022691,
                3953153, 3985921, 657923, 2886147, 2918915, 663043, 3953155, 3985923, 1857027])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0051 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0049 cutsR0X2T18Batch_part_0050)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0052 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0048 cutsR0X2T18Batch_part_0051)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0053 : CutBatch := (.leaf [
                657931, 663051, 3985931, 3934732, 4006433, 6063651, 3842595, 6070819, 4006435,
                6084131, 6087203, 5072419, 1857072, 6084144, 6072897, 5072449])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0054 : CutBatch := (.leaf [
                5473859, 4464195, 5021251, 5054019, 2957905, 5072465, 3580001, 4863073,
                1848417, 5026913, 3835235, 4989313, 1854883, 2923947, 2888108, 598467, 263628])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0055 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0053 cutsR0X2T18Batch_part_0054)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0056 : CutBatch := (.leaf [
                5912033, 800225, 807393, 800227, 807395, 810477, 1848833, 2524675, 1848835,
                493070, 800271, 807439, 805411, 838179, 5899843, 5907011, 5034563])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0057 : CutBatch := (.leaf [
                5067331, 2363980, 303692, 2563661, 5899856, 5909072, 5914192, 2937424,
                6063462, 1850787, 1883555, 1916323, 3677611, 5030315, 1714657, 2763265,
                1738251])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0058 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0056 cutsR0X2T18Batch_part_0057)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0059 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0055 cutsR0X2T18Batch_part_0058)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0060 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0052 cutsR0X2T18Batch_part_0059)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0061 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0045 cutsR0X2T18Batch_part_0060)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0062 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0030 cutsR0X2T18Batch_part_0061)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0063 : CutBatch := (.leaf [
                1714703, 2786859, 2590275, 2597443, 2598467, 2932291, 2965059, 5768779,
                5774923, 1547853, 2629197, 2932301, 4122019, 2867621, 3068387, 3073517])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0064 : CutBatch := (.leaf [
                3985935, 3938401, 1858721, 1892515, 4988259, 2900325, 2973089, 4120995,
                2900389, 1891749, 4997547, 6194691, 3068419, 4121091, 2024963, 1892869,
                3953163])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0065 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0063 cutsR0X2T18Batch_part_0064)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0066 : CutBatch := (.leaf [
                2023949, 2024973, 4117007, 2024975, 6087205, 2926149, 1854627, 6081699,
                1926499, 4023654, 820611, 844163, 844165, 820614, 844171, 3947937])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0067 : CutBatch := (.leaf [
                2965931, 4022699, 2975147, 844204, 819692, 2975275, 820780, 844332, 2966091,
                1926731, 820812, 4895841, 708705, 327873, 3015875, 668001, 700769])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0068 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0066 cutsR0X2T18Batch_part_0067)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0069 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0065 cutsR0X2T18Batch_part_0068)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0070 : CutBatch := (.leaf [
                708961, 2523521, 800129, 427395, 33158, 797089, 853443, 6103491, 1919427,
                3999174, 1818061, 4021709, 427491, 787948, 800236, 802285])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0071 : CutBatch := (.leaf [
                493038, 769518, 1967619, 1987075, 1967622, 802317, 493071, 787983, 671247,
                802319, 3016227, 1985059, 2950702, 4006446, 788015, 1967664, 1991216])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0072 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0070 cutsR0X2T18Batch_part_0071)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0073 : CutBatch := (.leaf [
                2327105, 328257, 655937, 4464193, 4529729, 1711681, 1714753, 3016259, 4072003,
                938563, 33350, 328262, 852550, 918086, 3025478, 1518157, 502349])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0074 : CutBatch := (.leaf [
                2950734, 6103630, 867918, 493135, 1705551, 671311, 1967696, 933456, 938576,
                4072017, 3933539, 262529, 2885003, 795075, 795084, 2899405, 2885131])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0075 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0073 cutsR0X2T18Batch_part_0074)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0076 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0072 cutsR0X2T18Batch_part_0075)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0077 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0069 cutsR0X2T18Batch_part_0076)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0078 : CutBatch := (.leaf [
                296483, 303651, 796195, 861731, 927267, 3039779, 2885163, 2902574, 4073027,
                927313, 432225, 865377, 436417, 865473, 865475, 2730209])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0079 : CutBatch := (.leaf [
                4008161, 871649, 1921251, 4008166, 2720065, 852289, 2730305, 862529, 871745,
                872771, 329030, 853318, 862534, 633159, 2763079, 862535, 3820871])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0080 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0078 cutsR0X2T18Batch_part_0079)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0081 : CutBatch := (.leaf [
                871751, 872775, 4018531, 872807, 852330, 853354, 872810, 3998081, 865665,
                865667, 427398, 853382, 865670, 299399, 856455, 861575])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0082 : CutBatch := (.leaf [
                33162, 852362, 853386, 3998091, 6096267, 2730401, 5878177, 4010401, 2870689,
                871841, 2429351, 2953639, 2566567, 2959783, 2963879, 1920423, 862634])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0083 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0081 cutsR0X2T18Batch_part_0082)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0084 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0080 cutsR0X2T18Batch_part_0083)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0085 : CutBatch := (.leaf [
                871850, 2953644, 4463043, 858563, 876065, 2696743, 861740, 1924653, 4022465,
                3997921, 229729, 2490721, 400737, 793953, 859489, 799073])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0086 : CutBatch := (.leaf [
                3933542, 2974054, 655719, 2949479, 4019585, 876929, 876934, 2949511, 876939,
                502177, 797094, 2974118, 799147, 4010411, 876972, 3951041, 876993])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0087 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0085 cutsR0X2T18Batch_part_0086)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0088 : CutBatch := (.leaf [
                876998, 877003, 877004, 877005, 3951137, 2974246, 877100, 877102, 6217891,
                2025699, 6194563, 6218115, 4121093, 4121100, 2396743, 1905223, 1910343])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0089 : CutBatch := (.leaf [
                1447968, 2889760, 1847328, 1912864, 2900128, 4013249, 3679456, 4014304,
                3679461, 4833509, 2900320, 4014432, 5071200, 2965863, 2900384, 4022688,
                2964902])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0090 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0088 cutsR0X2T18Batch_part_0089)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0091 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0087 cutsR0X2T18Batch_part_0090)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0092 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0084 cutsR0X2T18Batch_part_0091)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0093 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0077 cutsR0X2T18Batch_part_0092)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0094 : CutBatch := (.leaf [
                2965927, 1847840, 1913376, 3944993, 5776960, 2631239, 2599105, 801985, 787653,
                787813, 802214, 3951045, 802246, 2964934, 960999, 399905])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0095 : CutBatch := (.leaf [
                401953, 3945005, 2961965, 2599489, 502342, 2434631, 1847712, 1913248, 1847744,
                1451552, 3945006, 3774818, 3034466, 4069762, 4069771, 263497, 1967465])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0096 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0094 cutsR0X2T18Batch_part_0095)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0097 : CutBatch := (.leaf [
                2496898, 2496962, 930242, 917961, 1312233, 3409386, 2819562, 3409387, 4587978,
                5808617, 4900329, 3777035, 3777039, 399745, 399809, 301516])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0098 : CutBatch := (.leaf [
                402892, 655655, 655689, 663881, 623079, 675303, 655849, 1442282, 4850154,
                401930, 635407, 2759200, 2762272, 623143, 655911, 262697, 655913])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0099 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0097 cutsR0X2T18Batch_part_0098)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0100 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0096 cutsR0X2T18Batch_part_0099)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0101 : CutBatch := (.leaf [
                664105, 262698, 655914, 664106, 229935, 623151, 655919, 630319, 675375,
                631344, 1677671, 1612235, 1789447, 2728457, 628960, 2162983])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0102 : CutBatch := (.leaf [
                622887, 624935, 2163015, 393545, 2492745, 2498889, 2660704, 2726240, 2296167,
                624999, 640480, 640489, 630272, 2833927, 196834, 721122, 393538])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0103 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0101 cutsR0X2T18Batch_part_0102)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0104 : CutBatch := (.leaf [
                623074, 262633, 262634, 622817, 262433, 327969, 1384737, 3277095, 3473703,
                2429223, 3608871, 2566439, 1311041, 1679681, 328007, 328009, 336201])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0105 : CutBatch := (.leaf [
                295303, 459143, 5833095, 463239, 5837191, 468359, 599431, 604551, 2228617,
                459145, 460169, 463241, 2429353, 463273, 469417, 463276, 599596])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0106 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0104 cutsR0X2T18Batch_part_0105)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0107 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0103 cutsR0X2T18Batch_part_0106)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0108 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0100 cutsR0X2T18Batch_part_0107)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0109 : CutBatch := (.leaf [
                2434278, 335169, 2596161, 859457, 500033, 860481, 502081, 867649, 502086,
                867654, 2804097, 6113665, 860618, 867786, 5065164, 596513])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0110 : CutBatch := (.leaf [
                597537, 859690, 860714, 870956, 858670, 759840, 2293824, 2752736, 2130208,
                655680, 1678657, 655840, 754144, 2871776, 1809889, 4424170, 2860576])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0111 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0109 cutsR0X2T18Batch_part_0110)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0112 : CutBatch := (.leaf [
                2871840, 1678881, 1822241, 641575, 674343, 2727466, 2772522, 2761952, 132384,
                1179938, 1511714, 2986400, 3778087, 2762279, 5055680, 4123008])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0113 : CutBatch := (.leaf [
                4785541, 5145989, 4114821, 4123015, 2392583, 131596, 4117996, 5154304,
                5145095, 969228, 5145103, 954432, 861312, 2008192, 2025600, 2229408, 2000032])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0114 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0112 cutsR0X2T18Batch_part_0113)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0115 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0111 cutsR0X2T18Batch_part_0114)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0116 : CutBatch := (.leaf [
                2396320, 2986144, 954528, 4123808, 331938, 954530, 960674, 2008228, 3646660,
                861380, 867524, 3482821, 861412, 2729190, 871654, 951584])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0117 : CutBatch := (.leaf [
                960802, 3474725, 951589, 960805, 977216, 703812, 867652, 965956, 873796,
                972100, 977220, 969029, 2025824, 2026848, 1999202, 2025828, 2026853])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0118 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0116 cutsR0X2T18Batch_part_0117)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0119 : CutBatch := (.leaf [
                977258, 856480, 4325794, 328098, 332194, 4526501, 4788645, 5083557, 3746213,
                4041125, 6146469, 2949543, 870826, 6220224, 867780, 966084, 2025924])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0120 : CutBatch := (.leaf [
                4114885, 2702794, 966090, 870858, 969162, 977354, 2025931, 1999330, 1999339,
                861732, 1671394, 4124128, 328162, 960994, 895461, 2026987, 1933805])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0121 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0119 cutsR0X2T18Batch_part_0120)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0122 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0118 cutsR0X2T18Batch_part_0121)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0123 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0115 cutsR0X2T18Batch_part_0122)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0124 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0108 cutsR0X2T18Batch_part_0123)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0125 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0093 cutsR0X2T18Batch_part_0124)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T18Batch_part_0126 : CutBatch := (.branch
    cutsR0X2T18Batch_part_0062 cutsR0X2T18Batch_part_0125)

noncomputable def cutsR0X2T18Batch : CutBatch := cutsR0X2T18Batch_part_0126
/-- Ordered certificate data `cutsR0X2T18` for the quad cut6r0x2c case. -/
noncomputable def cutsR0X2T18 : List Nat := cutsR0X2T18Batch.toList
/-- Balanced list of cuts `cutsR0X2T19Batch` for the quad cut6r0x2c case. -/
noncomputable def cutsR0X2T19Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              3074467, 299492, 3969517, 2634317, 2931113, 6077702, 2964742, 5072134, 1926568,
              2890220, 5018024, 3641832, 3969512, 2866496, 2591048, 1739080, 1752392, 2526570,
              3640682, 2532714, 2598250])
            (.leaf [
              2602346, 2864522, 434571, 2866784, 4963946, 5029482, 2597483, 2859628, 3976520,
              2897282, 2995586, 3943816, 4009352, 3943818, 6053258, 5746282, 1850626, 834818,
              1543490, 1850690, 1883458, 1543522]))
          (.branch
            (.leaf [
              1883746, 835176, 2466412, 769280, 1542402, 2787586, 1752322, 2197826, 428354,
              1542466, 5015874, 429378, 505154, 832834, 2853192, 1817928, 1818216, 1958280,
              4886952, 6001066, 1872298])
            (.leaf [
              5037482, 1511917, 1882605, 2526562, 3944008, 3944010, 2895436, 2928234, 1841730,
              2855168, 2855232, 133448, 2459976, 821576, 2462024, 3641672, 2855240, 3550792,
              3911240, 3912264, 3911242, 3911244])))
        (.branch
          (.branch
            (.leaf [
              906498, 910594, 2560320, 2865472, 854408, 887176, 1960328, 4950410, 463264,
              758176, 768416, 841122, 6011306, 833962, 1806912, 5083720, 1806922, 4054604,
              594509, 758349, 772685])
            (.leaf [
              2888008, 1858888, 1858952, 1945164, 1453672, 1814120, 1815144, 1453682, 843010,
              843074, 758344, 1413706, 843362, 843368, 840297, 2725409, 896196, 896292,
              896294, 267617, 758219, 3408353]))
          (.branch
            (.leaf [
              1316385, 168491, 266795, 267819, 2757166, 2531887, 4825569, 631329, 898598,
              631343, 636463, 5873953, 368934, 2772521, 6141485, 5680550, 4042150, 5092774,
              786913, 806369, 2772457])
            (.leaf [
              5918255, 4057217, 3008804, 4003361, 1920553, 856193, 888961, 168193, 889089,
              5084417, 889092, 168481, 856609, 856612, 168488, 4018729, 430408, 594248,
              2700616, 890209, 168296, 889192]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              890216, 397674, 758122, 766314, 430536, 889288, 1947080, 1954249, 430538,
              758218, 2864586, 889291, 908747, 2700776, 2523626, 3736042, 2700778, 594472,
              2692648, 594474, 594504])
            (.leaf [
              903752, 594506, 889419, 889422, 594513, 898541, 426607, 791777, 955943, 3932769,
              2865283, 4490499, 1312006, 2658663, 2822503, 2299495, 562791, 2660967, 2824807,
              2860195, 2865315, 2865316]))
          (.branch
            (.leaf [
              1885411, 2016483, 1621347, 1620579, 468064, 828512, 959584, 833632, 964704,
              975968, 5711008, 664736, 3815584, 976096, 2299108, 3980643, 1890663, 5539267,
              726471, 2360776, 296392])
            (.leaf [
              3449288, 828992, 3974723, 2299460, 2299463, 1873479, 1874503, 3313230, 2395726,
              2397774, 604768, 768611, 2299492, 2561636, 2823790, 2299506, 2856100, 836967,
              3638723, 2598339, 2397637, 738759])))
        (.branch
          (.branch
            (.leaf [
              4767179, 2833867, 3884491, 2299493, 4757102, 2836078, 2397347, 758947, 894213,
              3311043, 3900867, 2397635, 2594243, 3904963, 2860483, 6012355, 759237, 763333,
              890469, 891493, 795744])
            (.leaf [
              861280, 800864, 866400, 843872, 876640, 877664, 1926336, 877763, 977123, 861792,
              1350243, 1907299, 957027, 960099, 977507, 4111784, 403011, 3947809, 800865,
              2014817, 493160, 1573317]))
          (.branch
            (.leaf [
              1573323, 5946945, 3312833, 5049537, 5051622, 5702917, 3839553, 857665, 874049,
              539205, 866885, 833664, 5159040, 976000, 1882243, 6207619, 2024579, 2024676,
              539237, 876896, 726241])
            (.leaf [
              736481, 973025, 5410241, 3313217, 527950, 2627150, 726625, 973409, 2627182,
              4110944, 3313249, 5148257, 3313262, 2625134, 2264690, 3313057, 4689313, 5049761,
              868773, 4691367, 5051815, 6110631])))))
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              855649, 857697, 977505, 4720229, 5047909, 967275, 977515, 2264685, 3673709,
              855661, 2627181, 857709, 868973, 4722081, 3675553, 2637217, 4099521, 1676513,
              5702885, 1676865, 4654661])
            (.leaf [
              1214023, 1513031, 1676871, 1813827, 1417699, 1810915, 1813987, 1813994, 2864619,
              1348074, 1511914, 1348076, 1887725, 3613162, 1315139, 627011, 631107, 627107,
              332202, 1675690, 3615146, 2733539]))
          (.branch
            (.leaf [
              3615210, 5876202, 5880298, 1485291, 2566637, 633325, 1685997, 1485323, 1485327,
              2433610, 3787242, 961005, 970221, 2566733, 2359882, 590410, 1647178, 1653322,
              1653327, 860483, 263530])
            (.leaf [
              1377642, 336234, 6105514, 6109610, 4017578, 861645, 1377770, 1508842, 1639914,
              853482, 1915370, 3474923, 6105581, 1915373, 965101, 977389, 263690, 263691,
              860739, 33354, 2425418, 1901130])))
        (.branch
          (.branch
            (.leaf [
              263754, 329290, 460362, 853578, 860746, 862794, 4012618, 263755, 329291, 336459,
              862797, 961101, 4012621, 965197, 977485, 329295, 460367, 853583, 951887,
              2566735, 862799])
            (.leaf [
              961103, 1915471, 965199, 2026063, 263760, 501222, 1746411, 1909955, 1841633,
              1841635, 1844707, 1857003, 1853999, 1886767, 1892911, 2965062, 3979853, 6101089,
              6119521, 3946857, 866729, 805417]))
          (.branch
            (.leaf [
              1919529, 866889, 539211, 3684941, 836173, 956899, 959971, 2496609, 6107233,
              4111777, 3548707, 3941923, 1999329, 1343973, 524773, 524779, 967149, 327873,
              688481, 808289, 2959782])
            (.leaf [
              334305, 694753, 2796001, 797153, 808417, 929889, 5138529, 3671531, 4079169,
              2623055, 939233, 1992931, 2730305, 5060935, 2730401, 539047, 866727, 6111655,
              4112839, 697831, 866887, 944711]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              977479, 2028103, 853579, 2501025, 2496961, 3938753, 4102593, 3944897, 4121025,
              3949003, 537037, 3064302, 861734, 2896430, 3684935, 4079175, 4080199, 4013249,
              4686049, 3997921, 917729])
            (.leaf [
              4096225, 4718821, 2964710, 917793, 942369, 942371, 917799, 4718951, 2949479,
              2964902, 2497057, 301603, 399907, 793123, 858659, 3637537, 2293825, 393281,
              399425, 403521, 2785441, 2795681]))
          (.branch
            (.leaf [
              4008129, 399810, 2434533, 2796005, 399906, 2890286, 2297921, 5050561, 4690337,
              5050785, 4490821, 4720197, 1445985, 667971, 5058883, 872771, 2970019, 670122,
              672170, 6111658, 872874])
            (.leaf [
              2497985, 864707, 864714, 2970083, 670186, 872938, 1718765, 2970093, 2498049,
              668163, 668170, 3546638, 859726, 2020577, 4733255, 5062983, 1747297, 534890,
              862570, 862635, 2006465, 959943])))
        (.branch
          (.branch
            (.leaf [
              1753575, 5777898, 5063146, 535019, 862699, 705003, 1917421, 229953, 623169,
              950849, 2006593, 4116033, 637517, 2006606, 2636002, 4696385, 5777730, 2636098,
              5744966, 4700487, 5782855])
            (.leaf [
              5767522, 534946, 502182, 502186, 540074, 5062058, 5777890, 2893350, 2014785,
              4116039, 3768385, 2734306, 5882082, 5767490, 901538, 2730049, 1741025, 5946593,
              5950689, 2432321, 861671, 4824609]))
          (.branch
            (.leaf [
              632359, 5066279, 5053994, 2734658, 4660810, 4693578, 4824657, 2428993, 3608802,
              3048807, 4121121, 4105767, 4121131, 5767233, 3674177, 626753, 5777473, 2736193,
              3614882, 2730177, 3783873, 2730178])
            (.leaf [
              2434245, 2637025, 2736353, 2625762, 626914, 5711077, 2729190, 2735334, 2968806,
              2628929, 4729153, 2637121, 2566469, 2959686, 2964806, 4686241, 2959846, 2025963,
              632358, 871974, 2735686, 1281473]))))))

/-- Ordered certificate data `cutsR0X2T19` for the quad cut6r0x2c case. -/
noncomputable def cutsR0X2T19 : List Nat := cutsR0X2T19Batch.toList
/-- Balanced list of cuts `cutsR0X2T20Batch` for the quad cut6r0x2c case. -/
noncomputable def cutsR0X2T20Batch_part_0000 : CutBatch := (.leaf [
                764163, 774403, 770339, 756008, 2762051, 763203, 774467, 774472, 843081,
                875849, 877897, 770403, 770409, 534915, 764291, 770435])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0001 : CutBatch := (.leaf [
                764296, 770441, 1819019, 770531, 770537, 836073, 868841, 2940393, 1924585,
                878057, 876010, 878058, 770539, 770540, 535107, 330312, 526921])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0002 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0000 cutsR0X2T20Batch_part_0001)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0003 : CutBatch := (.leaf [
                3811715, 328072, 655752, 3811720, 2871690, 623084, 754156, 773612, 675340,
                839183, 843338, 764492, 821769, 2771267, 772419, 3803464])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0004 : CutBatch := (.leaf [
                756040, 774499, 657768, 756072, 774504, 657770, 756074, 774506, 674307,
                674314, 838154, 738787, 771561, 5374248, 722346, 1803658, 758185])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0005 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0003 cutsR0X2T20Batch_part_0004)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0006 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0002 cutsR0X2T20Batch_part_0005)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0007 : CutBatch := (.leaf [
                776620, 4949580, 3981938, 1181256, 1887753, 4491657, 2853257, 2984329,
                2860425, 1942921, 5070247, 2860457, 1910185, 876103, 876105, 853581])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0008 : CutBatch := (.leaf [
                862797, 876109, 862829, 4729458, 862834, 868978, 2758880, 760032, 1644967,
                6003111, 772519, 3802688, 4720204, 6119015, 5070441, 770668, 4958829])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0009 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0007 cutsR0X2T20Batch_part_0008)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0010 : CutBatch := (.leaf [
                3802701, 2853157, 4032805, 6011299, 2426277, 4962729, 3025477, 623112,
                1802760, 773640, 559683, 2602278, 3344680, 2361697, 434534, 500070])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0011 : CutBatch := (.leaf [
                2602342, 2296169, 3574121, 3639657, 3578217, 3650921, 893483, 2529899,
                2995819, 5677611, 1819247, 2729512, 1679985, 3853938, 697706, 697802, 697803])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0012 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0010 cutsR0X2T20Batch_part_0011)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0013 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0009 cutsR0X2T20Batch_part_0012)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0014 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0006 cutsR0X2T20Batch_part_0013)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0015 : CutBatch := (.leaf [
                3876321, 2729448, 633455, 829570, 828705, 829730, 829732, 1976612, 943396,
                838952, 698690, 302409, 335177, 630089, 337225, 632137])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0016 : CutBatch := (.leaf [
                633161, 2737640, 2434537, 1680873, 1681897, 337386, 632298, 633322, 2663915,
                302633, 630313, 925225, 632361, 927273, 937513, 302634, 630314])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0017 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0015 cutsR0X2T20Batch_part_0016)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0018 : CutBatch := (.leaf [
                632362, 2729519, 2360583, 4064320, 5118144, 3545408, 4069696, 4075840,
                4069702, 265637, 3807718, 694758, 709094, 2595306, 3508771, 5409322])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0019 : CutBatch := (.leaf [
                3770922, 628266, 841957, 726341, 726629, 824933, 842341, 842343, 4920938,
                824945, 4967682, 638280, 3780130, 3867779, 558371, 2819396, 755172])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0020 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0018 cutsR0X2T20Batch_part_0019)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0021 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0017 cutsR0X2T20Batch_part_0020)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0022 : CutBatch := (.leaf [
                820713, 166378, 5997897, 4916707, 2819556, 4949481, 1213930, 3905002, 3954819,
                726340, 2889028, 2906436, 726500, 2889252, 1971752, 4986410])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0023 : CutBatch := (.leaf [
                3933315, 3902857, 4982307, 2262564, 2885156, 4458787, 2198057, 4459049,
                788803, 2886186, 5972586, 4072049, 3410147, 3907811, 267589, 2361671, 267877])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0024 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0022 cutsR0X2T20Batch_part_0023)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0025 : CutBatch := (.leaf [
                267882, 923249, 268611, 366915, 301507, 367043, 370115, 367050, 3515939,
                298542, 364078, 370222, 926311, 268906, 531050, 533098, 959076])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0026 : CutBatch := (.leaf [
                268905, 2857577, 762473, 959081, 3071593, 4104548, 531049, 5161577, 268515,
                760035, 268647, 3908195, 268903, 760423, 2859623, 268907, 959083])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0027 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0025 cutsR0X2T20Batch_part_0026)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0028 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0024 cutsR0X2T20Batch_part_0027)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0029 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0021 cutsR0X2T20Batch_part_0028)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0030 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0014 cutsR0X2T20Batch_part_0029)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0031 : CutBatch := (.leaf [
                793187, 435297, 963873, 956706, 2529571, 1483043, 963937, 956770, 2529635,
                4109673, 435745, 2532899, 2531881, 964193, 957026, 2529891])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0032 : CutBatch := (.leaf [
                3061355, 5677411, 3815025, 800353, 5546211, 1823279, 1720943, 1823343,
                2871921, 301347, 435753, 538217, 2864753, 364066, 268904, 1351943, 4073031])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0033 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0031 cutsR0X2T20Batch_part_0032)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0034 : CutBatch := (.leaf [
                1680968, 1680977, 3920487, 2859633, 2360935, 3802727, 2852455, 4071783,
                869824, 1916526, 3036354, 5737925, 2493898, 5737930, 2601418, 492706])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0035 : CutBatch := (.leaf [
                820386, 3980450, 6073826, 6077922, 2932197, 2764262, 3649989, 2929093,
                2932165, 3650021, 2929125, 2601454, 3813870, 3977710, 6077934, 6083054,
                3988002])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0036 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0034 cutsR0X2T20Batch_part_0035)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0037 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0033 cutsR0X2T20Batch_part_0036)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0038 : CutBatch := (.leaf [
                3988014, 2493029, 5117122, 4920930, 3806822, 741998, 167106, 1412290, 1969346,
                3511490, 2197701, 6163810, 658790, 920934, 938342, 2592194])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0039 : CutBatch := (.leaf [
                2821570, 4931010, 5029314, 2493893, 4853190, 2756043, 395749, 821733, 362982,
                657894, 2263654, 2830958, 395887, 2592098, 5127522, 4865515, 395791])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0040 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0038 cutsR0X2T20Batch_part_0039)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0041 : CutBatch := (.leaf [
                920933, 2985349, 6017383, 3035495, 4087143, 4087365, 4962889, 3917389,
                5545123, 4018405, 2853253, 854405, 861573, 4021637, 854409, 4021641, 5998021])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0042 : CutBatch := (.leaf [
                3807685, 6003141, 4037061, 6017477, 5103045, 3807687, 5998028, 5103052,
                5998029, 3807693, 6003149, 6017485, 2931267, 3041893, 2973292, 3038834,
                1782947])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0043 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0041 cutsR0X2T20Batch_part_0042)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0044 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0040 cutsR0X2T20Batch_part_0043)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0045 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0037 cutsR0X2T20Batch_part_0044)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0046 : CutBatch := (.leaf [
                6010019, 1824931, 2826469, 3920160, 2832675, 1823013, 2858403, 2767273,
                1823145, 6019523, 6019525, 2871753, 755200, 776707, 755205, 776709])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0047 : CutBatch := (.leaf [
                776713, 755213, 755214, 776718, 2832963, 3887685, 4086341, 3884615, 3887687,
                2767433, 4930121, 3887689, 2871881, 3887694, 776784, 757360, 1890531])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0048 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0046 cutsR0X2T20Batch_part_0047)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0049 : CutBatch := (.leaf [
                4924709, 3908901, 2958629, 4039973, 1825155, 6161797, 4020613, 4086149,
                1990021, 3041669, 4020617, 5965260, 4970956, 1891907, 2937415, 1989196])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0050 : CutBatch := (.leaf [
                1990220, 1990252, 3041900, 4924579, 5540133, 4924803, 2820485, 1956229,
                4020615, 4021639, 861577, 5539237, 5544357, 4859301, 4957605, 6001063, 6017447])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0051 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0049 cutsR0X2T20Batch_part_0050)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0052 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0048 cutsR0X2T20Batch_part_0051)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0053 : CutBatch := (.leaf [
                1956300, 2820613, 2820620, 3802693, 1771077, 1771084, 3802702, 1771086,
                1771088, 727267, 2663811, 301475, 563619, 2663843, 6101415, 727491])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0054 : CutBatch := (.leaf [
                1377741, 1382861, 1812941, 1377870, 1574478, 1583694, 1714766, 1780302,
                1813070, 1720910, 1786446, 1819214, 5997856, 4031781, 2953607, 1934729,
                2655653])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0055 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0053 cutsR0X2T20Batch_part_0054)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0056 : CutBatch := (.leaf [
                2660773, 2661797, 2770341, 2868645, 5703081, 5711273, 2983369, 4921863,
                3480077, 1721925, 1787461, 1820229, 3614281, 2860617, 3614285, 3679821,
                1615437])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0057 : CutBatch := (.leaf [
                2828880, 1905255, 1905260, 2726117, 1789157, 4967653, 5065957, 2721157,
                1789317, 1789319, 6096293, 6101413, 6115749, 6118821, 6096300, 6099372,
                6112684])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0058 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0056 cutsR0X2T20Batch_part_0057)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0059 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0055 cutsR0X2T20Batch_part_0058)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0060 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0052 cutsR0X2T20Batch_part_0059)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0061 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0045 cutsR0X2T20Batch_part_0060)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0062 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0030 cutsR0X2T20Batch_part_0061)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0063 : CutBatch := (.leaf [
                2973100, 733637, 766405, 236045, 399909, 558636, 198192, 1783365, 740965,
                875109, 740967, 6114919, 875111, 740972, 875116, 842354])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0064 : CutBatch := (.leaf [
                2563169, 5715041, 2563265, 2767041, 2832579, 2770144, 2755809, 1646822,
                2826470, 1722598, 1788134, 2767137, 3815718, 2832678, 5984550, 2563489,
                5709222])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0065 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0063 cutsR0X2T20Batch_part_0064)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0066 : CutBatch := (.leaf [
                1722822, 1788358, 3885511, 2770496, 2767425, 2832966, 3887686, 4097184,
                1986721, 6183075, 3867941, 4018469, 4086147, 2819465, 2432417, 1711521])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0067 : CutBatch := (.leaf [
                1714593, 3048869, 3048901, 3070405, 2819529, 957901, 6161925, 6183429,
                2819593, 3037708, 2763329, 2755873, 1646022, 3879459, 1788454, 3879463,
                2837038])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0068 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0066 cutsR0X2T20Batch_part_0067)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0069 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0065 cutsR0X2T20Batch_part_0068)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0070 : CutBatch := (.leaf [
                1722950, 1788486, 3820103, 3820110, 2837070, 3884625, 3805216, 722016,
                2658528, 738528, 2838752, 2756833, 3867936, 2838816, 722211, 561568])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0071 : CutBatch := (.leaf [
                2331041, 2658727, 2838976, 596423, 598471, 2770464, 738848, 741920, 741927,
                741929, 2759214, 741934, 738880, 2839104, 741969, 922209, 3051936])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0072 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0070 cutsR0X2T20Batch_part_0071)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0073 : CutBatch := (.leaf [
                4102565, 4103589, 230853, 235973, 662981, 728517, 957893, 3054029, 200199,
                727589, 2830894, 727600, 558701, 134368, 5098725, 911589, 870695])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0074 : CutBatch := (.leaf [
                903463, 911655, 2000256, 2000261, 2025861, 99744, 134560, 658848, 953760,
                977317, 134567, 2395559, 855463, 5542311, 1905063, 5544359, 1910183])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0075 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0073 cutsR0X2T20Batch_part_0074)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0076 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0072 cutsR0X2T20Batch_part_0075)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0077 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0069 cutsR0X2T20Batch_part_0076)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0078 : CutBatch := (.leaf [
                2000300, 968108, 977324, 2011589, 2000332, 2021836, 99840, 624133, 2723335,
                740871, 3802656, 656933, 5904933, 1716773, 3802669, 5904941])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0079 : CutBatch := (.leaf [
                673325, 3802670, 725575, 738892, 1577549, 561741, 1885777, 2937425, 624229,
                558700, 722540, 738924, 869996, 1902189, 869997, 722542, 722544])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0080 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0078 cutsR0X2T20Batch_part_0079)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0081 : CutBatch := (.leaf [
                740976, 558705, 837233, 738930, 855329, 872737, 298279, 2690343, 599335,
                664871, 730407, 739623, 3879367, 656896, 741888, 2756097])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0082 : CutBatch := (.leaf [
                666113, 3804679, 741895, 4051463, 5899785, 3804681, 741897, 741902, 741936,
                725568, 2429505, 2626113, 2757185, 2769473, 561735, 3820105, 739913])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0083 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0081 cutsR0X2T20Batch_part_0082)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0084 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0080 cutsR0X2T20Batch_part_0083)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0085 : CutBatch := (.leaf [
                2763344, 741968, 674976, 1921185, 626912, 675040, 3576033, 668897, 631013,
                675045, 132352, 656640, 659712, 430337, 659713, 2953473])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0086 : CutBatch := (.leaf [
                668929, 4011265, 872705, 872709, 2526471, 658695, 2527495, 659719, 668935,
                656680, 853288, 658728, 855336, 872744, 2497985, 840135, 624128])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0087 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0085 cutsR0X2T20Batch_part_0086)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0088 : CutBatch := (.leaf [
                675328, 335361, 663041, 675333, 675335, 99848, 656904, 658952, 663054,
                5511717, 664101, 1717825, 2527815, 4798023, 669255, 2930247, 660040])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0089 : CutBatch := (.leaf [
                669256, 1888846, 2917996, 3918409, 2688617, 3983986, 1648195, 1807946,
                3545509, 5440936, 1279400, 5444008, 1282472, 1284520, 2917836, 1443277,
                1448397])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0090 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0088 cutsR0X2T20Batch_part_0089)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0091 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0087 cutsR0X2T20Batch_part_0090)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0092 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0084 cutsR0X2T20Batch_part_0091)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0093 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0077 cutsR0X2T20Batch_part_0092)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0094 : CutBatch := (.leaf [
                1279496, 1279528, 820780, 5473837, 2498093, 6063662, 1880622, 5473840,
                5342633, 858405, 199976, 858408, 1148264, 99689, 853384, 5572107])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0095 : CutBatch := (.leaf [
                394795, 853608, 460393, 866921, 878188, 834162, 2688520, 99880, 2360880,
                336464, 2688616, 2329985, 5115265, 5119366, 930316, 5115500, 4091504])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0096 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0094 cutsR0X2T20Batch_part_0095)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0097 : CutBatch := (.leaf [
                4857024, 4084225, 4589059, 5113347, 4076035, 4084230, 5911047, 2994695,
                331276, 4862512, 662593, 1477761, 331907, 662722, 1973442, 1986754])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0098 : CutBatch := (.leaf [
                1986850, 1969444, 1986854, 1987878, 1987106, 6181414, 1987113, 2756161,
                4598339, 4893251, 5943875, 4525636, 692835, 134756, 1969764, 922212, 4085350])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0099 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0097 cutsR0X2T20Batch_part_0098)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0100 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0096 cutsR0X2T20Batch_part_0099)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0101 : CutBatch := (.leaf [
                1969769, 1988201, 1740402, 2530336, 668704, 2661440, 662592, 672832, 2330720,
                1973346, 921731, 927875, 3474627, 1967299, 3480771, 3844291])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0102 : CutBatch := (.leaf [
                927939, 3036355, 927940, 673024, 673026, 902402, 935170, 905474, 938242,
                945410, 930051, 938246, 1987875, 938280, 3278179, 918883, 921955])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0103 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0101 cutsR0X2T20Batch_part_0102)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0104 : CutBatch := (.leaf [
                921956, 918886, 662978, 673314, 935458, 4076067, 2667048, 668200, 930344,
                673320, 935464, 938536, 5575235, 3543619, 3838531, 134724, 332356])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0105 : CutBatch := (.leaf [
                666182, 2796102, 668232, 2330656, 561408, 299271, 561415, 563463, 661767,
                2663687, 664839, 673031, 401863, 402887, 661960, 665032, 668174])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0106 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0104 cutsR0X2T20Batch_part_0105)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0107 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0103 cutsR0X2T20Batch_part_0106)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0108 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0100 cutsR0X2T20Batch_part_0107)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0109 : CutBatch := (.leaf [
                662056, 664110, 429281, 134401, 1248519, 1480967, 3280225, 3476833, 2429281,
                2625889, 3680609, 134503, 200039, 1249639, 134504, 201064])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0110 : CutBatch := (.leaf [
                232961, 5639681, 527873, 400897, 531969, 5646849, 535041, 537089, 525835,
                2428427, 527883, 535051, 400910, 2429515, 528971, 535115, 535120])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0111 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0109 cutsR0X2T20Batch_part_0110)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0112 : CutBatch := (.leaf [
                2956481, 1379684, 1583460, 329062, 3579329, 2956737, 2956742, 4000961,
                3411140, 827622, 855302, 1484039, 2196838, 438721, 864705, 2923974])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0113 : CutBatch := (.leaf [
                2975174, 1484231, 1881543, 2532808, 2962888, 822886, 855654, 2975334, 1877607,
                4492904, 5049960, 598535, 598567, 269872, 597552, 855393, 855400])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0114 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0112 cutsR0X2T20Batch_part_0113)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0115 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0111 cutsR0X2T20Batch_part_0114)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0116 : CutBatch := (.leaf [
                858472, 596360, 429505, 855489, 2957766, 200136, 855496, 858568, 200139,
                855499, 858571, 432588, 429665, 865889, 1642088, 855659])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0117 : CutBatch := (.leaf [
                603756, 298606, 429678, 855662, 435822, 865902, 3580196, 3578249, 2695716,
                3061028, 197992, 2000233, 2695684, 969252, 953899, 3343976, 2885224])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0118 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0116 cutsR0X2T20Batch_part_0117)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0119 : CutBatch := (.leaf [
                3343977, 1246827, 4104708, 4104713, 4787752, 5741163, 5095019, 2529900,
                265345, 789633, 2197761, 593156, 2361633, 2597158, 2197857, 429668, 200296])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0120 : CutBatch := (.leaf [
                200299, 434369, 428321, 1483041, 2531622, 428385, 429409, 3737960, 593256,
                3742056, 1848705, 435590, 2529675, 505446, 505451, 1548841, 2901377])
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0121 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0119 cutsR0X2T20Batch_part_0120)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0122 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0118 cutsR0X2T20Batch_part_0121)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0123 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0115 cutsR0X2T20Batch_part_0122)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0124 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0108 cutsR0X2T20Batch_part_0123)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0125 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0093 cutsR0X2T20Batch_part_0124)
/-- Generated certificate helper. -/
noncomputable def cutsR0X2T20Batch_part_0126 : CutBatch := (.branch
    cutsR0X2T20Batch_part_0062 cutsR0X2T20Batch_part_0125)

noncomputable def cutsR0X2T20Batch : CutBatch := cutsR0X2T20Batch_part_0126
/-- Ordered certificate data `cutsR0X2T20` for the quad cut6r0x2c case. -/
noncomputable def cutsR0X2T20 : List Nat := cutsR0X2T20Batch.toList
/-- Balanced list of cuts `cutsR0X2T21Batch` for the quad cut6r0x2c case. -/
noncomputable def cutsR0X2T21Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              843012, 2631942, 2926854, 2932998, 843076, 2926918, 3975496, 1878438, 1381800,
              3970472, 1878440, 829866, 843236, 843242, 876011, 2921997, 3478856, 2856264,
              2664776, 3877192, 1885512])
            (.leaf [
              1890632, 3741098, 5805544, 5031400, 1644010, 1873386, 1885674, 1886698, 1644013,
              2805252, 2838020, 3872264, 5036552, 3806730, 3872266, 1890826, 1742349, 775492,
              906564, 330056, 3705160, 756040]))
          (.branch
            (.leaf [
              4893098, 5016072, 657930, 690698, 1757706, 2938381, 908868, 535110, 830022,
              836166, 1813064, 6072904, 770632, 6079048, 6086216, 4958794, 5089866, 404045,
              830029, 832077, 3311944])
            (.leaf [
              3967304, 3970474, 3983786, 1778084, 2720036, 3872168, 3872170, 2823693, 2856424,
              3713642, 3910250, 1583730, 3910258, 1819250, 1791498, 2162948, 1605892, 622852,
              1607940, 624900, 4950276, 640260])))
        (.branch
          (.branch
            (.leaf [
              1819908, 773380, 2934022, 2661672, 1608004, 2984260, 1951044, 836934, 2934246,
              2936328, 1787140, 1605924, 3703080, 2720040, 2727208, 2737448, 1787204, 771396,
              1820132, 4965864, 771562])
            (.leaf [
              2299407, 3971599, 1935688, 1951048, 2660841, 629257, 2826864, 2770240, 6014272,
              4968768, 1823306, 2867787, 3035717, 2701901, 335458, 699687, 600360, 829736,
              837928, 4894023, 403784, 633160]))
          (.branch
            (.leaf [
              2732360, 371017, 698697, 699721, 693600, 403880, 698793, 403882, 700842, 403912,
              371145, 371146, 403914, 2502090, 403917, 633384, 829992, 2936360, 698921,
              829993, 841257])
            (.leaf [
              633386, 698922, 1756714, 1922603, 698925, 4008494, 3542632, 2723432, 2732648,
              2732650, 665826, 698594, 2805986, 698690, 371015, 698695, 2806114, 666050,
              371143, 666055, 3812807, 4018635]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              1717707, 6108782, 2963051, 2534855, 5871168, 3839552, 4902464, 724583, 734823,
              5951054, 693312, 202080, 5675367, 2962891, 708032, 1415623, 432583, 3346023,
              4627047, 432750, 3775086])
            (.leaf [
              636526, 366887, 693602, 334281, 367049, 2932898, 2599201, 2894113, 1246528,
              4425029, 2466273, 2597345, 2892257, 503265, 2932834, 1817761, 1981601, 2923683,
              2932899, 1621285, 1588709, 2465857]))
          (.branch
            (.leaf [
              941249, 5774531, 859331, 2965699, 531653, 761029, 924869, 770245, 934085,
              941253, 1858849, 3917093, 2466209, 1810849, 1813921, 2466210, 3906981, 761254,
              2466274, 2633186, 836069])
            (.leaf [
              537062, 2466285, 798241, 5473829, 2295338, 230954, 3381802, 3375661, 2458157,
              3513901, 3943983, 2927714, 769313, 2466275, 802337, 2465315, 3704357, 2661925,
              5815849, 3948073, 2901545, 4697647])))
        (.branch
          (.branch
            (.leaf [
              3948079, 2464931, 830627, 695619, 696803, 699875, 826915, 831011, 3507749,
              3966501, 2465317, 2924069, 2666021, 3976741, 6080037, 774304, 938145, 1822912,
              662725, 728261, 671941])
            (.leaf [
              737477, 741573, 774341, 776389, 663014, 1318373, 925157, 1712613, 926181,
              938469, 597413, 4081226, 3884391, 737509, 1983975, 558570, 6145447, 1510947,
              1510953, 4860960, 2457824, 4849888]))
          (.branch
            (.leaf [
              5768515, 539043, 672163, 667047, 4042151, 905639, 1989697, 1818786, 6176930,
              1989794, 770242, 5128386, 941250, 539107, 741670, 797921, 804065, 942305,
              3506599, 798183, 942567])
            (.leaf [
              5603879, 459309, 3616301, 3616303, 4080102, 3506663, 5112295, 2458093, 2458159,
              2556463, 4654563, 4851171, 655847, 667111, 938471, 932329, 938473, 4763201,
              4861505, 5916225, 670275, 3506759])))))
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              4751943, 4850247, 2458191, 2556495, 655951, 3616335, 667215, 670287, 4063783,
              4653639, 3616327, 2669127, 5768289, 1486049, 1410465, 1486241, 1584545, 4720035,
              1486247, 626287, 708210])
            (.leaf [
              732385, 929217, 3870183, 925285, 926309, 3743973, 5906661, 5916901, 4935909,
              4081223, 1281635, 462435, 1969767, 462441, 932466, 3743173, 3874245, 564832,
              1941097, 2834793, 2770336, 539049]))
          (.branch
            (.leaf [
              672171, 1716683, 733643, 672331, 2636365, 768589, 2769485, 2867789, 1711264,
              1777253, 1778277, 1778279, 1956457, 1782382, 1815150, 1825390, 3706215, 5913153,
              2769952, 4656225, 2019489])
            (.leaf [
              2770144, 4754657, 2755809, 3017953, 953569, 968933, 5165285, 4656417, 2755873,
              953697, 973157, 953703, 973159, 3684769, 672161, 656809, 269765, 598469, 664005,
              729541, 2695623, 2770496])))
        (.branch
          (.branch
            (.leaf [
              3606121, 3606125, 4860128, 3411172, 3481828, 4425123, 4654499, 4762183, 4860487,
              2756832, 4033763, 2986211, 593124, 594148, 598244, 598468, 598564, 2695719,
              3875367, 4071975, 3885607])
            (.leaf [
              4086311, 3875374, 3885614, 2331235, 2986595, 2986599, 4113831, 134368, 888103,
              907559, 2757184, 266855, 725607, 893543, 907879, 4110753, 4113825, 662976,
              4078113, 3881513, 2691655, 604753]))
          (.branch
            (.leaf [
              3029617, 978145, 4866305, 2527495, 938401, 971169, 2027937, 3817896, 539201,
              672321, 2527815, 3674696, 5902920, 3814984, 5915208, 892513, 1384040, 1816178,
              1583720, 1384048, 1873157])
            (.leaf [
              1250917, 1873509, 1874533, 1873512, 2936425, 1382661, 2298280, 332360, 1485384,
              3674701, 5673576, 3584616, 430706, 922226, 931442, 432389, 436485, 1675657,
              436805, 2733669, 3674728, 4732520]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              1675881, 1675884, 2626162, 1586802, 661765, 1180968, 197928, 201000, 198024,
              198025, 661925, 99752, 132520, 198056, 525736, 656808, 2231720, 2297256,
              1707432, 659880, 661928])
            (.leaf [
              132521, 198057, 201129, 198060, 660045, 922189, 934477, 938573, 663121, 1181288,
              1443432, 1574504, 657000, 1720936, 3278441, 132717, 525933, 657005, 919149,
              3674733, 660077, 922221]))
          (.branch
            (.leaf [
              1720941, 934509, 1987181, 5902962, 1720946, 934514, 938610, 396712, 1448360,
              1585576, 1585773, 3676776, 4070849, 4086215, 4086217, 2631809, 3477732, 3015969,
              2667552, 2765856, 5774433])
            (.leaf [
              2527360, 4666497, 3683457, 3684481, 2625667, 2527456, 2667744, 3618017, 3717345,
              2527460, 5705956, 3618020, 2667936, 2635172, 1344039, 1975847, 2530336, 3379296,
              436353, 3614849, 2526436, 5704932])))
        (.branch
          (.branch
            (.leaf [
              436452, 2566372, 5804288, 2756864, 2770176, 4733185, 4765953, 4864257, 4768001,
              2625795, 5705988, 2636036, 2396423, 4657415, 4755719, 2565383, 2668807, 4728232,
              4761000, 433600, 669120])
            (.leaf [
              433601, 4863425, 4629959, 4859336, 4629965, 4755015, 4867656, 2757216, 1987177,
              5704996, 4076961, 4076967, 1983911, 2825664, 561728, 463428, 561736, 571976,
              5913160, 5706340, 5706344, 1993953]))
          (.branch
            (.leaf [
              1937703, 463144, 659752, 298407, 429479, 920999, 1975719, 925217, 1975853,
              660041, 538189, 1948257, 4864616, 463465, 660073, 899689, 1718898, 1943777,
              6141153, 6145249, 663137, 5704964])
            (.leaf [
              703044, 1648869, 4868357, 870661, 872709, 870789, 2696583, 870792, 674341,
              2696743, 674344, 2696748, 665133, 2970181, 866888, 868936, 873032, 2970213,
              868968, 873064, 1917554, 2970226]))))))

/-- Ordered certificate data `cutsR0X2T21` for the quad cut6r0x2c case. -/
noncomputable def cutsR0X2T21 : List Nat := cutsR0X2T21Batch.toList
/-- Balanced list of cuts `cutsR0X2T22Batch` for the quad cut6r0x2c case. -/
noncomputable def cutsR0X2T22Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.leaf [
            1804648, 1709448, 1807752, 2871688, 824808, 1214984, 1706504, 821768, 1709576,
            824840, 840200, 2758156, 2265615, 562472, 1807656, 4965672, 2332041, 2265577,
            2921961, 2921993, 662920, 266728, 1872360, 827880, 297482, 3988841, 3443050])
          (.leaf [
            759177, 2920939, 2920971, 202252, 2759180, 5816616, 2859592, 2940200, 2940488,
            1574473, 561411, 5804323, 132392, 558376, 754984, 820520, 2658600, 2934056,
            5015048, 755272, 2925128, 528745, 3903849, 1872233, 770409, 835945, 2263530]))
        (.branch
          (.leaf [
            528875, 836075, 3904073, 758347, 1709384, 1578472, 2397706, 2758154, 2762250,
            4086341, 821738, 768361, 833897, 834057, 657930, 821770, 840202, 463371, 834059,
            665825, 6018145, 703681, 933057, 939201, 5901508, 2669696, 593027])
          (.leaf [
            870564, 1771682, 5971107, 2839747, 3022021, 3021987, 5134499, 5115238, 2530819,
            6095371, 5138955, 5134530, 5442913, 4725089, 5439937, 5151169, 527555, 3670369,
            200038, 4722022, 360971, 4075019, 3944929, 979430, 3041807, 3539457, 393793])))
      (.branch
        (.branch
          (.leaf [
            787009, 950849, 799297, 963137, 975425, 925254, 799311, 930383, 963151, 942671,
            975439, 979535, 98896, 229968, 393808, 233040, 396880, 400976, 934082, 950753,
            2949647, 5770337, 3981441, 3031236, 2633060, 3026276, 3031396])
          (.leaf [
            3026436, 721414, 5112326, 3583499, 4077067, 5780577, 1477761, 537729, 832641,
            429187, 5770371, 537731, 1441985, 1585345, 1978562, 3027298, 1412452, 1477988,
            437604, 537956, 1979748, 536934, 930150, 2862277, 3913029, 2871491, 774467]))
        (.branch
          (.leaf [
            2863429, 774470, 756101, 330118, 756102, 764294, 166406, 330246, 333318, 3475980,
            706723, 690340, 854180, 873636, 4011333, 362693, 428229, 437445, 767173, 767365,
            767366, 854533, 5309964, 821772, 829964, 3476076, 330352])
          (.leaf [
            854640, 862832, 920076, 928268, 4086339, 853385, 853387, 870860, 730505, 861577,
            874889, 606665, 763433, 861737, 876073, 1967664, 534089, 599625, 730697, 763465,
            606793, 737865, 739913, 776777, 1779276, 1655374, 2860625]))))
    (.branch
      (.branch
        (.branch
          (.leaf [
            927313, 941649, 2821317, 2196837, 593092, 951683, 853451, 591308, 1902028,
            1902123, 3540526, 1902126, 864814, 731717, 1770060, 2396780, 725612, 856684,
            730732, 861804, 875116, 868974, 1877617, 861809, 878193, 730738, 737906])
          (.leaf [
            399745, 3539339, 399809, 2490828, 596357, 3549611, 590284, 596428, 969164, 537037,
            534125, 5121645, 934509, 525608, 33160, 329288, 525896, 535112, 1813064, 4723304,
            3904104, 5018216, 6079080, 2940520, 3904105, 6066793, 6079081]))
        (.branch
          (.leaf [
            3989097, 1819250, 1884786, 3989106, 525769, 591305, 591433, 838217, 525902,
            2688590, 3909234, 33064, 1180040, 2229640, 5017992, 1180041, 329224, 6066796,
            5023340, 2920739, 2393674, 824709, 843333, 759397, 824933, 843365, 824940])
          (.leaf [
            951756, 1681925, 3676750, 1975921, 927346, 530888, 5113352, 1645125, 2295368,
            4069960, 4790862, 1681765, 334245, 3343788, 853420, 858540, 861612, 852428,
            858572, 2496973, 858573, 864717, 3540491, 5646859, 3540493, 2501133, 930317])))
      (.branch
        (.branch
          (.leaf [
            3540523, 3540525, 919085, 927277, 930349, 394800, 930352, 878188, 861805, 944749,
            2935365, 3539329, 3027330, 4075915, 427531, 534788, 196968, 2818438, 2294152,
            197003, 198027, 399755, 1583524, 928164, 934308, 534952, 2294216])
          (.leaf [
            524744, 197067, 399819, 3479813, 334181, 131432, 328040, 201064, 332136, 334184,
            5937541, 928171, 399915, 5642796, 402988, 922219, 706949, 198059, 624043, 334251,
            629163, 924075, 633259, 937387, 2796037, 2938380, 599660]))
        (.branch
          (.leaf [
            838252, 701825, 898465, 4049317, 3581356, 603597, 632365, 433761, 2989665, 898657,
            3820133, 4049509, 435820, 435821, 599661, 894573, 2700909, 2995821, 3000941,
            603758, 302705, 663153, 665201, 2897284, 2533796, 4041125, 4051365])
          (.leaf [
            664998, 1352230, 664102, 665126, 1713709, 2530916, 794212, 800356, 671334, 800364,
            3820141, 3002989, 1842305, 1852801, 1852833, 1951137, 1958305, 1477028, 1837476,
            1848740, 1615276, 1844652, 1619372, 1848748, 1852844, 1346093, 1706541])))))

/-- Ordered certificate data `cutsR0X2T22` for the quad cut6r0x2c case. -/
noncomputable def cutsR0X2T22 : List Nat := cutsR0X2T22Batch.toList
/-- Balanced list of cuts `cutsR0X2T23Batch` for the quad cut6r0x2c case. -/
noncomputable def cutsR0X2T23Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              2761859, 2860163, 774275, 2867491, 3904804, 2762051, 763203, 774467, 2757956,
              759108, 2762052, 763204, 774468, 759113, 868713, 770435, 770441, 868745])
            (.leaf [
              2973065, 868747, 3314084, 3445156, 3446180, 3876260, 3314089, 3446186, 824746,
              828842, 2867779, 843338, 770636, 2838852, 599459, 3876266, 266660, 565670]))
          (.branch
            (.leaf [
              827814, 761220, 758340, 3904073, 2229540, 3876259, 2229668, 2393412, 165284,
              2393508, 301571, 665092, 665098, 3974669, 1873485, 741507, 741699, 3676451])
            (.leaf [
              2298377, 3379785, 727171, 759939, 776323, 769284, 834820, 2940164, 6013224,
              2828611, 1890628, 334211, 727427, 760195, 731523, 2861443, 776579, 727428])))
        (.branch
          (.branch
            (.leaf [
              760196, 2828682, 1890724, 3609001, 2693635, 498180, 825860, 835076, 3685896,
              3980808, 5030408, 5706249, 3674633, 2636297, 1888778, 2560525, 2931213, 926851])
            (.leaf [
              941187, 600323, 764163, 1820931, 2857251, 923939, 941347, 233764, 921892,
              924964, 941348, 539944, 769320, 2434371, 927043, 928067, 927044, 731528]))
          (.branch
            (.leaf [
              764296, 4970888, 760201, 858505, 823716, 2925988, 2939304, 2696707, 299524,
              823812, 2926084, 1654280, 1655304, 1886728, 496137, 2953737, 465417, 498185])
            (.leaf [
              530953, 858633, 506377, 2963977, 540169, 867849, 2966025, 858636, 2396685,
              2565645, 2940484, 3685960, 4963912, 3980872, 6013512, 5037640, 506441, 2636361,
              2865737]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              540233, 769609, 2931277, 2603600, 2636368, 3979856, 2637392, 2932304, 605216,
              496768, 595072, 605312, 605313, 903456, 897385, 402921, 595488, 595492])
            (.leaf [
              599593, 2697505, 3549641, 2533825, 1714625, 1717697, 4527649, 2533696, 2730304,
              3781952, 2864576, 2533984, 2730592, 2864736, 2870880, 2533994, 2730602, 2733674]))
          (.branch
            (.leaf [
              3913326, 2992160, 1946880, 1953024, 1993984, 633120, 1714464, 2992416, 675104,
              904480, 1954080, 904488, 1939808, 1485248, 666048, 1812928, 669120, 774592])
            (.leaf [
              666057, 328297, 623209, 633449, 3582574, 764526, 435456, 926976, 730688,
              2398792, 268840, 432744, 2531944, 268913, 3482912, 1811936, 2859616, 2859456])))
        (.branch
          (.branch
            (.leaf [
              2669728, 492736, 2636997, 98725, 328101, 331173, 3906982, 2362853, 4558309,
              369125, 572928, 1314309, 2526725, 495109, 2657797, 1483269, 500229, 1614341])
            (.leaf [
              505349, 2668037, 572933, 3411471, 493088, 367141, 1546789, 1579557, 503333,
              536101, 2637349, 230950, 493094, 525862, 2596390, 3677734, 2637350, 2362949]))
          (.branch
            (.leaf [
              364101, 1478213, 369221, 1483333, 437829, 3411535, 3509839, 921167, 926287,
              929359, 1314384, 1478224, 1483344, 499872, 565408, 769221, 2867397, 3804581])
            (.leaf [
              2854309, 3920293, 429541, 2624997, 658917, 434661, 2630117, 664037, 538085,
              669157, 2769381, 658925, 2625029, 1871365, 2635269, 833029, 1884677, 232973,
              429583])))))
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              2625039, 538127, 500256, 434725, 500261, 533029, 664101, 762405, 827941, 505381,
              538149, 669221, 767525, 833061, 671269, 769573, 835109, 672293])
            (.leaf [
              770597, 836133, 774693, 840229, 843301, 769574, 770598, 663085, 761389, 774701,
              434735, 533039, 664111, 538159, 669231, 672303, 433712, 532016]))
          (.branch
            (.leaf [
              826928, 538160, 833072, 836144, 233037, 233040, 494181, 756325, 821861, 769637,
              835173, 1891941, 769638, 769649, 2899569, 835185, 810609, 843377])
            (.leaf [
              844401, 2769093, 966853, 970949, 974021, 953765, 971173, 974245, 3920294,
              971174, 974246, 2264549, 953829, 2463205, 3675621, 660965, 955877, 5778917])))
        (.branch
          (.branch
            (.leaf [
              667109, 962021, 967141, 971237, 967142, 971238, 953837, 971245, 757253, 3719685,
              770565, 771589, 3677702, 761350, 770566, 757261, 1215013, 1411621])
            (.leaf [
              559653, 657957, 1804837, 1837605, 952869, 2463269, 562725, 661029, 1807909,
              2889253, 955941, 568869, 667173, 1814053, 2895397, 962085, 673317, 771621]))
          (.branch
            (.leaf [
              804389, 968229, 807461, 971301, 1859109, 974373, 975397, 663078, 1809958,
              957990, 774694, 971302, 974374, 971309, 974381, 3511855, 661039, 955951])
            (.leaf [
              667183, 962095, 971311, 564784, 761392, 771632, 167072, 229796, 167392, 1587622,
              2013606, 4733414, 1587693, 958022, 1999437, 972397, 798322, 962162, 975474]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              896423, 470509, 536045, 539142, 470541, 536077, 539149, 470543, 536079, 1587727,
              896583, 361037, 885325, 896589, 962125, 978509, 538982, 964966])
            (.leaf [
              967014, 524705, 901547, 967083, 978347, 262735, 978539, 978541, 771235, 771459,
              1820037, 738883, 1820227, 837187, 1825347, 3988035, 843331, 771653]))
          (.branch
            (.leaf [
              771660, 776289, 841955, 4971073, 1890887, 1773130, 757326, 841297, 732385,
              2665921, 771521, 3679363, 3883139, 689444, 704804, 200998, 2298438, 2923078])
            (.leaf [
              2298441, 3971267, 2926147, 563779, 2625828, 3987619, 737605, 3883171, 729251,
              2400643, 296387, 624072, 298444, 626124, 632268, 6205025, 367214, 2364972,
              2725420])))
        (.branch
          (.branch
            (.leaf [
              693804, 696876, 708140, 267884, 2725484, 2725489, 3411404, 2365900, 303555,
              629192, 263779, 268910, 788067, 3347809, 2297217, 2297281, 1284449, 2890113])
            (.leaf [
              1344968, 2630252, 498248, 5872200, 638536, 708177, 1312360, 2728552, 1312366,
              1410670, 1803886, 629362, 760434, 773746, 3515841, 763329, 3449288, 763457]))
          (.branch
            (.leaf [
              632392, 3775016, 697793, 699841, 631336, 3809832, 697921, 700001, 694898,
              1822321, 2786720, 6096300, 1884745, 836201, 901737, 910953, 869997, 1884786])
            (.leaf [
              868978, 878194, 230560, 656544, 689312, 662688, 695456, 708768, 656800, 709024,
              656805, 689573, 709029, 728677, 826981, 842341, 943301, 943525, 943526]))))))

/-- Ordered certificate data `cutsR0X2T23` for the quad cut6r0x2c case. -/
noncomputable def cutsR0X2T23 : List Nat := cutsR0X2T23Batch.toList

theorem ok_r0_x2_t16 :
    validCell 20 30 moves L0 L1 2 16 cutsR0X2T16 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 2 16
    cutsR0X2T16Batch (by decide +kernel)
theorem ok_r0_x2_t17 :
    validCell 20 30 moves L0 L1 2 17 cutsR0X2T17 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 2 17
    cutsR0X2T17Batch (by decide +kernel)
theorem ok_r0_x2_t18 :
    validCell 20 30 moves L0 L1 2 18 cutsR0X2T18 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 2 18
    cutsR0X2T18Batch (by decide +kernel)
theorem ok_r0_x2_t19 :
    validCell 20 30 moves L0 L1 2 19 cutsR0X2T19 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 2 19
    cutsR0X2T19Batch (by decide +kernel)
theorem ok_r0_x2_t20 :
    validCell 20 30 moves L0 L1 2 20 cutsR0X2T20 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 2 20
    cutsR0X2T20Batch (by decide +kernel)
theorem ok_r0_x2_t21 :
    validCell 20 30 moves L0 L1 2 21 cutsR0X2T21 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 2 21
    cutsR0X2T21Batch (by decide +kernel)
theorem ok_r0_x2_t22 :
    validCell 20 30 moves L0 L1 2 22 cutsR0X2T22 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 2 22
    cutsR0X2T22Batch (by decide +kernel)
theorem ok_r0_x2_t23 :
    validCell 20 30 moves L0 L1 2 23 cutsR0X2T23 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 2 23
    cutsR0X2T23Batch (by decide +kernel)

end Sun273568.Quad.Prune6
