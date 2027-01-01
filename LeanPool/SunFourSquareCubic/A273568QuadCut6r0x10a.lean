/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves6
public import LeanPool.SunFourSquareCubic.A273568QuadLayers6

/-! # Quad Cut6r0x10a -/

@[expose] public section

namespace Sun273568.Quad.Prune6
open Sun273568.Quad Sun273568.Quad.Lite



/-- Balanced list of cuts `cutsR0X10T0Batch` for the quad cut6r0x10a case. -/
noncomputable def cutsR0X10T0Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.leaf [
            824614, 2804263, 674407, 2804327, 709223, 629361, 641649, 2804337, 708209,
            2924137, 2871918, 707106, 3853905, 695906, 707170, 3646627, 3908771, 3446947,
            3643555])
          (.leaf [
            2598117, 491847, 623114, 2603461, 2858597, 2865765, 1718894, 3905699, 2588901,
            499141, 3816903, 763331, 334017, 5744067, 769475, 501191, 665031, 1350243,
            3906147, 1812067]))
        (.branch
          (.leaf [
            468581, 1351278, 1711726, 1713774, 465520, 826657, 202051, 300355, 301379, 301603,
            301610, 629290, 632362, 1284705, 3843627, 630183, 640557, 2530887, 2534983])
          (.leaf [
            2733639, 4725329, 4823633, 639569, 5610098, 1846887, 597218, 607778, 641575,
            708135, 1615406, 695879, 708167, 3840593, 597607, 695911, 3381874, 2792050,
            2793074, 660710])))
      (.branch
        (.branch
          (.leaf [
            235809, 694817, 301609, 564641, 957857, 968097, 597415, 607789, 660045, 663117,
            3679787, 2802219, 3246688, 5802378, 4627043, 3381861, 1514085, 1808997, 3381868])
          (.leaf [
            1481328, 1677936, 1685104, 5609859, 3775084, 732483, 2465162, 2465386, 1278533,
            1284677, 3375690, 4599171, 1682826, 3545667, 3545676, 3546700, 634474, 596131,
            3581411, 603619]))
        (.branch
          (.leaf [
            3743205, 3885670, 921130, 3768938, 2738794, 1689923, 1690211, 3818890, 655714,
            938539, 2195650, 852326, 2262210, 2589890, 1545410, 1541442, 1541446, 1212641,
            1966305, 1971425])
          (.leaf [
            917857, 917863, 769579, 303713, 1549922, 769378, 638571, 370120, 2738669, 370248,
            1681997, 1418830, 1675855, 2895464, 1413746, 823922, 831090, 634276, 2862500,
            773540]))))
    (.branch
      (.branch
        (.branch
          (.leaf [
            3480045, 2693613, 4823533, 927339, 2468264, 1418856, 1844840, 371304, 797288,
            371309, 1415789, 1350255, 2502052, 2464168, 301544, 5472485, 5478629, 3611077,
            5478855])
          (.leaf [
            3676611, 1907203, 2635267, 1914371, 1917443, 2628110, 3447235, 3709379, 2663875,
            2398661, 2660878, 1413443, 233797, 3510659, 233861, 2331018, 1413514, 2724234,
            3375687, 1283559]))
        (.branch
          (.leaf [
            5440066, 1283687, 1283695, 627077, 4004428, 201155, 2666883, 4834828, 530659,
            528771, 530819, 3682691, 530823, 836071, 5063148, 532999, 2925063, 836103, 528908,
            2933263])
          (.leaf [
            3971655, 5439682, 327874, 1441986, 334018, 1448130, 403650, 3539139, 3545283,
            3682499, 3719555, 2634118, 2732422, 2736518, 563683, 573923, 530918, 825830,
            3981798, 573932])))
      (.branch
        (.branch
          (.leaf [
            1581574, 631302, 1876486, 1942022, 639494, 1884678, 1950214, 839174, 904710,
            1959430, 1622540, 1688076, 573967, 837135, 4391494, 3965510, 3971654, 825935,
            831056])
          (.leaf [
            2981986, 2988130, 393795, 787050, 2994274, 2982114, 2988258, 4391139, 5079267,
            2988259, 1442114, 393539, 5643658, 400874, 3546604, 4010476, 2982082, 891074,
            1147075, 131267]))
        (.branch
          (.leaf [
            1933507, 1182915, 2297027, 2985155, 1249475, 1937603, 2988227, 196838, 884966,
            917734, 2988262, 3021030, 4823430, 5052806, 623206, 897218, 3414246, 3973350,
            2990310, 3007718])
          (.leaf [
            2496902, 831974, 1926735, 819814, 2916978, 1884774, 2493635, 897219, 3023078,
            1913222, 1972806, 4069959, 6082150, 235747, 892131, 3539331, 524675, 868742,
            524908, 840006])))))

/-- Ordered certificate data `cutsR0X10T0` for the quad cut6r0x10a case. -/
noncomputable def cutsR0X10T0 : List Nat := cutsR0X10T0Batch.toList
/-- Balanced list of cuts `cutsR0X10T1Batch` for the quad cut6r0x10a case. -/
noncomputable def cutsR0X10T1Batch_part_0000 : CutBatch := (.leaf [
              6081796, 761284, 1822308, 1887844, 1891940, 1678564, 628999, 564676, 197159,
              3577347, 3773955, 762376, 773640, 843272, 2332169, 3413513, 3773961, 3806729,
              3970569, 3415561, 2727433, 3809801, 1822248, 2727465, 4824624, 4955696, 4967984,
              1822312])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0001 : CutBatch := (.leaf [
              1891944, 974440, 976488, 3821161, 3986025, 5715568, 4831856, 4864624, 4962928,
              5028464, 3821168, 3986032, 3809737, 5538339, 3777923, 3787145, 4826659, 2729516,
              3909164, 773676, 3821164, 773740, 774764, 3808878, 5033352, 3983753, 6081929,
              6082953])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0002 : CutBatch := (.branch cutsR0X10T1Batch_part_0000
    cutsR0X10T1Batch_part_0001)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0003 : CutBatch := (.leaf [
              773580, 2399788, 5873196, 5873198, 4967982, 6004332, 2924140, 5037676, 955843,
              3413449, 3806665, 974446, 5983857, 2873969, 1351012, 1678692, 1744228, 2794852,
              688683, 2727137, 3774721, 2727169, 401665, 635137, 962817, 3777985, 3415553,
              2727425])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0004 : CutBatch := (.leaf [
                4661761, 4825601, 2737667, 3415560, 2629128, 3678728, 2730510, 2005537,
                1485360, 1616432, 5813808, 3413569, 4629072, 3578449])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0005 : CutBatch := (.leaf [
                1352289, 4104801, 2008673, 4104808, 3580528, 3580530, 2663619, 5543139,
                6202598, 5157126, 5543239, 3483078, 3548614, 3549638, 3546625])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0006 : CutBatch := (.branch cutsR0X10T1Batch_part_0004
    cutsR0X10T1Batch_part_0005)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0007 : CutBatch := (.branch cutsR0X10T1Batch_part_0003
    cutsR0X10T1Batch_part_0006)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0008 : CutBatch := (.branch cutsR0X10T1Batch_part_0002
    cutsR0X10T1Batch_part_0007)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0009 : CutBatch := (.leaf [
              4108806, 2568712, 4108808, 2636296, 5159432, 5162534, 5708328, 5159464, 3544641,
              3545665, 3545672, 3060304, 201825, 628833, 956513, 3056835, 2016451, 4826339,
              628995, 956675, 471302, 964870, 3311937, 628033, 628035, 3311943, 5540167,
              628039])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0010 : CutBatch := (.leaf [
                4826439, 2727361, 3777987, 5545415, 3777991, 3777994, 635393, 963073, 573955,
                968195, 403974, 469510, 567814, 961030])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0011 : CutBatch := (.leaf [
                471558, 569862, 4766214, 5159430, 3546632, 5709320, 635400, 2734600, 970248,
                2004545, 956993, 202307, 2004547, 956995, 5681744])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0012 : CutBatch := (.branch cutsR0X10T1Batch_part_0010
    cutsR0X10T1Batch_part_0011)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0013 : CutBatch := (.branch cutsR0X10T1Batch_part_0009
    cutsR0X10T1Batch_part_0012)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0014 : CutBatch := (.leaf [
              5158480, 2729582, 398593, 529667, 6202982, 4763845, 5157061, 6210757, 962821,
              537093, 963077, 5157445, 4728035, 3056867, 966883, 3381697, 967175, 5812806,
              5162566, 3380321, 235976, 5873032, 3874312, 3880456, 3886600, 2328078, 3769870,
              3769865])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0015 : CutBatch := (.leaf [
                675112, 662920, 675208, 3808872, 3821160, 3808876, 3821166, 5709424, 3808880,
                2163015, 196935, 229703, 3440967, 2720071])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0016 : CutBatch := (.leaf [
                1868103, 198983, 231751, 3967303, 235847, 301383, 629063, 825671, 302407,
                630087, 826695, 5023047, 3984711, 3916291, 5767687])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0017 : CutBatch := (.branch cutsR0X10T1Batch_part_0015
    cutsR0X10T1Batch_part_0016)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0018 : CutBatch := (.branch cutsR0X10T1Batch_part_0014
    cutsR0X10T1Batch_part_0017)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0019 : CutBatch := (.branch cutsR0X10T1Batch_part_0013
    cutsR0X10T1Batch_part_0018)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0020 : CutBatch := (.branch cutsR0X10T1Batch_part_0008
    cutsR0X10T1Batch_part_0019)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0021 : CutBatch := (.leaf [
              2720263, 5774855, 4833799, 2933255, 229898, 426506, 1868298, 433674, 630282,
              826890, 636426, 833034, 2936330, 2860643, 232042, 4491882, 428650, 4819562,
              302698, 433770, 630378, 435818, 636522, 1650720, 831520, 837664, 2023521,
              2928832])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0022 : CutBatch := (.leaf [
              831681, 843969, 3072193, 2024641, 2860227, 1844419, 1858755, 5168323, 2023619,
              2860355, 2925894, 1891654, 1485312, 1878528, 806401, 1920513, 844289, 4022785,
              975361, 878081, 4123137, 2023939, 6014470, 2934278, 2907654, 2940422, 5168646,
              2941446])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0023 : CutBatch := (.branch cutsR0X10T1Batch_part_0021
    cutsR0X10T1Batch_part_0022)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0024 : CutBatch := (.leaf [
              3073542, 1891850, 3910158, 1802762, 1822218, 1804906, 761450, 1822314, 436848,
              3779184, 2861680, 956641, 2923745, 969953, 976097, 1343718, 1507558, 1868006,
              950502, 1516774, 1877222, 1882342, 964838, 976102, 1870145, 1887553, 1343814,
              1868102])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0025 : CutBatch := (.leaf [
                770499, 531911, 639431, 2924033, 832001, 393734, 1507846, 1606150, 1802758,
                1868294, 1999366, 766470, 832006, 2865670])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0026 : CutBatch := (.leaf [
                1882630, 950791, 5782023, 965127, 970247, 976391, 531982, 535054, 639502,
                770574, 531980, 639500, 1673443, 3972359, 3775783])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0027 : CutBatch := (.branch cutsR0X10T1Batch_part_0025
    cutsR0X10T1Batch_part_0026)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0028 : CutBatch := (.branch cutsR0X10T1Batch_part_0024
    cutsR0X10T1Batch_part_0027)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0029 : CutBatch := (.branch cutsR0X10T1Batch_part_0023
    cutsR0X10T1Batch_part_0028)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0030 : CutBatch := (.leaf [
              4857127, 5020967, 3775784, 2923816, 5905863, 5918151, 2727369, 2858441, 1823177,
              2924040, 597513, 2858505, 3787273, 674313, 772617, 1886729, 1823241, 2940425,
              2770446, 1711719, 826983, 3821159, 1887847, 840295, 2924136, 2727529, 663145,
              2858601])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0031 : CutBatch := (.leaf [
                826985, 1823337, 2940521, 3971329, 2923777, 773379, 235783, 465159, 825607,
                466183, 637191, 833799, 655687, 3803463])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0032 : CutBatch := (.leaf [
                664903, 3820871, 763331, 3810759, 761288, 773576, 3810762, 2772426, 761352,
                768520, 834056, 567822, 763502, 230913, 427521])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0033 : CutBatch := (.branch cutsR0X10T1Batch_part_0031
    cutsR0X10T1Batch_part_0032)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0034 : CutBatch := (.branch cutsR0X10T1Batch_part_0030
    cutsR0X10T1Batch_part_0033)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0035 : CutBatch := (.leaf [
              624129, 820737, 951809, 2930177, 2012673, 655879, 672263, 4628065, 2727521,
              2006625, 958064, 974448, 300129, 631905, 959585, 3606753, 5706977, 824545,
              5709025, 4831457, 833761, 827649, 976129, 234785, 267553, 628001, 824609, 955681])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0036 : CutBatch := (.leaf [
                269601, 2727201, 2923809, 4103457, 631073, 827681, 958753, 6212897, 4121889,
                955683, 6212899, 234791, 628007, 660775])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0037 : CutBatch := (.leaf [
                824615, 269608, 957736, 958760, 970024, 976168, 231745, 297281, 461121,
                234817, 300353, 464193, 302401, 466241, 630081])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0038 : CutBatch := (.branch cutsR0X10T1Batch_part_0036
    cutsR0X10T1Batch_part_0037)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0039 : CutBatch := (.branch cutsR0X10T1Batch_part_0035
    cutsR0X10T1Batch_part_0038)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0040 : CutBatch := (.branch cutsR0X10T1Batch_part_0034
    cutsR0X10T1Batch_part_0039)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0041 : CutBatch := (.branch cutsR0X10T1Batch_part_0029
    cutsR0X10T1Batch_part_0040)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0042 : CutBatch := (.branch cutsR0X10T1Batch_part_0020
    cutsR0X10T1Batch_part_0041)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0043 : CutBatch := (.leaf [
              468289, 632129, 637249, 461127, 234823, 464199, 660807, 466247, 662855, 637255,
              670023, 630088, 234825, 628041, 660809, 630089, 662857, 675145, 302529, 302538,
              630218, 662986, 827905, 958977, 834049, 965121, 958984, 836104])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0044 : CutBatch := (.leaf [
              976392, 433673, 2006537, 434697, 958985, 636425, 669193, 833033, 964105,
              2018825, 971273, 2024969, 466442, 663050, 637450, 670218, 675338, 636521,
              964201, 6213225, 2493824, 2690432, 3748224, 3246688, 2690656, 3246694, 2493536,
              2690144])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0045 : CutBatch := (.branch cutsR0X10T1Batch_part_0043
    cutsR0X10T1Batch_part_0044)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0046 : CutBatch := (.leaf [
              4590979, 2788544, 2919808, 2935168, 4294752, 4589664, 4786272, 2918496, 2919520,
              2928736, 2934880, 2296000, 3836096, 2297024, 2791616, 3246464, 2296192, 4589952,
              3737984, 2918784, 2297216, 2496896, 2693504, 2922880, 2929024, 3246467, 4589955,
              3737987])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0047 : CutBatch := (.leaf [
                2918787, 4787587, 3968387, 3748227, 5026179, 2935171, 3246470, 2903593,
                1873513, 2561646, 1213736, 2701935, 2925955, 2721064])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0048 : CutBatch := (.leaf [
                2328104, 2721320, 3751301, 6081993, 2923980, 3966505, 3984937, 2924076,
                3989036, 2924078, 3984942, 2924142, 2924145, 2936433, 2940529])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0049 : CutBatch := (.branch cutsR0X10T1Batch_part_0047
    cutsR0X10T1Batch_part_0048)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0050 : CutBatch := (.branch cutsR0X10T1Batch_part_0046
    cutsR0X10T1Batch_part_0049)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0051 : CutBatch := (.branch cutsR0X10T1Batch_part_0045
    cutsR0X10T1Batch_part_0050)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0052 : CutBatch := (.leaf [
              2869740, 1516014, 1810926, 3914222, 2935404, 496930, 2725154, 2735394, 5848549,
              1648108, 497250, 497257, 1516143, 1548911, 1647215, 2603631, 3646850, 4957570,
              3915138, 2598380, 4957676, 2866668, 4785349, 1770757, 1541445, 1770789, 2701930,
              2735266])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0053 : CutBatch := (.leaf [
                492770, 2735397, 492839, 5735746, 492871, 5997895, 769351, 2603626, 2702954,
                2837797, 2720003, 4818377, 773644, 229634])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0054 : CutBatch := (.leaf [
                3054978, 5971368, 957954, 974338, 957964, 970252, 3874317, 622690, 32930,
                491682, 33026, 622850, 3376386, 3769602, 2727170])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0055 : CutBatch := (.branch cutsR0X10T1Batch_part_0053
    cutsR0X10T1Batch_part_0054)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0056 : CutBatch := (.branch cutsR0X10T1Batch_part_0052
    cutsR0X10T1Batch_part_0055)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0057 : CutBatch := (.leaf [
              33029, 3736869, 329000, 3071362, 4425122, 3638690, 3644834, 3638693, 2327976,
              3868072, 2727522, 2870882, 3645026, 3915362, 6180451, 499309, 229474, 295010,
              1350754, 229635, 641219, 936131, 937155, 936133, 740614, 4081955, 4081957,
              936230])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0058 : CutBatch := (.leaf [
                599523, 4072931, 936419, 936421, 936422, 3033577, 937574, 3038831, 3885315,
                6047907, 2973859, 6048003, 2906371, 805125])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0059 : CutBatch := (.leaf [
                4829571, 1782179, 3870118, 1445292, 2837096, 1773165, 4920515, 592227, 788835,
                3950947, 3950949, 395427, 592035, 602275, 592229])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0060 : CutBatch := (.branch cutsR0X10T1Batch_part_0058
    cutsR0X10T1Batch_part_0059)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0061 : CutBatch := (.branch cutsR0X10T1Batch_part_0057
    cutsR0X10T1Batch_part_0060)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0062 : CutBatch := (.branch cutsR0X10T1Batch_part_0056
    cutsR0X10T1Batch_part_0061)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0063 : CutBatch := (.branch cutsR0X10T1Batch_part_0051
    cutsR0X10T1Batch_part_0062)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0064 : CutBatch := (.leaf [
              788837, 604517, 2834021, 1519209, 1555049, 2458917, 2698853, 165059, 722115,
              165123, 722179, 1213702, 591139, 918819, 605477, 933157, 492838, 605801, 857347,
              874755, 870691, 853288, 3034401, 639329, 934241, 937313, 1654117, 638313])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0065 : CutBatch := (.leaf [
                1981801, 937321, 495211, 506475, 605803, 606565, 460171, 2897387, 2884143,
                5997093, 2903401, 2885161, 3932651, 4063723])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0066 : CutBatch := (.leaf [
                4088299, 798180, 798189, 798255, 765508, 470605, 4995693, 1825093, 2884937,
                4982314, 1771113, 4916842, 3878178, 2822466, 2822754])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0067 : CutBatch := (.branch cutsR0X10T1Batch_part_0065
    cutsR0X10T1Batch_part_0066)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0068 : CutBatch := (.branch cutsR0X10T1Batch_part_0064
    cutsR0X10T1Batch_part_0067)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0069 : CutBatch := (.leaf [
              732777, 3871338, 2884930, 3956036, 724293, 724581, 4294250, 4327018, 2873925,
              765521, 798289, 5004881, 470642, 732786, 798322, 810148, 809285, 461221, 788901,
              801189, 365034, 791018, 798186, 365103, 735813, 768581, 801349, 809541])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0070 : CutBatch := (.leaf [
                810565, 461413, 789093, 801381, 1412714, 3935850, 363117, 461421, 789101,
                2567789, 365167, 791151, 798319, 3935858])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0071 : CutBatch := (.leaf [
                2886978, 2884994, 590252, 364034, 790018, 798210, 810500, 790026, 362018,
                788002, 798242, 33324, 788012, 459309, 470573])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0072 : CutBatch := (.branch cutsR0X10T1Batch_part_0070
    cutsR0X10T1Batch_part_0071)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0073 : CutBatch := (.branch cutsR0X10T1Batch_part_0069
    cutsR0X10T1Batch_part_0072)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0074 : CutBatch := (.branch cutsR0X10T1Batch_part_0068
    cutsR0X10T1Batch_part_0073)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0075 : CutBatch := (.leaf [
              765488, 798256, 810544, 99938, 2885218, 364130, 790114, 364144, 790128, 798320,
              460401, 463473, 470641, 801393, 765444, 798212, 364042, 798218, 798221, 757328,
              790096, 810576, 787052, 459373, 131697, 361073, 787057, 201263])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0076 : CutBatch := (.leaf [
                2464303, 793135, 3072612, 201327, 793199, 197233, 201329, 793201, 728554,
                796268, 960108, 2024044, 301679, 2464367])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0077 : CutBatch := (.leaf [
                370287, 4561521, 1846402, 2023810, 1837474, 962082, 1838658, 1858114, 2460898,
                4918498, 1183047, 1772871, 1773895, 363650, 330978])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0078 : CutBatch := (.branch cutsR0X10T1Batch_part_0076
    cutsR0X10T1Batch_part_0077)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0079 : CutBatch := (.branch cutsR0X10T1Batch_part_0075
    cutsR0X10T1Batch_part_0078)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0080 : CutBatch := (.leaf [
              4623586, 370914, 436450, 363748, 789732, 371170, 436706, 437730, 371175, 436711,
              437735, 363042, 821794, 1879586, 363053, 1890882, 168162, 364770, 2462946,
              365159, 809090, 1213826, 1840514, 366082, 792066, 792076, 787044, 1484992])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0081 : CutBatch := (.leaf [
                829632, 1487040, 1881280, 3615174, 1817030, 1619462, 1816070, 1848838,
                2012678, 4116048, 337510, 764518, 2730606, 3910254])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0082 : CutBatch := (.leaf [
                4598342, 3058246, 870432, 804033, 2697664, 596417, 804353, 567878, 766214,
                974086, 1819974, 538124, 2723200, 2788448, 3837123])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0083 : CutBatch := (.branch cutsR0X10T1Batch_part_0081
    cutsR0X10T1Batch_part_0082)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0084 : CutBatch := (.branch cutsR0X10T1Batch_part_0080
    cutsR0X10T1Batch_part_0083)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0085 : CutBatch := (.branch cutsR0X10T1Batch_part_0079
    cutsR0X10T1Batch_part_0084)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0086 : CutBatch := (.branch cutsR0X10T1Batch_part_0074
    cutsR0X10T1Batch_part_0085)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0087 : CutBatch := (.branch cutsR0X10T1Batch_part_0063
    cutsR0X10T1Batch_part_0086)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T1Batch_part_0088 : CutBatch := (.branch cutsR0X10T1Batch_part_0042
    cutsR0X10T1Batch_part_0087)

noncomputable def cutsR0X10T1Batch : CutBatch := cutsR0X10T1Batch_part_0088
/-- Ordered certificate data `cutsR0X10T1` for the quad cut6r0x10a case. -/
noncomputable def cutsR0X10T1 : List Nat := cutsR0X10T1Batch.toList
/-- Balanced list of cuts `cutsR0X10T2Batch` for the quad cut6r0x10a case. -/
noncomputable def cutsR0X10T2Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              3031656, 3020400, 4084336, 1709582, 1807886, 2804322, 2936068, 706850, 598569,
              631337, 4835881, 707177, 762371, 3919363, 4869744, 2870896])
            (.leaf [
              5033584, 3986032, 1887363, 2736388, 2932996, 1720772, 639524, 533032, 639528,
              709220, 2858498, 2858594, 533960, 625200, 1648241, 3541248]))
          (.branch
            (.leaf [
              592128, 602368, 4101445, 4101446, 952648, 3541504, 2492936, 166410, 2500128,
              2696736, 2699808, 5157414, 3748392, 5157416, 5163560, 3063338])
            (.leaf [
              962657, 5151905, 504003, 962755, 4111555, 400641, 957697, 2011393, 962819,
              957701, 400897, 235013, 231944, 400904, 963105, 504355])))
        (.branch
          (.branch
            (.leaf [
              963107, 966179, 504358, 966182, 395816, 952872, 395824, 963139, 2728992,
              2729120, 5874849, 628229, 2729504, 5153955, 398533, 962821])
            (.leaf [
              398853, 2971137, 2964993, 2727208, 2727432, 740872, 623113, 2727528, 5873264,
              5669379, 3815024, 3637538, 3644706, 636163, 636419, 4961795]))
          (.branch
            (.leaf [
              433672, 636424, 636515, 433768, 636520, 636528, 3641442, 3706978, 607297,
              967745, 968769, 3062882, 5714081, 569505, 571553, 964769])
            (.leaf [
              967841, 3062978, 3637571, 3637574, 2024965, 3710114, 820741, 2006081, 569441,
              4113505, 400545, 466081, 826529, 831649, 833697, 976033, 957602]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              962723, 393411, 5709313, 471553, 832001, 2931201, 393731, 400901, 466437,
              826885, 471557, 832005, 834053, 393734, 950370, 466177])
            (.leaf [
              826625, 833793, 964865, 976129, 957698, 466440, 834056, 466544, 670320, 834160,
              969825, 969985, 628225, 634436, 700004, 2398760]))
          (.branch
            (.leaf [
              628995, 956675, 629283, 629288, 629315, 629320, 629329, 665120, 660937, 674345,
              675369, 641609, 2754977, 3347587, 461126, 5477473])
            (.leaf [
              559334, 2656646, 559495, 100545, 658753, 3345802, 100769, 658849, 559301,
              199045, 559493, 563589, 3246470, 690598, 691622, 2197932, 2871813])))
        (.branch
          (.branch
            (.leaf [
              2758254, 5972259, 5917196, 2871820, 1722988, 674416, 838256, 2858370, 5905932,
              2871916, 925296, 3040880, 3038722, 974210, 843244, 1638927])
            (.leaf [
              755810, 756034, 1509699, 1804611, 965226, 1988869, 5840265, 4763011, 2862595,
              2864653, 2862691, 2864749, 3583600, 3911280, 335144, 2432392]))
          (.branch
            (.leaf [
              335241, 772621, 3342928, 1284706, 1284720, 1481328, 3513667, 5610883, 368010,
              1416707, 1278474, 1409546, 1416714, 531980, 536076, 1586701])
            (.leaf [
              2465386, 3381834, 531843, 232842, 2624940, 531021, 2858242, 2861448, 3911048,
              2858466, 4955624, 2869741, 1416712, 3911272, 2862700, 929392, 2858082])))))
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              6003971, 2862339, 771331, 567688, 1521261, 5613962, 328073, 764298, 3911050,
              539049, 768483, 459241, 590313, 604649, 754156, 768611])
            (.leaf [
              765546, 557448, 539043, 330945, 567493, 862405, 2966725, 567557, 862469, 869637,
              567558, 862470, 869638, 2656614, 461222, 461227]))
          (.branch
            (.leaf [
              166083, 464067, 6187333, 1969706, 3735914, 3342698, 3742058, 3246438, 3607910,
              3706214, 1618309, 2657675, 2197931, 3311971, 872773, 869701])
            (.leaf [
              560454, 869702, 869733, 560490, 6098282, 869738, 560522, 2838949, 2818309,
              1409637, 929093, 2949413, 3014952, 2818661, 2949733, 2818664, 2949737])))
        (.branch
          (.branch
            (.leaf [
              2964073, 937249, 2622056, 2835048, 623209, 637545, 5048939, 1848711, 436453,
              3061125, 4395330, 2330946, 2923682, 3073186, 5162498, 3750048])
            (.leaf [
              2883779, 2883907, 6029638, 557571, 2884099, 6095363, 804355, 869891, 877059,
              6029830, 3381826, 4395234, 2330850, 1415530, 1846794, 3381831]))
          (.branch
            (.leaf [
              3342695, 1573223, 3735911, 3742055, 2701671, 3752295, 3346786, 3346791, 3674471,
              3346794, 524807, 5675360, 196832, 426208, 458976, 590048])
            (.leaf [
              432352, 465120, 472288, 603360, 604384, 823522, 196928, 590144, 4666720, 364903,
              430439, 366951, 432487, 437607, 470375, 535911, 472423]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              537959, 432320, 891072, 4043968, 432486, 537958, 432512, 825730, 432518, 530822,
              537990, 432523, 530827, 537995, 1874370, 3971532])
            (.leaf [
              5847072, 5169670, 2994373, 2994757, 1513504, 5838880, 5062753, 465056, 596128,
              465057, 530593, 563361, 596129, 3684513, 3750049, 573601]))
          (.branch
            (.leaf [
              1654945, 607393, 966819, 399557, 956613, 5773665, 530789, 399941, 956997,
              3545670, 4102726, 897185, 897217, 1585509, 897601, 1814790])
            (.leaf [
              2022662, 5773739, 236074, 465451, 5773735, 432555, 538027, 596320, 891232,
              604512, 899424, 903520, 196838, 622822, 628966, 196934, 1874247])))
        (.branch
          (.branch
            (.leaf [
              603488, 629094, 2726247, 2736487, 641383, 835975, 891328, 5085638, 1874375,
              1874378, 268678, 532870, 268742, 629190, 631238, 268748])
            (.leaf [
              827852, 5773703, 6068618, 432556, 1586604, 1881516, 3981740, 196835, 491747,
              524515, 497891, 539875, 268518, 3342723, 524675, 196999]))
          (.branch
            (.leaf [
              262535, 524679, 3735943, 3965319, 268679, 596359, 825735, 532871, 598407,
              827783, 606599, 5032327, 590218, 819594, 6080906, 661699])
            (.leaf [
              465216, 604480, 661827, 661830, 661923, 199078, 657830, 661926, 661930, 3344710,
              3737927, 5835143, 2296202, 2689418, 2918794, 6068547, 1677732]))))))

/-- Ordered certificate data `cutsR0X10T2` for the quad cut6r0x10a case. -/
noncomputable def cutsR0X10T2 : List Nat := cutsR0X10T2Batch.toList
/-- Balanced list of cuts `cutsR0X10T3Batch` for the quad cut6r0x10a case. -/
noncomputable def cutsR0X10T3Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              426437, 3061358, 631076, 557634, 950850, 968258, 564804, 3061318, 570958,
              197201, 3061350, 5912174, 3055218, 459330, 603749, 597612, 3743109])
            (.leaf [
              637282, 2838059, 964838, 268545, 4593921, 401665, 4594951, 1717798, 3061286,
              971302, 4626984, 4101697, 4102721, 955975, 4102737, 6207057, 269928]))
          (.branch
            (.leaf [
              434792, 3546625, 3546631, 3055111, 6205959, 952842, 3062311, 2569478, 471303,
              3347777, 3344712, 436742, 231944, 395784, 428552, 3546632, 3579400])
            (.leaf [
              335374, 2569766, 505382, 506406, 433704, 466472, 472616, 966186, 2530864,
              2530928, 433777, 964102, 4626982, 956966, 2799152, 432710, 956998, 2530896])))
        (.branch
          (.branch
            (.leaf [
              958032, 964176, 693857, 695920, 3055216, 702064, 964208, 1283698, 1480306,
              956018, 3577088, 4003072, 6108416, 201985, 3544321, 4003168, 890208])
            (.leaf [
              911712, 202088, 2954600, 858472, 3577376, 3380769, 3841569, 2528808, 955944,
              964136, 3841584, 2006576, 2790432, 2790656, 3847424, 4887809, 5943553, 4004192]))
          (.branch
            (.leaf [
              2495848, 3847680, 2799112, 1913192, 2790944, 3348001, 236065, 3348011, 766181,
              962789, 974053, 472294, 2602214, 506086, 767495, 2569830, 5715559])
            (.leaf [
              775683, 2857123, 1546435, 4430081, 4594945, 2531840, 4396619, 1914368, 4019712,
              4010504, 1914376, 2531584, 2957568, 972295, 3547656, 3580424, 972327, 4123144]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              891467, 532048, 3768771, 3644677, 466536, 472680, 2760302, 4103429, 2654659,
              3808716, 967266, 3055208, 6207080, 532078, 536174, 667246, 672366])
            (.leaf [
              2017442, 4102241, 4593824, 596129, 1874081, 602273, 831649, 837793, 968865,
              3073185, 3053731, 3071139, 1891653, 1484390, 596197, 6002917, 772325, 399585]))
          (.branch
            (.leaf [
              1874145, 831713, 399589, 1874149, 831717, 842981, 838983, 2525477, 1870117,
              1881381, 3782089, 4863433, 2772425, 1507879, 5912169, 1513735, 671046])
            (.leaf [
              965958, 971078, 2629058, 666054, 1884615, 4102730, 4098209, 1887681, 3785159,
              592453, 1245767, 4825377, 958753, 4115745, 2012454, 202055, 235848, 669126])))
        (.branch
          (.branch
            (.leaf [
              662986, 2006562, 2013734, 1514023, 1284648, 964137, 236074, 433710, 431685,
              1250887, 964169, 202314, 663146, 808491, 786990, 1482306, 5938785])
            (.leaf [
              6220392, 2971248, 3074672, 5872768, 6200928, 2004033, 707713, 629025, 432424,
              432681, 669230, 1283650, 955970, 958018, 432713, 629321, 972385, 3845476]))
          (.branch
            (.leaf [
              2797099, 4831714, 4121199, 460258, 3048942, 3035760, 826828, 5472814, 3055212,
              3983852, 3211811, 2163810, 4655202, 1769635, 722083, 3409379, 3737061])
            (.leaf [
              624101, 641509, 599532, 1877484, 5964291, 5965315, 1081861, 1769989, 722437,
              264739, 631343, 959075, 3066476, 500335, 598639, 2702959, 2590181, 3751397])))))
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              1573422, 605797, 4832879, 641647, 592067, 936133, 928006, 66883, 4097347,
              952643, 330054, 5144963, 337290, 3057034, 960906, 2688162, 33093])
            (.leaf [
              33226, 2164226, 3017218, 33290, 625186, 2738338, 2738722, 3787301, 5873256,
              2654371, 4115843, 4103557, 4114821, 3054984, 4115848, 5811651, 2328005, 1607109]))
          (.branch
            (.leaf [
              2535011, 5879400, 970344, 630380, 970348, 360901, 361925, 368069, 2465381,
              4103554, 4798885, 468066, 498850, 623139, 499298, 499301, 503397])
            (.leaf [
              2727537, 302178, 229539, 1507491, 466083, 564387, 1620131, 433411, 630019,
              1784227, 302562, 302563, 433635, 466403, 435683, 468451, 472547, 466405])))
        (.branch
          (.branch
            (.leaf [
              433640, 539117, 368227, 433763, 630371, 433775, 732389, 1639810, 2621701,
              2632965, 2785828, 1914248, 2025864, 2025996, 1922433, 4010497, 4019713])
            (.leaf [
              1922572, 2020876, 1750572, 2026092, 3072259, 704868, 1547777, 4005377, 1552897,
              1752577, 1916417, 1750400, 1752449, 1916289, 1757571, 1752588, 1914240, 1922432]))
          (.branch
            (.leaf [
              665987, 698755, 701832, 895371, 538124, 1750540, 705036, 2733547, 3945963,
              2906667, 634415, 1680737, 796001, 806241, 4083042, 4078082, 3039755])
            (.leaf [
              806433, 796225, 932418, 2893387, 927307, 942667, 4995664, 932432, 942672,
              3955281, 626753, 626850, 299393, 3051905, 1872033, 1887393, 2461000, 2461064]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              3509642, 6073834, 6087146, 3510658, 3507594, 2462252, 470444, 2888230, 3052076,
              462412, 801357, 3919275, 3039693, 1986029, 1991149, 1846766, 1977838])
            (.leaf [
              1991150, 2895406, 732719, 831023, 809519, 842287, 844335, 708011, 775595,
              808363, 3067373, 1551748, 2567563, 3946891, 1879595, 1889835, 808296, 806312]))
          (.branch
            (.leaf [
              961964, 2010604, 370946, 371010, 371016, 961922, 470408, 371106, 371112,
              3615144, 470440, 634280, 3783080, 2468266, 371234, 961058, 962082])
            (.leaf [
              371240, 371242, 371245, 797229, 756964, 2886884, 3910884, 3955940, 3942660,
              331108, 757092, 789860, 1812836, 1805671, 1858919, 2894184, 371108, 764324])))
        (.branch
          (.branch
            (.leaf [
              797092, 765348, 798116, 810404, 765351, 798119, 810407, 797096, 2861483, 371236,
              797220, 1846820, 1846823, 797224, 797227, 801031, 396647])
            (.leaf [
              462183, 471399, 3944807, 801127, 1849704, 470407, 798087, 801159, 1849736,
              2013576, 1846828, 786820, 2894087, 2009351, 3549543, 2894183, 691496, 975136]))
          (.branch
            (.leaf [
              808230, 2003328, 951689, 694368, 694432, 700576, 694435, 775331, 465056, 471200,
              702624, 971939, 465088, 694464, 472256, 701632, 702656])
            (.leaf [
              465093, 694469, 702661, 688739, 1579201, 1448288, 1579361, 536929, 1579366,
              1481216, 301574, 1481222, 1484294, 708705, 530784, 700448, 706817, 972296]))))))

/-- Ordered certificate data `cutsR0X10T3` for the quad cut6r0x10a case. -/
noncomputable def cutsR0X10T3 : List Nat := cutsR0X10T3Batch.toList
/-- Balanced list of cuts `cutsR0X10T4Batch` for the quad cut6r0x10a case. -/
noncomputable def cutsR0X10T4Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              2726216, 635402, 2798186, 3906819, 1683777, 2727240, 2867656, 1744451, 630352,
              1651297, 4829805, 3773042, 2730510, 438497, 891429, 399944])
            (.leaf [
              3912007, 3447333, 297511, 202277, 427561, 4426049, 1280065, 1640513, 1645633,
              1280322, 2662946, 1647138, 1656354, 5168645, 1579271, 770567, 4693445]))
          (.branch
            (.leaf [
              4102341, 4121925, 4121926, 6086154, 3073546, 3685831, 368074, 368206, 3846465,
              6016458, 403969, 3844609, 700929, 700938, 3853834, 635208])
            (.leaf [
              761290, 3919370, 951877, 3060298, 534977, 3785160, 535041, 537089, 639496,
              535054, 639502, 3781197, 2797994, 3543624, 2804333, 1546561, 3971393])))
        (.branch
          (.branch
            (.leaf [
              2923841, 3743137, 2923937, 3751329, 3983777, 3852711, 5943879, 1546849, 1654369,
              1546858, 1752682, 2702957, 3967297, 3743297, 3748423, 2693746])
            (.leaf [
              2804338, 493889, 5479009, 597601, 635464, 3775050, 5873226, 4902474, 1383873,
              1872200, 505248, 669228, 701996, 709164, 702060, 702065, 3820070]))
          (.branch
            (.leaf [
              5802410, 4734464, 3718658, 5816746, 2361673, 5709386, 5713482, 2461264, 1514821,
              2330181, 1510981, 2592325, 1515077, 1555013, 2824780, 2398799, 2598514])
            (.leaf [
              494885, 501321, 736841, 495205, 298601, 495209, 501353, 2887280, 100778, 854340,
              855366, 657924, 2820612, 854532, 741892, 872964, 875012]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              495142, 3637858, 787042, 802402, 796272, 730729, 730736, 2904578, 2637357,
              1582640, 501361, 2834944, 1917440, 1923584, 3685920, 5816874])
            (.leaf [
              1606052, 1654374, 867942, 871014, 1608004, 4260260, 1608100, 1608196, 1787396,
              495136, 3967233, 3543560, 1854049, 3705094, 3574017, 3967105, 3016833]))
          (.branch
            (.leaf [
              4076673, 3040385, 3377345, 2656452, 2667780, 5013924, 2654692, 3965412, 2934244,
              3965421, 570884, 2527752, 561672, 570888, 567823, 2359844])
            (.leaf [
              426532, 2531876, 931041, 1619172, 931044, 935140, 2656516, 335201, 917985,
              928225, 2656740, 920036, 3032548, 935399, 2656744, 4522433, 4620737])))
        (.branch
          (.branch
            (.leaf [
              3712483, 3483115, 295406, 3483118, 426542, 829793, 5015969, 829931, 200235,
              1883265, 3836164, 1870084, 2802948, 1885444, 1889540, 4686244])
            (.leaf [
              1883556, 2934248, 3648001, 3651073, 1553924, 3932708, 2359855, 472193, 4655521,
              4688289, 2603425, 2931105, 2603521, 472580, 2603533, 1783937, 1383937]))
          (.branch
            (.leaf [
              1482241, 1515009, 2656708, 1614372, 1450272, 1814921, 2492908, 3414304, 2164161,
              1450240, 1924323, 2365801, 755139, 1819875, 5511520, 3709280, 4759904])
            (.leaf [
              5441988, 65985, 428481, 428484, 570820, 570823, 559560, 66017, 5800430, 5802478,
              570916, 570919, 197166, 557614, 432686, 570926, 557615])))))
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              3541480, 427233, 558307, 3572001, 558439, 2294217, 566499, 2523593, 1481161,
              561347, 2958563, 557350, 2228678, 566368, 296163, 5544288])
            (.leaf [
              303456, 566624, 296291, 566627, 2393447, 4030945, 757955, 856259, 875715,
              757987, 856291, 757990, 856294, 875750, 758211, 1802694, 758214]))
          (.branch
            (.leaf [
              758215, 889287, 767433, 852454, 1475054, 4030958, 1947118, 299459, 894407,
              435657, 199115, 297419, 2958819, 861671, 894439, 6137326])
            (.leaf [
              1918179, 2851273, 5703873, 798052, 5704102, 5736870, 1415595, 1411565, 3581377,
              3057089, 960961, 964033, 701896, 3483105, 4631073, 434729, 2431531])))
        (.branch
          (.branch
            (.leaf [
              637254, 833862, 964934, 838982, 970054, 834054, 965126, 1519114, 1879562,
              834058, 2013706, 1547850, 1551946, 506442, 1519184, 3064334])
            (.leaf [
              4726016, 3679495, 1687078, 1883686, 539872, 498944, 826624, 539904, 834816,
              835840, 835104, 4693541, 2633223, 368165, 503333, 503335, 2633287]))
          (.branch
            (.leaf [
              3685959, 361041, 492113, 868839, 370917, 501989, 459014, 2632967, 470536,
              536072, 539144, 492070, 229928, 4693550, 2599271, 502311, 3972648])
            (.leaf [
              502315, 633387, 4013543, 4734440, 4013544, 4014568, 369159, 4694535, 503303,
              369160, 503304, 732680, 4734479, 966191, 1417799, 1311304, 1409608]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              3670600, 1417800, 1581640, 1584712, 369232, 1581648, 368870, 531715, 336134,
              368902, 532742, 370950, 534790, 535814, 336230, 631142])
            (.leaf [
              729446, 633190, 731494, 740710, 336232, 639366, 3380480, 4594944, 4595872,
              3907877, 3511424, 2011496, 3073416, 4595973, 2595394, 492098, 524866]))
          (.branch
            (.leaf [
              1588802, 1588816, 736848, 491778, 524546, 3645895, 3645896, 540130, 966126,
              2597390, 1781320, 524898, 1573480, 1573490, 2834690, 2834786])
            (.leaf [
              5972328, 5980520, 6201803, 3415560, 3677704, 3415566, 3685794, 540072, 540173,
              973385, 737704, 737708, 573858, 573954, 2933986, 2934018, 3982599])))
        (.branch
          (.branch
            (.leaf [
              2934050, 3714343, 836903, 2934056, 842024, 565703, 869831, 565704, 827911,
              827912, 836104, 836109, 574024, 1621218, 2835746, 2939170])
            (.leaf [
              2835778, 2835810, 4932969, 4056455, 536971, 897419, 4047243, 967051, 978315,
              401867, 398796, 537195, 3675756, 3970668, 3977836, 398958, 6120674]))
          (.branch
            (.leaf [
              4731496, 3977832, 838882, 2939138, 893287, 2939266, 733576, 2939272, 907659,
              401864, 897484, 934283, 940427, 827752, 1876584, 828011, 902503])
            (.leaf [
              3711595, 2835714, 968008, 6201704, 967016, 5981544, 968040, 973160, 968042,
              967048, 973192, 973195, 2919842, 868779, 6078892, 958920, 978380]))))))

/-- Ordered certificate data `cutsR0X10T4` for the quad cut6r0x10a case. -/
noncomputable def cutsR0X10T4 : List Nat := cutsR0X10T4Batch.toList
/-- Balanced list of cuts `cutsR0X10T5Batch` for the quad cut6r0x10a case. -/
noncomputable def cutsR0X10T5Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.leaf [
          3780705, 3779841, 2862337, 366849, 399617, 628993, 3550465, 201153, 367041, 367048,
          371201, 633345, 634369, 634376, 368142, 766209, 969987, 1315425, 3510849, 3510862,
          961123, 5869921, 3770795, 2331083, 2331211, 3379790])
        (.leaf [
          3543617, 627297, 201160, 856520, 858568, 633358, 3543624, 269936, 5053897, 2333128,
          2858440, 2858600, 4955758, 5476648, 3073318, 773569, 6114753, 875969, 6114761,
          530689, 536833, 639233, 627137, 856513, 629185, 858561]))
      (.branch
        (.leaf [
          2726344, 1674628, 673249, 658924, 3881477, 625795, 736645, 3313124, 1510884,
          1512932, 735717, 2361857, 5969423, 1612036, 792836, 804100, 1554693, 669957, 670981,
          673256, 793092, 1250824, 1512968, 792072, 1513992, 793096])
        (.leaf [
          801288, 729613, 3752099, 739525, 3639424, 2263169, 2701475, 1906880, 2361636,
          3413348, 2361860, 2954758, 2364939, 4020741, 530528, 596163, 2918692, 2631170,
          5783042, 6162724, 6162948, 6166020, 2633792, 5638432, 2757985, 3885413, 2263553])))
    (.branch
      (.branch
        (.leaf [
          2627073, 3770884, 3773956, 2823691, 395296, 536608, 1902784, 1214657, 1214660,
          395553, 493888, 854336, 867648, 854342, 3770880, 5882368, 4017664, 467460, 3777028,
          3783172, 1214982, 1903110, 854538, 1891654, 3057958, 3073350])
        (.leaf [
          824515, 2935078, 6211878, 973094, 595107, 922787, 936099, 4789443, 922819, 936131,
          496837, 595141, 922821, 933061, 936133, 805350, 4494531, 791747, 599235, 795843,
          805059, 739619, 605478, 4078885, 4020745, 496835]))
      (.branch
        (.leaf [
          4723907, 736547, 874787, 940320, 737792, 940544, 723465, 3037705, 503970, 3646818,
          2631010, 1451522, 1552898, 1585666, 504325, 2598411, 1349131, 2627083, 4694307,
          5054755, 3041568, 3041792, 3041801, 539744, 867424, 868448])
        (.leaf [
          1554563, 3041440, 506019, 866467, 1588416, 3736739, 631073, 2950435, 2589989,
          2688293, 605477, 1515875, 4792675, 1653091, 3409315, 1574051, 2703557, 5506339,
          3638563, 6112800, 2953769, 2954528, 365920, 5782978, 6176270, 6177294, 6173198]))))

/-- Ordered certificate data `cutsR0X10T5` for the quad cut6r0x10a case. -/
noncomputable def cutsR0X10T5 : List Nat := cutsR0X10T5Batch.toList
/-- Balanced list of cuts `cutsR0X10T6Batch` for the quad cut6r0x10a case. -/
noncomputable def cutsR0X10T6Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.leaf [
            773379, 3784964, 696930, 2859619, 632067, 4828420, 1687683, 1581379, 2936227,
            828003, 369922, 2794754, 2796802, 2797122, 2797128, 2804322, 2870632, 2736552,
            836010, 2936429, 5543456, 839171, 2868770, 2863729, 2852354, 2868418, 629889,
            2727489])
          (.branch
            (.leaf [
              630340, 634436, 633987, 597601, 695922, 695914, 911522, 911714, 1920523,
              5085345, 263365, 99619, 886053, 263525])
            (.leaf [
              886117, 263526, 886121, 66979, 99747, 100771, 263589, 656805, 263590, 99753,
              263595, 1679851, 4460013, 4853229, 67075])))
        (.branch
          (.branch
            (.leaf [
              263685, 263686, 263691, 67085, 263693, 67171, 263781, 263782, 263787, 67181,
              263789, 3410541, 67184, 263792])
            (.leaf [
              3410544, 3344513, 559233, 563329, 4036737, 902273, 2364546, 2988196, 565444,
              4048161, 560420, 2985252, 4048164, 558374, 902497]))
          (.branch
            (.leaf [
              902500, 558441, 902505, 2197924, 2361764, 4819364, 3017124, 2362788, 2723236,
              3018148, 3776932, 6168996, 6180260, 559585])
            (.leaf [
              2364898, 4724194, 2630114, 2197988, 3312100, 2361828, 559588, 4819428, 3017188,
              2264548, 2362852, 560612, 2723300, 3018212, 562660]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              5871076, 565732, 5874148, 640484, 935396, 5131748, 565734, 560617, 3246573,
              3410413, 4819437, 4065773, 4820461, 5115373])
            (.leaf [
              2728429, 6169069, 6180333, 2361860, 559620, 565764, 558598, 558601, 558603,
              2361871, 559631, 565775, 560676, 560687, 673327]))
          (.branch
            (.leaf [
              1608289, 2361956, 559716, 565860, 558694, 3711590, 558697, 558699, 2361967,
              559727, 565871, 558704, 3705456, 3711600])
            (.leaf [
              2957669, 4461990, 3410529, 1909349, 1909355, 6168740, 6188196, 2364610, 4461764,
              3809477, 762212, 773476, 908644, 756132, 1810852])))
        (.branch
          (.branch
            (.leaf [
              773540, 2761126, 729510, 741798, 3776939, 762283, 773547, 756228, 762372,
              762379, 876043, 1804813, 762381, 757293])
            (.leaf [
              2957509, 1712485, 1921381, 1954149, 1712555, 1723819, 267682, 1709478, 5507585,
              562372, 565606, 1949218, 1949220, 1951268, 1936937]))
          (.branch
            (.leaf [
              1542756, 2362660, 2364770, 3413348, 2630050, 2592292, 626212, 638500, 626221,
              3347585, 562305, 6165634, 6168706, 6175874])
            (.leaf [
              6188162, 2594947, 925858, 945314, 3020964, 3645767, 2966889, 5710343, 4756833,
              869894, 625252, 631396, 1909350, 625261, 631405])))))
    (.branch
      (.branch
        (.branch
          (.leaf [
            1909360, 401701, 569637, 887105, 500034, 532802, 893250, 539970, 900418, 901442,
            264516, 493892, 887108, 500036, 893252, 900420, 565573, 565577, 893257, 2999625,
            3547557, 3542441, 401833, 264618, 526762, 532906, 264714, 606732])
          (.branch
            (.leaf [
              2756208, 3968624, 1785414, 5975632, 2928240, 1519174, 3649094, 1555014, 3509862,
              3812976, 1956994, 908450, 1957028, 1924613])
            (.leaf [
              859650, 2951693, 3040288, 3030400, 1952365, 1949158, 930022, 3042726, 5086700,
              5170208, 910592, 976128, 3075328, 976129, 910752])))
        (.branch
          (.branch
            (.leaf [
              910760, 3063840, 2006593, 3042534, 2986406, 790989, 6140134, 893318, 922022,
              4596166, 399815, 2765286, 3002854, 6140391])
            (.leaf [
              4051137, 889062, 921830, 917632, 5099745, 3014976, 917828, 2654534, 2752838,
              4072775, 894439, 6148583, 4072768, 938304, 897286]))
          (.branch
            (.leaf [
              367879, 896392, 368103, 368104, 400872, 2989544, 404968, 896488, 897512, 896492,
              3055176, 704673, 1744129, 236103])
            (.leaf [
              2791653, 900518, 4079014, 3542503, 4034023, 2668738, 2669090, 4766246, 573632,
              5029125, 5029413, 966181, 968230, 835112, 963109]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              1611296, 4761120, 3548709, 3682565, 6205701, 431659, 2626912, 539845, 539909,
              835845, 539910, 3063109, 572742, 869728])
            (.leaf [
              6202597, 2012423, 599360, 959813, 599367, 4105543, 3066183, 6205797, 2015589,
              1652071, 2012519, 3066215, 3061096, 5850474, 5163370]))
          (.branch
            (.leaf [
              568512, 965862, 505094, 2931975, 965958, 968006, 4111687, 568672, 437606,
              961894, 570726, 963942, 968038, 434536])
            (.leaf [
              573920, 673248, 573926, 3511424, 502981, 500965, 3511648, 2463076, 3679712,
              3679717, 1480036, 671936, 1921216, 1921504, 4018662])))
        (.branch
          (.branch
            (.leaf [
              2973158, 869801, 565675, 860587, 573867, 868779, 869803, 3446048, 5051680,
              5055776, 573795, 2965990, 836866, 839938])
            (.leaf [
              2704738, 6111616, 2704770, 836994, 838018, 3711368, 3973512, 3711371, 1349056,
              300489, 923081, 1975753, 6169035, 6104224, 868549]))
          (.branch
            (.leaf [
              2965989, 1417573, 363872, 1969504, 4074848, 2496960, 4069824, 2502080, 4074944,
              3027392, 2703714, 6177122, 3033442, 3718504])
            (.leaf [
              2703746, 4047234, 903554, 4048266, 5139906, 6176203, 3008972, 6145352, 3715466,
              5091786, 4010444, 6148423, 3875176, 2362763, 2499020]))))))

/-- Ordered certificate data `cutsR0X10T6` for the quad cut6r0x10a case. -/
noncomputable def cutsR0X10T6 : List Nat := cutsR0X10T6Batch.toList
/-- Balanced list of cuts `cutsR0X10T7Batch` for the quad cut6r0x10a case. -/
noncomputable def cutsR0X10T7Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              4884803, 236074, 230001, 700481, 700865, 395714, 690626, 1749442, 1744330,
              3841610, 1875530, 1889866, 3637857, 2932321, 5742192, 2793074, 1875570, 1889906,
              5741889, 2923841, 1883457])
            (.leaf [
              2924129, 1442019, 1673540, 3834435, 2327154, 2785906, 4426052, 4884804, 5938500,
              5742081, 1547873, 5938788, 5931620, 4005488, 66658, 2851938, 2852962, 5102690,
              2852002, 5997731, 6012067]))
          (.branch
            (.leaf [
              5102755, 66850, 787842, 3933573, 3955078, 66978, 2196770, 100642, 2852226,
              5997957, 3016069, 1990021, 2196898, 100770, 2197929, 1180770, 1180834, 918690,
              921762, 925858, 945314])
            (.leaf [
              1180835, 263458, 265506, 263462, 918914, 558498, 918946, 560546, 920994,
              3032482, 3016101, 99810, 132578, 263650, 558562, 3280354, 3411426, 3706338,
              3412450, 2658786, 3711458])))
        (.branch
          (.branch
            (.leaf [
              3278307, 722403, 725475, 132581, 263653, 266725, 3409382, 99817, 263657, 265705,
              99821, 5801453, 560621, 562690, 738831, 3412578, 561762, 565858, 902754,
              3412581, 2364015])
            (.leaf [
              561775, 565871, 2753698, 656578, 459971, 459973, 656581, 467141, 669893,
              3868163, 722444, 558605, 2871842, 670245, 670246, 885955, 3903874, 3936642,
              3956098, 3278211, 3933574]))
          (.branch
            (.leaf [
              3949986, 787878, 2885036, 4088236, 4031971, 889315, 886246, 893414, 132588,
              3868141, 2835949, 3999237, 3868173, 2865699, 3809826, 3809829, 3809830, 4006181,
              4006182, 2967045, 3613218])
            (.leaf [
              4688960, 4065568, 3018144, 1216034, 1316386, 1512994, 1316390, 1513008, 2966821,
              2967049, 2827785, 3684674, 1606149, 3673152, 3024160, 2624930, 2988130, 891042,
              3675330, 532674, 265538, 3607874]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              2624834, 1515842, 1581378, 565573, 2629958, 4759881, 3684866, 2627078, 2636298,
              2669066, 3719690, 3719693, 721187, 1540419, 1769987, 721417, 1580453, 1621509,
              2952512, 2966853, 1901061])
            (.leaf [
              262435, 5734722, 1540194, 491651, 721027, 736387, 32931, 5472420, 491684,
              498852, 33059, 622883, 263459, 623907, 264483, 624931, 631075, 3178789, 753827,
              886275, 4033027]))
          (.branch
            (.leaf [
              6150659, 3604643, 2603171, 854305, 3408165, 3999013, 854529, 2950665, 3613221,
              591010, 805026, 2973889, 2974209, 3933698, 3933701, 886277, 909829, 4022790,
              876705, 4022789, 5002852])
            (.leaf [
              2923649, 3375492, 4458820, 5939524, 3375489, 4426122, 1835137, 2366788, 1933697,
              1940865, 1968522, 1973642, 3211812, 1968682, 3211820, 3017260, 3967105, 2359460,
              5474468, 2366628, 5474497, 5472453])))
        (.branch
          (.branch
            (.leaf [
              5474501, 3953924, 66085, 3211814, 3375493, 3408261, 1318277, 328225, 852165,
              854213, 799971, 2897155, 800007, 426369, 295301, 303493, 894341, 435591, 931207,
              5071299, 295365])
            (.leaf [
              852421, 861637, 3998150, 796103, 927175, 5136839, 295372, 917964, 2533923,
              295461, 1933861, 297509, 1935909, 894501, 435751, 5121575, 931367, 295468,
              426540, 435756, 898604]))
          (.branch
            (.leaf [
              931372, 3042860, 295470, 918062, 6170158, 4065670, 2996608, 887332, 920100,
              4055588, 6185508, 6188580, 2998400, 4426053, 4458821, 1652264, 3736177, 597617,
              436321, 436769, 1487144])
            (.leaf [
              403051, 3738084, 1476897, 3541478, 2803047, 3846636, 794752, 65729, 919878,
              1974666, 2994571, 1978763, 945547, 1278501, 1941029, 945707, 795872, 698851,
              1911267, 1922531, 864747, 393708])))))
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              796963, 694660, 690660, 2425321, 2427369, 4085227, 1978860, 4085228, 229665,
              426273, 433441, 303456, 5138790, 303488, 894343, 945543, 1487240, 303499,
              926091, 4063718, 1925347])
            (.leaf [
              2901251, 2901283, 567592, 796968, 2901288, 796007, 808295, 942439, 3211718,
              4065734, 1925575, 797128, 328137, 6029769, 2894281, 5136843, 4085223, 403944,
              2163182, 328174, 4063726]))
          (.branch
            (.leaf [
              330222, 3017198, 928238, 4760771, 5055683, 939398, 939399, 5931462, 5068230,
              5133766, 3840460, 939468, 3834342, 3836390, 4085222, 3834350, 4085230, 1975491,
              2953667, 3019203, 943564])
            (.leaf [
              299459, 927171, 690630, 697799, 861639, 894407, 697803, 927179, 894535, 297550,
              887374, 894542, 3016900, 945380, 3851494, 869606, 1921254, 3035366, 887268,
              3017188, 945636, 4052455])))
        (.branch
          (.branch
            (.leaf [
              4091367, 1942758, 1955046, 3854758, 1994182, 2396390, 2789606, 2953446, 295334,
              3801510, 4882854, 5046694, 664998, 697766, 861606, 4018598, 4019622, 697767,
              861607, 4019623, 697771])
            (.leaf [
              2228678, 2789830, 3019206, 2789831, 4882893, 3684384, 704641, 538848, 538849,
              934116, 695553, 906500, 531809, 695649, 704865, 704868, 803172, 808292, 2792808,
              698913, 808484]))
          (.branch
            (.leaf [
              906788, 939556, 906792, 808491, 531617, 695457, 704673, 2792709, 2792805,
              4022627, 6102373, 2970981, 2905448, 6038979, 2974155, 5138891, 894412, 945612,
              337441, 894510, 945710])
            (.leaf [
              4988200, 861539, 861543, 944487, 796107, 861643, 894503, 945703, 335401, 302635,
              925227, 5121579, 2011496, 2012520, 2692580, 1447404, 595075, 568517, 666821,
              672965, 672997, 568677]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              3550566, 595427, 2502123, 4764262, 2195808, 2589024, 2621792, 505192, 537960,
              570728, 3580328, 532904, 538024, 3022249, 538027, 2392576, 2589184, 2818560,
              3037705, 4686347, 5645888])
            (.leaf [
              4731456, 5644872, 4731464, 533069, 926285, 934477, 927312, 3875240, 5977512,
              3547592, 5808584, 5812680, 5815752, 2833864, 3884488, 1318349, 728525, 2826701,
              4764232, 2499150, 5808718]))
          (.branch
            (.leaf [
              5809742, 3745358, 5812814, 607822, 3683944, 1900896, 1903968, 1916256, 1917280,
              2654731, 5815819, 6177195, 2458112, 3878400, 3878409, 5112331, 4079115, 5129739,
              672002, 562633, 529986])
            (.leaf [
              562761, 4068937, 935497, 267854, 300622, 398926, 562766, 595534, 534112, 534130,
              1805664, 1817952, 1818976, 3983586, 2690402, 2692546, 6067650, 838082, 2935239,
              438531, 842024, 396643])))
        (.branch
          (.branch
            (.leaf [
              953699, 962915, 504168, 536936, 533984, 398819, 955875, 963043, 1584619, 962027,
              537067, 963051, 967147, 836200, 672367, 5743808, 1582272, 1588416, 3718336,
              1622208, 5743846])
            (.leaf [
              2669798, 2601222, 1585414, 1588486, 1551718, 1621350, 1584614, 1585638, 574048,
              574054, 673383, 837223, 840295, 2662663, 4048135, 6150440, 4046183, 4046184,
              2999656, 3042665, 4694471]))
          (.branch
            (.leaf [
              4792775, 3872201, 599527, 733672, 737768, 366057, 726505, 732649, 726510,
              733678, 739822, 2662983, 5841479, 5809735, 3745351, 4802119, 403023, 534095,
              599631, 910951, 672360])
            (.leaf [
              901736, 905832, 910953, 901739, 574016, 670950, 4699392, 2635008, 2995624,
              5101992, 5101993, 5036457, 3973543, 3987913, 200032, 4725088, 4757856, 940393,
              822700, 727499, 737771, 5118411]))))))

/-- Ordered certificate data `cutsR0X10T7` for the quad cut6r0x10a case. -/
noncomputable def cutsR0X10T7 : List Nat := cutsR0X10T7Batch.toList

theorem ok_r0_x10_t0 :
    validCell 20 30 moves L0 L1 10 0 cutsR0X10T0 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 10 0
    cutsR0X10T0Batch (by decide +kernel)
theorem ok_r0_x10_t1 :
    validCell 20 30 moves L0 L1 10 1 cutsR0X10T1 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 10 1
    cutsR0X10T1Batch (by decide +kernel)
theorem ok_r0_x10_t2 :
    validCell 20 30 moves L0 L1 10 2 cutsR0X10T2 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 10 2
    cutsR0X10T2Batch (by decide +kernel)
theorem ok_r0_x10_t3 :
    validCell 20 30 moves L0 L1 10 3 cutsR0X10T3 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 10 3
    cutsR0X10T3Batch (by decide +kernel)
theorem ok_r0_x10_t4 :
    validCell 20 30 moves L0 L1 10 4 cutsR0X10T4 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 10 4
    cutsR0X10T4Batch (by decide +kernel)
theorem ok_r0_x10_t5 :
    validCell 20 30 moves L0 L1 10 5 cutsR0X10T5 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 10 5
    cutsR0X10T5Batch (by decide +kernel)
theorem ok_r0_x10_t6 :
    validCell 20 30 moves L0 L1 10 6 cutsR0X10T6 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 10 6
    cutsR0X10T6Batch (by decide +kernel)
theorem ok_r0_x10_t7 :
    validCell 20 30 moves L0 L1 10 7 cutsR0X10T7 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 10 7
    cutsR0X10T7Batch (by decide +kernel)

end Sun273568.Quad.Prune6
