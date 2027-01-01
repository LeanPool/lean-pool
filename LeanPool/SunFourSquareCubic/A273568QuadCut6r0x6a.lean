/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves6
public import LeanPool.SunFourSquareCubic.A273568QuadLayers6

/-! # Quad Cut6r0x6a -/

@[expose] public section

namespace Sun273568.Quad.Prune6
open Sun273568.Quad Sun273568.Quad.Lite



/-- Balanced list of cuts `cutsR0X6T0Batch` for the quad cut6r0x6a case. -/
noncomputable def cutsR0X6T0Batch_part_0000 : CutBatch := (.leaf [
              3514957, 495970, 2462082, 267682, 2463138, 2594210, 369058, 267842, 2463298,
              369218, 2564674, 3616322, 395853, 267853, 398925, 2627149, 401997, 405069,
              537165, 4687138, 1548482, 690598, 696742, 703910, 704934, 5769798, 5933638,
              5775942])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0001 : CutBatch := (.leaf [
              3842630, 4899398, 1739341, 696909, 1748557, 1753677, 738691, 597608, 808195,
              2764162, 2904456, 742979, 808515, 2905672, 1312354, 4851298, 1712738, 743011,
              808547, 4903528, 2904680, 2905704, 741996, 460402, 689778, 722546, 788082,
              2800242])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0002 : CutBatch := (.branch cutsR0X6T0Batch_part_0000
    cutsR0X6T0Batch_part_0001)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0003 : CutBatch := (.leaf [
              2898546, 3848772, 1653348, 3848804, 707172, 2892363, 3711330, 806249, 2662987,
              804427, 1679718, 5087659, 3644707, 531747, 539939, 531749, 540073, 929349,
              471628, 498851, 539811, 2327971, 3677603, 499109, 531877, 540069, 3644963,
              3677731])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0004 : CutBatch := (.leaf [
                5783075, 499237, 532005, 540197, 529965, 3644973, 2629165, 530001, 230498,
                394338, 400482, 4562082, 2661538, 2665634])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0005 : CutBatch := (.leaf [
                66754, 132290, 394434, 133314, 2492610, 397506, 3638467, 525507, 722115,
                536771, 733379, 539843, 736451, 737475, 539845])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0006 : CutBatch := (.branch cutsR0X6T0Batch_part_0004
    cutsR0X6T0Batch_part_0005)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0007 : CutBatch := (.branch cutsR0X6T0Batch_part_0003
    cutsR0X6T0Batch_part_0006)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0008 : CutBatch := (.branch cutsR0X6T0Batch_part_0002
    cutsR0X6T0Batch_part_0007)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0009 : CutBatch := (.leaf [
              230690, 296226, 558370, 302370, 564514, 2663714, 230691, 492835, 525603, 498981,
              564517, 539941, 572709, 573733, 492838, 525606, 539942, 2396546, 397698,
              2499970, 397702, 725382, 2492994, 395846, 537158, 930380, 2699459, 4073861])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0010 : CutBatch := (.leaf [
              399939, 4758090, 4758085, 5020229, 5445194, 5020234, 3751107, 834757, 5019050,
              2932262, 198211, 531717, 3546499, 5030314, 5030442, 5030474, 1283500, 2599333,
              2432428, 2694691, 2703907, 395328, 2656320, 3999808, 569408, 864320, 2966592,
              503904])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0011 : CutBatch := (.branch cutsR0X6T0Batch_part_0009
    cutsR0X6T0Batch_part_0010)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0012 : CutBatch := (.leaf [
              864352, 867424, 2669728, 2664610, 5638336, 4698304, 2966848, 2966850, 3037578,
              6187402, 504291, 4698598, 2997741, 2656832, 2656834, 4081221, 4081226, 2664770,
              4598146, 5056898, 940424, 2688195, 6107267, 3649699, 2666821, 2972035, 4882692,
              2818499])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0013 : CutBatch := (.leaf [
                5979587, 2556356, 2905700, 2826862, 3882275, 2822537, 2556360, 2833865,
                4657736, 4887112, 3848776, 2822729, 2757196, 1507588])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0014 : CutBatch := (.leaf [
                4897028, 3932419, 2818467, 703080, 801384, 2838917, 3813827, 2838981, 3813836,
                3650115, 5911107, 5914179, 2758220, 1541709, 2765390])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0015 : CutBatch := (.branch cutsR0X6T0Batch_part_0013
    cutsR0X6T0Batch_part_0014)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0016 : CutBatch := (.branch cutsR0X6T0Batch_part_0012
    cutsR0X6T0Batch_part_0015)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0017 : CutBatch := (.branch cutsR0X6T0Batch_part_0011
    cutsR0X6T0Batch_part_0016)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0018 : CutBatch := (.branch cutsR0X6T0Batch_part_0008
    cutsR0X6T0Batch_part_0017)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0019 : CutBatch := (.leaf [
              3816867, 2838949, 660908, 3545539, 498115, 671181, 5900877, 661069, 2768461,
              3650126, 3652174, 2230857, 1513930, 1645002, 2822437, 2822533, 2822725, 2363688,
              5869960, 491939, 2833833, 799107, 807299, 164301, 726477, 1706565, 398926,
              464462])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0020 : CutBatch := (.leaf [
              661070, 728227, 737443, 728355, 728357, 497059, 529827, 726435, 737701, 398915,
              529987, 434528, 898400, 5376384, 4460928, 6130080, 6136224, 6140320, 1417644,
              5507660, 1417804, 2993741, 6112585, 5050752, 866698, 4008228, 2666816, 3027269])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0021 : CutBatch := (.branch cutsR0X6T0Batch_part_0019
    cutsR0X6T0Batch_part_0020)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0022 : CutBatch := (.leaf [
              897504, 6140397, 503968, 504229, 504293, 5779949, 3685869, 5095917, 1902720,
              5769636, 5779876, 5095844, 1315010, 561506, 3641734, 4723078, 570955, 133184,
              297024, 460864, 299072, 462912, 856128, 468032, 861248, 866368, 133312, 460992])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0023 : CutBatch := (.leaf [
                397504, 463040, 495808, 471232, 506048, 460994, 2623682, 528578, 538818,
                861472, 861474, 869666, 297344, 395648])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0024 : CutBatch := (.leaf [
                461184, 299392, 4592000, 463232, 402816, 468352, 861568, 471424, 866688,
                133506, 297346, 362882, 461186, 854402, 1905026])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0025 : CutBatch := (.branch cutsR0X6T0Batch_part_0023
    cutsR0X6T0Batch_part_0024)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0026 : CutBatch := (.branch cutsR0X6T0Batch_part_0022
    cutsR0X6T0Batch_part_0025)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0027 : CutBatch := (.branch cutsR0X6T0Batch_part_0021
    cutsR0X6T0Batch_part_0026)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0028 : CutBatch := (.leaf [
              2467202, 2565506, 861570, 3616130, 863618, 866690, 133510, 395654, 4657542,
              471430, 861577, 362914, 2623906, 535970, 5638566, 4698534, 2634150, 395692,
              404908, 732588, 461376, 363074, 461378, 2624066, 536130, 568898, 539202, 571970])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0029 : CutBatch := (.leaf [
                2671170, 2636358, 920140, 2567756, 929356, 932428, 368034, 264384, 401600,
                499904, 500128, 401830, 6130244, 6144580])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0030 : CutBatch := (.leaf [
                4753994, 1581644, 5081408, 6129988, 630023, 2833799, 673160, 3874275, 3874279,
                723527, 728675, 728679, 728687, 661890, 691812])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0031 : CutBatch := (.branch cutsR0X6T0Batch_part_0029
    cutsR0X6T0Batch_part_0030)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0032 : CutBatch := (.branch cutsR0X6T0Batch_part_0028
    cutsR0X6T0Batch_part_0031)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0033 : CutBatch := (.leaf [
              2297452, 3807619, 3853800, 5877229, 6038127, 2905711, 2871556, 3738189, 4934221,
              4463209, 5605799, 5606823, 2723239, 2731431, 2723431, 3772013, 3772904, 3838440,
              2462185, 2231788, 692815, 3510565, 2829605, 2829733, 2829737, 3920355, 2757100,
              1675493])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0034 : CutBatch := (.leaf [
                2870535, 2855399, 2859495, 707845, 2797029, 2840133, 2831952, 755975, 368935,
                1791333, 2787688, 2698661, 2820523, 2459111])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0035 : CutBatch := (.leaf [
                765415, 3921384, 734731, 1755717, 1788485, 1739336, 428619, 690763, 2820683,
                472651, 702027, 734795, 703051, 735819, 742987])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0036 : CutBatch := (.branch cutsR0X6T0Batch_part_0034
    cutsR0X6T0Batch_part_0035)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0037 : CutBatch := (.branch cutsR0X6T0Batch_part_0033
    cutsR0X6T0Batch_part_0036)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0038 : CutBatch := (.branch cutsR0X6T0Batch_part_0032
    cutsR0X6T0Batch_part_0037)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0039 : CutBatch := (.branch cutsR0X6T0Batch_part_0027
    cutsR0X6T0Batch_part_0038)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0040 : CutBatch := (.branch cutsR0X6T0Batch_part_0018
    cutsR0X6T0Batch_part_0039)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0041 : CutBatch := (.leaf [
              3739941, 4901028, 2836644, 2839716, 2787588, 2787684, 3869028, 2832740, 2839908,
              2836900, 2840164, 2840165, 740972, 494983, 559528, 640424, 1609132, 1787308,
              3512802, 1776108, 732653, 771592, 560652, 738828, 560653, 738829, 637511, 740941])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0042 : CutBatch := (.leaf [
              729699, 1776239, 2853124, 1640868, 3509741, 264807, 100973, 4917869, 755940,
              768228, 765223, 601513, 363047, 723499, 634413, 732717, 740909, 437807, 723563,
              723569, 874091, 132325, 873829, 132581, 689637, 2789861, 132645, 627244])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0043 : CutBatch := (.branch cutsR0X6T0Batch_part_0041
    cutsR0X6T0Batch_part_0042)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0044 : CutBatch := (.leaf [
              874085, 5081252, 526692, 6138020, 4042916, 1378724, 4041124, 1943973, 2994597,
              3475908, 6097348, 4008388, 1918410, 6097356, 3475917, 5802574, 907684, 887211,
              4041060, 4041061, 5172548, 3049828, 4124004, 2015593, 6210922, 4124010, 2623883,
              330084])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0045 : CutBatch := (.leaf [
                821604, 829796, 910692, 890218, 2361739, 330187, 3312107, 796836, 798884,
                976196, 955754, 532869, 955882, 955883])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0046 : CutBatch := (.leaf [
                2971779, 3649667, 736387, 4013187, 819524, 721284, 852356, 403587, 731267,
                862339, 403619, 5409195, 731587, 5441101, 5442125])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0047 : CutBatch := (.branch cutsR0X6T0Batch_part_0045
    cutsR0X6T0Batch_part_0046)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0048 : CutBatch := (.branch cutsR0X6T0Batch_part_0044
    cutsR0X6T0Batch_part_0047)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0049 : CutBatch := (.branch cutsR0X6T0Batch_part_0043
    cutsR0X6T0Batch_part_0048)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0050 : CutBatch := (.leaf [
              2660941, 3980645, 4089221, 3987846, 2934187, 2932267, 2660939, 3982698, 5112202,
              4756906, 4756907, 890283, 902571, 3975620, 3987908, 3967435, 3869132, 2975076,
              825701, 926053, 922986, 935274, 738660, 968036, 5167460, 429348, 331045, 527653])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0051 : CutBatch := (.leaf [
              534821, 429540, 953828, 964068, 429545, 4624676, 963940, 1778050, 4043360,
              907876, 2765408, 667246, 2764960, 1685928, 2832845, 2558541, 3606951, 2832973,
              4825351, 2859271, 2771370, 2771402, 2603597, 4593761, 1823107, 3545537, 2693569,
              1808835])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0052 : CutBatch := (.branch cutsR0X6T0Batch_part_0050
    cutsR0X6T0Batch_part_0051)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0053 : CutBatch := (.leaf [
              3920323, 1823180, 3922380, 268833, 596513, 598561, 3915299, 605741, 596526,
              760366, 772654, 1771749, 1653063, 1782151, 1640871, 1771943, 1653159, 1784231,
              1788327, 2568647, 1651143, 1782215, 1653191, 1784263, 1788359, 1821127, 1825223,
              831585])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0054 : CutBatch := (.leaf [
                834979, 671148, 831937, 842177, 831939, 843203, 833994, 833997, 401953,
                827937, 832033, 1541677, 835117, 832046])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0055 : CutBatch := (.leaf [
                497228, 835149, 3606955, 4459047, 625191, 631335, 4819501, 1115687, 1673768,
                3412583, 264615, 264749, 631341, 854603, 866891])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0056 : CutBatch := (.branch cutsR0X6T0Batch_part_0054
    cutsR0X6T0Batch_part_0055)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0057 : CutBatch := (.branch cutsR0X6T0Batch_part_0053
    cutsR0X6T0Batch_part_0056)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0058 : CutBatch := (.branch cutsR0X6T0Batch_part_0052
    cutsR0X6T0Batch_part_0057)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0059 : CutBatch := (.branch cutsR0X6T0Batch_part_0049
    cutsR0X6T0Batch_part_0058)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0060 : CutBatch := (.leaf [
              3641955, 500333, 631405, 638573, 1315439, 398731, 2499111, 635431, 5772811,
              901646, 3671595, 2634286, 901678, 1950256, 3685969, 6129891, 6140131, 897507,
              897511, 904743, 857317, 897254, 857445, 398695, 529767, 857447, 536935, 864615])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0061 : CutBatch := (.leaf [
              868711, 536967, 897478, 537031, 6140359, 901575, 3682763, 3682764, 537063,
              537067, 537068, 537070, 897539, 897542, 398855, 529927, 890375, 537095, 897543,
              901639, 398859, 537099, 537100, 537102, 897550, 537103, 897574, 537127])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0062 : CutBatch := (.branch cutsR0X6T0Batch_part_0060
    cutsR0X6T0Batch_part_0061)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0063 : CutBatch := (.leaf [
              901671, 537135, 537136, 897584, 526919, 854599, 868935, 5063243, 537191, 537195,
              3682924, 393838, 524910, 537198, 537199, 537200, 3682929, 826531, 1886531,
              826789, 2693667, 2935331, 1886762, 3546307, 3644611, 2497926, 2596230, 2825606])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0064 : CutBatch := (.leaf [
                2833798, 531878, 2923942, 836006, 673194, 540198, 836134, 901670, 836166,
                1622605, 759905, 825441, 766049, 842849])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0065 : CutBatch := (.leaf [
                840001, 668033, 741761, 672161, 770465, 836001, 774561, 840097, 843169,
                530977, 760353, 825889, 533025, 762401, 770593])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0066 : CutBatch := (.branch cutsR0X6T0Batch_part_0064
    cutsR0X6T0Batch_part_0065)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0067 : CutBatch := (.branch cutsR0X6T0Batch_part_0063
    cutsR0X6T0Batch_part_0066)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0068 : CutBatch := (.branch cutsR0X6T0Batch_part_0062
    cutsR0X6T0Batch_part_0067)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0069 : CutBatch := (.leaf [
              836129, 843297, 843299, 3671597, 755245, 770605, 3989037, 836161, 6121034,
              2623057, 4037827, 5020237, 6009027, 6012099, 3980483, 3988675, 5102787, 3007683,
              1774949, 1825126, 2940326, 2852267, 2262571, 5768779, 727233, 760001, 825537,
              776385])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0070 : CutBatch := (.leaf [
                841921, 842945, 3381443, 1808579, 1809603, 833857, 727393, 760161, 776545,
                1808739, 1250662, 726374, 759142, 1775974])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0071 : CutBatch := (.leaf [
                1808742, 1809830, 924193, 941601, 943649, 3912227, 202278, 497190, 759334,
                1448486, 760358, 766502, 769574, 843302, 759339])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0072 : CutBatch := (.branch cutsR0X6T0Batch_part_0070
    cutsR0X6T0Batch_part_0071)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0073 : CutBatch := (.branch cutsR0X6T0Batch_part_0069
    cutsR0X6T0Batch_part_0072)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0074 : CutBatch := (.leaf [
              760363, 825921, 5020230, 821411, 886947, 910499, 929987, 933059, 943299, 945347,
              1938629, 1959109, 398694, 569739, 573835, 231843, 821667, 826819, 826829,
              930339, 933411, 943651, 930342, 933414, 943654, 1443371, 6079022, 821827])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0075 : CutBatch := (.leaf [
                2950731, 6079054, 1449571, 394859, 3671659, 1279597, 532078, 2492017, 2623089,
                3671666, 393836, 33389, 2655819, 398531])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0076 : CutBatch := (.leaf [
                496995, 497187, 759331, 1808941, 841889, 890019, 197985, 693603, 700803,
                703875, 820641, 198209, 820801, 878149, 1907275])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0077 : CutBatch := (.branch cutsR0X6T0Batch_part_0075
    cutsR0X6T0Batch_part_0076)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0078 : CutBatch := (.branch cutsR0X6T0Batch_part_0074
    cutsR0X6T0Batch_part_0077)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0079 : CutBatch := (.branch cutsR0X6T0Batch_part_0073
    cutsR0X6T0Batch_part_0078)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0080 : CutBatch := (.branch cutsR0X6T0Batch_part_0068
    cutsR0X6T0Batch_part_0079)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0081 : CutBatch := (.branch cutsR0X6T0Batch_part_0059
    cutsR0X6T0Batch_part_0080)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T0Batch_part_0082 : CutBatch := (.branch cutsR0X6T0Batch_part_0040
    cutsR0X6T0Batch_part_0081)

noncomputable def cutsR0X6T0Batch : CutBatch := cutsR0X6T0Batch_part_0082
/-- Ordered certificate data `cutsR0X6T0` for the quad cut6r0x6a case. -/
noncomputable def cutsR0X6T0 : List Nat := cutsR0X6T0Batch.toList
/-- Balanced list of cuts `cutsR0X6T1Batch` for the quad cut6r0x6a case. -/
noncomputable def cutsR0X6T1Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.leaf [
            3816578, 2769026, 3644802, 3677570, 3939714, 3685762, 3817058, 3882604, 2671170,
            2896002, 397538, 495970, 2888066, 2888258, 1852996, 528967, 561739, 365132,
            2895436, 2589986, 3939716, 2802244, 2905668])
          (.leaf [
            5003852, 526566, 2601254, 1585446, 4927782, 2637094, 2833702, 1575334, 2623911,
            1582505, 1575494, 2624071, 1182285, 1577549, 492739, 525507, 3685571, 2597155,
            2629923, 263587, 1978924, 533059, 3678793]))
        (.branch
          (.leaf [
            2497929, 1622597, 2834728, 3021345, 4076069, 4089381, 6144552, 4080168, 5140008,
            3414593, 6034883, 6045123, 6038081, 3414113, 794721, 2931875, 2924835, 2932003,
            3873217, 3938753, 5445059, 6067651, 3643843])
          (.leaf [
            3938755, 2922947, 2932163, 2941379, 3980741, 3980745, 2660810, 3873226, 2835914,
            6074926, 6036033, 268867, 4987459, 795203, 2890318, 3938625, 3938627, 4693449,
            4922825, 793034, 804298, 4071585, 2433187, 2597027])))
      (.branch
        (.branch
          (.leaf [
            2599075, 2597157, 2630051, 2430403, 2431427, 2599363, 1616325, 557514, 1442350,
            4983011, 565577, 565834, 233865, 725385, 3874185, 1615141, 730405, 738597,
            1839491, 3279427, 3479938, 3643778, 4696450])
          (.leaf [
            4729218, 2894210, 2595436, 2824812, 3480162, 2431596, 3938722, 793004, 825772,
            844204, 6078956, 6081004, 5000706, 3938914, 793196, 4991596, 2890349, 435691,
            2015330, 1819106, 6015463, 1579618, 1852002, 3680876]))
        (.branch
          (.leaf [
            3950983, 639458, 2018786, 1245805, 1835629, 3913281, 3913289, 930945, 701505,
            432417, 923937, 928040, 3038497, 429346, 934401, 331273, 921097, 928265, 427137,
            754817, 767105, 427297, 754977])
          (.leaf [
            918817, 427300, 754980, 767268, 689665, 755201, 919041, 775681, 939521, 941569,
            329220, 755204, 764420, 755209, 919049, 941577, 3038785, 767556, 941648, 2703843,
            597123, 760431, 2670915, 770667]))))
    (.branch
      (.branch
        (.branch
          (.leaf [
            2687595, 606563, 2704867, 3900011, 3917423, 2916580, 531779, 564547, 597315,
            606531, 607555, 531811, 597347, 2916708, 229735, 819559, 826727, 770409, 531818,
            597354, 607843, 1656431, 2916644])
          (.leaf [
            2926884, 819495, 3900009, 840137, 3900007, 3474028, 3670636, 3054787, 1245574,
            5767559, 852198, 196996, 2687332, 837988, 819588, 950660, 976260, 819595, 590436,
            3572068, 2700644, 832868, 426372, 426379]))
        (.branch
          (.leaf [
            3052739, 3741158, 3899851, 825572, 2934052, 843047, 2929956, 600324, 960772,
            2700548, 2012420, 968964, 1999300, 1474690, 524738, 3847428, 2803972, 2939168,
            1890752, 401857, 1843649, 799169, 1548745])
          (.leaf [
            1778121, 1843657, 1876425, 1850825, 1857993, 1892809, 1611210, 1283598, 1873422,
            1449486, 1875470, 1880590, 3968544, 6074928, 557376, 2769421, 2769453, 5034541,
            5911088, 3818032, 3954977, 3642661, 3970341, 2657600])))
      (.branch
        (.branch
          (.leaf [
            1888672, 1707552, 1888800, 4051488, 4071969, 3673640, 6131240, 4066856, 2364969,
            2922025, 5022249, 1216042, 3678765, 3809837, 5903920, 3414609, 3056033, 1581609,
            3040417, 1972481, 920837, 6070561, 4853056])
          (.leaf [
            3068320, 3073441, 672169, 672265, 2923041, 3040801, 1940008, 664105, 672297,
            2758186, 971360, 959073, 533097, 672361, 3678829, 5907053, 959085, 2769517,
            967277, 971373, 533105, 664177, 2769521, 2891378]))
        (.branch
          (.leaf [
            2940065, 3038369, 658688, 905472, 3038465, 3005701, 3038469, 1707336, 760161,
            1818984, 2564513, 2931105, 1720840, 531979, 1718797, 530987, 3381835, 1417805,
            393376, 4056325, 1651040, 2802024, 4047208])
          (.leaf [
            3003752, 1651200, 2699787, 5849611, 3750413, 3676520, 1705504, 1934880, 3978789,
            4077093, 3343915, 525867, 5479019, 2628203, 3677803, 432753, 531057, 662129,
            3683953, 2766449, 236146, 2366066, 2791784, 670218])))))

/-- Ordered certificate data `cutsR0X6T1` for the quad cut6r0x6a case. -/
noncomputable def cutsR0X6T1 : List Nat := cutsR0X6T1Batch.toList
/-- Balanced list of cuts `cutsR0X6T2Batch` for the quad cut6r0x6a case. -/
noncomputable def cutsR0X6T2Batch_part_0000 : CutBatch := (.leaf [
              3743972, 3817860, 532608, 2661572, 5816516, 2835652, 2823396, 5935334, 5968102,
              2839782, 1613156, 233830, 561510, 692582, 1613158, 695654, 705894, 692583,
              233867, 264608, 267684, 726436, 1778084, 726439, 533056, 2803270, 706123,
              1313357])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0001 : CutBatch := (.leaf [
                4654208, 525440, 1316068, 1283460, 660868, 1840516, 662916, 2891140, 1574084,
                558276, 1639620, 722116, 1656004, 5949670])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0002 : CutBatch := (.leaf [
                558436, 1639780, 607588, 1607014, 1639782, 4801894, 1791398, 804420, 1739341,
                669826, 1720450, 669954, 1509636, 1720706, 6050184])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0003 : CutBatch := (.branch cutsR0X6T2Batch_part_0001
    cutsR0X6T2Batch_part_0002)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0004 : CutBatch := (.branch cutsR0X6T2Batch_part_0000
    cutsR0X6T2Batch_part_0003)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0005 : CutBatch := (.leaf [
              2836035, 1622604, 2901580, 67144, 689736, 788040, 3816036, 3816040, 805220,
              807268, 2737510, 4867430, 2738534, 1723750, 3817862, 804427, 3744100, 3809636,
              2695527, 2633094, 667014, 5980742, 5981766, 2733417, 800139, 924835, 1642726,
              5982438])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0006 : CutBatch := (.leaf [
                2331011, 463235, 466307, 368005, 3279267, 5704099, 463267, 725414, 594343,
                725415, 463276, 920131, 934467, 2703456])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0007 : CutBatch := (.leaf [
                606752, 2703907, 597155, 594112, 133536, 594336, 199107, 2427331, 395715,
                334275, 399811, 403907, 1776074, 438819, 199235])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0008 : CutBatch := (.branch cutsR0X6T2Batch_part_0006
    cutsR0X6T2Batch_part_0007)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0009 : CutBatch := (.branch cutsR0X6T2Batch_part_0005
    cutsR0X6T2Batch_part_0008)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0010 : CutBatch := (.branch cutsR0X6T2Batch_part_0004
    cutsR0X6T2Batch_part_0009)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0011 : CutBatch := (.leaf [
              395843, 399939, 531018, 199246, 395854, 399950, 4731473, 2633288, 2633256,
              962120, 2496960, 4796960, 3541568, 405073, 2426976, 4032608, 3680352, 3000416,
              2984323, 2427328, 4047392, 4047395, 4630592, 1857763, 2772392, 2466242, 4697538,
              3887724])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0012 : CutBatch := (.leaf [
                3541248, 3608835, 2363655, 3543303, 2724103, 3805447, 2498823, 3813639,
                3846407, 3820807, 4869511, 4935047, 5000583, 1418632])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0013 : CutBatch := (.leaf [
                3810696, 1682824, 2764168, 2772360, 1411496, 2826823, 1411656, 1748552,
                6043779, 794951, 303432, 796042, 5918124, 1515780, 1712388])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0014 : CutBatch := (.branch cutsR0X6T2Batch_part_0012
    cutsR0X6T2Batch_part_0013)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0015 : CutBatch := (.branch cutsR0X6T2Batch_part_0011
    cutsR0X6T2Batch_part_0014)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0016 : CutBatch := (.leaf [
              1442240, 1507776, 3547392, 4661504, 669955, 5713352, 5714376, 4819207, 4884743,
              3935616, 4936108, 3652035, 2359751, 297544, 697928, 1779276, 4563534, 2764200,
              5710280, 5939656, 2797000, 4897224, 2785735, 4891214, 3279075, 723367, 721351,
              723527])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0017 : CutBatch := (.leaf [
                1352264, 1418824, 1418828, 263296, 4981888, 467072, 794752, 2330755, 4657283,
                4984963, 466051, 2890883, 1843424, 2265316])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0018 : CutBatch := (.leaf [
                3412196, 725220, 4985060, 791780, 729316, 794852, 809188, 2891139, 1216900,
                2331012, 725380, 4985220, 726404, 809348, 1216903])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0019 : CutBatch := (.branch cutsR0X6T2Batch_part_0017
    cutsR0X6T2Batch_part_0018)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0020 : CutBatch := (.branch cutsR0X6T2Batch_part_0016
    cutsR0X6T2Batch_part_0019)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0021 : CutBatch := (.branch cutsR0X6T2Batch_part_0015
    cutsR0X6T2Batch_part_0020)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0022 : CutBatch := (.branch cutsR0X6T2Batch_part_0010
    cutsR0X6T2Batch_part_0021)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0023 : CutBatch := (.leaf [
              726407, 791943, 664739, 5902563, 5001443, 299395, 796035, 733639, 531619,
              302469, 1581284, 3752164, 472448, 467520, 2999883, 3000907, 1654913, 1654977,
              639169, 641217, 3678404, 1655009, 2965732, 3752166, 636198, 1689953, 1619302,
              3749222])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0024 : CutBatch := (.leaf [
                636262, 1584513, 1586566, 1575489, 625217, 1655361, 639553, 641601, 3752516,
                3752518, 639558, 640582, 641606, 2703943])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0025 : CutBatch := (.leaf [
                640587, 641611, 3714410, 2993514, 4048234, 739748, 4048458, 592461, 3445024,
                4039968, 2966857, 4039232, 4039236, 2999881, 4759712])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0026 : CutBatch := (.branch cutsR0X6T2Batch_part_0024
    cutsR0X6T2Batch_part_0025)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0027 : CutBatch := (.branch cutsR0X6T2Batch_part_0023
    cutsR0X6T2Batch_part_0026)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0028 : CutBatch := (.leaf [
              3042596, 4760133, 5087392, 902437, 2433152, 5089408, 4497568, 2959652, 4039973,
              594278, 528774, 1413515, 2630214, 266432, 430272, 2793668, 2803908, 1182080,
              461184, 1511808, 461228, 461376, 2794052, 4072004, 705092, 4080196, 939588,
              2794054])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0029 : CutBatch := (.leaf [
                461389, 725382, 467360, 269732, 597412, 728484, 598436, 598438, 696742,
                729510, 1755558, 1755559, 742823, 466348])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0030 : CutBatch := (.leaf [
                728492, 735660, 936516, 707142, 3852871, 598605, 696909, 707149, 899648,
                3444768, 3477792, 2396449, 2658593, 5083425, 566561])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0031 : CutBatch := (.branch cutsR0X6T2Batch_part_0029
    cutsR0X6T2Batch_part_0030)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0032 : CutBatch := (.branch cutsR0X6T2Batch_part_0028
    cutsR0X6T2Batch_part_0031)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0033 : CutBatch := (.branch cutsR0X6T2Batch_part_0027
    cutsR0X6T2Batch_part_0032)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0034 : CutBatch := (.leaf [
              4039969, 2999585, 2999617, 4057412, 2999625, 2656833, 2999873, 4057417, 902505,
              4734500, 495149, 1722626, 1719842, 1720866, 1720868, 1608264, 1722978, 2738791,
              1788519, 3886695, 1722984, 2836044, 559693, 2666061, 657538, 657666, 657698,
              666914])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0035 : CutBatch := (.leaf [
                264488, 4858152, 3705256, 264744, 3410473, 667202, 673352, 4861513, 3780205,
                3887730, 1579106, 1808482, 1818722, 4692098])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0036 : CutBatch := (.leaf [
                2627714, 1579139, 1513988, 1819170, 1581603, 2859555, 1819171, 3026210,
                3804580, 4261287, 2721191, 2786887, 2459213, 4852328, 3869298])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0037 : CutBatch := (.branch cutsR0X6T2Batch_part_0035
    cutsR0X6T2Batch_part_0036)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0038 : CutBatch := (.branch cutsR0X6T2Batch_part_0034
    cutsR0X6T2Batch_part_0037)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0039 : CutBatch := (.leaf [
              769122, 768131, 2162978, 2457890, 4458791, 4261282, 3507618, 3900834, 99853,
              736835, 3869289, 1411488, 2870696, 1542723, 2866755, 1548878, 1752654, 2466249,
              4923977, 5507657, 5999183, 3922511, 3646032, 5309670, 1313191, 1313193, 2466217,
              4261350])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0040 : CutBatch := (.leaf [
                2821613, 1836544, 67078, 3212807, 4459017, 1313293, 3212815, 2753728, 2886148,
                3869295, 2467106, 4655620, 4491785, 4950568])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0041 : CutBatch := (.leaf [
                3410480, 789040, 795184, 3649090, 671300, 2467426, 2466409, 2467433, 3810921,
                65666, 3901570, 2853124, 65828, 3801380, 297378])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0042 : CutBatch := (.branch cutsR0X6T2Batch_part_0040
    cutsR0X6T2Batch_part_0041)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0043 : CutBatch := (.branch cutsR0X6T2Batch_part_0039
    cutsR0X6T2Batch_part_0042)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0044 : CutBatch := (.branch cutsR0X6T2Batch_part_0038
    cutsR0X6T2Batch_part_0043)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0045 : CutBatch := (.branch cutsR0X6T2Batch_part_0033
    cutsR0X6T2Batch_part_0044)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0046 : CutBatch := (.branch cutsR0X6T2Batch_part_0022
    cutsR0X6T2Batch_part_0045)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0047 : CutBatch := (.leaf [
              370082, 763298, 756132, 33250, 66018, 295394, 754146, 1344994, 1346018, 1811938,
              754148, 2853348, 66025, 2818537, 297453, 298477, 763373, 3212802, 1345026,
              2525700, 100877, 297485, 298509, 1346063, 33346, 66114, 492098, 66116])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0048 : CutBatch := (.leaf [
                492100, 494148, 66121, 721481, 33359, 1114703, 721487, 67152, 1346146,
                4852324, 3887721, 297581, 370285, 3876463])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0049 : CutBatch := (.leaf [
                1346160, 295401, 1346025, 4260452, 66153, 2359913, 361065, 2818665, 4260463,
                3867247, 754786, 623842, 624866, 623074, 624098])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0050 : CutBatch := (.branch cutsR0X6T2Batch_part_0048
    cutsR0X6T2Batch_part_0049)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0051 : CutBatch := (.branch cutsR0X6T2Batch_part_0047
    cutsR0X6T2Batch_part_0050)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0052 : CutBatch := (.leaf [
              773602, 755171, 99815, 624103, 626151, 2458210, 754152, 2394273, 2394561,
              3443141, 2394721, 6130273, 4040289, 3483241, 2991721, 3009130, 2394734, 6097518,
              1910382, 3705458, 6130290, 2999922, 2427330, 2959817, 6141417, 2427490, 2959977,
              5106281])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0053 : CutBatch := (.leaf [
                6105710, 2427234, 2959721, 5573067, 2951627, 2959819, 2959881, 2959883,
                559691, 887372, 5679721, 5060201, 5092969, 3705451])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0054 : CutBatch := (.leaf [
                2951787, 3713643, 2959979, 4015723, 899690, 461420, 3705455, 330181, 559563,
                428524, 5172833, 330341, 1608302, 567918, 3967265])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0055 : CutBatch := (.branch cutsR0X6T2Batch_part_0053
    cutsR0X6T2Batch_part_0054)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0056 : CutBatch := (.branch cutsR0X6T2Batch_part_0052
    cutsR0X6T2Batch_part_0055)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0057 : CutBatch := (.branch cutsR0X6T2Batch_part_0051
    cutsR0X6T2Batch_part_0056)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0058 : CutBatch := (.leaf [
              4056353, 5572969, 5576041, 5671529, 6171241, 5125737, 3041897, 4091497, 6141411,
              4091503, 829730, 657833, 2918825, 840105, 4033001, 666121, 6162721, 3042593,
              330018, 854377, 3042689, 4032993, 4033004, 3042913, 4091500, 5034410, 4089445,
              3975789])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0059 : CutBatch := (.leaf [
                3002883, 2425450, 3025520, 3042928, 3539299, 5646691, 6072677, 3211659,
                3549603, 3813795, 6072741, 5638571, 3549611, 1880491])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0060 : CutBatch := (.leaf [
                3025413, 4522595, 4588131, 4620899, 5079651, 2994787, 3975781, 2490987,
                1868395, 5646955, 3975787, 3977835, 2501229, 1880685, 3042433])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0061 : CutBatch := (.branch cutsR0X6T2Batch_part_0059
    cutsR0X6T2Batch_part_0060)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0062 : CutBatch := (.branch cutsR0X6T2Batch_part_0058
    cutsR0X6T2Batch_part_0061)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0063 : CutBatch := (.leaf [
              979105, 4089121, 3025189, 887105, 166217, 1935689, 1938761, 166250, 3042692,
              1935754, 976289, 960933, 436649, 2927017, 832937, 887274, 961125, 436845,
              961133, 964205, 3967266, 3975461, 943397, 1444194, 5570921, 5308778, 3211657,
              1933705])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0064 : CutBatch := (.leaf [
                917897, 3211658, 2929058, 928265, 945673, 945676, 2536034, 2982505, 1933932,
                1477058, 3575873, 767105, 1475940, 4633067])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0065 : CutBatch := (.leaf [
                767489, 1476100, 755204, 767492, 1476107, 470272, 3940647, 2892297, 670119,
                5710279, 1781193, 729582, 2562496, 1712648, 1317390])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0066 : CutBatch := (.branch cutsR0X6T2Batch_part_0064
    cutsR0X6T2Batch_part_0065)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0067 : CutBatch := (.branch cutsR0X6T2Batch_part_0063
    cutsR0X6T2Batch_part_0066)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0068 : CutBatch := (.branch cutsR0X6T2Batch_part_0062
    cutsR0X6T2Batch_part_0067)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0069 : CutBatch := (.branch cutsR0X6T2Batch_part_0057
    cutsR0X6T2Batch_part_0068)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0070 : CutBatch := (.leaf [
              1821187, 5004803, 667144, 3059208, 971272, 1804711, 1816999, 1822119, 3976653,
              3979725, 1870413, 368864, 663782, 535815, 368928, 368935, 532775, 535847,
              535848, 2796840, 2801960, 265702, 598502, 532967, 795111, 803303, 532969, 265734])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0071 : CutBatch := (.leaf [
                5836294, 598534, 265743, 598543, 795151, 639239, 467239, 538919, 801063,
                803111, 1519017, 1879465, 1784233, 1882537])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0072 : CutBatch := (.leaf [
                1890729, 467401, 1784265, 664039, 672231, 807399, 795113, 803305, 809449,
                674285, 741869, 598510, 739822, 526855, 788999])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0073 : CutBatch := (.branch cutsR0X6T2Batch_part_0071
    cutsR0X6T2Batch_part_0072)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0074 : CutBatch := (.branch cutsR0X6T2Batch_part_0070
    cutsR0X6T2Batch_part_0073)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0075 : CutBatch := (.leaf [
              532999, 803335, 533001, 1851913, 4786701, 2695694, 533007, 606735, 803343,
              4852237, 639272, 634281, 740777, 526856, 527881, 724553, 100944, 626281, 670157,
              965069, 674253, 969165, 741837, 971213, 973261, 838125, 969197, 840173])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0076 : CutBatch := (.leaf [
                971245, 976365, 593390, 658926, 953838, 674286, 969198, 971246, 674318,
                674319, 363053, 592429, 821805, 4795949])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0077 : CutBatch := (.leaf [
                5025325, 838191, 953966, 953967, 4599336, 4828712, 3984941, 3545646, 2464304,
                3742256, 3971632, 2928176, 2633224, 3820077, 3821101])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0078 : CutBatch := (.branch cutsR0X6T2Batch_part_0076
    cutsR0X6T2Batch_part_0077)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0079 : CutBatch := (.branch cutsR0X6T2Batch_part_0075
    cutsR0X6T2Batch_part_0078)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0080 : CutBatch := (.branch cutsR0X6T2Batch_part_0074
    cutsR0X6T2Batch_part_0079)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0081 : CutBatch := (.leaf [
              3812912, 5915184, 3820080, 3785128, 770561, 836097, 843265, 836109, 770593,
              6079009, 843297, 1688109, 765488, 770608, 836144, 772656, 843312, 1585697,
              1880609, 1651246, 2738600, 2703880, 2703912, 2738728, 870957, 871981, 873005,
              868912])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0082 : CutBatch := (.leaf [
                870960, 873008, 3821069, 799171, 1845667, 1855907, 2769153, 2937249, 2630145,
                2761217, 2769409, 2630177, 696865, 2925089])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0083 : CutBatch := (.leaf [
                2802209, 2938401, 2695726, 3033608, 538977, 702817, 704865, 470433, 830881,
                833953, 461227, 434625, 467393, 472513, 466381])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0084 : CutBatch := (.branch cutsR0X6T2Batch_part_0082
    cutsR0X6T2Batch_part_0083)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0085 : CutBatch := (.branch cutsR0X6T2Batch_part_0081
    cutsR0X6T2Batch_part_0084)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0086 : CutBatch := (.leaf [
                597453, 467457, 539137, 670209, 539147, 466445, 597517, 269838, 466446,
                597518, 369185, 434721, 437793, 536097])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0087 : CutBatch := (.leaf [
                699937, 831009, 2635297, 701985, 833057, 705067, 368173, 597549, 826925,
                269870, 433710, 597550, 728622, 434734, 1778222])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0088 : CutBatch := (.branch cutsR0X6T2Batch_part_0086
    cutsR0X6T2Batch_part_0087)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0089 : CutBatch := (.leaf [
                603694, 734766, 3885614, 269872, 532016, 597552, 232013, 2799201, 433774,
                433777, 695921, 702065, 662787, 597416])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0090 : CutBatch := (.leaf [
                433603, 663043, 531976, 597512, 663048, 674312, 433763, 5777761, 2927009,
                5769643, 5777835, 2926753, 1575499, 1575501, 3025509])
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0091 : CutBatch := (.branch cutsR0X6T2Batch_part_0089
    cutsR0X6T2Batch_part_0090)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0092 : CutBatch := (.branch cutsR0X6T2Batch_part_0088
    cutsR0X6T2Batch_part_0091)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0093 : CutBatch := (.branch cutsR0X6T2Batch_part_0085
    cutsR0X6T2Batch_part_0092)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0094 : CutBatch := (.branch cutsR0X6T2Batch_part_0080
    cutsR0X6T2Batch_part_0093)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0095 : CutBatch := (.branch cutsR0X6T2Batch_part_0069
    cutsR0X6T2Batch_part_0094)
/-- Generated certificate helper. -/
noncomputable def cutsR0X6T2Batch_part_0096 : CutBatch := (.branch cutsR0X6T2Batch_part_0046
    cutsR0X6T2Batch_part_0095)

noncomputable def cutsR0X6T2Batch : CutBatch := cutsR0X6T2Batch_part_0096
/-- Ordered certificate data `cutsR0X6T2` for the quad cut6r0x6a case. -/
noncomputable def cutsR0X6T2 : List Nat := cutsR0X6T2Batch.toList
/-- Balanced list of cuts `cutsR0X6T3Batch` for the quad cut6r0x6a case. -/
noncomputable def cutsR0X6T3Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.leaf [
            3806434, 2758023, 3808866, 3939938, 597607, 3939943, 805479, 3953031, 788544,
            3380450, 3742818, 6036578, 3819618, 6047842, 6049890, 5938307, 1645826, 1645827,
            630023, 3743330, 2694755, 3808867])
          (.leaf [
            3841635, 3939939, 2771555, 2804323, 3854947, 5002851, 3841636, 1646184, 4786274,
            4982882, 1853698, 739587, 1853699, 809219, 740615, 806151, 809223, 809352, 231554,
            3808482, 3953026, 264608, 5704096]))
        (.branch
          (.leaf [
            467360, 3607104, 3607117, 3770957, 637517, 2836545, 2825602, 2665893, 3508652,
            4801989, 740609, 937217, 940289, 368008, 728456, 368040, 630184, 5877160, 368044,
            2665925, 2698693, 4763085, 598560])
          (.leaf [
            2698789, 735328, 809056, 369960, 738755, 5713352, 2819648, 2562179, 3946627,
            801092, 460096, 2884928, 2557504, 460362, 729344, 1644867, 1841475, 2836928,
            4929952, 4926892, 4664781, 4926925, 2701408])))
      (.branch
        (.branch
          (.leaf [
            1312064, 2688320, 467264, 1646912, 1843520, 2701632, 723335, 4917671, 723372,
            2701760, 2821504, 4984192, 1837152, 787584, 809091, 728292, 809188, 728452,
            793988, 809348, 793991, 2885856])
          (.leaf [
            1509472, 1837283, 2164288, 5850465, 2733481, 3744164, 3744171, 4045216, 4050345,
            2663716, 640289, 2999657, 1581476, 235651, 1776867, 1790339, 1777251, 1790563,
            1777255, 564840, 2839148, 2889826, 2890338]))
        (.branch
          (.leaf [
            2464367, 364135, 790119, 798311, 1772935, 2023650, 962023, 2928107, 2934252,
            968172, 976364, 232807, 2530660, 2889858, 2890210, 3938787, 3938788, 3512814,
            2890306, 3884620, 367182, 563790, 568910])
          (.leaf [
            732750, 738894, 2464335, 2890319, 2895439, 2792047, 2890351, 3845743, 2895471,
            2829938, 2792015, 5806702, 5811822, 4933230, 5937778, 4937330, 5539298, 1836514,
            1844706, 1844834, 3447407, 2467439, 1844847]))))
    (.branch
      (.branch
        (.branch
          (.leaf [
            921990, 940422, 940646, 927340, 4086380, 1476175, 3178978, 2916834, 820706,
            3178882, 2130412, 492008, 2819462, 2590182, 1999330, 1147371, 1245677, 98859,
            98863, 437604, 2458084, 3509735])
          (.leaf [
            3509739, 896228, 886055, 361959, 362023, 362031, 2569710, 3975460, 823785,
            1881577, 1380969, 1517860, 1882404, 526724, 1511913, 1521129, 1378916, 1509988,
            1518180, 1512041, 1518185, 1182316, 1512047]))
        (.branch
          (.leaf [
            4624673, 3582244, 3576193, 1479049, 2527724, 4624513, 4106532, 4109604, 1479140,
            3018881, 3028097, 927908, 5977668, 2012740, 2021956, 3381860, 4756806, 1250918,
            5805670, 1612390, 2430570, 3713642, 6080111])
          (.leaf [
            1480900, 1481924, 4427078, 4754758, 2661702, 4427110, 1477990, 1482086, 232643,
            1281347, 331075, 5578051, 167238, 4429126, 1281379, 567919, 164034, 333126,
            567622, 567782, 4759146, 1948992, 1548672])))
      (.branch
        (.branch
          (.leaf [
            1646980, 1646987, 3678564, 600388, 328009, 590186, 2697828, 2501226, 600682,
            2667114, 2699882, 5850730, 830052, 830057, 269707, 597387, 597611, 597612, 327976,
            764489, 393832, 897312])
          (.leaf [
            5646629, 698664, 3482788, 2326884, 197028, 429611, 3313130, 1736834, 3834210,
            1737060, 689698, 689711, 3311074, 4096130, 3059970, 3047684, 3846658, 3846664,
            3047780, 961897, 2621954, 1585666, 2802178]))
        (.branch
          (.leaf [
            970881, 2949378, 2970882, 3074306, 2961666, 971297, 765483, 1515978, 604586,
            3744201, 604621, 739789, 4763052, 470444, 805155, 673155, 674211, 667052, 369134,
            4929963, 2466285, 4086054, 2597487])
          (.leaf [
            533103, 932169, 5978507, 1882538, 1587628, 1786284, 467401, 2669003, 2636236,
            1587661, 2834924, 737773, 930121, 4927881, 2568586, 736742, 733673, 2634220,
            4927980, 2634348, 3682927, 635503, 639599])))))

/-- Ordered certificate data `cutsR0X6T3` for the quad cut6r0x6a case. -/
noncomputable def cutsR0X6T3 : List Nat := cutsR0X6T3Batch.toList
/-- Balanced list of cuts `cutsR0X6T4Batch` for the quad cut6r0x6a case. -/
noncomputable def cutsR0X6T4Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.leaf [
          4827398, 330150, 3478956, 2495874, 1316233, 625062, 690598, 633254, 698790, 708006,
          5613996, 1280195, 428227, 433347, 2502018, 1384841, 1384873, 1384876, 5646727,
          5647751, 2568583, 3544289, 4527495])
        (.leaf [
          4658567, 634117, 4927651, 1783075, 2824549, 2824613, 3872932, 4921764, 360838,
          3886469, 862599, 866695, 2533799, 2427308, 5605804, 4327456, 1509952, 363073,
          4042317, 734435, 2825763, 494985, 495049]))
      (.branch
        (.leaf [
          495052, 921037, 929028, 568616, 940452, 943528, 935368, 3344937, 3873325, 2838923,
          2839115, 1775747, 1775779, 1481059, 1775971, 1710441, 4018571, 1776035, 1710505,
          1710507, 2838955, 4011595, 4018763])
        (.leaf [
          4020811, 2970188, 4020812, 3880395, 3880393, 1476035, 2836900, 5836201, 3742121,
          3246632, 3246633, 2837060, 2756012, 1148462, 2771533, 560389, 561413, 592164,
          560421, 1610021, 559400, 560424, 561448])))
    (.branch
      (.branch
        (.leaf [
          134533, 725381, 134536, 134537, 1804840, 593185, 1641857, 1869186, 99721, 591241,
          593289, 723557, 133742, 2525807, 66162, 627777, 164161, 955714, 164193, 955746,
          164202, 955754, 956002])
        (.leaf [
          956010, 956011, 561774, 2014529, 168321, 168327, 3477895, 3608967, 3477889, 1649028,
          3314177, 3772929, 3805697, 3773953, 3817985, 3821057, 3714628, 365124, 167968,
          627744, 628224, 168544, 3516932]))
      (.branch
        (.leaf [
          2468432, 627873, 632996, 168448, 496129, 497153, 540161, 638465, 671233, 634372,
          628229, 496225, 660065, 671329, 365168, 496240, 660080, 503408, 5910128, 671344,
          627297, 3780208, 2772592])
        (.leaf [
          702944, 702976, 773633, 633348, 503310, 1715726, 671246, 506383, 702991, 768527,
          704015, 769551, 775695, 773729, 634468, 3805806, 765552, 773744, 774768, 506378,
          2889227, 570730, 1843723]))))

/-- Ordered certificate data `cutsR0X6T4` for the quad cut6r0x6a case. -/
noncomputable def cutsR0X6T4 : List Nat := cutsR0X6T4Batch.toList
/-- Balanced list of cuts `cutsR0X6T5Batch` for the quad cut6r0x6a case. -/
noncomputable def cutsR0X6T5Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              1383814, 3677574, 1583494, 2795716, 2566404, 2795780, 2603268, 2800900, 1747206,
              1750278, 3583239, 2566724, 5876296, 1686088, 1485094])
            (.leaf [
              5647751, 2498625, 958529, 6204481, 962625, 893281, 958817, 2026849, 958818,
              4896102, 5937513, 1939817, 1745257, 1941865, 1955177, 2498945]))
          (.branch
            (.leaf [
              1482022, 2333065, 335366, 2333193, 3381772, 3480076, 1383948, 1941569, 1944641,
              1945665, 631073, 904481, 1941794, 631361, 5087809, 904769])
            (.leaf [
              1942082, 336452, 434761, 3777097, 2733641, 2995785, 3576071, 3478023, 3478024,
              5706311, 5712455, 2429520, 3345569, 4462755, 2529443, 2294979])))
        (.branch
          (.branch
            (.leaf [
              2297029, 4462979, 3415561, 3415564, 1248353, 66658, 197730, 263266, 1247330,
              1312866, 1316962, 134305, 200865, 1317026, 1248419])
            (.leaf [
              1313955, 66754, 197826, 198850, 66755, 99523, 100547, 198851, 428227, 199875,
              429251, 2529475, 921889, 4457762, 266533, 201057]))
          (.branch
            (.leaf [
              268642, 268643, 201061, 266597, 268645, 199042, 3410306, 268674, 199043, 264579,
              199046, 268802, 3940643, 2884969, 794121, 4113761])
            (.leaf [
              789601, 788578, 3410498, 1313347, 428611, 3409091, 3933379, 4459717, 789701,
              794821, 3933475, 794917, 2360614, 2884902, 3940646, 2884966]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              501956, 497956, 334180, 498020, 3647844, 3582310, 502118, 505190, 235881,
              498025, 1547625, 334212, 235915, 334219, 1383819])
            (.leaf [
              334340, 236043, 334347, 1383947, 3482124, 199171, 264707, 3516929, 3773761,
              3510849, 5869921, 790881, 806241, 627045, 790885, 806245]))
          (.branch
            (.leaf [
              790890, 3508450, 891170, 199170, 2558530, 2996802, 3773001, 5935457, 3853665,
              369154, 369164, 266827, 2361932, 707873, 906529, 694566])
            (.leaf [
              906593, 432486, 694630, 2460039, 428614, 1483339, 1942091, 1947211, 3675457,
              5778497, 4328014, 2460238, 3510862, 1550956, 5876337, 364770])))
        (.branch
          (.branch
            (.leaf [
              370914, 133378, 1411330, 1542402, 364802, 1551618, 626951, 3779847, 1378786,
              1542626, 1542632, 4819432, 1687016, 3517026, 1551970, 1419879])
            (.leaf [
              1486439, 1683047, 2535016, 1551976, 2731624, 1554024, 4830824, 1687144, 626914,
              2526471, 3476871, 3477922, 4067746, 4073890, 332199, 634466]))
          (.branch
            (.leaf [
              2526823, 2461288, 5672552, 2428524, 328108, 2196076, 1936776, 1937000, 4034156,
              3277377, 3277386, 2883649, 2883905, 2729121, 3310177, 5411425])
            (.leaf [
              3310186, 5411434, 5673582, 2228850, 3945930, 3716682, 638277, 773445, 164169,
              622921, 2725193, 164393, 492074, 1966634, 497194, 4068906])))))
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              933418, 795204, 810565, 2870593, 937281, 3038529, 918049, 923169, 2729025,
              426305, 1480001, 1684801, 4626017, 426602, 431722])
            (.leaf [
              300097, 627777, 628034, 4924866, 3900001, 759393, 3913313, 759402, 3945923,
              1619402, 1619534, 3784101, 3947941, 3952037, 497197, 3474595]))
          (.branch
            (.leaf [
              1845763, 1721770, 1856013, 562602, 492707, 4981923, 501923, 1845411, 1850531,
              1850787, 1845765, 1541667, 493093, 394403, 798883, 438851])
            (.leaf [
              799299, 800323, 766533, 799301, 922753, 3309857, 3020100, 917729, 753953,
              775489, 939329, 263524, 504167, 930151, 933223, 688641])))
        (.branch
          (.branch
            (.leaf [
              754177, 775681, 755204, 393735, 754185, 775690, 394763, 767553, 931393, 941633,
              762436, 930375, 941642, 401995, 926283, 930379])
            (.leaf [
              396880, 757328, 766544, 2566372, 2533604, 2533636, 2602244, 3583236, 503044,
              3847428, 1446407, 3549703, 364769, 364801, 3576066, 594183]))
          (.branch
            (.leaf [
              600327, 601351, 604423, 1747174, 1750246, 701830, 701831, 429448, 930946,
              2796004, 757858, 504962, 1747075, 430306, 1380579, 889090])
            (.leaf [
              898306, 900354, 1380611, 769506, 2796003, 764387, 775651, 5745124, 703972,
              5745128, 2429443, 900712, 496226, 5083746, 3751535, 772579]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              659521, 659681, 666849, 4854087, 365057, 496129, 365063, 371207, 3801409,
              3801410, 885346, 665927, 535018, 4854370, 5100130])
            (.leaf [
              5672992, 659488, 668704, 131136, 655424, 659520, 5374112, 655520, 659616,
              659617, 5374114, 1933474, 4853922, 4034722, 4051106, 655680]))
          (.branch
            (.leaf [
              659776, 708928, 3801413, 2799072, 505313, 538081, 540129, 705002, 3277376,
              3277378, 3277381, 660064, 4854373, 2921061, 2986597, 2937445])
            (.leaf [
              3002981, 1959525, 2937061, 655687, 437696, 699840, 701888, 703982, 131682,
              5898855, 819815, 5034599, 2753130, 2523616, 3670506, 655970])))
        (.branch
          (.branch
            (.leaf [
              364576, 437280, 1413568, 5374565, 1872494, 1940072, 5116258, 890151, 1952135,
              1955207, 2026887, 1944167, 1952359, 4066434, 2690436, 2985348])
            (.leaf [
              2804100, 3000708, 2690532, 3000932, 2026660, 3066084, 3050884, 3066244, 3069316,
              3075460, 910725, 976261, 2026885, 691682, 1740260, 1740268]))
          (.branch
            (.leaf [
              887938, 906370, 888194, 906626, 2264555, 2398537, 202185, 956874, 2397673,
              3050820, 703970, 4117962, 917730, 939234, 666953, 4903367])
            (.leaf [
              2467109, 2467141, 664905, 753959, 737576, 1819240, 269929, 532073, 2630249,
              1820267, 537096, 537192, 3711594, 537200, 263787, 672368]))))))

/-- Ordered certificate data `cutsR0X6T5` for the quad cut6r0x6a case. -/
noncomputable def cutsR0X6T5 : List Nat := cutsR0X6T5Batch.toList
/-- Balanced list of cuts `cutsR0X6T6Batch` for the quad cut6r0x6a case. -/
noncomputable def cutsR0X6T6Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.leaf [
          4524262, 1575334, 166311, 2790989, 659969, 672257, 2724417, 2230864, 5409360,
          5411408, 2892067, 3945987, 2892355, 4999331, 167424, 3940450, 4989506, 1854821,
          431427, 2698465, 5607937, 4730369, 5837313])
        (.leaf [
          5838337, 2703873, 3510864, 2692612, 1249803, 1249867, 1249872, 1345696, 624800,
          631968, 2698756, 1415691, 133696, 428608, 887360, 430656, 889408, 898624, 4624704,
          788963, 100845, 330287, 3770991]))
      (.branch
        (.leaf [
          437476, 929028, 363783, 929060, 363815, 363816, 929064, 929252, 929256, 929257,
          502319, 1983751, 806049, 2893253, 557579, 557611, 557616, 950865, 955714, 497002,
          3410379, 966186, 975426])
        (.leaf [
          974410, 2892366, 2974121, 2974217, 1843362, 1843363, 1679653, 1843493, 1909097,
          3820969, 3953065, 4018601, 4018697, 2904589, 2970125, 1843781, 1909321, 2974281,
          1909323, 3952169, 3952171, 1672741, 2896290])))
    (.branch
      (.branch
        (.leaf [
          3211722, 3211723, 2896450, 5636683, 3547723, 1081902, 2961997, 2949712, 491843,
          502083, 395618, 491875, 1550691, 491882, 493930, 502122, 1870282, 328195, 797187,
          328202, 328203, 393575, 1803780])
        (.leaf [
          1442311, 33291, 393739, 394763, 333218, 3583367, 3642786, 3314050, 2265516, 370918,
          437478, 437638, 371174, 3478017, 3680769, 3478023, 3516807, 3582343, 4008327,
          4011399, 4012423, 1446402, 436711]))
      (.branch
        (.leaf [
          3577324, 6100460, 2962924, 430466, 431490, 901510, 832903, 431586, 832999, 824812,
          833004, 878060, 562732, 1906220, 869932, 2959919, 901734, 574060, 836204, 901740,
          837228, 902764, 910956])
        (.leaf [
          430178, 437475, 437635, 371078, 567687, 568711, 570759, 571783, 869767, 567783,
          862695, 869863, 333292, 562668, 567788, 862700, 869868, 371201, 371207, 2829705,
          638248, 1776009, 573832]))))

/-- Ordered certificate data `cutsR0X6T6` for the quad cut6r0x6a case. -/
noncomputable def cutsR0X6T6 : List Nat := cutsR0X6T6Batch.toList
/-- Balanced list of cuts `cutsR0X6T7Batch` for the quad cut6r0x6a case. -/
noncomputable def cutsR0X6T7Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              3616007, 3478951, 3312173, 4524589, 2430509, 5706980, 2263169, 631072, 893216,
              5098784, 906535, 893280, 701799, 898407, 906599])
            (.leaf [
              1743209, 1939817, 1745257, 6136169, 1955177, 625056, 3344804, 701863, 1677737,
              1743273, 1756585, 3578283, 264704, 2263553, 3344900, 2296333]))
          (.branch
            (.leaf [
              5679399, 6138151, 4044071, 202116, 334249, 202252, 696676, 264580, 2623908,
              2802084, 3582379, 3583239, 436515, 731427, 734499, 731431])
            (.leaf [
              734503, 731432, 3314055, 3447179, 2400651, 2400779, 2398732, 2400780, 5511331,
              3776675, 199045, 264581, 5511685, 561216, 561440, 3772704])))
        (.branch
          (.branch
            (.leaf [
              640288, 266530, 3707170, 565538, 565602, 303465, 565609, 1615209, 266626,
              266633, 1347977, 303497, 266754, 266761, 1348105])
            (.leaf [
              303625, 2298380, 2363916, 1348108, 4391008, 720992, 727136, 2294944, 2819232,
              2819360, 2295136, 2819424, 3873120, 727395, 3868005, 3873125]))
          (.branch
            (.leaf [
              3868009, 1247396, 723108, 721125, 1247653, 625061, 4078887, 730507, 3407968,
              66688, 263296, 264320, 1316995, 32928, 65696, 262304])
            (.leaf [
              622752, 66720, 2360480, 264352, 624800, 2728096, 1245347, 1310883, 66724,
              197796, 263332, 1312932, 1317028, 2359523, 327907, 336099]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              1310949, 268579, 334115, 336163, 268580, 268581, 336167, 334179, 4392292,
              960871, 268676, 264708, 268804, 199173, 264709])
            (.leaf [
              5771681, 5777825, 3773761, 3778881, 2986306, 2999618, 3477889, 3477898, 2429356,
              1348096, 1742052, 3741924, 1743076, 1755364, 1743204, 432487]))
          (.branch
            (.leaf [
              201122, 1743268, 432551, 4888999, 629163, 2733483, 2805163, 1680736, 299392,
              5838337, 6165732, 923876, 936164, 923940, 694567, 923943])
            (.leaf [
              1987879, 2693639, 1675616, 4034624, 1937728, 1953088, 2625858, 2670914, 2625954,
              5673386, 1586602, 1511936, 3614208, 3476903, 3476904, 3869924])))
        (.branch
          (.branch
            (.leaf [
              2821383, 3579107, 3509735, 5614055, 3509736, 5614056, 2428397, 5876271, 3886632,
              3784104, 570627, 832771, 363880, 429416, 2534760, 727458])
            (.leaf [
              842147, 560584, 2002376, 568776, 4107720, 968136, 363979, 2929927, 963847,
              3073287, 953799, 961991, 3579108, 625927, 1682695, 1684743]))
          (.branch
            (.leaf [
              4828647, 626152, 634344, 367844, 437476, 437508, 3968487, 830951, 3984871,
              830952, 4988452, 3886629, 1687080, 1687085, 3716675, 3880515])
            (.leaf [
              3884611, 568910, 2229411, 1773957, 1916488, 1923660, 503368, 558243, 4916387,
              561315, 1773731, 1787043, 1773955, 558531, 1607109, 1787461])))))
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              591011, 739491, 739747, 838051, 641445, 739749, 740773, 961762, 3058946,
              3509607, 953569, 910599, 978183, 607521, 967969])
            (.leaf [
              968993, 197922, 822631, 593281, 820610, 822663, 888199, 910727, 910728, 591241,
              822667, 969121, 825762, 839079, 970151, 976295]))
          (.branch
            (.leaf [
              976296, 596393, 956841, 969129, 590252, 819628, 838060, 5673454, 1610255,
              168065, 332929, 3577153, 436545, 1214788, 330052, 1608004])
            (.leaf [
              333124, 1611076, 1216993, 1480161, 1676769, 3314148, 1611236, 2528746, 1611242,
              2725354, 1619434, 4830698, 1689066, 1182308, 1608292, 4622954])))
        (.branch
          (.branch
            (.leaf [
              1608298, 1619562, 436353, 2720065, 2720225, 431588, 2261482, 5865962, 3277313,
              3277327, 332353, 3478084, 4100676, 4106820, 2195983, 134736])
            (.leaf [
              1737194, 1737226, 2785807, 691684, 4001028, 4001031, 333025, 857313, 862433,
              862436, 5056769, 168321, 333185, 333191, 567687, 5875942]))
          (.branch
            (.leaf [
              3476902, 2861539, 5056995, 2973155, 855524, 2952680, 2723430, 637543, 3608168,
              5573827, 333030, 627942, 4001027, 3476899, 5574115, 1381926])
            (.leaf [
              1813039, 5573763, 1739907, 2795651, 5056643, 2970755, 855235, 862403, 330948,
              855236, 862404, 862435, 862438, 871654, 855302, 862470]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              911622, 3476900, 2796003, 1824227, 2971107, 4893156, 5056996, 6116836, 862694,
              3001958, 572007, 640615, 899688, 856321, 463464])
            (.leaf [
              4021345, 855297, 757217, 6098401, 6118881, 331236, 628262, 890406, 904742,
              902769, 397633, 398657, 403777, 536897, 3778884, 333127]))
          (.branch
            (.leaf [
              3772481, 2724162, 562498, 3773762, 2737474, 4050242, 3740033, 1649025, 3674177,
              1937570, 2429317, 567780, 2986594, 2986597, 2667119, 632961])
            (.leaf [
              640130, 1380513, 829604, 698692, 705860, 707908, 1380677, 706026, 5804642,
              902754, 837220, 823909, 910949, 5804650, 832101, 969858])))
        (.branch
          (.branch
            (.leaf [
              1937440, 1952800, 904704, 904705, 623114, 5106209, 902756, 953473, 978049,
              857448, 4091432, 822625, 2331907, 2332003, 859496, 3014914])
            (.leaf [
              4075585, 1987682, 2798050, 2490882, 2785794, 3015170, 2798082, 2994690, 3027458,
              3036674, 3042818, 775683, 1988099, 941571, 1933922, 885348]))
          (.branch
            (.leaf [
              1933936, 3047554, 2490978, 688258, 906370, 688644, 906756, 1745386, 5155108,
              699745, 1741281, 1749473, 1749505, 1955329, 1988097, 3415400])
            (.leaf [
              926248, 369195, 2465387, 2458217, 801130, 3643880, 198121, 866796, 1883625,
              1882602, 301547, 2562539, 468459, 604554, 604650, 604652]))))))

/-- Ordered certificate data `cutsR0X6T7` for the quad cut6r0x6a case. -/
noncomputable def cutsR0X6T7 : List Nat := cutsR0X6T7Batch.toList

theorem ok_r0_x6_t0 :
    validCell 20 30 moves L0 L1 6 0 cutsR0X6T0 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 6 0
    cutsR0X6T0Batch (by decide +kernel)
theorem ok_r0_x6_t1 :
    validCell 20 30 moves L0 L1 6 1 cutsR0X6T1 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 6 1
    cutsR0X6T1Batch (by decide +kernel)
theorem ok_r0_x6_t2 :
    validCell 20 30 moves L0 L1 6 2 cutsR0X6T2 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 6 2
    cutsR0X6T2Batch (by decide +kernel)
theorem ok_r0_x6_t3 :
    validCell 20 30 moves L0 L1 6 3 cutsR0X6T3 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 6 3
    cutsR0X6T3Batch (by decide +kernel)
theorem ok_r0_x6_t4 :
    validCell 20 30 moves L0 L1 6 4 cutsR0X6T4 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 6 4
    cutsR0X6T4Batch (by decide +kernel)
theorem ok_r0_x6_t5 :
    validCell 20 30 moves L0 L1 6 5 cutsR0X6T5 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 6 5
    cutsR0X6T5Batch (by decide +kernel)
theorem ok_r0_x6_t6 :
    validCell 20 30 moves L0 L1 6 6 cutsR0X6T6 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 6 6
    cutsR0X6T6Batch (by decide +kernel)
theorem ok_r0_x6_t7 :
    validCell 20 30 moves L0 L1 6 7 cutsR0X6T7 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 6 7
    cutsR0X6T7Batch (by decide +kernel)

end Sun273568.Quad.Prune6
