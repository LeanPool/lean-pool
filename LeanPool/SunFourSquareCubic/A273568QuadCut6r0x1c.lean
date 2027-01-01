/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves6
public import LeanPool.SunFourSquareCubic.A273568QuadLayers6

/-! # Quad Cut6r0x1c -/

@[expose] public section

namespace Sun273568.Quad.Prune6
open Sun273568.Quad Sun273568.Quad.Lite



/-- Balanced list of cuts `cutsR0X1T16Batch` for the quad cut6r0x1c case. -/
noncomputable def cutsR0X1T16Batch_part_0000 : CutBatch := (.leaf [
                4049258, 1347978, 594314, 599434, 595339, 2265483, 5542380, 1741377, 1741387,
                1741391, 1610113, 1619329, 1754497, 1742219, 3510500, 3513572])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0001 : CutBatch := (.leaf [
                901377, 889092, 906529, 892196, 896292, 2465063, 3841319, 2796839, 890152,
                233828, 662884, 1282407, 1744231, 1744233, 368071, 433607])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0002 : CutBatch := (.branch cutsR0X1T16Batch_part_0000
    cutsR0X1T16Batch_part_0001)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0003 : CutBatch := (.leaf [
                437703, 4562377, 705089, 901697, 906817, 1945156, 699975, 901704, 1748553,
                896585, 906825, 361038, 775457, 972065, 974113, 961828])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0004 : CutBatch := (.leaf [
                4824359, 1842471, 3853607, 1854759, 1856807, 969025, 954692, 1179975, 1278279,
                1282375, 957769, 1937764, 1282410, 706945, 889220, 692615])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0005 : CutBatch := (.branch cutsR0X1T16Batch_part_0003
    cutsR0X1T16Batch_part_0004)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0006 : CutBatch := (.branch cutsR0X1T16Batch_part_0002
    cutsR0X1T16Batch_part_0005)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0007 : CutBatch := (.leaf [
                693641, 561546, 607626, 889227, 906635, 707041, 772577, 775649, 1610218,
                1642986, 1656298, 594412, 607724, 707052, 1737287, 787015])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0008 : CutBatch := (.leaf [
                808519, 366153, 693833, 792137, 1846857, 1857097, 1955403, 693836, 890444,
                906828, 1283367, 1414439, 1676583, 1742119, 2731303, 3785888])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0009 : CutBatch := (.branch cutsR0X1T16Batch_part_0007
    cutsR0X1T16Batch_part_0008)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0010 : CutBatch := (.leaf [
                1605920, 902437, 3506656, 3509760, 2458127, 622752, 885029, 33157, 2983493,
                4051529, 2754124, 3999309, 2950565, 2950693, 433315, 433347])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0011 : CutBatch := (.leaf [
                2628803, 537795, 433349, 5053637, 865477, 4529413, 728325, 731397, 4427014,
                537987, 767365, 865669, 537990, 865670, 4014470, 538083])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0012 : CutBatch := (.branch cutsR0X1T16Batch_part_0010
    cutsR0X1T16Batch_part_0011)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0013 : CutBatch := (.branch cutsR0X1T16Batch_part_0009
    cutsR0X1T16Batch_part_0012)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0014 : CutBatch := (.branch cutsR0X1T16Batch_part_0006
    cutsR0X1T16Batch_part_0013)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0015 : CutBatch := (.leaf [
                734693, 767461, 776677, 538086, 538092, 767468, 770540, 2694307, 2694339,
                3480773, 4791493, 5151941, 4794565, 5056709, 4106437, 3906821])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0016 : CutBatch := (.leaf [
                5053701, 4103429, 4958469, 4008197, 4106501, 4021509, 4122885, 2432262,
                4103430, 4008198, 3057926, 4122886, 875912, 1547427, 605347, 1817763])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0017 : CutBatch := (.branch cutsR0X1T16Batch_part_0015
    cutsR0X1T16Batch_part_0016)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0018 : CutBatch := (.leaf [
                2869411, 2596035, 3873987, 3906755, 605379, 3882179, 2866371, 3885251,
                2869443, 3922115, 1547461, 3906757, 2599109, 4958405, 605381, 2866373])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0019 : CutBatch := (.leaf [
                4013253, 965829, 3918021, 5070021, 4119749, 3906819, 2825478, 2858246,
                2828550, 6007046, 2873606, 2971910, 3070214, 4021510, 3071238, 3649061])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0020 : CutBatch := (.branch cutsR0X1T16Batch_part_0018
    cutsR0X1T16Batch_part_0019)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0021 : CutBatch := (.branch cutsR0X1T16Batch_part_0017
    cutsR0X1T16Batch_part_0020)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0022 : CutBatch := (.leaf [
                2960544, 2960768, 1546400, 1551520, 1552800, 5610755, 2862467, 2858374,
                5610888, 2960776, 2960936, 232645, 3476677, 3640517, 756933, 5049541])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0023 : CutBatch := (.leaf [
                776611, 1550757, 1812901, 1818021, 2599334, 731558, 3910054, 736678, 2866598,
                776614, 731560, 928168, 940456, 2953376, 5573893, 856384])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0024 : CutBatch := (.branch cutsR0X1T16Batch_part_0022
    cutsR0X1T16Batch_part_0023)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0025 : CutBatch := (.leaf [
                332101, 862533, 1905184, 2593317, 5050922, 867878, 732712, 1806661, 1924421,
                332325, 758309, 764453, 862757, 876069, 758314, 876074])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0026 : CutBatch := (.leaf [
                1451336, 2499976, 1449354, 1451402, 1913226, 723073, 2689380, 98663, 6196576,
                65890, 5410181, 4822405, 2832512, 964736, 972928, 100514, 198820])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0027 : CutBatch := (.branch cutsR0X1T16Batch_part_0025
    cutsR0X1T16Batch_part_0026)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0028 : CutBatch := (.branch cutsR0X1T16Batch_part_0024
    cutsR0X1T16Batch_part_0027)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0029 : CutBatch := (.branch cutsR0X1T16Batch_part_0021
    cutsR0X1T16Batch_part_0028)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0030 : CutBatch := (.branch cutsR0X1T16Batch_part_0014
    cutsR0X1T16Batch_part_0029)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0031 : CutBatch := (.leaf [
                624804, 628900, 3609984, 3783044, 2821728, 2004576, 2832992, 2013792, 3070560,
                2562660, 957028, 965220, 973412, 3444327, 2561644, 2985122])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0032 : CutBatch := (.leaf [
                6160610, 6163682, 4293024, 5144992, 4293026, 5112226, 1250725, 4293031,
                197031, 5112231, 5144999, 200103, 924071, 956839, 5410220, 626092])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0033 : CutBatch := (.branch cutsR0X1T16Batch_part_0031
    cutsR0X1T16Batch_part_0032)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0034 : CutBatch := (.leaf [
                628140, 98752, 98754, 885186, 917954, 2985410, 4066754, 3042754, 1248709,
                4033989, 98759, 197063, 295367, 754119, 917959, 1248711])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0035 : CutBatch := (.leaf [
                298439, 3902919, 4066759, 301511, 3905991, 924103, 763335, 927175, 4087239,
                98765, 197069, 917965, 200141, 921037, 924109, 721408])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0036 : CutBatch := (.branch cutsR0X1T16Batch_part_0034
    cutsR0X1T16Batch_part_0035)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0037 : CutBatch := (.branch cutsR0X1T16Batch_part_0033
    cutsR0X1T16Batch_part_0036)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0038 : CutBatch := (.leaf [
                724480, 973312, 3017218, 5538311, 6160903, 5541383, 6163975, 5121543, 5154311,
                5173767, 164365, 623117, 167437, 626189, 628237, 923149])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0039 : CutBatch := (.leaf [
                955917, 937485, 970253, 98830, 295438, 918030, 298510, 921102, 927246, 957031,
                2008679, 3071591, 3772012, 4293229, 2261613, 1245805])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0040 : CutBatch := (.branch cutsR0X1T16Batch_part_0038
    cutsR0X1T16Batch_part_0039)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0041 : CutBatch := (.leaf [
                623213, 5145197, 1248877, 626285, 1250925, 628333, 3053165, 629357, 2005613,
                970349, 98926, 197230, 295534, 754286, 1248878, 298606])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0042 : CutBatch := (.leaf [
                2854510, 301678, 2857582, 763502, 5341808, 721520, 4361840, 3444336, 3772016,
                724592, 5148272, 300656, 628336, 726640, 1681008, 730736, 2008688])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0043 : CutBatch := (.branch cutsR0X1T16Batch_part_0041
    cutsR0X1T16Batch_part_0042)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0044 : CutBatch := (.branch cutsR0X1T16Batch_part_0040
    cutsR0X1T16Batch_part_0043)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0045 : CutBatch := (.branch cutsR0X1T16Batch_part_0037
    cutsR0X1T16Batch_part_0044)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0046 : CutBatch := (.leaf [
                740976, 4116080, 973424, 4066690, 4084098, 459168, 3801506, 3804578, 938402,
                3804588, 3018156, 938412, 4116908, 3076524, 2726405, 3018252])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0047 : CutBatch := (.leaf [
                3035660, 3076620, 3342861, 2753037, 2756109, 662029, 670221, 938509, 3068429,
                658464, 658784, 971104, 658816, 971136, 4853121, 658827])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0048 : CutBatch := (.branch cutsR0X1T16Batch_part_0046
    cutsR0X1T16Batch_part_0047)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0049 : CutBatch := (.leaf [
                953739, 971147, 4849729, 5082273, 4293025, 3021218, 5575776, 4360289, 2992226,
                825504, 5084547, 3479040, 6067712, 6072832, 3479043, 3479044])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0050 : CutBatch := (.leaf [
                334432, 727648, 825797, 910789, 202272, 1381920, 334368, 5409315, 5573155,
                4527651, 825893, 793130, 825902, 164400, 328240, 819760])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0051 : CutBatch := (.branch cutsR0X1T16Batch_part_0049
    cutsR0X1T16Batch_part_0050)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0052 : CutBatch := (.branch cutsR0X1T16Batch_part_0048
    cutsR0X1T16Batch_part_0051)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0053 : CutBatch := (.leaf [
                1381936, 1878576, 2824810, 334449, 5099907, 797222, 3680452, 3971269, 4528742,
                2628198, 2632294, 4934785, 2916864, 6065664, 3979776, 4819457])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0054 : CutBatch := (.leaf [
                788993, 806401, 2887170, 4831748, 2198021, 2734604, 1379936, 469600, 2985570,
                899692, 5702256, 4656752, 5711472, 5542944, 2827296, 2893922])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0055 : CutBatch := (.branch cutsR0X1T16Batch_part_0053
    cutsR0X1T16Batch_part_0054)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0056 : CutBatch := (.leaf [
                6152290, 5870721, 5081251, 4035811, 4396260, 6133989, 6134215, 2926080,
                5871108, 5876228, 5407239, 337504, 730720, 730721, 2431588, 337520])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0057 : CutBatch := (.leaf [
                720960, 336992, 945250, 4360323, 4524163, 724128, 166051, 4035747, 166052,
                723108, 201892, 726180, 727204, 2982114, 2985186, 3042530, 945379])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0058 : CutBatch := (.branch cutsR0X1T16Batch_part_0056
    cutsR0X1T16Batch_part_0057)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0059 : CutBatch := (.branch cutsR0X1T16Batch_part_0055
    cutsR0X1T16Batch_part_0058)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0060 : CutBatch := (.branch cutsR0X1T16Batch_part_0052
    cutsR0X1T16Batch_part_0059)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0061 : CutBatch := (.branch cutsR0X1T16Batch_part_0045
    cutsR0X1T16Batch_part_0060)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0062 : CutBatch := (.branch cutsR0X1T16Batch_part_0030
    cutsR0X1T16Batch_part_0061)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0063 : CutBatch := (.leaf [
                6130917, 2985346, 628100, 1938821, 945603, 4033991, 6151623, 1994183, 4033996,
                1379840, 5540355, 330243, 5543427, 337411, 330244, 625156])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0064 : CutBatch := (.leaf [
                166405, 821765, 202340, 726628, 724581, 726629, 727653, 1379952, 1382000,
                5901474, 822434, 839842, 5903523, 4051107, 819426, 822498])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0065 : CutBatch := (.branch cutsR0X1T16Batch_part_0063
    cutsR0X1T16Batch_part_0064)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0066 : CutBatch := (.leaf [
                300259, 562403, 955619, 566499, 894179, 959715, 902371, 967907, 978147,
                167141, 1873125, 2987237, 6153445, 3002757, 902595, 968131])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0067 : CutBatch := (.leaf [
                3706311, 4099527, 3917255, 4048327, 968135, 3071431, 3075527, 819714, 822786,
                840194, 844290, 559619, 5900803, 3049987, 562691, 5903875])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0068 : CutBatch := (.branch cutsR0X1T16Batch_part_0066
    cutsR0X1T16Batch_part_0067)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0069 : CutBatch := (.branch cutsR0X1T16Batch_part_0065
    cutsR0X1T16Batch_part_0068)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0070 : CutBatch := (.leaf [
                566787, 2762243, 960003, 673283, 968195, 5165571, 6062599, 1216007, 6065671,
                300551, 562695, 1873415, 955911, 4761095, 5023239, 6080007])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0071 : CutBatch := (.leaf [
                3073543, 2657806, 3051022, 968206, 956003, 134757, 168549, 5407335, 1216103,
                1775207, 4953703, 956007, 953966, 974446, 168099, 659619])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0072 : CutBatch := (.branch cutsR0X1T16Batch_part_0070
    cutsR0X1T16Batch_part_0071)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0073 : CutBatch := (.leaf [
                888995, 2973890, 839174, 852578, 855650, 1923682, 4362851, 4526691, 862822,
                495216, 2594416, 5898402, 4106435, 2023619, 2887042, 6050178])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0074 : CutBatch := (.leaf [
                1855875, 1958275, 655810, 971203, 655813, 885189, 3002821, 5376515, 4362755,
                4854275, 2264580, 2735622, 842981, 908517, 875750, 774533, 908677])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0075 : CutBatch := (.branch cutsR0X1T16Batch_part_0073
    cutsR0X1T16Batch_part_0074)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0076 : CutBatch := (.branch cutsR0X1T16Batch_part_0072
    cutsR0X1T16Batch_part_0075)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0077 : CutBatch := (.branch cutsR0X1T16Batch_part_0069
    cutsR0X1T16Batch_part_0076)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0078 : CutBatch := (.leaf [
                773510, 774597, 908741, 773574, 557511, 885191, 950727, 98764, 623052, 655820,
                754124, 885196, 626124, 658892, 3902924, 675276])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0079 : CutBatch := (.leaf [
                773580, 904652, 774604, 5103052, 635398, 786956, 2887180, 806412, 6050316,
                164366, 557582, 623118, 655886, 950798, 167438, 626190])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0080 : CutBatch := (.branch cutsR0X1T16Batch_part_0078
    cutsR0X1T16Batch_part_0079)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0081 : CutBatch := (.leaf [
                658958, 562702, 628238, 661006, 955918, 640526, 673294, 675342, 970254,
                971278, 6034563, 6039683, 1837187, 3980805, 502374, 1916518])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0082 : CutBatch := (.leaf [
                2593392, 4292865, 4849921, 4030721, 1707265, 4033793, 3002625, 4292993,
                4850049, 5898632, 3047816, 1707400, 5165448, 2952616, 3041704, 3074472])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0083 : CutBatch := (.branch cutsR0X1T16Batch_part_0081
    cutsR0X1T16Batch_part_0082)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0084 : CutBatch := (.branch cutsR0X1T16Batch_part_0080
    cutsR0X1T16Batch_part_0083)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0085 : CutBatch := (.leaf [
                4096256, 4033797, 4063618, 4063624, 4066696, 4125064, 950792, 953864, 979464,
                5538316, 3015180, 5541388, 4826636, 4859404, 5121548, 5154316])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0086 : CutBatch := (.leaf [
                3706016, 3539458, 3542530, 3542541, 4048421, 756997, 4063616, 4066688, 979328,
                979456, 3998216, 2952712, 4001293, 977421, 756965, 658853])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0087 : CutBatch := (.branch cutsR0X1T16Batch_part_0085
    cutsR0X1T16Batch_part_0086)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0088 : CutBatch := (.leaf [
                4293036, 164268, 3801516, 660908, 1984007, 1992199, 1212940, 1709580, 661005,
                757349, 819815, 822887, 842343, 843367, 976487, 4293228])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0089 : CutBatch := (.leaf [
                164460, 4817516, 393837, 396909, 398957, 963181, 819824, 822896, 824944,
                839280, 976496, 395778, 5898760, 1212936, 1216008, 3408361, 3707457])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0090 : CutBatch := (.branch cutsR0X1T16Batch_part_0088
    cutsR0X1T16Batch_part_0089)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0091 : CutBatch := (.branch cutsR0X1T16Batch_part_0087
    cutsR0X1T16Batch_part_0090)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0092 : CutBatch := (.branch cutsR0X1T16Batch_part_0084
    cutsR0X1T16Batch_part_0091)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0093 : CutBatch := (.branch cutsR0X1T16Batch_part_0077
    cutsR0X1T16Batch_part_0092)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0094 : CutBatch := (.leaf [
                3278410, 3704394, 3707466, 4892140, 3576385, 1750593, 1479244, 1741388,
                1750604, 1479246, 3584385, 1905230, 1914446, 625984, 568865, 563749])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0095 : CutBatch := (.leaf [
                367149, 4102701, 962093, 956844, 773444, 632196, 2855233, 5377441, 4592033,
                5377450, 134433, 4590881, 397601, 134473, 301449, 134569])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0096 : CutBatch := (.branch cutsR0X1T16Batch_part_0094
    cutsR0X1T16Batch_part_0095)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0097 : CutBatch := (.leaf [
                397737, 5640641, 659905, 668097, 5640649, 667182, 397569, 569601, 5476740,
                4496772, 5476812, 4627916, 1282441, 1744265, 1773963, 2331081])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0098 : CutBatch := (.leaf [
                4887017, 1615340, 1282569, 1741321, 1744393, 1774091, 1282572, 1741324,
                1774092, 1744396, 1777164, 742924, 1282574, 1741327, 299400, 201097])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0099 : CutBatch := (.branch cutsR0X1T16Batch_part_0097
    cutsR0X1T16Batch_part_0098)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0100 : CutBatch := (.branch cutsR0X1T16Batch_part_0096
    cutsR0X1T16Batch_part_0099)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0101 : CutBatch := (.leaf [
                1413513, 366985, 399753, 694665, 3550601, 5647817, 3805643, 1446348, 4562380,
                4595148, 2502092, 2535884, 368172, 1416750, 201000, 399656])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0102 : CutBatch := (.leaf [
                1413481, 1446344, 1913288, 1413579, 3840288, 695680, 3584393, 695712, 364969,
                692649, 3845545, 233898, 302508, 368044, 400812, 695724])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0103 : CutBatch := (.branch cutsR0X1T16Batch_part_0101
    cutsR0X1T16Batch_part_0102)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0104 : CutBatch := (.leaf [
                370092, 402860, 697772, 404908, 1748396, 700844, 235968, 201161, 2527689,
                2464201, 5642697, 5675465, 5680585, 4633033, 233930, 233933])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0105 : CutBatch := (.leaf [
                368077, 400845, 1480999, 3840295, 1750311, 435591, 4892039, 1750407, 566664,
                3075333, 3029410, 2493472, 6017281, 3074440, 2493856, 4292640, 2490400])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0106 : CutBatch := (.branch cutsR0X1T16Batch_part_0104
    cutsR0X1T16Batch_part_0105)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0107 : CutBatch := (.branch cutsR0X1T16Batch_part_0103
    cutsR0X1T16Batch_part_0106)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0108 : CutBatch := (.branch cutsR0X1T16Batch_part_0100
    cutsR0X1T16Batch_part_0107)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0109 : CutBatch := (.leaf [
                4292673, 2957864, 2493728, 4853025, 6196642, 958888, 860744, 2990664, 2970184,
                4051528, 911944, 2957905, 757025, 766241, 908584, 399776])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0110 : CutBatch := (.leaf [
                2297257, 6017601, 2973256, 4007500, 1450279, 369063, 1450407, 404903, 1317289,
                2007468, 1450439, 1712583, 5910983, 1960392, 5644745, 3449292])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0111 : CutBatch := (.branch cutsR0X1T16Batch_part_0109
    cutsR0X1T16Batch_part_0110)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0112 : CutBatch := (.leaf [
                4006348, 4007372, 369191, 401959, 405031, 3411497, 396841, 3411501, 3509805,
                396845, 3514925, 405037, 401966, 1317257, 4006444, 6136393])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0113 : CutBatch := (.leaf [
                467532, 866892, 664009, 893385, 668105, 897481, 1954249, 2957870, 864814,
                164097, 660737, 2490656, 1147169, 164129, 4587809, 4849953])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0114 : CutBatch := (.branch cutsR0X1T16Batch_part_0112
    cutsR0X1T16Batch_part_0113)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0115 : CutBatch := (.branch cutsR0X1T16Batch_part_0111
    cutsR0X1T16Batch_part_0114)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0116 : CutBatch := (.leaf [
                167201, 398625, 660769, 2757928, 1847712, 885032, 6148392, 888101, 1712716,
                399456, 5647456, 5059107, 1901731, 853571, 853573, 911941])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0117 : CutBatch := (.leaf [
                268583, 5642535, 696615, 2797863, 696711, 893319, 3003783, 369033, 696713,
                696743, 2797991, 363945, 691625, 369065, 696745, 303532])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0118 : CutBatch := (.branch cutsR0X1T16Batch_part_0116
    cutsR0X1T16Batch_part_0117)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0119 : CutBatch := (.leaf [
                369068, 268743, 399815, 661959, 268745, 303565, 402893, 364073, 369193,
                3514924, 706944, 4010376, 599468, 602540, 405036, 700972])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0120 : CutBatch := (.leaf [
                4019756, 3846701, 5709194, 5711242, 5061002, 369027, 401827, 369187, 1312301,
                3835437, 99754, 99946, 820842, 822890, 3245677, 4561059, 878122])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0121 : CutBatch := (.branch cutsR0X1T16Batch_part_0119
    cutsR0X1T16Batch_part_0120)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0122 : CutBatch := (.branch cutsR0X1T16Batch_part_0118
    cutsR0X1T16Batch_part_0121)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0123 : CutBatch := (.branch cutsR0X1T16Batch_part_0115
    cutsR0X1T16Batch_part_0122)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0124 : CutBatch := (.branch cutsR0X1T16Batch_part_0108
    cutsR0X1T16Batch_part_0123)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0125 : CutBatch := (.branch cutsR0X1T16Batch_part_0093
    cutsR0X1T16Batch_part_0124)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T16Batch_part_0126 : CutBatch := (.branch cutsR0X1T16Batch_part_0062
    cutsR0X1T16Batch_part_0125)

noncomputable def cutsR0X1T16Batch : CutBatch := cutsR0X1T16Batch_part_0126
/-- Ordered certificate data `cutsR0X1T16` for the quad cut6r0x1c case. -/
noncomputable def cutsR0X1T16 : List Nat := cutsR0X1T16Batch.toList
/-- Balanced list of cuts `cutsR0X1T17Batch` for the quad cut6r0x1c case. -/
noncomputable def cutsR0X1T17Batch_part_0000 : CutBatch := (.leaf [
              3415169, 403652, 567492, 5812420, 3542278, 462086, 471302, 4834692, 464262,
              2659718, 571782, 5736900, 2593220, 5883492, 5884516, 4050536, 1645697, 1646721,
              2495681, 4043014, 1643905, 1689988, 2986438])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0001 : CutBatch := (.leaf [
              2694689, 5938721, 2804257, 1643044, 1675812, 1646116, 1678884, 1690148, 2789926,
              2986534, 3003942, 1953320, 2698796, 1682988, 1690156, 4042286, 1655393, 1690220,
              1690225, 536833, 1741254, 229857, 1280484])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0002 : CutBatch := (.branch cutsR0X1T17Batch_part_0000
    cutsR0X1T17Batch_part_0001)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0003 : CutBatch := (.leaf [
              1282532, 1937894, 133614, 1282607, 5083695, 1941039, 3579009, 728193, 729217,
              734337, 904680, 2738668, 4117857, 4120929, 531906, 6168002, 934338, 5136939,
              3031598, 3677633, 1754497, 2803169, 2361828])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0004 : CutBatch := (.leaf [
              2803180, 729636, 4461103, 163905, 234561, 267553, 693537, 5939489, 365858,
              5669313, 5676481, 2466345, 4620513, 4882657, 5673412, 2530756, 4620743, 3580385,
              4896225, 1477092, 3580388, 1614313, 1754601])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0005 : CutBatch := (.branch cutsR0X1T17Batch_part_0003
    cutsR0X1T17Batch_part_0004)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0006 : CutBatch := (.branch cutsR0X1T17Batch_part_0002
    cutsR0X1T17Batch_part_0005)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0007 : CutBatch := (.leaf [
              529473, 2888238, 1744226, 1987938, 6182370, 3036651, 3040750, 1974831, 3677761,
              433380, 6036834, 4889959, 233834, 954730, 5152106, 233930, 233931, 266730,
              823790, 6033963, 433217, 433378, 564450])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0008 : CutBatch := (.leaf [
              570594, 561479, 233831, 692583, 695681, 957825, 972161, 564610, 233863, 561543,
              627079, 692615, 564615, 630151, 695687, 640391, 705927, 707975, 561546, 954762,
              968074, 233867, 692619])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0009 : CutBatch := (.branch cutsR0X1T17Batch_part_0007
    cutsR0X1T17Batch_part_0008)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0010 : CutBatch := (.leaf [
              954763, 695691, 957835, 972171, 433602, 233932, 800290, 1479207, 1479214,
              433761, 433762, 564834, 794210, 570978, 800354, 804450, 433767, 564839, 570983,
              794219, 564844, 433774, 800369])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0011 : CutBatch := (.leaf [
              3842401, 3412324, 2363883, 2793963, 3853903, 958725, 2022661, 2025733, 2027781,
              767269, 434501, 926021, 931141, 926024, 438601, 762213, 762216, 767365, 931205,
              1993093, 810376, 5070216, 1990024])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0012 : CutBatch := (.branch cutsR0X1T17Batch_part_0010
    cutsR0X1T17Batch_part_0011)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0013 : CutBatch := (.branch cutsR0X1T17Batch_part_0009
    cutsR0X1T17Batch_part_0012)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0014 : CutBatch := (.branch cutsR0X1T17Batch_part_0006
    cutsR0X1T17Batch_part_0013)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0015 : CutBatch := (.leaf [
              942472, 6187400, 438665, 536969, 766345, 537993, 767369, 1819017, 438666,
              930186, 931210, 767397, 438697, 766377, 767401, 438698, 399788, 432556, 760236,
              438700, 767404, 4021733, 2022885])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0016 : CutBatch := (.leaf [
              2025957, 4021736, 2022888, 2025960, 537065, 766441, 1819113, 774635, 537068,
              766444, 4010476, 3916268, 4014572, 4021740, 766445, 4792837, 1819016, 1917320,
              1982856, 2496928, 1448512, 1448525, 4565579])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0017 : CutBatch := (.branch cutsR0X1T17Batch_part_0015
    cutsR0X1T17Batch_part_0016)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0018 : CutBatch := (.leaf [
              4563533, 4596301, 2972832, 2973056, 4957605, 5546408, 3514629, 2466216, 1417800,
              666187, 667211, 1317453, 1650181, 368933, 434469, 437541, 368936, 437669,
              404905, 437673, 4009445, 4009448, 404969])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0019 : CutBatch := (.leaf [
              1415661, 1448429, 1453549, 1417733, 1417736, 795144, 798216, 369161, 598597,
              601669, 369225, 1715791, 369232, 598608, 601680, 1450400, 2494692, 2592996,
              5746916, 4724321, 3748452, 5878372, 2560228])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0020 : CutBatch := (.branch cutsR0X1T17Batch_part_0018
    cutsR0X1T17Batch_part_0019)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0021 : CutBatch := (.branch cutsR0X1T17Batch_part_0017
    cutsR0X1T17Batch_part_0020)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0022 : CutBatch := (.leaf [
              5880196, 4632802, 2658916, 5870180, 3880001, 2558082, 2820226, 2832514, 2569442,
              2462752, 4887584, 2796576, 1542208, 2595040, 2602210, 498112, 3648960, 4695490,
              3643847, 956871, 4111815, 202240, 2463232])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0023 : CutBatch := (.leaf [
              367104, 694784, 2797056, 5674497, 529921, 5680641, 536065, 4732417, 4896257,
              4899329, 5678594, 201223, 397831, 3576327, 4657671, 5149191, 399879, 432647,
              465415, 956935, 438791, 471559, 963079])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0024 : CutBatch := (.branch cutsR0X1T17Batch_part_0022
    cutsR0X1T17Batch_part_0023)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0025 : CutBatch := (.leaf [
              4666887, 5158407, 3062279, 3610124, 3783180, 301582, 367118, 891406, 956942,
              2299488, 399975, 4037230, 202352, 399984, 531056, 629360, 891504, 2998896,
              4050544, 196832, 360672, 1415392, 297410])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0026 : CutBatch := (.leaf [
              1542594, 1935812, 1415623, 1551815, 501250, 505346, 3617284, 4829700, 2994692,
              3783172, 2996740, 6147588, 1486343, 1519111, 503303, 505351, 506375, 501262,
              503310, 900622, 966158, 33376, 164448])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0027 : CutBatch := (.branch cutsR0X1T17Batch_part_0025
    cutsR0X1T17Batch_part_0026)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0028 : CutBatch := (.branch cutsR0X1T17Batch_part_0024
    cutsR0X1T17Batch_part_0027)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0029 : CutBatch := (.branch cutsR0X1T17Batch_part_0021
    cutsR0X1T17Batch_part_0028)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0030 : CutBatch := (.branch cutsR0X1T17Batch_part_0014
    cutsR0X1T17Batch_part_0029)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0031 : CutBatch := (.leaf [
              197216, 165472, 198240, 730722, 3879524, 2994788, 740964, 904804, 4053604,
              1245799, 301678, 4040302, 3679856, 4040304, 2654560, 1507744, 3834272, 5708192,
              2791840, 702880, 2988493, 2991565, 3042765])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0032 : CutBatch := (.leaf [
              2458112, 5702144, 2654720, 5713408, 4766208, 702976, 2785805, 885261, 894477,
              2800141, 899597, 3029517, 906765, 945677, 3076622, 2792032, 703072, 464492,
              2792045, 468589, 703085, 5154414, 529008])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0033 : CutBatch := (.branch cutsR0X1T17Batch_part_0031
    cutsR0X1T17Batch_part_0032)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0034 : CutBatch := (.leaf [
              2790000, 2561648, 5936752, 468592, 5940848, 2568816, 5943920, 2636400, 2734704,
              703088, 3850864, 5951088, 5166704, 3062151, 295335, 426407, 459175, 435623,
              468391, 472487, 4077996, 763335, 769479])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0035 : CutBatch := (.leaf [
              974279, 4083148, 4115916, 4125132, 533965, 934349, 5374471, 2392583, 5669383,
              4493831, 5678599, 2523661, 5678605, 2569741, 4896269, 5125645, 3034638, 3067406,
              706144, 299623, 954983, 960103, 531053])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0036 : CutBatch := (.branch cutsR0X1T17Batch_part_0034
    cutsR0X1T17Batch_part_0035)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0037 : CutBatch := (.branch cutsR0X1T17Batch_part_0033
    cutsR0X1T17Batch_part_0036)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0038 : CutBatch := (.leaf [
              534125, 705133, 2631278, 4826734, 2736750, 3064430, 3067502, 2499810, 4629730,
              4096359, 763330, 3445319, 3609159, 3614279, 3783244, 2724466, 2011233, 962881,
              396650, 1945985, 1683851, 2493994, 1445419])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0039 : CutBatch := (.leaf [
              978241, 897418, 3440992, 978337, 2392491, 524806, 2392587, 2500107, 971808,
              4117920, 972193, 2398635, 3541443, 301515, 3545547, 402891, 972289, 623117,
              632333, 708109, 970253, 3069453, 3834464])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0040 : CutBatch := (.branch cutsR0X1T17Batch_part_0038
    cutsR0X1T17Batch_part_0039)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0041 : CutBatch := (.leaf [
              689761, 623213, 2785901, 708205, 2622064, 3834480, 967776, 196960, 200032,
              563552, 569699, 2654624, 563616, 3712416, 705952, 4113824, 935331, 968099,
              3076515, 465344, 5711296, 3616192, 4110784])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0042 : CutBatch := (.leaf [
              920003, 952771, 3027395, 963011, 979395, 978381, 3076557, 5711360, 5159424,
              559619, 1968643, 569859, 3027459, 935427, 968195, 3076611, 5800461, 2663949,
              706061, 3032589, 3065357, 3076621, 1346062])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0043 : CutBatch := (.branch cutsR0X1T17Batch_part_0041
    cutsR0X1T17Batch_part_0042)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0044 : CutBatch := (.branch cutsR0X1T17Batch_part_0040
    cutsR0X1T17Batch_part_0043)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0045 : CutBatch := (.branch cutsR0X1T17Batch_part_0037
    cutsR0X1T17Batch_part_0044)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0046 : CutBatch := (.leaf [
              1444366, 461326, 920078, 952846, 2568718, 3029518, 3062286, 2568814, 3604832,
              869795, 944547, 4123043, 4010435, 944579, 977347, 1513931, 1520075, 2955725,
              4007373, 944589, 977357, 3608064, 560640])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0047 : CutBatch := (.leaf [
              4099584, 854531, 6107651, 869891, 944643, 5171715, 1507851, 1520139, 571915,
              2949645, 4007437, 640525, 869901, 871949, 937485, 944653, 3074573, 2958862,
              470542, 863758, 2961934, 2963982, 944654])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0048 : CutBatch := (.branch cutsR0X1T17Batch_part_0046
    cutsR0X1T17Batch_part_0047)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0049 : CutBatch := (.leaf [
              977422, 3027555, 1507947, 1520235, 4063853, 937581, 4076142, 932462, 4063856,
              4076144, 932464, 937584, 6107491, 3998123, 4004267, 4592227, 3604864, 2556299,
              1915403, 956838, 760262, 956870, 974278])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0050 : CutBatch := (.leaf [
              768460, 908748, 766438, 394854, 33387, 459372, 852589, 866926, 2964080, 3649923,
              2601580, 5080449, 4687238, 468384, 965024, 459180, 530880, 533952, 536000,
              967104, 2556428, 965133, 635406])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0051 : CutBatch := (.branch cutsR0X1T17Batch_part_0049
    cutsR0X1T17Batch_part_0050)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0052 : CutBatch := (.branch cutsR0X1T17Batch_part_0048
    cutsR0X1T17Batch_part_0051)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0053 : CutBatch := (.leaf [
              531040, 957024, 539232, 967264, 957037, 965229, 399982, 498286, 1579630, 629358,
              504430, 537198, 635502, 540270, 638574, 966254, 3415170, 2366980, 2924674,
              2923650, 2923682, 2923684, 2989616])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0054 : CutBatch := (.leaf [
              1280584, 3212549, 722181, 2820357, 722501, 722504, 789601, 230925, 230957,
              230960, 1934896, 876771, 789923, 855459, 876963, 876967, 875943, 861731, 852519,
              867783, 820386, 2328130, 466179])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0055 : CutBatch := (.branch cutsR0X1T17Batch_part_0053
    cutsR0X1T17Batch_part_0054)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0056 : CutBatch := (.leaf [
              860419, 1923333, 466018, 1318147, 1776899, 2826499, 1909152, 2973088, 2826659,
              2873765, 1923493, 4021669, 2826664, 4020648, 5055912, 4009381, 1671624, 2724334,
              3777033, 2724366, 2363952, 2822670, 1416779])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0057 : CutBatch := (.leaf [
              402824, 401000, 401004, 471660, 3448396, 3550829, 3513970, 2367052, 2567789,
              5165152, 665891, 1380963, 131235, 327971, 786784, 2228579, 131429, 4690531,
              495210, 4329067, 627299, 823907, 839267, 626276])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0058 : CutBatch := (.branch cutsR0X1T17Batch_part_0056
    cutsR0X1T17Batch_part_0057)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0059 : CutBatch := (.branch cutsR0X1T17Batch_part_0055
    cutsR0X1T17Batch_part_0058)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0060 : CutBatch := (.branch cutsR0X1T17Batch_part_0052
    cutsR0X1T17Batch_part_0059)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0061 : CutBatch := (.branch cutsR0X1T17Batch_part_0045
    cutsR0X1T17Batch_part_0060)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T17Batch_part_0062 : CutBatch := (.branch cutsR0X1T17Batch_part_0030
    cutsR0X1T17Batch_part_0061)

noncomputable def cutsR0X1T17Batch : CutBatch := cutsR0X1T17Batch_part_0062
/-- Ordered certificate data `cutsR0X1T17` for the quad cut6r0x1c case. -/
noncomputable def cutsR0X1T17 : List Nat := cutsR0X1T17Batch.toList
/-- Balanced list of cuts `cutsR0X1T18Batch` for the quad cut6r0x1c case. -/
noncomputable def cutsR0X1T18Batch_part_0000 : CutBatch := (.leaf [
              793858, 597282, 924962, 936226, 805186, 641353, 957794, 2020706, 2023778,
              2027874, 793960, 925033, 3954050, 2020738, 2023810, 909704, 638346, 1850762,
              806282, 3954059, 2020747, 2023819, 805314])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0001 : CutBatch := (.leaf [
              641481, 641482, 805322, 806346, 806348, 805346, 936418, 1988066, 641513, 936425,
              937449, 605674, 638442, 1850858, 641514, 805354, 806378, 6051307, 6182379,
              810475, 941547, 1991147, 638444])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0002 : CutBatch := (.branch cutsR0X1T18Batch_part_0000
    cutsR0X1T18Batch_part_0001)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0003 : CutBatch := (.leaf [
              2801132, 2899436, 2805228, 806380, 2905580, 599534, 632302, 796142, 641518,
              805358, 4628066, 1752555, 1850859, 1981931, 2729415, 1680935, 1680942, 5411368,
              5476910, 4824622, 3953890, 2905575, 4987330])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0004 : CutBatch := (.leaf [
              4430283, 3379554, 2331083, 889384, 890408, 1282603, 1351214, 1479266, 233794,
              594242, 597314, 233834, 3838338, 627082, 3838347, 594370, 594378, 627146,
              1348044, 1675724, 1680844, 430626, 433698])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0005 : CutBatch := (.branch cutsR0X1T18Batch_part_0003
    cutsR0X1T18Batch_part_0004)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0006 : CutBatch := (.branch cutsR0X1T18Batch_part_0002
    cutsR0X1T18Batch_part_0005)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0007 : CutBatch := (.leaf [
              234026, 1937964, 1282658, 234090, 1282667, 758379, 761451, 234097, 430705,
              433777, 1678791, 463969, 627809, 4831329, 2366659, 557409, 3768673, 640353,
              5768611, 2633123, 2566625, 567777, 571873])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0008 : CutBatch := (.leaf [
              4665827, 4633091, 4665859, 3813899, 2730177, 1481923, 1482947, 3820897, 2764193,
              1487331, 1485286, 1553926, 1487375, 2764353, 2960961, 2970177, 1450563, 1483331,
              1453635, 1486403, 1487427, 2531910, 6103622])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0009 : CutBatch := (.branch cutsR0X1T18Batch_part_0007
    cutsR0X1T18Batch_part_0008)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0010 : CutBatch := (.leaf [
              2963014, 1716811, 3805773, 1446479, 2527823, 1487439, 1487440, 638310, 1715585,
              1312131, 1417603, 265606, 1912225, 361900, 1417804, 1712716, 4861516, 826563,
              2695363, 827587, 837827, 668043, 3584492])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0011 : CutBatch := (.leaf [
              4119814, 4122886, 500133, 6168997, 933285, 5135944, 3030605, 3645862, 2327939,
              2963846, 1915366, 4012524, 826947, 5611084, 330949, 336069, 332101, 335174,
              6102342, 862534, 5836198, 5841318, 2331210])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0012 : CutBatch := (.branch cutsR0X1T18Batch_part_0010
    cutsR0X1T18Batch_part_0011)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0013 : CutBatch := (.branch cutsR0X1T18Batch_part_0009
    cutsR0X1T18Batch_part_0012)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0014 : CutBatch := (.branch cutsR0X1T18Batch_part_0006
    cutsR0X1T18Batch_part_0013)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0015 : CutBatch := (.leaf [
              4787392, 5049536, 4787616, 2695587, 5844387, 1639811, 3743107, 3743110, 5065094,
              1514890, 1915274, 501957, 2862669, 1908997, 1992965, 6187397, 3041672, 4086188,
              1973836, 3645990, 598112, 5054720, 6004997])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0016 : CutBatch := (.leaf [
              368936, 5153064, 961832, 368009, 369064, 369065, 732588, 6008392, 467104,
              598176, 604320, 598213, 368896, 863488, 470304, 598437, 369120, 401888, 467424,
              860640, 404960, 470496, 863712])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0017 : CutBatch := (.branch cutsR0X1T18Batch_part_0015
    cutsR0X1T18Batch_part_0016)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0018 : CutBatch := (.leaf [
              471520, 864736, 866784, 467429, 860646, 958950, 977382, 369128, 860648, 958952,
              863720, 962024, 977384, 470505, 962025, 965097, 369133, 467456, 598528, 604672,
              467461, 598533, 762373])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0019 : CutBatch := (.leaf [
              604677, 768517, 772613, 598534, 762376, 598541, 467471, 1650240, 772677,
              1650253, 772688, 3513603, 4005126, 2465160, 2956680, 4010540, 496039, 498087,
              501159, 966055, 563655, 5809607, 968135])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0020 : CutBatch := (.branch cutsR0X1T18Batch_part_0018
    cutsR0X1T18Batch_part_0019)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0021 : CutBatch := (.branch cutsR0X1T18Batch_part_0017
    cutsR0X1T18Batch_part_0020)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0022 : CutBatch := (.leaf [
              3076557, 560622, 501255, 960007, 572935, 966151, 402957, 1549837, 534029,
              632333, 2601485, 537101, 635405, 3060237, 540173, 638477, 3063309, 639501,
              967181, 960014, 968206, 5804647, 5806695])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0023 : CutBatch := (.leaf [
              5814887, 5162599, 635501, 3027565, 3060333, 3076717, 3032686, 968302, 3076718,
              2657903, 3715695, 2665072, 3715696, 3786352, 3345671, 4721121, 4852198, 3785188,
              2736655, 2297448, 806273, 796065, 959905])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0024 : CutBatch := (.branch cutsR0X1T18Batch_part_0022
    cutsR0X1T18Batch_part_0023)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0025 : CutBatch := (.leaf [
              975265, 5806503, 959937, 3611079, 2791885, 2794957, 972237, 804333, 807405,
              625153, 100872, 706061, 691726, 560655, 3703399, 2792045, 2803309, 3840622,
              3851888, 3706119, 3837384, 3843528, 3706343])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0026 : CutBatch := (.leaf [
              2657768, 1754728, 5950724, 4117956, 4828676, 689764, 5951076, 5166692, 4096615,
              2788974, 3069550, 964836, 637188, 2559239, 3853732, 3034532, 970148, 939428,
              972196, 979364, 3707303, 4113831, 1615272])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0027 : CutBatch := (.branch cutsR0X1T18Batch_part_0025
    cutsR0X1T18Batch_part_0026)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0028 : CutBatch := (.branch cutsR0X1T18Batch_part_0024
    cutsR0X1T18Batch_part_0027)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0029 : CutBatch := (.branch cutsR0X1T18Batch_part_0021
    cutsR0X1T18Batch_part_0028)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0030 : CutBatch := (.branch cutsR0X1T18Batch_part_0014
    cutsR0X1T18Batch_part_0029)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0031 : CutBatch := (.leaf [
              3777960, 1689000, 702916, 932292, 965060, 939460, 3076548, 2559431, 4110791,
              939469, 3034628, 1609224, 1689096, 2737677, 935437, 4083213, 396814, 4066830,
              930318, 460388, 1967716, 637540, 703076])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0032 : CutBatch := (.leaf [
              932452, 965220, 3034724, 939620, 3076708, 459367, 2231911, 2559591, 5803623,
              1609320, 572008, 1689192, 561773, 692845, 2737773, 3032685, 3065453, 2805357,
              939629, 972397, 396910, 5705326, 399982])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0033 : CutBatch := (.branch cutsR0X1T18Batch_part_0031
    cutsR0X1T18Batch_part_0032)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0034 : CutBatch := (.leaf [
              2562670, 471662, 701038, 930414, 963182, 703086, 3029614, 3062382, 939630,
              3018352, 930416, 935536, 3034736, 295175, 298247, 468231, 3769764, 918948,
              951716, 566695, 4001223, 468423, 2958791])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0035 : CutBatch := (.leaf [
              866759, 4123079, 3807693, 3810765, 4084173, 971213, 4001287, 869895, 2952718,
              869991, 1246829, 558701, 1672813, 919149, 951917, 2952814, 866926, 3074670,
              3640944, 2952816, 6107760, 3718768, 2965104])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0036 : CutBatch := (.branch cutsR0X1T18Batch_part_0034
    cutsR0X1T18Batch_part_0035)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0037 : CutBatch := (.branch cutsR0X1T18Batch_part_0033
    cutsR0X1T18Batch_part_0036)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0038 : CutBatch := (.leaf [
              870000, 6114928, 977126, 301480, 629160, 977350, 2297288, 2398664, 854534,
              864782, 977510, 2726504, 864878, 971206, 495201, 971046, 675305, 2720329,
              2018500, 970022, 622888, 1723878, 1683944])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0039 : CutBatch := (.leaf [
              1671752, 4790432, 2726048, 4835488, 3477734, 4002022, 5056742, 4099328, 792997,
              3674535, 3065312, 4696582, 3512864, 3709472, 3714592, 3715631, 3550768, 792992,
              803232, 4112800, 975264, 200128, 560576])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0040 : CutBatch := (.branch cutsR0X1T18Batch_part_0038
    cutsR0X1T18Batch_part_0039)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0041 : CutBatch := (.leaf [
              593344, 563648, 596416, 607680, 498125, 933325, 3027437, 3060205, 3076589,
              3032558, 367104, 956928, 962048, 2958855, 866823, 4594189, 2595341, 5151245,
              498190, 501262, 2958862, 867854, 2297440])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0042 : CutBatch := (.leaf [
              5607008, 5836384, 5610080, 5839456, 4763232, 3747424, 5156448, 5850720, 3065440,
              5163616, 2953831, 2690670, 5839470, 2705006, 2967150, 5065326, 5130862, 3713647,
              6101616, 6105712, 4009584, 5171824, 1609159])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0043 : CutBatch := (.branch cutsR0X1T18Batch_part_0041
    cutsR0X1T18Batch_part_0042)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0044 : CutBatch := (.branch cutsR0X1T18Batch_part_0040
    cutsR0X1T18Batch_part_0043)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0045 : CutBatch := (.branch cutsR0X1T18Batch_part_0037
    cutsR0X1T18Batch_part_0044)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0046 : CutBatch := (.leaf [
              869831, 301581, 563726, 869902, 567823, 659054, 662126, 673390, 873070, 938606,
              2595440, 563824, 503408, 3752096, 3966115, 134368, 298208, 1347808, 1348000,
              1577376, 3679648, 1705379, 198053])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0047 : CutBatch := (.leaf [
              1574309, 4725157, 4764131, 1347072, 4829699, 668163, 832003, 2772483, 3984899,
              3985923, 825861, 100871, 297479, 330247, 298503, 331271, 2434567, 3807757,
              3810829, 528992, 1610336, 1643104, 574048])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0048 : CutBatch := (.branch cutsR0X1T18Batch_part_0046
    cutsR0X1T18Batch_part_0047)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0049 : CutBatch := (.leaf [
              606816, 3715683, 5878371, 5911139, 3786339, 2770531, 2772579, 531045, 5839461,
              606821, 529005, 531053, 672365, 967277, 2759280, 2765424, 2768496, 3679456,
              1574117, 959904, 533927, 632320, 370272])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0050 : CutBatch := (.leaf [
              566880, 599648, 632416, 960096, 634464, 640608, 641632, 970336, 496230, 5837414,
              502374, 5843558, 4800102, 5062246, 5065318, 299623, 2429543, 337511, 861799,
              299629, 301677, 665197, 960109])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0051 : CutBatch := (.branch cutsR0X1T18Batch_part_0049
    cutsR0X1T18Batch_part_0050)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0052 : CutBatch := (.branch cutsR0X1T18Batch_part_0048
    cutsR0X1T18Batch_part_0051)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0053 : CutBatch := (.leaf [
              337520, 403056, 501360, 632432, 665200, 3753120, 3703971, 3982499, 2934981,
              3782147, 3681376, 5647875, 2567683, 3714144, 3779680, 4833376, 3838402, 1744327,
              2905543, 4889035, 565412, 1889634, 1318244])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0054 : CutBatch := (.leaf [
              2923876, 1876324, 3954114, 1889730, 2941378, 2923972, 2923979, 3986891, 695652,
              565604, 723106, 2361893, 704928, 808384, 691776, 694852, 1706610, 775296,
              775616, 688580, 754116, 775620, 264782])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0055 : CutBatch := (.branch cutsR0X1T18Batch_part_0053
    cutsR0X1T18Batch_part_0054)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0056 : CutBatch := (.leaf [
              264814, 264818, 2761330, 753860, 3212642, 2917730, 821602, 821794, 821803,
              1312299, 3874914, 3874978, 2366627, 2825379, 2826403, 2367075, 1315368, 2367023,
              3772942, 631307, 631311, 3414575, 2363952])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0057 : CutBatch := (.leaf [
              2658830, 629227, 640527, 3546730, 2502253, 3513970, 2928237, 1445291, 3550636,
              5172452, 4730372, 524809, 2460932, 4555272, 393731, 404996, 732676, 733700,
              890180, 1414660, 363650, 363778, 756999, 167236])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0058 : CutBatch := (.branch cutsR0X1T18Batch_part_0056
    cutsR0X1T18Batch_part_0057)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0059 : CutBatch := (.branch cutsR0X1T18Batch_part_0055
    cutsR0X1T18Batch_part_0058)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0060 : CutBatch := (.branch cutsR0X1T18Batch_part_0052
    cutsR0X1T18Batch_part_0059)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0061 : CutBatch := (.branch cutsR0X1T18Batch_part_0045
    cutsR0X1T18Batch_part_0060)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T18Batch_part_0062 : CutBatch := (.branch cutsR0X1T18Batch_part_0030
    cutsR0X1T18Batch_part_0061)

noncomputable def cutsR0X1T18Batch : CutBatch := cutsR0X1T18Batch_part_0062
/-- Ordered certificate data `cutsR0X1T18` for the quad cut6r0x1c case. -/
noncomputable def cutsR0X1T18 : List Nat := cutsR0X1T18Batch.toList
/-- Balanced list of cuts `cutsR0X1T19Batch` for the quad cut6r0x1c case. -/
noncomputable def cutsR0X1T19Batch_part_0000 : CutBatch := (.leaf [
                2568418, 670018, 1510727, 3280263, 3277415, 2231916, 396514, 658754, 100834,
                2755106, 4051498, 3836462, 2984495, 2787778, 2787906, 598081])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0001 : CutBatch := (.leaf [
                4890689, 706625, 2596993, 598145, 605313, 598146, 4456801, 4461922, 824674,
                827746, 605569, 805250, 838018, 844162, 605572, 605665])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0002 : CutBatch := (.branch cutsR0X1T19Batch_part_0000
    cutsR0X1T19Batch_part_0001)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0003 : CutBatch := (.leaf [
                3849697, 707041, 707042, 805346, 605668, 605676, 802284, 805356, 2364481,
                4625473, 4887617, 3052609, 4628545, 5152833, 3580033, 3580034])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0004 : CutBatch := (.leaf [
                2364769, 3839329, 3052897, 4104545, 4117857, 3839330, 4986210, 4101474,
                4890978, 3940706, 4104546, 3954018, 4117858, 808427, 2626625, 4985921])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0005 : CutBatch := (.branch cutsR0X1T19Batch_part_0003
    cutsR0X1T19Batch_part_0004)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0006 : CutBatch := (.branch cutsR0X1T19Batch_part_0002
    cutsR0X1T19Batch_part_0005)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0007 : CutBatch := (.leaf [
                1581121, 2891841, 537665, 2896961, 2801729, 2900033, 966721, 6050881, 3072065,
                2629761, 2891905, 2924673, 537729, 2897025, 2929793, 2900097])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0008 : CutBatch := (.leaf [
                2932865, 2941057, 1581186, 537730, 3945602, 1851522, 6034785, 2921825,
                2892129, 2924897, 3954017, 2938209, 2941281, 3072353, 3073377, 3940708])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0009 : CutBatch := (.branch cutsR0X1T19Batch_part_0007
    cutsR0X1T19Batch_part_0008)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0010 : CutBatch := (.leaf [
                3674690, 3838178, 2789863, 1577186, 1582306, 1688007, 4460900, 2892257,
                2888164, 4461035, 2789867, 2789963, 2261057, 262209, 2621505, 4882497])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0011 : CutBatch := (.leaf [
                786497, 2627009, 3937729, 824769, 2900417, 836033, 844225, 1578434, 1840578,
                1851842, 844228, 824779, 923083, 943563, 3845346, 365858])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0012 : CutBatch := (.branch cutsR0X1T19Batch_part_0010
    cutsR0X1T19Batch_part_0011)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0013 : CutBatch := (.branch cutsR0X1T19Batch_part_0009
    cutsR0X1T19Batch_part_0012)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0014 : CutBatch := (.branch cutsR0X1T19Batch_part_0006
    cutsR0X1T19Batch_part_0013)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0015 : CutBatch := (.leaf [
                693538, 699687, 5407074, 2633282, 1748551, 4894281, 705089, 823883, 1846562,
                1856802, 366146, 693826, 792130, 798274, 808514, 798281])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0016 : CutBatch := (.leaf [
                808521, 1677673, 1677801, 1679849, 1756649, 2726379, 2766120, 436712, 1415657,
                432617, 437737, 2468328, 4561388, 1912358, 1912360, 1912364])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0017 : CutBatch := (.branch cutsR0X1T19Batch_part_0015
    cutsR0X1T19Batch_part_0016)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0018 : CutBatch := (.leaf [
                1519078, 1653222, 1915366, 1911272, 2363488, 2461792, 1417472, 1908992,
                368899, 893187, 2363712, 2953536, 4006208, 659779, 663875, 872774])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0019 : CutBatch := (.leaf [
                1909064, 666979, 671078, 665962, 266656, 594336, 598432, 5509546, 856608,
                1708579, 671270, 867878, 872998, 660010, 1905194, 873002])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0020 : CutBatch := (.branch cutsR0X1T19Batch_part_0018
    cutsR0X1T19Batch_part_0019)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0021 : CutBatch := (.branch cutsR0X1T19Batch_part_0017
    cutsR0X1T19Batch_part_0020)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0022 : CutBatch := (.leaf [
                671275, 134701, 1715459, 1314080, 1412384, 1417504, 961827, 963878, 1417512,
                4596032, 1810752, 1814848, 4010304, 1924416, 954691, 876870])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0023 : CutBatch := (.leaf [
                975174, 977222, 958793, 800134, 865670, 876934, 1486217, 1518985, 1521033,
                863712, 667107, 865766, 667112, 872936, 470505, 472553])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0024 : CutBatch := (.branch cutsR0X1T19Batch_part_0022
    cutsR0X1T19Batch_part_0023)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0025 : CutBatch := (.leaf [
                862698, 437740, 472556, 865772, 757280, 1904160, 876064, 1921576, 332330,
                1806890, 764458, 862762, 1924650, 666159, 862767, 873007])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0026 : CutBatch := (.leaf [
                1380672, 2494784, 1384768, 1452352, 1911104, 2556130, 3378570, 6131179,
                6131307, 1376875, 1379947, 2785739, 3768933, 3772005, 3768942, 1379951,
                1944175])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0027 : CutBatch := (.branch cutsR0X1T19Batch_part_0025
    cutsR0X1T19Batch_part_0026)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0028 : CutBatch := (.branch cutsR0X1T19Batch_part_0024
    cutsR0X1T19Batch_part_0027)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0029 : CutBatch := (.branch cutsR0X1T19Batch_part_0021
    cutsR0X1T19Batch_part_0028)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0030 : CutBatch := (.branch cutsR0X1T19Batch_part_0014
    cutsR0X1T19Batch_part_0029)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0031 : CutBatch := (.leaf [
                806976, 5964384, 5967456, 5978720, 3070560, 624229, 5898304, 786496, 3801248,
                6160544, 3804320, 6163616, 3035296, 3801250, 5341632, 5148096])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0032 : CutBatch := (.leaf [
                885186, 5341637, 5341678, 5571054, 2982382, 331246, 2985454, 895470, 721408,
                724480, 809472, 842240, 973312, 3072512, 786946, 5341710])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0033 : CutBatch := (.branch cutsR0X1T19Batch_part_0031
    cutsR0X1T19Batch_part_0032)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0034 : CutBatch := (.leaf [
                623118, 2428430, 626190, 5148174, 633358, 3058190, 970254, 5341711, 3539471,
                331279, 4591119, 5440096, 6160992, 5443168, 6164064, 4659808])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0035 : CutBatch := (.leaf [
                4921952, 5118560, 5151328, 1981024, 1989216, 5173856, 3016293, 328302,
                2982510, 331374, 2985582, 895598, 961134, 3075694, 4293232, 4522608])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0036 : CutBatch := (.branch cutsR0X1T19Batch_part_0034
    cutsR0X1T19Batch_part_0035)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0037 : CutBatch := (.branch cutsR0X1T19Batch_part_0033
    cutsR0X1T19Batch_part_0036)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0038 : CutBatch := (.leaf [
                2490992, 721520, 5145200, 724592, 404080, 731760, 733808, 3060336, 973424,
                786786, 4063717, 4066789, 4063719, 4066791, 979431, 979559])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0039 : CutBatch := (.leaf [
                2785899, 3837547, 3834478, 972398, 3015279, 3018351, 3042927, 3076719,
                3816002, 3801442, 4099431, 3036619, 3069387, 4063723, 4066795, 3050987])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0040 : CutBatch := (.branch cutsR0X1T19Batch_part_0038
    cutsR0X1T19Batch_part_0039)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0041 : CutBatch := (.leaf [
                4125163, 4063726, 4125166, 950891, 953963, 979563, 5440111, 5443183, 4594287,
                5085807, 5118575, 5151343, 4292966, 3801446, 1933670, 3804518])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0042 : CutBatch := (.leaf [
                5082470, 3002726, 4293094, 5079526, 5082598, 1933803, 5172715, 4359299,
                4523139, 1803395, 6001795, 6006915, 2872481, 529921, 693761, 1753601, 5608964])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0043 : CutBatch := (.branch cutsR0X1T19Batch_part_0041
    cutsR0X1T19Batch_part_0042)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0044 : CutBatch := (.branch cutsR0X1T19Batch_part_0040
    cutsR0X1T19Batch_part_0043)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0045 : CutBatch := (.branch cutsR0X1T19Batch_part_0037
    cutsR0X1T19Batch_part_0044)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0046 : CutBatch := (.leaf [
                1889797, 2634337, 3883618, 5604964, 5614180, 3681904, 6148580, 807968,
                4935744, 809024, 98720, 3604896, 3801504, 3932576, 4096416, 462240])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0047 : CutBatch := (.leaf [
                658848, 789920, 953760, 3815840, 3946912, 965024, 5001632, 3068320, 3072416,
                799137, 807330, 3002786, 909730, 799201, 807394, 3002850])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0048 : CutBatch := (.branch cutsR0X1T19Batch_part_0046
    cutsR0X1T19Batch_part_0047)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0049 : CutBatch := (.leaf [
                909794, 98797, 393709, 2753005, 2884077, 885229, 396781, 658925, 789997,
                888301, 668141, 799213, 897517, 6050285, 909805, 635489])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0050 : CutBatch := (.leaf [
                98925, 328301, 393837, 2556525, 885357, 3048045, 331373, 396909, 462445,
                888429, 953965, 404077, 469613, 895597, 961133, 471661])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0051 : CutBatch := (.branch cutsR0X1T19Batch_part_0049
    cutsR0X1T19Batch_part_0050)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0052 : CutBatch := (.branch cutsR0X1T19Batch_part_0048
    cutsR0X1T19Batch_part_0051)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0053 : CutBatch := (.leaf [
                897645, 963181, 899693, 965229, 978541, 2851439, 757359, 766575, 5103215,
                3052673, 2022529, 2762882, 6137986, 3002498, 6130850, 658850])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0054 : CutBatch := (.leaf [
                888226, 978340, 888229, 1823204, 1957348, 2851301, 5103077, 2425443, 6129252,
                6138468, 5090916, 370818, 666754, 896130, 371202, 5614084])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0055 : CutBatch := (.branch cutsR0X1T19Batch_part_0053
    cutsR0X1T19Batch_part_0054)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0056 : CutBatch := (.leaf [
                688645, 691717, 733793, 5441124, 4528740, 2988644, 524912, 3680880, 327744,
                2762816, 1779776, 333952, 465024, 661632, 956544, 469120])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0057 : CutBatch := (.leaf [
                2762880, 960640, 669824, 964736, 970880, 721056, 724128, 721058, 6127778,
                907426, 3801506, 670116, 965028, 1376768, 5574144, 4991488, 1878528])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0058 : CutBatch := (.branch cutsR0X1T19Batch_part_0056
    cutsR0X1T19Batch_part_0057)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0059 : CutBatch := (.branch cutsR0X1T19Batch_part_0055
    cutsR0X1T19Batch_part_0058)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0060 : CutBatch := (.branch cutsR0X1T19Batch_part_0052
    cutsR0X1T19Batch_part_0059)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0061 : CutBatch := (.branch cutsR0X1T19Batch_part_0045
    cutsR0X1T19Batch_part_0060)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0062 : CutBatch := (.branch cutsR0X1T19Batch_part_0030
    cutsR0X1T19Batch_part_0061)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0063 : CutBatch := (.leaf [
                961024, 360962, 961028, 2884109, 950797, 975373, 1376864, 5574240, 334432,
                469600, 1780320, 961120, 460388, 3049060, 465508, 957028])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0064 : CutBatch := (.leaf [
                469604, 899684, 965220, 5172836, 721509, 2851429, 724581, 776805, 907877,
                5907520, 296034, 328802, 820322, 336994, 828514, 829538])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0065 : CutBatch := (.branch cutsR0X1T19Batch_part_0063
    cutsR0X1T19Batch_part_0064)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0066 : CutBatch := (.leaf [
                938112, 328834, 4850818, 938148, 819426, 201956, 1343904, 4063648, 5907872,
                3941792, 927136, 1986976, 4088224, 1343906, 938404, 2752933])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0067 : CutBatch := (.leaf [
                4063653, 3035557, 5571042, 1714658, 403939, 4860388, 2752997, 819714, 828930,
                829954, 2397699, 337411, 829955, 1212935, 2916871, 1344013])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0068 : CutBatch := (.branch cutsR0X1T19Batch_part_0066
    cutsR0X1T19Batch_part_0067)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0069 : CutBatch := (.branch cutsR0X1T19Batch_part_0065
    cutsR0X1T19Batch_part_0068)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0070 : CutBatch := (.leaf [
                2893325, 2130530, 329314, 722530, 165475, 394851, 3479139, 5641827, 5646947,
                165476, 202340, 3479140, 1213031, 1213040, 1382000, 4968612])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0071 : CutBatch := (.leaf [
                822501, 4531296, 3806372, 3904676, 5646531, 5025987, 4523204, 4527332,
                4528358, 3971302, 825862, 202247, 825863, 3479143, 5969511, 2824807])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0072 : CutBatch := (.branch cutsR0X1T19Batch_part_0070
    cutsR0X1T19Batch_part_0071)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0073 : CutBatch := (.leaf [
                5974631, 202352, 3982563, 3715555, 3713511, 2663939, 2753029, 562695, 2934279,
                673295, 4764259, 4589158, 755302, 766566, 5964391, 2821735])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0074 : CutBatch := (.leaf [
                3884647, 2667119, 2294384, 4751984, 5803632, 5806704, 2827329, 2593889,
                5543425, 2594305, 2598401, 759361, 5408324, 5572164, 4527684, 730530, 741794])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0075 : CutBatch := (.branch cutsR0X1T19Batch_part_0073
    cutsR0X1T19Batch_part_0074)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0076 : CutBatch := (.branch cutsR0X1T19Batch_part_0072
    cutsR0X1T19Batch_part_0075)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0077 : CutBatch := (.branch cutsR0X1T19Batch_part_0069
    cutsR0X1T19Batch_part_0076)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0078 : CutBatch := (.leaf [
                300551, 2926089, 730690, 300615, 1381959, 337479, 763465, 730701, 300624,
                167538, 331378, 724594, 1382002, 1775218, 730338, 828935])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0079 : CutBatch := (.leaf [
                3024325, 4598242, 4849858, 5082309, 5115333, 5341638, 4091365, 884966, 884999,
                6193415, 978183, 885223, 978407, 885224, 950760, 978408])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0080 : CutBatch := (.branch cutsR0X1T19Batch_part_0078
    cutsR0X1T19Batch_part_0079)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0081 : CutBatch := (.leaf [
                4030917, 4033989, 945605, 5341639, 560583, 5148103, 945646, 3075566, 2500194,
                3444334, 894574, 902766, 945774, 197024, 200096, 298400])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0082 : CutBatch := (.leaf [
                920992, 301472, 792992, 924064, 98725, 658853, 920997, 98727, 295360, 298432,
                5115328, 927168, 959936, 1385922, 98765, 295373])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0083 : CutBatch := (.branch cutsR0X1T19Batch_part_0081
    cutsR0X1T19Batch_part_0082)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0084 : CutBatch := (.branch cutsR0X1T19Batch_part_0080
    cutsR0X1T19Batch_part_0083)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0085 : CutBatch := (.leaf [
                917965, 298445, 921037, 927181, 393710, 403950, 3342848, 2005504, 960000,
                3073543, 98829, 197133, 200205, 298509, 790029, 301581])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0086 : CutBatch := (.leaf [
                793101, 1344014, 393742, 1347086, 396814, 1385998, 402958, 2008590, 403982,
                963086, 819815, 822887, 976487, 197229, 918125, 200301])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0087 : CutBatch := (.branch cutsR0X1T19Batch_part_0085
    cutsR0X1T19Batch_part_0086)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0088 : CutBatch := (.leaf [
                921197, 924269, 393838, 396910, 404078, 928366, 930414, 963182, 819824,
                822896, 334448, 1448560, 825968, 2005616, 830064, 832112])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0089 : CutBatch := (.leaf [
                976496, 394338, 402530, 32930, 967907, 976099, 960003, 968195, 976387,
                2009607, 2016775, 2664975, 98560, 99589, 820419, 2524419, 655682])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0090 : CutBatch := (.branch cutsR0X1T19Batch_part_0088
    cutsR0X1T19Batch_part_0089)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0091 : CutBatch := (.branch cutsR0X1T19Batch_part_0087
    cutsR0X1T19Batch_part_0090)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0092 : CutBatch := (.branch cutsR0X1T19Batch_part_0084
    cutsR0X1T19Batch_part_0091)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0093 : CutBatch := (.branch cutsR0X1T19Batch_part_0077
    cutsR0X1T19Batch_part_0092)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0094 : CutBatch := (.leaf [
                5341414, 5082438, 5905962, 1941039, 3841617, 3768550, 3771622, 1147206,
                328006, 4817222, 5079366, 331078, 4820294, 633158, 895302, 2720071])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0095 : CutBatch := (.leaf [
                2723143, 331110, 895334, 4041066, 1822151, 658794, 5099882, 1738882, 690722,
                709154, 690724, 3841615, 5869796, 632036, 4902468, 4292805])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0096 : CutBatch := (.branch cutsR0X1T19Batch_part_0094
    cutsR0X1T19Batch_part_0095)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0097 : CutBatch := (.leaf [
                3068258, 2720199, 2793035, 6193605, 957899, 2760235, 695851, 709163, 4051499,
                3003947, 3032517, 5103974, 3069419, 1351146, 564783, 706095])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0098 : CutBatch := (.leaf [
                5873066, 662954, 892330, 675242, 904618, 1954218, 2333165, 2791917, 2792941,
                630349, 2793037, 708173, 786758, 806214, 807274, 632263])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0099 : CutBatch := (.branch cutsR0X1T19Batch_part_0097
    cutsR0X1T19Batch_part_0098)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0100 : CutBatch := (.branch cutsR0X1T19Batch_part_0096
    cutsR0X1T19Batch_part_0099)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0101 : CutBatch := (.leaf [
                2392522, 959982, 5104166, 2905643, 3840559, 1678656, 1678752, 1940896,
                6147488, 1757611, 233920, 627136, 1678784, 1351114, 2006510, 234048])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0102 : CutBatch := (.leaf [
                627264, 630336, 3375690, 623178, 3277390, 3375694, 623182, 3379790, 627278,
                5542018, 65993, 630212, 233956, 234052, 1280590, 4000334])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0103 : CutBatch := (.branch cutsR0X1T19Batch_part_0101
    cutsR0X1T19Batch_part_0102)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0104 : CutBatch := (.leaf [
                3379791, 66057, 721417, 723465, 3211790, 742985, 4019791, 4017742, 5806569,
                5808617, 4900329, 302400, 859456, 5875008, 4007232, 2968896])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0105 : CutBatch := (.leaf [
                4007239, 302496, 632224, 894368, 302506, 5875114, 859584, 2969024, 131530,
                852426, 233930, 4002250, 859594, 235981, 629197, 663008, 859616])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0106 : CutBatch := (.branch cutsR0X1T19Batch_part_0104
    cutsR0X1T19Batch_part_0105)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0107 : CutBatch := (.branch cutsR0X1T19Batch_part_0103
    cutsR0X1T19Batch_part_0106)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0108 : CutBatch := (.branch cutsR0X1T19Batch_part_0100
    cutsR0X1T19Batch_part_0107)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0109 : CutBatch := (.leaf [
                2970080, 233962, 859626, 201198, 233966, 1905134, 236014, 858606, 131658,
                234058, 865767, 3853803, 432622, 629230, 636398, 627279])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0110 : CutBatch := (.leaf [
                872015, 468546, 463430, 299598, 954958, 4105806, 393511, 2895142, 5603782,
                4828614, 5603785, 360774, 634182, 360777, 5877158, 896422])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0111 : CutBatch := (.branch cutsR0X1T19Batch_part_0109
    cutsR0X1T19Batch_part_0110)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0112 : CutBatch := (.leaf [
                904614, 5877162, 360906, 634314, 301546, 889421, 799011, 399843, 3616294,
                3616297, 3508777, 3607081, 3787238, 3747366, 1650221, 1748525])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0113 : CutBatch := (.leaf [
                1755693, 1650223, 5052908, 1919526, 1912367, 1919535, 303527, 4042152, 369065,
                2396586, 5837226, 5869994, 370090, 5842346, 2698666, 4835754])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0114 : CutBatch := (.branch cutsR0X1T19Batch_part_0112
    cutsR0X1T19Batch_part_0113)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0115 : CutBatch := (.branch cutsR0X1T19Batch_part_0111
    cutsR0X1T19Batch_part_0114)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0116 : CutBatch := (.leaf [
                860615, 369097, 365002, 863690, 266701, 369101, 631245, 860647, 3772906,
                3787242, 5509613, 3772909, 4792813, 4825581, 3787245, 266734])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0117 : CutBatch := (.leaf [
                627182, 268782, 631278, 860654, 871918, 1647936, 1919296, 596448, 5052896,
                1919456, 465387, 299498, 1413610, 370154, 632298, 861674])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0118 : CutBatch := (.branch cutsR0X1T19Batch_part_0116
    cutsR0X1T19Batch_part_0117)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0119 : CutBatch := (.leaf [
                367083, 4563437, 1682925, 1315405, 266831, 1413448, 370026, 632170, 1413544,
                1682859, 1756587, 634214, 637286, 5511651, 4563427, 5057930])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0120 : CutBatch := (.leaf [
                2466218, 1879528, 1417706, 1909226, 1513964, 1879656, 1417834, 1909354,
                1912426, 1912428, 1417837, 1417839, 1876591, 1909359, 1879663, 1912431,
                  878191])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0121 : CutBatch := (.branch cutsR0X1T19Batch_part_0119
    cutsR0X1T19Batch_part_0120)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0122 : CutBatch := (.branch cutsR0X1T19Batch_part_0118
    cutsR0X1T19Batch_part_0121)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0123 : CutBatch := (.branch cutsR0X1T19Batch_part_0115
    cutsR0X1T19Batch_part_0122)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0124 : CutBatch := (.branch cutsR0X1T19Batch_part_0108
    cutsR0X1T19Batch_part_0123)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0125 : CutBatch := (.branch cutsR0X1T19Batch_part_0093
    cutsR0X1T19Batch_part_0124)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T19Batch_part_0126 : CutBatch := (.branch cutsR0X1T19Batch_part_0062
    cutsR0X1T19Batch_part_0125)

noncomputable def cutsR0X1T19Batch : CutBatch := cutsR0X1T19Batch_part_0126
/-- Ordered certificate data `cutsR0X1T19` for the quad cut6r0x1c case. -/
noncomputable def cutsR0X1T19 : List Nat := cutsR0X1T19Batch.toList
/-- Balanced list of cuts `cutsR0X1T20Batch` for the quad cut6r0x1c case. -/
noncomputable def cutsR0X1T20Batch_part_0000 : CutBatch := (.leaf [
                3980649, 1415721, 498217, 503337, 500267, 2365995, 5610065, 1841636, 1841643,
                1841743, 1677860, 1688100, 1855012, 1843755, 3446945, 3482785])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0001 : CutBatch := (.leaf [
                825601, 832772, 828737, 829761, 844100, 2434373, 2893125, 3942725, 827720,
                334177, 731489, 1382757, 1845605, 1845610, 1877473, 800228])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0002 : CutBatch := (.branch cutsR0X1T20Batch_part_0000
    cutsR0X1T20Batch_part_0001)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0003 : CutBatch := (.leaf [
                832996, 844260, 796133, 833000, 1844714, 828906, 844266, 337509, 534117,
                535141, 5580394, 296559, 1352005, 1384773, 1614149, 1843525])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0004 : CutBatch := (.leaf [
                2663749, 4761925, 3949893, 923937, 933156, 1246501, 1377573, 1382693, 927041,
                876868, 942404, 944452, 1747269, 1754437, 1856837, 928073])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0005 : CutBatch := (.branch cutsR0X1T20Batch_part_0003
    cutsR0X1T20Batch_part_0004)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0006 : CutBatch := (.branch cutsR0X1T20Batch_part_0002
    cutsR0X1T20Batch_part_0005)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0007 : CutBatch := (.leaf [
                1874273, 1382761, 689637, 1836517, 808421, 303594, 696810, 795114, 1746410,
                1857002, 1892843, 825889, 802340, 793125, 629289, 638505])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0008 : CutBatch := (.leaf [
                795178, 825899, 844331, 795183, 827951, 844335, 802372, 867908, 877124,
                1546825, 1677897, 1687113, 498257, 638545, 802385, 3785954])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0009 : CutBatch := (.branch cutsR0X1T20Batch_part_0007
    cutsR0X1T20Batch_part_0008)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0010 : CutBatch := (.leaf [
                1672514, 838983, 3443106, 3442242, 3442253, 558306, 820551, 2916839, 3987946,
                2851343, 33319, 2818607, 2851335, 2851207, 2533571, 534723])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0011 : CutBatch := (.leaf [
                537795, 534755, 4958435, 770275, 534758, 4524291, 4529415, 662791, 665863,
                538147, 3913251, 770595, 538150, 770599, 868903, 538179])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0012 : CutBatch := (.branch cutsR0X1T20Batch_part_0010
    cutsR0X1T20Batch_part_0011)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0013 : CutBatch := (.branch cutsR0X1T20Batch_part_0009
    cutsR0X1T20Batch_part_0012)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0014 : CutBatch := (.branch cutsR0X1T20Batch_part_0006
    cutsR0X1T20Batch_part_0013)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0015 : CutBatch := (.leaf [
                538182, 672327, 868935, 873031, 538193, 865873, 868945, 3647683, 2432227,
                4693219, 4955363, 3022051, 4696291, 5122275, 2599142, 2432259])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0016 : CutBatch := (.leaf [
                3906819, 3022083, 4073731, 4087043, 3906823, 5053703, 4070663, 4958471,
                4008199, 4073735, 4021511, 4087047, 876072, 2697411, 2762947, 2959555])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0017 : CutBatch := (.branch cutsR0X1T20Batch_part_0015
    cutsR0X1T20Batch_part_0016)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0018 : CutBatch := (.leaf [
                605379, 2768067, 2964675, 2771139, 2967747, 2969795, 2694371, 5053667,
                1648867, 2959587, 605411, 2964707, 2869475, 2967779, 936163, 6118627])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0019 : CutBatch := (.leaf [
                3041507, 1648870, 605414, 2964710, 1919206, 2759939, 6102275, 2763011,
                2959619, 2871555, 2969859, 3035395, 4021507, 3041539, 4008198, 3745159])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0020 : CutBatch := (.branch cutsR0X1T20Batch_part_0018
    cutsR0X1T20Batch_part_0019)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0021 : CutBatch := (.branch cutsR0X1T20Batch_part_0017
    cutsR0X1T20Batch_part_0020)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0022 : CutBatch := (.leaf [
                1642722, 1647842, 1653250, 2860258, 2860578, 4531462, 2860424, 2959907,
                2958886, 4531752, 2860584, 2328803, 329955, 2689251, 4950243, 854243])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0023 : CutBatch := (.leaf [
                2694659, 663043, 4005379, 674307, 2968067, 872963, 872966, 1646087, 1908231,
                1919495, 663048, 957960, 971272, 1518888, 2567720, 1518121])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0024 : CutBatch := (.branch cutsR0X1T20Batch_part_0022
    cutsR0X1T20Batch_part_0023)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0025 : CutBatch := (.leaf [
                1519145, 1817129, 2857186, 5474567, 760098, 235815, 761127, 1808770, 2693511,
                4954505, 772483, 664968, 1906983, 1924391, 235911, 858503])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0026 : CutBatch := (.leaf [
                761223, 859527, 875911, 858505, 875913, 3774948, 3342825, 3768809, 3774953,
                3676644, 1851876, 1579567, 1841711, 1851951, 4992593, 1579631, 3684900])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0027 : CutBatch := (.branch cutsR0X1T20Batch_part_0025
    cutsR0X1T20Batch_part_0026)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0028 : CutBatch := (.branch cutsR0X1T20Batch_part_0024
    cutsR0X1T20Batch_part_0027)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0029 : CutBatch := (.branch cutsR0X1T20Batch_part_0021
    cutsR0X1T20Batch_part_0028)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0030 : CutBatch := (.branch cutsR0X1T20Batch_part_0014
    cutsR0X1T20Batch_part_0029)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0031 : CutBatch := (.leaf [
                1809007, 1819247, 869665, 568865, 198980, 4655428, 465220, 198985, 5442052,
                4659716, 5442057, 199178, 465418, 365098, 5708388, 727652])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0032 : CutBatch := (.leaf [
                735844, 5708394, 730732, 2955556, 559394, 922160, 632196, 627079, 3052032,
                299532, 3019276, 927244, 1382826, 1841578, 1845674, 1710507])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0033 : CutBatch := (.branch cutsR0X1T20Batch_part_0031
    cutsR0X1T20Batch_part_0032)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0034 : CutBatch := (.leaf [
                1382954, 1845802, 1710635, 1382957, 1710637, 1841709, 1714733, 1845805,
                807469, 4987466, 1841741, 1683025, 2431594, 1383021, 5577329, 465156])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0035 : CutBatch := (.leaf [
                637188, 5577249, 4565537, 4729457, 367144, 201258, 299562, 463402, 791082,
                1350186, 3614250, 337452, 5711466, 3873387, 1386092, 1514097])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0036 : CutBatch := (.branch cutsR0X1T20Batch_part_0034
    cutsR0X1T20Batch_part_0035)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0037 : CutBatch := (.branch cutsR0X1T20Batch_part_0033
    cutsR0X1T20Batch_part_0036)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0038 : CutBatch := (.leaf [
                5580401, 2565745, 4663921, 2636401, 201032, 463176, 1349994, 1514088, 1817192,
                1350251, 1577285, 3936581, 1851717, 536101, 4992549, 1851941])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0039 : CutBatch := (.leaf [
                634408, 3684906, 3936578, 797186, 334345, 301578, 793098, 3941898, 797218,
                337456, 370224, 468528, 1844784, 371248, 469552, 797232])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0040 : CutBatch := (.branch cutsR0X1T20Batch_part_0038
    cutsR0X1T20Batch_part_0039)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0041 : CutBatch := (.leaf [
                470576, 798256, 801328, 332386, 334441, 201322, 2396778, 5706346, 5771882,
                2628202, 5777002, 4733546, 334448, 337520, 469616, 168261])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0042 : CutBatch := (.leaf [
                5706053, 1512773, 791877, 2898245, 3312010, 297354, 300426, 1512965, 792069,
                2898437, 297482, 789002, 300554, 792074, 2263564, 2394636, 2397708])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0043 : CutBatch := (.branch cutsR0X1T20Batch_part_0041
    cutsR0X1T20Batch_part_0042)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0044 : CutBatch := (.branch cutsR0X1T20Batch_part_0040
    cutsR0X1T20Batch_part_0043)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0045 : CutBatch := (.branch cutsR0X1T20Batch_part_0037
    cutsR0X1T20Batch_part_0044)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0046 : CutBatch := (.leaf [
                792101, 824869, 2941477, 300586, 792106, 2397740, 300592, 366128, 168549,
                463461, 725605, 1513061, 1775205, 5978725, 168554, 5707370])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0047 : CutBatch := (.leaf [
                366192, 470640, 3511921, 3905137, 3911281, 802338, 3914280, 468524, 801324,
                503344, 506416, 5646889, 5647913, 4960809, 2898444, 2856492])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0048 : CutBatch := (.branch cutsR0X1T20Batch_part_0046
    cutsR0X1T20Batch_part_0047)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0049 : CutBatch := (.leaf [
                2907692, 908681, 463042, 5711042, 300422, 464390, 1212940, 2884108, 300582,
                65993, 885193, 887241, 66057, 2163214, 4493542, 2939140])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0050 : CutBatch := (.leaf [
                3040519, 3060224, 2558082, 6117636, 2558466, 3038760, 2558274, 4917572,
                2856328, 759272, 2921960, 2873832, 3987944, 843240, 2856428, 6162944])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0051 : CutBatch := (.branch cutsR0X1T20Batch_part_0049
    cutsR0X1T20Batch_part_0050)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0052 : CutBatch := (.branch cutsR0X1T20Batch_part_0048
    cutsR0X1T20Batch_part_0051)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0053 : CutBatch := (.leaf [
                923144, 4260992, 4260994, 2557058, 4916484, 4261412, 4916772, 4917796,
                5965352, 3016232, 5134888, 854340, 866628, 877896, 6117860, 2973160])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0054 : CutBatch := (.leaf [
                463362, 2230794, 2862639, 300421, 464261, 468357, 461194, 300549, 468485,
                1217034, 461324, 468492, 1971760, 1891944, 464492, 726634])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0055 : CutBatch := (.branch cutsR0X1T20Batch_part_0053
    cutsR0X1T20Batch_part_0054)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0056 : CutBatch := (.leaf [
                824938, 735850, 834154, 1890922, 2856556, 768620, 6067690, 1217066, 398895,
                766511, 4962694, 1802470, 754150, 754151, 843239, 263428])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0057 : CutBatch := (.leaf [
                729348, 2557250, 1115460, 263492, 4654404, 4916548, 264516, 467268, 729412,
                2826568, 1751554, 820552, 6084936, 1775151, 821575, 658561, 2592097])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0058 : CutBatch := (.branch cutsR0X1T20Batch_part_0056
    cutsR0X1T20Batch_part_0057)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0059 : CutBatch := (.branch cutsR0X1T20Batch_part_0055
    cutsR0X1T20Batch_part_0058)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0060 : CutBatch := (.branch cutsR0X1T20Batch_part_0052
    cutsR0X1T20Batch_part_0059)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0061 : CutBatch := (.branch cutsR0X1T20Batch_part_0045
    cutsR0X1T20Batch_part_0060)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0062 : CutBatch := (.branch cutsR0X1T20Batch_part_0030
    cutsR0X1T20Batch_part_0061)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0063 : CutBatch := (.leaf [
                66917, 4760103, 723074, 723298, 6162786, 940386, 723490, 940578, 5507623,
                723499, 920107, 940587, 4916352, 5015780, 5146112, 4261380])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0064 : CutBatch := (.leaf [
                4119072, 4098608, 4125232, 99680, 3813441, 929857, 938049, 100576, 134369,
                560353, 561377, 2494913, 922049, 930241, 938433, 2755010])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0065 : CutBatch := (.branch cutsR0X1T20Batch_part_0063
    cutsR0X1T20Batch_part_0064)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0066 : CutBatch := (.leaf [
                1974722, 2765250, 1978818, 3035586, 3508677, 3715617, 3547682, 3547694,
                2658727, 4261376, 3868160, 3869184, 973312, 4261378, 394754, 5113346])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0067 : CutBatch := (.leaf [
                2229773, 3868173, 3869197, 725517, 733709, 4086285, 973325, 4098592, 4098605,
                4119085, 4125229, 2820656, 3037744, 973360, 6194336, 6195360])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0068 : CutBatch := (.branch cutsR0X1T20Batch_part_0066
    cutsR0X1T20Batch_part_0067)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0069 : CutBatch := (.branch cutsR0X1T20Batch_part_0065
    cutsR0X1T20Batch_part_0068)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0070 : CutBatch := (.leaf [
                2918624, 3050912, 656802, 657826, 938402, 5604773, 6194597, 5605797, 6195621,
                5123493, 5156261, 6222245, 922053, 1977797, 3041733, 5309901])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0071 : CutBatch := (.leaf [
                656845, 4458957, 3508685, 3705293, 657869, 5114317, 369101, 565709, 664013,
                1617357, 667085, 1977805, 673229, 4081101, 938445, 4261381])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0072 : CutBatch := (.branch cutsR0X1T20Batch_part_0070
    cutsR0X1T20Batch_part_0071)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0073 : CutBatch := (.leaf [
                132613, 5113349, 5146117, 133637, 922117, 954885, 1315335, 263693, 558605,
                264717, 559629, 565773, 926221, 958989, 935437, 968205])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0074 : CutBatch := (.leaf [
                4261390, 1181198, 3409422, 558606, 5113358, 1182222, 559630, 1315342, 561678,
                1970702, 565774, 4071950, 935438, 2656814, 5507632, 559664, 565808])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0075 : CutBatch := (.branch cutsR0X1T20Batch_part_0073
    cutsR0X1T20Batch_part_0074)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0076 : CutBatch := (.branch cutsR0X1T20Batch_part_0072
    cutsR0X1T20Batch_part_0075)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0077 : CutBatch := (.branch cutsR0X1T20Batch_part_0069
    cutsR0X1T20Batch_part_0076)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0078 : CutBatch := (.leaf [
                67168, 820832, 951904, 2919008, 4098656, 3073632, 67170, 67173, 132709,
                362085, 853605, 951909, 1182309, 363109, 4000357, 4098661])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0079 : CutBatch := (.leaf [
                365157, 4002405, 954981, 863845, 962149, 4123237, 1182311, 3967591, 67181,
                362093, 951917, 363117, 952941, 962157, 67182, 132718])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0080 : CutBatch := (.branch cutsR0X1T20Batch_part_0078
    cutsR0X1T20Batch_part_0079)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0081 : CutBatch := (.leaf [
                362094, 853614, 1182318, 363118, 4000366, 365166, 4002414, 863854, 67184,
                132720, 951920, 133744, 952944, 954992, 4867201, 2787744])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0082 : CutBatch := (.leaf [
                4764065, 2983330, 6130082, 4043170, 4754852, 691620, 705956, 2197927, 2918848,
                1280450, 400834, 5637581, 4590029, 5647821, 3715629, 832046])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0083 : CutBatch := (.branch cutsR0X1T20Batch_part_0081
    cutsR0X1T20Batch_part_0082)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0084 : CutBatch := (.branch cutsR0X1T20Batch_part_0080
    cutsR0X1T20Batch_part_0083)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0085 : CutBatch := (.leaf [
                5808257, 5611650, 2763906, 4460705, 2792640, 2923712, 6083776, 4463810,
                4459716, 2924741, 6066405, 5016806, 3415457, 5807521, 5808545, 3415458])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0086 : CutBatch := (.leaf [
                6135202, 6136226, 2993570, 5506469, 3415462, 2331073, 368066, 667074, 667076,
                368077, 6066789, 2917536, 2918560, 3073184, 976064, 4426945])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0087 : CutBatch := (.branch cutsR0X1T20Batch_part_0085
    cutsR0X1T20Batch_part_0086)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0088 : CutBatch := (.leaf [
                4459713, 367810, 976069, 265441, 658657, 266465, 659681, 663777, 657634,
                6064357, 265446, 3973350, 232865, 560545, 1280418, 232870])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0089 : CutBatch := (.leaf [
                5606822, 368038, 5611942, 265639, 888231, 266689, 664001, 657863, 659911,
                664007, 1280461, 1318349, 2918944, 565793, 5022246, 1876519, 3967589])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0090 : CutBatch := (.branch cutsR0X1T20Batch_part_0088
    cutsR0X1T20Batch_part_0089)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0091 : CutBatch := (.branch cutsR0X1T20Batch_part_0087
    cutsR0X1T20Batch_part_0090)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0092 : CutBatch := (.branch cutsR0X1T20Batch_part_0084
    cutsR0X1T20Batch_part_0091)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0093 : CutBatch := (.branch cutsR0X1T20Batch_part_0077
    cutsR0X1T20Batch_part_0092)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0094 : CutBatch := (.leaf [
                5072485, 2025061, 976486, 3967601, 656448, 889058, 233922, 659906, 233858,
                266626, 1318274, 5475718, 5508486, 4464006, 889223, 692617])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0095 : CutBatch := (.leaf [
                230828, 263596, 886188, 1318316, 1940908, 2757065, 233932, 889447, 910951,
                889452, 3578977, 2986211, 4428227, 2527683, 2530755, 5036582])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0096 : CutBatch := (.branch cutsR0X1T20Batch_part_0094
    cutsR0X1T20Batch_part_0095)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0097 : CutBatch := (.leaf [
                695683, 4261124, 3966212, 1771780, 3967236, 2853384, 3038728, 3071496,
                1772072, 4064514, 3967239, 918952, 919976, 979368, 4097568, 4097576])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0098 : CutBatch := (.leaf [
                4098600, 4125224, 5604909, 4097581, 5605933, 4763181, 4927021, 5123629,
                5156397, 3770594, 3984775, 3605920, 3606944, 2558477, 854279, 979362])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0099 : CutBatch := (.branch cutsR0X1T20Batch_part_0097
    cutsR0X1T20Batch_part_0098)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0100 : CutBatch := (.branch cutsR0X1T20Batch_part_0096
    cutsR0X1T20Batch_part_0099)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0101 : CutBatch := (.leaf [
                3900840, 2853288, 2853389, 941581, 4097570, 4098594, 979490, 854245, 877797,
                6129061, 6130085, 4828581, 5090725, 6147493, 2018725, 3042725])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0102 : CutBatch := (.leaf [
                2026917, 886213, 887237, 905669, 911813, 945605, 854471, 886221, 887245,
                893389, 902605, 945613, 723463, 729613, 460302, 461326])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0103 : CutBatch := (.branch cutsR0X1T20Batch_part_0101
    cutsR0X1T20Batch_part_0102)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0104 : CutBatch := (.leaf [
                467470, 932366, 1312301, 1778221, 4261422, 263726, 4752942, 4261424, 263728,
                2819632, 729648, 462240, 5965224, 3311178, 1312168, 1313192])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0105 : CutBatch := (.leaf [
                885920, 886944, 368837, 630981, 925893, 634053, 830661, 928965, 838853,
                937157, 943301, 5966048, 887008, 907488, 264421, 2924773, 1941733])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0106 : CutBatch := (.branch cutsR0X1T20Batch_part_0104
    cutsR0X1T20Batch_part_0105)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0107 : CutBatch := (.branch cutsR0X1T20Batch_part_0103
    cutsR0X1T20Batch_part_0106)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0108 : CutBatch := (.branch cutsR0X1T20Batch_part_0100
    cutsR0X1T20Batch_part_0107)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0109 : CutBatch := (.leaf [
                5104869, 5972198, 3987686, 886176, 887200, 906656, 907680, 1313189, 369061,
                631205, 1941925, 926117, 626086, 5967270, 3018150, 631206])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0110 : CutBatch := (.leaf [
                5972390, 634278, 2829734, 929190, 740774, 937382, 5134758, 5506501, 1313221,
                1712581, 5054917, 926149, 926150, 199111, 268743, 2939431])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0111 : CutBatch := (.branch cutsR0X1T20Batch_part_0109
    cutsR0X1T20Batch_part_0110)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0112 : CutBatch := (.leaf [
                3770981, 4065893, 3984997, 4017765, 937573, 3040869, 3041893, 839270, 937574,
                3770989, 4065901, 937581, 920174, 944750, 2872416, 268518])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0113 : CutBatch := (.leaf [
                727270, 825574, 902563, 755136, 756160, 1823168, 761283, 4430278, 4463046,
                592333, 2695629, 875683, 911589, 571811, 869923, 875047])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0114 : CutBatch := (.branch cutsR0X1T20Batch_part_0112
    cutsR0X1T20Batch_part_0113)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0115 : CutBatch := (.branch cutsR0X1T20Batch_part_0111
    cutsR0X1T20Batch_part_0114)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0116 : CutBatch := (.leaf [
                878119, 689709, 3836461, 706093, 4937261, 869987, 624229, 820837, 919141,
                2939495, 875111, 878183, 263789, 558701, 624237, 722541])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0117 : CutBatch := (.leaf [
                919149, 264813, 559725, 723565, 565869, 631405, 729709, 926317, 640621,
                738925, 935533, 740973, 940653, 67185, 558705, 722545])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0118 : CutBatch := (.branch cutsR0X1T20Batch_part_0116
    cutsR0X1T20Batch_part_0117)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0119 : CutBatch := (.leaf [
                820849, 853617, 559729, 723569, 4000369, 738929, 837233, 870001, 875121,
                6121073, 3022019, 1987779, 5965024, 2361761, 2704803, 5442982])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0120 : CutBatch := (.leaf [
                4463014, 4921766, 2787872, 4937248, 1791526, 1889830, 722528, 940646, 722535,
                820839, 5938369, 5939393, 1739969, 4049319, 597443, 1821123, 2693581])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0121 : CutBatch := (.branch cutsR0X1T20Batch_part_0119
    cutsR0X1T20Batch_part_0120)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0122 : CutBatch := (.branch cutsR0X1T20Batch_part_0118
    cutsR0X1T20Batch_part_0121)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0123 : CutBatch := (.branch cutsR0X1T20Batch_part_0115
    cutsR0X1T20Batch_part_0122)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0124 : CutBatch := (.branch cutsR0X1T20Batch_part_0108
    cutsR0X1T20Batch_part_0123)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0125 : CutBatch := (.branch cutsR0X1T20Batch_part_0093
    cutsR0X1T20Batch_part_0124)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T20Batch_part_0126 : CutBatch := (.branch cutsR0X1T20Batch_part_0062
    cutsR0X1T20Batch_part_0125)

noncomputable def cutsR0X1T20Batch : CutBatch := cutsR0X1T20Batch_part_0126
/-- Ordered certificate data `cutsR0X1T20` for the quad cut6r0x1c case. -/
noncomputable def cutsR0X1T20 : List Nat := cutsR0X1T20Batch.toList
/-- Balanced list of cuts `cutsR0X1T21Batch` for the quad cut6r0x1c case. -/
noncomputable def cutsR0X1T21Batch_part_0000 : CutBatch := (.leaf [
              698624, 703776, 502080, 960832, 965952, 572745, 928096, 1987936, 1991008,
              2027872, 698728, 960874, 4729280, 3954208, 1988128, 1991200, 841256, 607785,
              706089, 1755689, 3954219, 1988139, 1991211])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0001 : CutBatch := (.leaf [
              704064, 966208, 2024000, 573001, 605769, 704073, 607817, 706121, 1755721,
              573002, 966218, 968266, 5002827, 874059, 2020939, 6218315, 977483, 607825,
              706129, 2901585, 2804305, 2902609, 2905681])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0002 : CutBatch := (.branch cutsR0X1T21Batch_part_0000
    cutsR0X1T21Batch_part_0001)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0003 : CutBatch := (.leaf [
              704096, 573033, 704105, 706153, 573034, 706161, 503410, 568946, 700018, 573042,
              704114, 1755723, 1854027, 2017867, 1617285, 2666085, 1617516, 5511560, 5577324,
              4762220, 3953824, 2905669, 4887136])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0004 : CutBatch := (.leaf [
              4526699, 3479904, 2431595, 825736, 827784, 1382795, 1419884, 1579456, 1616485,
              334112, 497952, 502048, 334185, 530816, 534912, 334217, 1382848, 334281,
              1382859, 858571, 862667, 334284, 530892])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0005 : CutBatch := (.branch cutsR0X1T21Batch_part_0003
    cutsR0X1T21Batch_part_0004)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0006 : CutBatch := (.branch cutsR0X1T21Batch_part_0002
    cutsR0X1T21Batch_part_0005)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0007 : CutBatch := (.leaf [
              534988, 3938848, 563753, 3938859, 1874476, 498272, 498281, 563817, 1415793,
              1612401, 1617521, 3478723, 401604, 565444, 4763844, 3704164, 623972, 640356,
              5714342, 4733350, 3881387, 5669382, 2532870])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0008 : CutBatch := (.leaf [
              2498116, 630340, 635460, 4665926, 2661507, 1578179, 1583299, 3884388, 1655203,
              2627043, 6002147, 2867683, 2827748, 2860516, 2873828, 1512934, 1578470, 1517030,
              1582566, 1587686, 1784299, 1587693, 2827780])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0009 : CutBatch := (.branch cutsR0X1T21Batch_part_0007
    cutsR0X1T21Batch_part_0008)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0010 : CutBatch := (.leaf [
              2824719, 1580611, 1587782, 1587789, 1514063, 2628175, 1587791, 607587, 1811972,
              166435, 1779236, 1212966, 1349158, 1349167, 1775151, 4924975, 295472, 3642563,
              890051, 895171, 900291, 735787, 3684945])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0011 : CutBatch := (.leaf [
              4087043, 4090115, 5171688, 595463, 6198791, 969223, 4114959, 3741187, 895462,
              2863651, 2425382, 4531759, 1815107, 3912273, 231651, 234723, 335139, 761123,
              6007075, 235815, 2431465, 5736963, 5740035])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0012 : CutBatch := (.branch cutsR0X1T21Batch_part_0010
    cutsR0X1T21Batch_part_0011)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0013 : CutBatch := (.branch cutsR0X1T21Batch_part_0009
    cutsR0X1T21Batch_part_0012)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0014 : CutBatch := (.branch cutsR0X1T21Batch_part_0006
    cutsR0X1T21Batch_part_0013)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0015 : CutBatch := (.leaf [
              3648035, 4963875, 1540646, 3648038, 1452585, 1815081, 4687970, 4950114, 4688386,
              2594310, 5744134, 597219, 4007439, 1807623, 2022663, 6217255, 3071528, 3741059,
              2009647, 3068464, 2865708, 496834, 4953346])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0016 : CutBatch := (.leaf [
              6100231, 300360, 5117256, 927048, 6104552, 300552, 300554, 337450, 665136,
              3909891, 3482886, 2434600, 2861608, 398562, 496866, 504034, 496867, 300290,
              763138, 402754, 398754, 497058, 504226])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0017 : CutBatch := (.branch cutsR0X1T21Batch_part_0015
    cutsR0X1T21Batch_part_0016)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0018 : CutBatch := (.leaf [
              497059, 398759, 497063, 857511, 504231, 864679, 867751, 857512, 1549794, 867815,
              867821, 497159, 497165, 1549839, 300610, 398914, 464450, 759362, 403010, 468546,
              763458, 471618, 766530])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0019 : CutBatch := (.leaf [
              768578, 759363, 923203, 941635, 398919, 300616, 759368, 923208, 763464, 927304,
              941640, 403018, 927306, 930378, 398925, 300624, 1250696, 2430540, 2660973,
              562603, 3347884, 2265676, 562765])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0020 : CutBatch := (.branch cutsR0X1T21Batch_part_0018
    cutsR0X1T21Batch_part_0019)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0021 : CutBatch := (.branch cutsR0X1T21Batch_part_0017
    cutsR0X1T21Batch_part_0020)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0022 : CutBatch := (.leaf [
              2726509, 561739, 640589, 3615177, 2434542, 3614222, 2991630, 1509899, 2565680,
              468385, 664993, 670113, 460198, 4623940, 2394369, 4490664, 5137569, 4629921,
              427434, 827681, 1352097, 296992, 297216])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0023 : CutBatch := (.leaf [
              854277, 264481, 601509, 929189, 641445, 936357, 5870021, 5872069, 5878213,
              5131717, 2727373, 3783117, 3786189, 594437, 596485, 601605, 936453, 437773,
              470541, 568845, 1650189, 472589, 570893])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0024 : CutBatch := (.branch cutsR0X1T21Batch_part_0022
    cutsR0X1T21Batch_part_0023)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0025 : CutBatch := (.leaf [
              603661, 931341, 571917, 3750413, 4078093, 607757, 4082189, 571918, 4078094,
              4110862, 4125198, 3770958, 2734670, 627301, 5877349, 937573, 929389, 937581,
              937582, 4116078, 4125294, 3076720, 625266])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0026 : CutBatch := (.leaf [
              560548, 100776, 3769797, 3952077, 699908, 929284, 939524, 5870085, 806413,
              2888206, 2903566, 706084, 625229, 708176, 742992, 929380, 3543653, 789101,
              2888302, 2888304, 2895472, 942704, 3770629])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0027 : CutBatch := (.branch cutsR0X1T21Batch_part_0025
    cutsR0X1T21Batch_part_0026)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0028 : CutBatch := (.branch cutsR0X1T21Batch_part_0024
    cutsR0X1T21Batch_part_0027)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0029 : CutBatch := (.branch cutsR0X1T21Batch_part_0021
    cutsR0X1T21Batch_part_0028)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0030 : CutBatch := (.branch cutsR0X1T21Batch_part_0014
    cutsR0X1T21Batch_part_0029)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0031 : CutBatch := (.leaf [
              1854920, 3770949, 2722376, 3934824, 3944040, 929953, 569601, 2492677, 3065249,
              1673640, 1689000, 393665, 786881, 1999297, 569793, 799169, 930241, 963009,
              6047169, 3065281, 5136833, 975297, 3076545])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0032 : CutBatch := (.leaf [
              394693, 4064709, 2296261, 2492869, 5867973, 1673672, 635336, 1689032, 3049933,
              965069, 3065293, 970189, 3950081, 935425, 3065345, 942593, 975361, 979457,
              3774981, 4083205, 3714568, 1682952, 1689096])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0033 : CutBatch := (.branch cutsR0X1T21Batch_part_0031
    cutsR0X1T21Batch_part_0032)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0034 : CutBatch := (.leaf [
              3786253, 3065357, 970253, 629262, 793102, 2737678, 3950094, 4083214, 4115982,
              942606, 975374, 799329, 930401, 963169, 4088417, 975457, 3076705, 2493029,
              4076133, 461421, 3050093, 965229, 5638766])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0035 : CutBatch := (.leaf [
              461422, 3934830, 3543662, 463470, 471662, 799342, 4076142, 4108910, 801390,
              932462, 965230, 4088430, 975470, 975472, 6046977, 4760993, 3279109, 2230728,
              3716673, 3716685, 4918851, 3381411, 3905699])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0036 : CutBatch := (.branch cutsR0X1T21Batch_part_0034
    cutsR0X1T21Batch_part_0035)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0037 : CutBatch := (.branch cutsR0X1T21Batch_part_0033
    cutsR0X1T21Batch_part_0036)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0038 : CutBatch := (.leaf [
              4955299, 4690146, 2658530, 4766946, 4065538, 3445122, 3772802, 3777922, 4791715,
              2565548, 3578373, 692743, 3034690, 2734668, 299426, 922018, 927138, 2862501,
              766373, 2230722, 5540290, 5736898, 5542338])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0039 : CutBatch := (.leaf [
              5738946, 3646914, 4826562, 5121474, 4832706, 5127618, 3034562, 2857413, 6001101,
              6004173, 3909069, 6011341, 6014413, 5135821, 692738, 701954, 4077058, 939522,
              4657677, 2691597, 5116429, 2727502, 3029584])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0040 : CutBatch := (.branch cutsR0X1T21Batch_part_0038
    cutsR0X1T21Batch_part_0039)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0041 : CutBatch := (.leaf [
              3062352, 3076688, 133730, 494178, 625250, 496226, 627298, 638562, 2862693,
              594541, 601709, 3911277, 772717, 3639918, 3902062, 5739118, 3784302, 4963950,
              5160558, 2870894, 594544, 969328, 4116082])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0042 : CutBatch := (.leaf [
              773541, 773573, 2691533, 627149, 599501, 3787213, 2869709, 773581, 365069,
              630349, 1673829, 3902053, 773733, 627309, 773741, 723566, 725614, 740974,
              776814, 973422, 3871344, 3878512, 4119152])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0043 : CutBatch := (.branch cutsR0X1T21Batch_part_0041
    cutsR0X1T21Batch_part_0042)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0044 : CutBatch := (.branch cutsR0X1T21Batch_part_0040
    cutsR0X1T21Batch_part_0043)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0045 : CutBatch := (.branch cutsR0X1T21Batch_part_0037
    cutsR0X1T21Batch_part_0044)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0046 : CutBatch := (.leaf [
              3583138, 3650786, 1474789, 568738, 2465189, 370114, 566722, 503234, 568770,
              634306, 929218, 572866, 640450, 935362, 5740995, 596419, 5742019, 597443,
              4799939, 4963779, 4966851, 2333125, 367045])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0047 : CutBatch := (.leaf [
              368069, 765381, 5738951, 368077, 470477, 568781, 601549, 732621, 2832845,
              2836941, 3583490, 929282, 437765, 4624903, 2829837, 365070, 367118, 732686,
              929294, 198818, 362658, 1415330, 4030694])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0048 : CutBatch := (.branch cutsR0X1T21Batch_part_0046
    cutsR0X1T21Batch_part_0047)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0049 : CutBatch := (.leaf [
              1411490, 100773, 231845, 362917, 232869, 363941, 4766118, 735654, 899494,
              2835878, 4048294, 4053414, 889255, 432578, 1546690, 1677762, 505282, 636354,
              5814726, 3783110, 5978566, 3786182, 2835910])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0050 : CutBatch := (.leaf [
              2837958, 430535, 505287, 2822605, 1415682, 1481218, 1769990, 131591, 1475079,
              2822669, 430606, 432654, 734734, 931342, 4831814, 3581122, 2500006, 5711270,
              3712194, 3777730, 3719590, 4764866, 3783906])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0051 : CutBatch := (.branch cutsR0X1T21Batch_part_0049
    cutsR0X1T21Batch_part_0050)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0052 : CutBatch := (.branch cutsR0X1T21Batch_part_0048
    cutsR0X1T21Batch_part_0051)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0053 : CutBatch := (.leaf [
              4046051, 3768550, 4050150, 361733, 362757, 404741, 3901861, 3738061, 2853325,
              3703297, 918017, 950785, 634373, 1180174, 1606158, 623118, 918030, 950798,
              405093, 766565, 4087397, 2853485, 766574])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0054 : CutBatch := (.leaf [
              4087406, 940656, 941219, 757155, 941507, 2658760, 365064, 561672, 941667,
              2230888, 2462312, 768621, 768622, 592324, 940643, 940355, 2655722, 738890,
              1983585, 935235, 558408, 1607144, 1787459])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0055 : CutBatch := (.branch cutsR0X1T21Batch_part_0053
    cutsR0X1T21Batch_part_0054)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0056 : CutBatch := (.leaf [
              1620552, 3938912, 1845861, 2905701, 627937, 1958240, 1381729, 1938785, 2992481,
              3954272, 3004000, 1958496, 2992737, 2992747, 4055659, 4985451, 628065, 658656,
              2264455, 797025, 791009, 788962, 808546])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0057 : CutBatch := (.leaf [
              800258, 3244384, 2982240, 888160, 888192, 888203, 1212811, 2823662, 2430182,
              2430406, 3806400, 3806432, 2757862, 2762982, 1773038, 876609, 788065, 853601,
              877153, 877154, 167406, 167534, 167535, 853089])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0058 : CutBatch := (.branch cutsR0X1T21Batch_part_0056
    cutsR0X1T21Batch_part_0057)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0059 : CutBatch := (.branch cutsR0X1T21Batch_part_0055
    cutsR0X1T21Batch_part_0058)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0060 : CutBatch := (.branch cutsR0X1T21Batch_part_0052
    cutsR0X1T21Batch_part_0059)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0061 : CutBatch := (.branch cutsR0X1T21Batch_part_0045
    cutsR0X1T21Batch_part_0060)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T21Batch_part_0062 : CutBatch := (.branch cutsR0X1T21Batch_part_0030
    cutsR0X1T21Batch_part_0061)

noncomputable def cutsR0X1T21Batch : CutBatch := cutsR0X1T21Batch_part_0062
/-- Ordered certificate data `cutsR0X1T21` for the quad cut6r0x1c case. -/
noncomputable def cutsR0X1T21 : List Nat := cutsR0X1T21Batch.toList
/-- Balanced list of cuts `cutsR0X1T22Batch` for the quad cut6r0x1c case. -/
noncomputable def cutsR0X1T22Batch_part_0000 : CutBatch := (.leaf [
              466017, 629857, 5879905, 2430081, 395523, 3606787, 471299, 5815745, 4834753,
              3982792, 4834849, 401955, 2728483, 635427, 5836385, 2693729, 1545345, 1550465,
              2564227, 3979523, 1546625, 1612161, 1550721])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0001 : CutBatch := (.leaf [
              1616257, 1621377, 2890115, 2922883, 2941315, 2599300, 6039940, 2899332, 1885576,
              1553860, 1621452, 1621537, 1548836, 2598444, 1615404, 1621548, 1621550, 2923107,
              2926188, 472324, 1379905, 1382977, 1874499])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0002 : CutBatch := (.branch cutsR0X1T22Batch_part_0000
    cutsR0X1T22Batch_part_0001)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0003 : CutBatch := (.leaf [
              329284, 1382988, 5020236, 1878604, 1841763, 200306, 660609, 2631809, 665729,
              671873, 837192, 2670161, 4085092, 4088164, 5166475, 436832, 6204000, 964192,
              4109932, 3582564, 660865, 1855012, 2264641])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0004 : CutBatch := (.leaf [
              2903620, 5445196, 2903633, 263296, 336000, 303424, 267588, 6034756, 794948,
              2397578, 5768804, 5778020, 1576513, 3675713, 3675716, 4997700, 1676874, 1855050,
              4719780, 4981924, 5773921, 2632289, 4720229])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0005 : CutBatch := (.branch cutsR0X1T22Batch_part_0003
    cutsR0X1T22Batch_part_0004)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0006 : CutBatch := (.branch cutsR0X1T22Batch_part_0002
    cutsR0X1T22Batch_part_0005)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0007 : CutBatch := (.leaf [
              434304, 3840620, 1845600, 2023776, 6218304, 3072587, 3582436, 2004556, 4124274,
              2901583, 534689, 5941600, 4991333, 334185, 924009, 5122409, 5937547, 202313,
              334441, 334443, 891506, 3347809, 3937636])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0008 : CutBatch := (.leaf [
              2299467, 2889291, 534656, 534688, 632992, 639136, 629029, 334181, 792933,
              704896, 1579397, 534976, 633280, 698816, 639424, 704960, 708032, 534980, 534981,
              633285, 639429, 698827, 704972])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0009 : CutBatch := (.branch cutsR0X1T22Batch_part_0007
    cutsR0X1T22Batch_part_0008)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0010 : CutBatch := (.leaf [
              633376, 797220, 928292, 942628, 334373, 563749, 629285, 793125, 567845, 633381,
              797221, 640549, 804389, 806437, 629289, 924201, 937513, 334379, 793131, 924203,
              797227, 928299, 942635])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0011 : CutBatch := (.leaf [
              633390, 535136, 1579628, 535150, 334449, 922887, 1989895, 1992967, 2027783,
              529703, 955687, 966951, 955688, 868679, 538953, 857447, 857448, 4691367, 868871,
              539145, 539146, 866826, 868874])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0012 : CutBatch := (.branch cutsR0X1T22Batch_part_0010
    cutsR0X1T22Batch_part_0011)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0013 : CutBatch := (.branch cutsR0X1T22Batch_part_0009
    cutsR0X1T22Batch_part_0012)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0014 : CutBatch := (.branch cutsR0X1T22Batch_part_0006
    cutsR0X1T22Batch_part_0013)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0015 : CutBatch := (.leaf [
              868903, 967207, 2022951, 874024, 972328, 6118952, 6217256, 2026024, 539177,
              965161, 967209, 472618, 538154, 1914410, 539178, 866858, 868906, 463408, 528944,
              856624, 539184, 868912, 4021831])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0016 : CutBatch := (.leaf [
              1990215, 1993287, 4021832, 1990216, 1993288, 472650, 1914442, 866890, 875083,
              866896, 472657, 3913297, 4011601, 3914321, 866897, 4021841, 1816104, 1914408,
              2012712, 1511906, 2560514, 1511951, 4496875])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0017 : CutBatch := (.branch cutsR0X1T22Batch_part_0015
    cutsR0X1T22Batch_part_0016)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0018 : CutBatch := (.leaf [
              4494863, 4658703, 2972898, 2973218, 5058055, 5608968, 3446023, 2397704, 1349096,
              728555, 730603, 1217039, 1549735, 1512962, 300359, 529735, 533831, 300360,
              1349031, 1349032, 693672, 697768, 300458])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0019 : CutBatch := (.leaf [
              497127, 501223, 300522, 300525, 497133, 501229, 534023, 468490, 534026, 3909191,
              3909192, 468554, 1779279, 1348176, 1512016, 1517136, 1607272, 3709554, 2759277,
              3708330, 3347884, 3709549, 469448])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0020 : CutBatch := (.branch cutsR0X1T22Batch_part_0018
    cutsR0X1T22Batch_part_0019)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0021 : CutBatch := (.branch cutsR0X1T22Batch_part_0017
    cutsR0X1T22Batch_part_0020)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0022 : CutBatch := (.leaf [
              470568, 469550, 471598, 2434542, 2500110, 2565646, 2468399, 2430511, 1385963,
              197862, 230726, 689506, 2295142, 197991, 5134530, 728390, 1284550, 4790726,
              592329, 4393419, 4784675, 559553, 563654])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0023 : CutBatch := (.leaf [
              891334, 902598, 2562209, 2693281, 5847201, 3652033, 5814721, 4628932, 4733088,
              5806529, 2726337, 2496673, 5812769, 2493472, 2755616, 2764832, 2769024, 2633888,
              2400386, 4989058, 2892930, 2567328, 4730016])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0024 : CutBatch := (.branch cutsR0X1T22Batch_part_0022
    cutsR0X1T22Batch_part_0023)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0025 : CutBatch := (.leaf [
              4064613, 3512805, 3545573, 3550693, 3709422, 3027493, 2667055, 863840, 3745378,
              1641536, 2703520, 2691234, 5778848, 266658, 299426, 790946, 2400674, 2893218,
              434596, 5775780, 435620, 5776804, 4732324])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0026 : CutBatch := (.leaf [
              4994468, 4997540, 201125, 397733, 463269, 528805, 922021, 4594085, 465317,
              3676581, 5118373, 471461, 5779877, 3027365, 539045, 932261, 5128613, 2363842,
              463301, 266701, 430541, 463309, 561613])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0027 : CutBatch := (.branch cutsR0X1T22Batch_part_0025
    cutsR0X1T22Batch_part_0026)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0028 : CutBatch := (.branch cutsR0X1T22Batch_part_0024
    cutsR0X1T22Batch_part_0027)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0029 : CutBatch := (.branch cutsR0X1T22Batch_part_0021
    cutsR0X1T22Batch_part_0028)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0030 : CutBatch := (.branch cutsR0X1T22Batch_part_0014
    cutsR0X1T22Batch_part_0029)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0031 : CutBatch := (.leaf [
              823757, 2930125, 3982797, 2499117, 2667053, 4796000, 594530, 3740261, 922213,
              4082277, 299629, 365165, 823917, 922221, 2921070, 132258, 296098, 1347746,
              601504, 606624, 3617185, 3715489, 2929057])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0032 : CutBatch := (.leaf [
              4766113, 2931105, 6079905, 1451429, 1582501, 599461, 602533, 606629, 667072,
              3815873, 2931137, 673217, 837057, 3985857, 33218, 131522, 262594, 132546,
              263618, 1181125, 3583437, 3976653, 364128])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0033 : CutBatch := (.branch cutsR0X1T22Batch_part_0031
    cutsR0X1T22Batch_part_0032)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0034 : CutBatch := (.leaf [
              1642080, 1871457, 1348197, 1648229, 599661, 601709, 838253, 936557, 365166,
              2928238, 5440933, 2459045, 5768613, 4561317, 5778853, 2888130, 806338, 367045,
              924101, 929221, 2890189, 6037965, 6041037])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0035 : CutBatch := (.leaf [
              6044109, 6047181, 5136845, 2888194, 361989, 394757, 525829, 404997, 536069,
              537093, 3671565, 3933709, 5778957, 3682829, 2896397, 4108813, 4997645, 5161485,
              430606, 3936782, 437774, 800270, 3060272])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0036 : CutBatch := (.branch cutsR0X1T22Batch_part_0034
    cutsR0X1T22Batch_part_0035)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0037 : CutBatch := (.branch cutsR0X1T22Batch_part_0033
    cutsR0X1T22Batch_part_0036)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0038 : CutBatch := (.leaf [
              863845, 871013, 944741, 4081261, 4114029, 4125293, 2535022, 4763246, 5123694,
              3716718, 4077166, 4081262, 437872, 964208, 4081265, 4114033, 4125297, 2721122,
              2393506, 5637538, 2721186, 5645730, 4829602])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0039 : CutBatch := (.leaf [
              799138, 799170, 432589, 2499021, 404941, 2535885, 2568653, 2666957, 799181,
              3945933, 1443330, 3933698, 5640706, 799234, 820749, 830989, 832013, 844301,
              976397, 405006, 799246, 401966, 2921072])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0040 : CutBatch := (.branch cutsR0X1T22Batch_part_0038
    cutsR0X1T22Batch_part_0039)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0041 : CutBatch := (.leaf [
              2928240, 3073648, 937154, 132450, 133474, 627042, 637286, 5647778, 5124514,
              626086, 2002342, 637350, 3062182, 937382, 970150, 3076518, 3933634, 2524621,
              3933645, 2721282, 627202, 3780098, 806402])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0042 : CutBatch := (.leaf [
              4083202, 4088322, 937478, 970246, 3076614, 5867021, 3780109, 806413, 4083213,
              4115981, 4088333, 4125197, 2885134, 397922, 3548770, 5647970, 4076130, 3608166,
              921190, 953958, 932454, 3062374, 979558])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0043 : CutBatch := (.branch cutsR0X1T22Batch_part_0041
    cutsR0X1T22Batch_part_0042)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0044 : CutBatch := (.branch cutsR0X1T22Batch_part_0040
    cutsR0X1T22Batch_part_0043)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0045 : CutBatch := (.branch cutsR0X1T22Batch_part_0037
    cutsR0X1T22Batch_part_0044)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0046 : CutBatch := (.leaf [
              3609195, 1412717, 396909, 1511021, 921197, 953965, 2568813, 4076141, 4108909,
              3617390, 943728, 3076720, 942210, 3507554, 942500, 2459051, 2567595, 786884,
              942596, 2459147, 2462219, 558605, 568845])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0047 : CutBatch := (.leaf [
              804365, 935437, 558606, 804366, 365163, 470635, 1980612, 932132, 461161,
              2558345, 1509771, 1882660, 1620523, 427427, 943620, 943396, 834089, 430530,
              922050, 438722, 931266, 404994, 930306])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0048 : CutBatch := (.branch cutsR0X1T22Batch_part_0046
    cutsR0X1T22Batch_part_0047)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0049 : CutBatch := (.leaf [
              930317, 922126, 930318, 3540525, 394800, 430690, 435810, 437858, 931426, 572013,
              1479278, 463470, 561774, 594542, 472686, 603758, 572014, 604782, 607854, 936558,
              3540322, 3541410, 625058])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0050 : CutBatch := (.leaf [
              4065698, 757158, 6011302, 773542, 5135782, 974246, 1443243, 1520043, 635307,
              3062214, 1443275, 1520075, 4097485, 963021, 4110797, 968141, 773638, 4087302,
              974342, 3900941, 2862605, 640525, 771597])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0051 : CutBatch := (.branch cutsR0X1T22Batch_part_0049
    cutsR0X1T22Batch_part_0050)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0052 : CutBatch := (.branch cutsR0X1T22Batch_part_0048
    cutsR0X1T22Batch_part_0051)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0053 : CutBatch := (.leaf [
              968205, 773645, 4087309, 974349, 3048974, 968206, 3914342, 941670, 974438,
              1446507, 1520235, 403053, 763501, 2862701, 2863725, 3914349, 941677, 974445,
              963182, 3062382, 2855536, 3911280, 941680])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0054 : CutBatch := (.leaf [
              974448, 6011238, 4659654, 3900939, 3904011, 459203, 33227, 2863565, 922115,
              755214, 394798, 866883, 856675, 922211, 944739, 766574, 864881, 878193, 1814955,
              3540514, 2491947, 3750438, 3750446])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0055 : CutBatch := (.branch cutsR0X1T22Batch_part_0053
    cutsR0X1T22Batch_part_0054)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0056 : CutBatch := (.leaf [
              5014052, 3478560, 2430369, 2987040, 2992160, 2992352, 2992353, 1379816, 3244295,
              655623, 2755847, 655847, 655848, 2927020, 328108, 1868204, 328204, 328205,
              775365, 775685, 690694, 756230, 775686])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0057 : CutBatch := (.leaf [
              690372, 884960, 2425312, 403718, 1822983, 759046, 3909127, 403648, 1381638,
              2757894, 1714438, 1807874, 2973186, 2758150, 1823239, 2970119, 4021767, 2758152,
              3920392, 4959752, 755077, 765318, 876037, 772709])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0058 : CutBatch := (.branch cutsR0X1T22Batch_part_0056
    cutsR0X1T22Batch_part_0057)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0059 : CutBatch := (.branch cutsR0X1T22Batch_part_0055
    cutsR0X1T22Batch_part_0058)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0060 : CutBatch := (.branch cutsR0X1T22Batch_part_0052
    cutsR0X1T22Batch_part_0059)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0061 : CutBatch := (.branch cutsR0X1T22Batch_part_0045
    cutsR0X1T22Batch_part_0060)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T22Batch_part_0062 : CutBatch := (.branch cutsR0X1T22Batch_part_0030
    cutsR0X1T22Batch_part_0061)

noncomputable def cutsR0X1T22Batch : CutBatch := cutsR0X1T22Batch_part_0062
/-- Ordered certificate data `cutsR0X1T22` for the quad cut6r0x1c case. -/
noncomputable def cutsR0X1T22 : List Nat := cutsR0X1T22Batch.toList
/-- Balanced list of cuts `cutsR0X1T23Batch` for the quad cut6r0x1c case. -/
noncomputable def cutsR0X1T23Batch_part_0000 : CutBatch := (.leaf [
                2568352, 733472, 1444133, 3343813, 3344933, 3344942, 460960, 723232, 2821504,
                3987849, 100928, 2920012, 2887276, 2887264, 2887136, 496672])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0001 : CutBatch := (.leaf [
                496768, 4985984, 801920, 496769, 2692225, 605313, 4461920, 890208, 893280,
                4359524, 704032, 900640, 906784, 605729, 605732, 704064])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0002 : CutBatch := (.branch cutsR0X1T23Batch_part_0000
    cutsR0X1T23Batch_part_0001)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0003 : CutBatch := (.leaf [
                802368, 605761, 605764, 802372, 3951172, 605777, 704081, 707153, 3675168,
                3413120, 4723840, 5117056, 4726912, 4989056, 4071552, 2626689])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0004 : CutBatch := (.leaf [
                3839328, 4986208, 4068704, 4890976, 3940704, 4071776, 3954016, 4088160,
                2364772, 4068708, 3940708, 3023204, 4088164, 808523, 1479712, 537632])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0005 : CutBatch := (.branch cutsR0X1T23Batch_part_0003
    cutsR0X1T23Batch_part_0004)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0006 : CutBatch := (.branch cutsR0X1T23Batch_part_0002
    cutsR0X1T23Batch_part_0005)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0007 : CutBatch := (.leaf [
                1750048, 3850272, 1479808, 3839104, 2531456, 4890752, 537728, 2798720,
                3945600, 930944, 3850368, 5002368, 4084864, 2528385, 3839105, 4035713])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0008 : CutBatch := (.leaf [
                537729, 2798721, 4043905, 2801793, 4046977, 4052097, 3839329, 2790756,
                2987364, 5939556, 2990436, 3954020, 3003748, 3036516, 3006820, 3042660])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0009 : CutBatch := (.branch cutsR0X1T23Batch_part_0007
    cutsR0X1T23Batch_part_0008)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0010 : CutBatch := (.leaf [
                3578336, 1480864, 1485984, 1619557, 3938464, 2890309, 5444961, 2890219,
                2792001, 2790980, 5445195, 2890315, 164992, 3409024, 3572864, 689280])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0011 : CutBatch := (.leaf [
                4981888, 1483360, 1745504, 1750624, 906849, 2531940, 3842660, 893540, 2799204,
                898660, 906852, 893547, 959083, 978539, 1610090, 1610314])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0012 : CutBatch := (.branch cutsR0X1T23Batch_part_0010
    cutsR0X1T23Batch_part_0011)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0013 : CutBatch := (.branch cutsR0X1T23Batch_part_0009
    cutsR0X1T23Batch_part_0012)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0014 : CutBatch := (.branch cutsR0X1T23Batch_part_0006
    cutsR0X1T23Batch_part_0013)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0015 : CutBatch := (.leaf [
                1611338, 1853002, 2658891, 3941536, 303424, 794944, 795973, 5506400, 2532832,
                1844709, 4990442, 800228, 891371, 1746240, 1856832, 303584])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0016 : CutBatch := (.leaf [
                696800, 795104, 697824, 808416, 697834, 808426, 2834760, 532040, 1348170,
                528970, 534090, 2399816, 4493905, 1811843, 1811848, 1812012])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0017 : CutBatch := (.branch cutsR0X1T23Batch_part_0015
    cutsR0X1T23Batch_part_0016)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0018 : CutBatch := (.leaf [
                1451587, 1552963, 1815107, 1809992, 2299074, 2398402, 1348866, 1807618,
                300294, 824582, 2299170, 3904802, 2857250, 776483, 726310, 727334])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0019 : CutBatch := (.leaf [
                1807656, 739683, 730470, 728425, 760194, 739715, 772483, 776579, 1776006,
                727433, 1808777, 776585, 739723, 202242, 497154, 498178])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0020 : CutBatch := (.branch cutsR0X1T23Batch_part_0018
    cutsR0X1T23Batch_part_0019)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0021 : CutBatch := (.branch cutsR0X1T23Batch_part_0017
    cutsR0X1T23Batch_part_0020)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0022 : CutBatch := (.leaf [
                4396553, 199180, 1283362, 4658466, 1284386, 2562338, 1514786, 1809698,
                3914018, 1778950, 1905954, 1915170, 1924386, 775459, 939299, 941347])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0023 : CutBatch := (.leaf [
                923942, 1214786, 1345858, 1348930, 934211, 927046, 1348936, 922953, 1804674,
                854402, 875906, 1825160, 235913, 1907081, 761225, 859529])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0024 : CutBatch := (.branch cutsR0X1T23Batch_part_0022
    cutsR0X1T23Batch_part_0023)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0025 : CutBatch := (.leaf [
                1924489, 705059, 770595, 775715, 1451562, 1582634, 1585706, 763458, 770627,
                730694, 730696, 776776, 761417, 403018, 537162, 728652])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0026 : CutBatch := (.leaf [
                761420, 776780, 534097, 537169, 770641, 722208, 6064715, 5309603, 5015843,
                5015907, 5974409, 3942892, 5016131, 1878604, 3703971, 3704995, 1115427])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0027 : CutBatch := (.branch cutsR0X1T23Batch_part_0025
    cutsR0X1T23Batch_part_0026)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0028 : CutBatch := (.branch cutsR0X1T23Batch_part_0024
    cutsR0X1T23Batch_part_0027)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0029 : CutBatch := (.branch cutsR0X1T23Batch_part_0021
    cutsR0X1T23Batch_part_0028)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0030 : CutBatch := (.branch cutsR0X1T23Batch_part_0014
    cutsR0X1T23Batch_part_0029)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0031 : CutBatch := (.leaf [
                4752675, 5014819, 4753699, 2655525, 2656549, 723305, 5036393, 230691, 231715,
                564515, 826659, 231779, 826723, 3972457, 4261443, 5015107])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0032 : CutBatch := (.leaf [
                1918565, 1838112, 789888, 809344, 789889, 5806241, 568481, 4998625, 2894415,
                809355, 1419849, 633420, 806476, 5810697, 731657, 829961])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0033 : CutBatch := (.branch cutsR0X1T23Batch_part_0031
    cutsR0X1T23Batch_part_0032)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0034 : CutBatch := (.leaf [
                738825, 837129, 1890825, 567823, 2894351, 804367, 2429520, 2888272, 2894416,
                1616162, 334306, 563682, 567778, 3474921, 558569, 1616386])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0035 : CutBatch := (.leaf [
                1878530, 6080002, 1858059, 334434, 563810, 1616482, 2459241, 1419881, 2295407,
                2426479, 558703, 2431599, 563823, 1976946, 689443, 705827])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0036 : CutBatch := (.branch cutsR0X1T23Batch_part_0034
    cutsR0X1T23Batch_part_0035)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0037 : CutBatch := (.branch cutsR0X1T23Batch_part_0033
    cutsR0X1T23Batch_part_0036)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0038 : CutBatch := (.leaf [
                742761, 5035395, 2905483, 2888268, 568933, 929394, 4261091, 3037536, 2894315,
                3017291, 5137995, 2655845, 2828683, 797067, 3987851, 2941323])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0039 : CutBatch := (.leaf [
                6162023, 928363, 5035363, 3039819, 2939235, 3067495, 5609504, 99946, 99754,
                656810, 658858, 2197101, 334305, 334401, 2431567, 567905])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0040 : CutBatch := (.branch cutsR0X1T23Batch_part_0038
    cutsR0X1T23Batch_part_0039)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0041 : CutBatch := (.leaf [
                1379951, 2854511, 807402, 2907727, 2868847, 5870154, 5871178, 5000778, 770629,
                3950155, 563791, 771663, 529010, 561778, 574066, 370978])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0042 : CutBatch := (.leaf [
                764194, 5811490, 3910946, 2868514, 3910949, 198121, 334313, 371202, 568834,
                830978, 371209, 5811721, 731714, 764482, 2873922, 334409, 764489])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0043 : CutBatch := (.branch cutsR0X1T23Batch_part_0041
    cutsR0X1T23Batch_part_0042)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0044 : CutBatch := (.branch cutsR0X1T23Batch_part_0040
    cutsR0X1T23Batch_part_0043)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0045 : CutBatch := (.branch cutsR0X1T23Batch_part_0037
    cutsR0X1T23Batch_part_0044)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0046 : CutBatch := (.leaf [
                764514, 2868834, 198249, 755305, 334441, 3906153, 764521, 332400, 561776,
                201330, 332402, 758386, 334450, 1809010, 366085, 3974664])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0047 : CutBatch := (.leaf [
                2464265, 5741065, 5806601, 370185, 2598409, 5809673, 5746185, 4767241, 300554,
                759365, 3709513, 3718729, 4396624, 4691536, 4757072, 3709520])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0048 : CutBatch := (.branch cutsR0X1T23Batch_part_0046
    cutsR0X1T23Batch_part_0047)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0049 : CutBatch := (.leaf [
                3718736, 759397, 301673, 566889, 763497, 300650, 202352, 300656, 562800,
                168562, 202354, 562802, 759410, 563826, 771698, 1551650])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0050 : CutBatch := (.leaf [
                1817890, 496194, 4952642, 1818178, 397899, 1349928, 370025, 568681, 1350152,
                1615371, 1852939, 4494928, 1615440, 1250831, 1350217, 367177])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0051 : CutBatch := (.branch cutsR0X1T23Batch_part_0049
    cutsR0X1T23Batch_part_0050)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0052 : CutBatch := (.branch cutsR0X1T23Batch_part_0048
    cutsR0X1T23Batch_part_0051)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0053 : CutBatch := (.leaf [
                370249, 568905, 765513, 299595, 202319, 566627, 569699, 3718723, 5411398,
                4494918, 4952657, 1942984, 1349065, 1807817, 1811913, 2397705])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0054 : CutBatch := (.leaf [
                1349134, 4957737, 1812014, 1943112, 1349193, 1807945, 1349198, 1807950,
                1939022, 1812046, 1943118, 908878, 1446481, 404960, 399843, 3059303])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0055 : CutBatch := (.branch cutsR0X1T23Batch_part_0053
    cutsR0X1T23Batch_part_0054)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0056 : CutBatch := (.leaf [
                367215, 924271, 3026543, 460101, 2794819, 5539427, 4761187, 5539434, 296227,
                566563, 296265, 5809667, 828931, 837123, 825871, 365129])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0057 : CutBatch := (.leaf [
                296553, 702790, 3548547, 463430, 3548554, 3646851, 1549836, 1844748, 1850892,
                1549900, 1817987, 1812044, 1818188, 3444106, 3542410, 2491552, 6064587])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0058 : CutBatch := (.branch cutsR0X1T23Batch_part_0056
    cutsR0X1T23Batch_part_0057)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0059 : CutBatch := (.branch cutsR0X1T23Batch_part_0055
    cutsR0X1T23Batch_part_0058)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0060 : CutBatch := (.branch cutsR0X1T23Batch_part_0052
    cutsR0X1T23Batch_part_0059)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0061 : CutBatch := (.branch cutsR0X1T23Batch_part_0045
    cutsR0X1T23Batch_part_0060)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0062 : CutBatch := (.branch cutsR0X1T23Batch_part_0030
    cutsR0X1T23Batch_part_0061)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0063 : CutBatch := (.leaf [
                3476009, 1279435, 1280459, 3704263, 3705287, 3879392, 2885227, 2655854,
                4261219, 3868003, 1869155, 3869027, 1869387, 3039851, 3072619, 3868000])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0064 : CutBatch := (.leaf [
                4065637, 918987, 920011, 979403, 4097607, 4098631, 4097611, 4098635, 4125259,
                5375566, 4097614, 5376590, 4098638, 4657742, 5018190, 5116494])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0065 : CutBatch := (.branch cutsR0X1T23Batch_part_0063
    cutsR0X1T23Batch_part_0064)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0066 : CutBatch := (.leaf [
                5149262, 4122190, 4125262, 3049074, 3076722, 1280590, 1875534, 742464,
                5899714, 5900738, 5910978, 3035586, 557511, 689504, 979397, 2885067])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0067 : CutBatch := (.leaf [
                3934667, 4097605, 4098629, 979525, 2885230, 942702, 689216, 5964864, 3867872,
                3867874, 6194402, 3868898, 6195426, 3070178, 689568, 656802])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0068 : CutBatch := (.branch cutsR0X1T23Batch_part_0066
    cutsR0X1T23Batch_part_0067)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0069 : CutBatch := (.branch cutsR0X1T23Batch_part_0065
    cutsR0X1T23Batch_part_0068)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0070 : CutBatch := (.leaf [
                657826, 709026, 905634, 938402, 3036578, 5375426, 6194626, 5376450, 6195650,
                4592066, 4854210, 5116354, 5149122, 2011586, 2019778, 6222274])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0071 : CutBatch := (.leaf [
                3047879, 4261325, 4425165, 2557389, 656845, 5113293, 657869, 466381, 662989,
                670157, 3029453, 938445, 5310029, 2557517, 232013, 4655693])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0072 : CutBatch := (.branch cutsR0X1T23Batch_part_0070
    cutsR0X1T23Batch_part_0071)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0073 : CutBatch := (.leaf [
                820832, 5310050, 5114466, 5310055, 5310061, 558701, 3377773, 559725, 5114477,
                564845, 4071021, 935533, 231022, 3966574, 232046, 3967598])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0074 : CutBatch := (.leaf [
                826990, 925294, 4089454, 5310066, 5473906, 3966578, 232050, 3967602, 826994,
                708672, 5984320, 808066, 571844, 742912, 841216, 2939392, 67074])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0075 : CutBatch := (.branch cutsR0X1T23Batch_part_0073
    cutsR0X1T23Batch_part_0074)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0076 : CutBatch := (.branch cutsR0X1T23Batch_part_0072
    cutsR0X1T23Batch_part_0075)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0077 : CutBatch := (.branch cutsR0X1T23Batch_part_0069
    cutsR0X1T23Batch_part_0076)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0078 : CutBatch := (.leaf [
                3540482, 3835394, 3868162, 4064770, 395778, 690690, 723458, 920066, 3846658,
                3879426, 930306, 5985794, 3036674, 3037698, 702980, 67086])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0079 : CutBatch := (.leaf [
                230926, 3540494, 460302, 820750, 4064782, 231950, 395790, 461326, 821774,
                920078, 400910, 466446, 826894, 925198, 471566, 832014])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0080 : CutBatch := (.branch cutsR0X1T23Batch_part_0078
    cutsR0X1T23Batch_part_0079)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0081 : CutBatch := (.leaf [
                930318, 834062, 932366, 943630, 742976, 841280, 2939456, 703044, 3999310,
                854606, 866894, 6121038, 67152, 460368, 2786896, 2819664])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0082 : CutBatch := (.leaf [
                820816, 461392, 690768, 723536, 821840, 703056, 735824, 834128, 4937296,
                841296, 2825248, 6069280, 2938912, 4071553, 1992833, 6064352])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0083 : CutBatch := (.branch cutsR0X1T23Batch_part_0081
    cutsR0X1T23Batch_part_0082)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0084 : CutBatch := (.branch cutsR0X1T23Batch_part_0080
    cutsR0X1T23Batch_part_0083)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0085 : CutBatch := (.leaf [
                5538241, 6062529, 5545409, 6069697, 5023169, 2569668, 2328006, 723456, 821760,
                943617, 821767, 6085185, 1923649, 1926721, 2950727, 6121031])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0086 : CutBatch := (.leaf [
                230464, 1711168, 2825280, 233537, 397377, 725057, 921665, 400449, 3873857,
                924737, 733249, 929857, 940097, 656608, 6063328, 839904])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0087 : CutBatch := (.branch cutsR0X1T23Batch_part_0085
    cutsR0X1T23Batch_part_0086)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0088 : CutBatch := (.leaf [
                656610, 657634, 296352, 302496, 925089, 1279394, 5474722, 4890018, 1940898,
                925090, 5374401, 393665, 3015105, 4428225, 397761, 2920897])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0089 : CutBatch := (.leaf [
                922049, 400833, 831937, 930241, 5137857, 1279426, 5474754, 233922, 400834,
                1711554, 925122, 656839, 2950599, 657863, 840135, 872903, 3868160])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0090 : CutBatch := (.branch cutsR0X1T23Batch_part_0088
    cutsR0X1T23Batch_part_0089)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0091 : CutBatch := (.branch cutsR0X1T23Batch_part_0087
    cutsR0X1T23Batch_part_0090)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0092 : CutBatch := (.branch cutsR0X1T23Batch_part_0084
    cutsR0X1T23Batch_part_0091)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0093 : CutBatch := (.branch cutsR0X1T23Batch_part_0077
    cutsR0X1T23Batch_part_0092)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0094 : CutBatch := (.leaf [
                733697, 930305, 3835405, 919053, 939533, 302112, 730144, 828448, 4423873,
                4456641, 2973924, 5545377, 5546401, 795044, 787879, 788903])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0095 : CutBatch := (.leaf [
                1958311, 670148, 427469, 3579341, 1900737, 6102209, 6103233, 434596, 1848740,
                3814848, 3581389, 4660800, 4916320, 5015779, 5473856, 4122183])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0096 : CutBatch := (.branch cutsR0X1T23Batch_part_0094
    cutsR0X1T23Batch_part_0095)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0097 : CutBatch := (.leaf [
                5310051, 5147239, 820387, 820485, 6161669, 943365, 820805, 943685, 820808,
                919112, 943688, 2567616, 5310053, 625253, 5114469, 3966567])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0098 : CutBatch := (.leaf [
                3967591, 976487, 2460270, 831086, 839278, 976494, 4089458, 976498, 3278242,
                1970594, 929186, 2983333, 3042725, 886213, 887237, 945605])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0099 : CutBatch := (.branch cutsR0X1T23Batch_part_0097
    cutsR0X1T23Batch_part_0098)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0100 : CutBatch := (.branch cutsR0X1T23Batch_part_0096
    cutsR0X1T23Batch_part_0099)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0101 : CutBatch := (.leaf [
                2229709, 886221, 887245, 233933, 1511885, 889293, 1970637, 892365, 899533,
                945613, 1410560, 132610, 1410562, 4097538, 133634, 363010])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0102 : CutBatch := (.leaf [
                952834, 365058, 692738, 954882, 3845634, 962050, 4118018, 67077, 67079,
                2819591, 4097543, 723463, 952839, 3070471, 67085, 132621])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0103 : CutBatch := (.branch cutsR0X1T23Batch_part_0101
    cutsR0X1T23Batch_part_0102)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0104 : CutBatch := (.leaf [
                1410573, 133645, 363021, 690701, 365069, 692749, 3845645, 132622, 951822,
                133646, 952846, 954894, 1416800, 362082, 363106, 5147234])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0105 : CutBatch := (.leaf [
                929378, 962146, 1410669, 460397, 1411693, 461421, 1416813, 466541, 470637,
                1977965, 932461, 460398, 461422, 466542, 958062, 932462, 965230])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0106 : CutBatch := (.branch cutsR0X1T23Batch_part_0104
    cutsR0X1T23Batch_part_0105)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0107 : CutBatch := (.branch cutsR0X1T23Batch_part_0103
    cutsR0X1T23Batch_part_0106)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0108 : CutBatch := (.branch cutsR0X1T23Batch_part_0100
    cutsR0X1T23Batch_part_0107)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0109 : CutBatch := (.leaf [
                67184, 362096, 951920, 363120, 952944, 962160, 460402, 466546, 66818, 65799,
                360640, 458944, 470208, 3001541, 937157, 945349])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0110 : CutBatch := (.leaf [
                32992, 1973669, 3001765, 1985957, 2731430, 929190, 937382, 945574, 3776069,
                3783238, 3776077, 884931, 2621702, 229408, 4915232, 5975104])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0111 : CutBatch := (.branch cutsR0X1T23Batch_part_0109
    cutsR0X1T23Batch_part_0110)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0112 : CutBatch := (.leaf [
                972865, 885920, 266401, 229568, 884928, 367808, 892096, 896192, 973025,
                886176, 892320, 896416, 1312165, 368038, 892326, 2466214])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0113 : CutBatch := (.leaf [
                2130368, 229824, 655808, 262593, 266689, 3415489, 1312197, 262598, 459206,
                3415494, 5709254, 5710278, 1312205, 1318349, 973313, 5975554])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0114 : CutBatch := (.branch cutsR0X1T23Batch_part_0112
    cutsR0X1T23Batch_part_0113)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0115 : CutBatch := (.branch cutsR0X1T23Batch_part_0111
    cutsR0X1T23Batch_part_0114)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0116 : CutBatch := (.leaf [
                2021890, 1777216, 4922945, 466502, 2819655, 5069025, 887013, 5093571, 631205,
                2819495, 4653507, 852419, 866755, 5899717, 2755013, 3820997])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0117 : CutBatch := (.leaf [
                4831686, 4818381, 5867981, 5870029, 740941, 3783246, 4423777, 5512353,
                4427939, 4034723, 4562114, 5708995, 3875041, 4006113, 889251, 266661])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0118 : CutBatch := (.branch cutsR0X1T23Batch_part_0116
    cutsR0X1T23Batch_part_0117)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0119 : CutBatch := (.leaf [
                889253, 2757061, 3415493, 5905861, 5906885, 266701, 3812480, 2695364, 5611940,
                2695588, 2698660, 5472737, 5505505, 4464097, 860644, 666784])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0120 : CutBatch := (.leaf [
                369061, 896421, 2993578, 667104, 1318373, 368101, 369125, 863722, 369133,
                231918, 264686, 657902, 1318382, 1712622, 667136, 741888, 667151])
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0121 : CutBatch := (.branch cutsR0X1T23Batch_part_0119
    cutsR0X1T23Batch_part_0120)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0122 : CutBatch := (.branch cutsR0X1T23Batch_part_0118
    cutsR0X1T23Batch_part_0121)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0123 : CutBatch := (.branch cutsR0X1T23Batch_part_0115
    cutsR0X1T23Batch_part_0122)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0124 : CutBatch := (.branch cutsR0X1T23Batch_part_0108
    cutsR0X1T23Batch_part_0123)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0125 : CutBatch := (.branch cutsR0X1T23Batch_part_0093
    cutsR0X1T23Batch_part_0124)
/-- Generated certificate helper. -/
noncomputable def cutsR0X1T23Batch_part_0126 : CutBatch := (.branch cutsR0X1T23Batch_part_0062
    cutsR0X1T23Batch_part_0125)

noncomputable def cutsR0X1T23Batch : CutBatch := cutsR0X1T23Batch_part_0126
/-- Ordered certificate data `cutsR0X1T23` for the quad cut6r0x1c case. -/
noncomputable def cutsR0X1T23 : List Nat := cutsR0X1T23Batch.toList

theorem ok_r0_x1_t16 :
    validCell 20 30 moves L0 L1 1 16 cutsR0X1T16 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 1 16
    cutsR0X1T16Batch (by decide +kernel)
theorem ok_r0_x1_t17 :
    validCell 20 30 moves L0 L1 1 17 cutsR0X1T17 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 1 17
    cutsR0X1T17Batch (by decide +kernel)
theorem ok_r0_x1_t18 :
    validCell 20 30 moves L0 L1 1 18 cutsR0X1T18 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 1 18
    cutsR0X1T18Batch (by decide +kernel)
theorem ok_r0_x1_t19 :
    validCell 20 30 moves L0 L1 1 19 cutsR0X1T19 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 1 19
    cutsR0X1T19Batch (by decide +kernel)
theorem ok_r0_x1_t20 :
    validCell 20 30 moves L0 L1 1 20 cutsR0X1T20 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 1 20
    cutsR0X1T20Batch (by decide +kernel)
theorem ok_r0_x1_t21 :
    validCell 20 30 moves L0 L1 1 21 cutsR0X1T21 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 1 21
    cutsR0X1T21Batch (by decide +kernel)
theorem ok_r0_x1_t22 :
    validCell 20 30 moves L0 L1 1 22 cutsR0X1T22 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 1 22
    cutsR0X1T22Batch (by decide +kernel)
theorem ok_r0_x1_t23 :
    validCell 20 30 moves L0 L1 1 23 cutsR0X1T23 = true := by
  exact validCell_of_batch 20 30 moves L0 L1 1 23
    cutsR0X1T23Batch (by decide +kernel)

end Sun273568.Quad.Prune6
