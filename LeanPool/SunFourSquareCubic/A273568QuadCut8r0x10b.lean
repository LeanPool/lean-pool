/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves8
public import LeanPool.SunFourSquareCubic.A273568QuadLayers8

/-! # Quad Cut8r0x10b -/

@[expose] public section

namespace Sun273568.Quad.Prune8
open Sun273568.Quad Sun273568.Quad.Lite



/-- Balanced list of cuts `cutsR0X10T8Batch` for the quad cut8r0x10b case. -/
noncomputable def cutsR0X10T8Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.leaf [
            902763, 4048487, 701769, 3846851, 3841743, 2398630, 2398822, 2660966, 2664038,
            4495981, 5151341, 4105837, 961028, 334532, 1481033, 963044, 1385168, 2825545,
            875106, 2825833, 2825834, 2924138])
          (.leaf [
            3884322, 4932930, 2835785, 1617474, 1912386, 869954, 2899526, 568905, 634441,
            1846857, 4834889, 4998729, 3972423, 3987978, 1875559, 5811522, 6049351, 6114887,
            5071431, 1617482, 2934082, 6084930]))
        (.branch
          (.leaf [
            5981578, 2687170, 655554, 2771138, 3987970, 3003913, 3881482, 2931210, 6183490,
            634306, 3037775, 3878594, 5036755, 3034690, 3509954, 3990214, 3968723, 1409346,
            1605954, 1769794, 2818374, 2916678])
          (.leaf [
            2939206, 5134922, 2939494, 3026242, 5129538, 6183234, 6178370, 5981770, 233929,
            761290, 899626, 806444, 164428, 758350, 3907242, 2989738, 908970, 761518, 2856626,
            758211, 4995619, 496195])))
      (.branch
        (.branch
          (.leaf [
            758339, 769603, 4087370, 5478050, 4562594, 765603, 4429090, 4560162, 367938,
            761154, 765250, 269641, 5610825, 3022153, 368969, 926025, 929097, 827881, 943657,
            1980970, 759362, 168521])
          (.leaf [
            3019337, 5117513, 3899978, 2949706, 1966666, 4021834, 1993290, 759458, 761506,
            765602, 235177, 366249, 368298, 2956970, 765610, 863914, 4021930, 4003506,
            2973362, 4828898, 3747561, 362218]))
        (.branch
          (.leaf [
            2950890, 863978, 723522, 233058, 728674, 3246754, 3377826, 4557474, 2820770,
            233122, 3509922, 3870370, 728738, 1772210, 854706, 5069490, 3378867, 3870387,
            4001459, 3874483, 4005555, 3747573])
          (.leaf [
            2968309, 633954, 4992291, 755139, 624163, 788003, 806435, 942633, 366306, 366313,
            595689, 857842, 830755, 2923849, 2939209, 820835, 1934947, 910947, 2939497,
            5090979, 2825897, 2825898]))))
    (.branch
      (.branch
        (.branch
          (.leaf [
            888499, 233794, 2229698, 133698, 67170, 2229858, 133730, 2229870, 133746, 723570,
            725618, 3379874, 2462370, 234154, 725682, 725683, 4035251, 196739, 524419, 655491,
            530563, 661635])
          (.leaf [
            671875, 434528, 570723, 337252, 537987, 533892, 435595, 3680676, 563683, 4760043,
            197155, 197156, 2365999, 404036, 666180, 668228, 332365, 337540, 665220, 666244,
            303755, 336523]))
        (.branch
          (.leaf [
            337547, 960140, 959121, 666258, 961170, 971410, 531139, 531140, 3680964, 967372,
            2632397, 957137, 961234, 961236, 5808481, 5147116, 4530880, 1712842, 565600,
            570720, 264554, 264682])
          (.leaf [
            5507563, 299680, 266944, 4526797, 529101, 3844809, 4458977, 4753889, 4459041,
            952879, 3842761, 697039, 5546272, 1608207, 303456, 435552, 567652, 4629888,
            564708, 264747, 1452740, 1585860])))
      (.branch
        (.branch
          (.leaf [
            336587, 3571843, 435556, 959876, 3414496, 297451, 303595, 566763, 2363936,
            2228772, 6193700, 3052068, 730373, 3061316, 2394595, 2360608, 2360864, 3409449,
            3999273, 6203977, 2655392, 2393381])
          (.leaf [
            5809637, 2939136, 1926600, 790626, 767266, 430402, 758082, 767298, 627011, 767305,
            790882, 790883, 761218, 793986, 810370, 787843, 755081, 758178, 790946, 810402,
            1839523, 758186]))
        (.branch
          (.leaf [
            790955, 810412, 806563, 793259, 924331, 942763, 430818, 791266, 800482, 791267,
            538345, 430826, 791275, 922347, 942827, 791277, 942837, 1954055, 977159, 955879,
            2785699, 1749539])
          (.leaf [
            3449385, 3842601, 4892201, 3053032, 3446415, 1746413, 4531488, 3449376, 5154345,
            3842607, 1614112, 1614313, 1754601, 968169, 2957568, 558368, 2957600, 1918240,
            1615337, 3999264, 2957856, 1386057])))))

/-- Ordered certificate data `cutsR0X10T8` for the quad cut8r0x10b case. -/
noncomputable def cutsR0X10T8 : List Nat := cutsR0X10T8Batch.toList
/-- Balanced list of cuts `cutsR0X10T9Batch` for the quad cut8r0x10b case. -/
noncomputable def cutsR0X10T9Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.leaf [
            431778, 1482434, 5846690, 2500640, 1648704, 2500832, 2500833, 4106466, 3061442,
            5147339, 3902156, 698400, 698592, 700640, 1747169, 964994, 964258, 969378, 756396,
            953004, 974508, 953036])
          (.leaf [
            974540, 428757, 756437, 953045, 964309, 974549, 5813673, 5816745, 2497056,
            2766381, 1448544, 1448561, 2988657, 1946225, 5158601, 3581645, 1487569, 3752225,
            5062945, 5842313, 1579425, 4109737, 4112809]))
        (.branch
          (.leaf [
            4113833, 3581641, 4105929, 3061453, 2952322, 6032962, 3783237, 2952802, 1923682,
            2952804, 663908, 860516, 872804, 500427, 2755714, 724098, 741506, 2969730, 874626,
            2738498, 1788226, 1853762, 3951938])
          (.leaf [
            3955010, 3739202, 2723394, 2756162, 2738754, 2771522, 2902594, 6049346, 3953218,
            265796, 2756164, 664132, 2738762, 1854026, 2903626, 605899, 368996, 666980,
            863588, 100868, 363012, 364036, 100964])))
      (.branch
        (.branch
          (.leaf [
            854628, 100976, 265860, 364164, 659076, 691844, 369284, 664196, 696964, 667268,
            700036, 709252, 707210, 805514, 808586, 369291, 598667, 664203, 601739, 667275,
            674443, 364176])
          (.leaf [
            264900, 3007905, 5021217, 2804391, 2925230, 724450, 722407, 742919, 2838054,
            3984934, 839334, 3970734, 2936497, 691682, 3988134, 3988145, 6076973, 1958541,
            5035566, 2921891, 942240, 979104, 979136]))
        (.branch
          (.leaf [
            927941, 4106437, 979141, 937478, 839238, 943782, 923312, 970470, 976614, 839410,
            731330, 829894, 633414, 333390, 740966, 839270, 970342, 5036646, 973414, 976486,
            824942, 628338, 633574])
          (.leaf [
            830182, 830190, 633586, 839411, 3018338, 3968614, 632002, 632546, 665314, 3821282,
            632550, 829158, 4079205, 3777253, 926437, 4083429, 3777258, 2722946, 1723522,
            1985858, 1988930, 1985861, 1904100]))))
    (.branch
      (.branch
        (.branch
          (.leaf [
            4083426, 4084450, 1724132, 2936554, 937706, 943850, 2931242, 3984710, 637482,
            839210, 2941486, 2924998, 1923685, 860901, 2728678, 470177, 634017, 637089,
            637249, 637253, 2728100, 860324])
          (.leaf [
            871588, 2728260, 867941, 4995716, 3314083, 2561444, 6066637, 1216643, 2887811,
            1840259, 890273, 2888099, 791971, 168356, 790948, 910721, 3280259, 823684,
            3989892, 842340, 910956, 790156, 728819]))
        (.branch
          (.leaf [
            2929388, 841858, 831880, 824034, 832232, 791268, 2921188, 809700, 844516, 844524,
            233602, 725122, 728194, 1770786, 133442, 887106, 889154, 756040, 230786, 787842,
            1934722, 793986, 892290])
          (.leaf [
            909698, 755081, 908682, 789154, 791266, 758506, 810732, 1783076, 1478980, 1848714,
            798378, 1839850, 4985485, 725647, 823748, 4760871, 4760999, 5809577, 4105641,
            2988641, 4040295, 4761287, 4765385])))
      (.branch
        (.branch
          (.leaf [
            6211273, 5809869, 3057357, 5813965, 3065549, 4801249, 2704105, 2802409, 2804457,
            1939488, 1939712, 2988289, 2999559, 5813544, 668968, 673064, 3814824, 665001,
            669097, 672169, 673193, 971177, 5063169])
          (.leaf [
            5916168, 672265, 6111753, 673289, 6112777, 872969, 971273, 5171721, 3064333,
            3065357, 3068429, 1940000, 2497057, 2988577, 6140449, 3578408, 4037160, 6141480,
            3002920, 669225, 1940064, 2955873, 1960545]))
        (.branch
          (.leaf [
            4037224, 6104681, 5162704, 1950433, 1952481, 5780776, 4768040, 5780904, 4768168,
            4866472, 4768264, 4866568, 959881, 4105932, 3578400, 3483337, 4106953, 969097,
            599465, 607657, 599468, 2970160, 5809769])
          (.leaf [
            599657, 607849, 599660, 599661, 607853, 5064304, 2955889, 969449, 969452, 3483241,
            5161705, 5161712, 3442080, 427424, 3442089, 2622889, 5801385, 3573280, 3573293,
            435904, 4856368, 563824, 1615136])))))

/-- Ordered certificate data `cutsR0X10T9` for the quad cut8r0x10b case. -/
noncomputable def cutsR0X10T9 : List Nat := cutsR0X10T9Batch.toList
/-- Balanced list of cuts `cutsR0X10T10Batch` for the quad cut8r0x10b case. -/
noncomputable def cutsR0X10T10Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              2701376, 2702048, 2696930, 3057378, 3750626, 4111074, 5163746, 3909356, 761589,
              764661, 660867, 297380, 969250, 3057250, 4115138, 2689745])
            (.leaf [
              3050193, 3066577, 665315, 674545, 969457, 971505, 3066614, 470080, 601152,
              369762, 370050, 5543299, 1414531, 1418627, 368098, 601632, 601634]))
          (.branch
            (.leaf [
              601792, 601794, 601809, 1351394, 1515234, 1646306, 303523, 2400867, 303725,
              300707, 337581, 3744467, 337653, 1378856, 371072, 3911047])
            (.leaf [
              371244, 602784, 3057249, 3057377, 133540, 969317, 166596, 232132, 1283780,
              1646277, 958149, 969413, 2689747, 953043, 4115155, 3748449, 675340])))
        (.branch
          (.branch
            (.leaf [
              638477, 303696, 1647205, 3738223, 1352304, 1712752, 1713776, 3738319, 2699881,
              2699977, 6206153, 3066569, 1651411, 3066377, 5744006, 4115152])
            (.leaf [
              605574, 6206057, 3066473, 1654245, 4497921, 500229, 3001029, 4124362, 1542628,
              400515, 302243, 302659, 302661, 403043, 302819, 663267, 302821]))
          (.branch
            (.leaf [
              302834, 597750, 2690176, 5032324, 3002819, 2990798, 3975725, 3984068, 6212324,
              3066250, 2735587, 597484, 630252, 5884396, 499181, 3000645])
            (.leaf [
              3066570, 1654240, 5917162, 5908067, 969412, 4104915, 675203, 4115148, 232143,
              597711, 1283663, 3056241, 2771569, 3066481, 2019953, 3002691, 2759043]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              4868490, 3068298, 894371, 301635, 891587, 3742412, 957132, 269010, 5737600,
              965763, 2690368, 3068227, 978243, 4099396, 900515, 895402])
            (.leaf [
              5086669, 826860, 961226, 497760, 498144, 498147, 629219, 661987, 2768355,
              675299, 675308, 3411140, 4001380, 691428, 804130, 869668, 626279]))
          (.branch
            (.leaf [
              2840039, 2788844, 1802927, 2935010, 3607810, 3844480, 1739239, 1149416, 756200,
              757224, 2460199, 1646016, 1646018, 595399, 4890080, 3033760])
            (.leaf [
              1646254, 6184612, 458976, 590048, 688352, 604384, 688615, 5708864, 728546,
              721383, 754151, 2873831, 5709312, 695808, 702976, 5709314, 728578])))
        (.branch
          (.branch
            (.leaf [
              735746, 742919, 775687, 776711, 695823, 728591, 761359, 742927, 775695, 776719,
              5709344, 761519, 761520, 5872705, 728577, 335393])
            (.leaf [
              2465313, 728609, 371233, 731681, 732705, 330276, 728624, 264772, 267844,
              2856516, 762436, 762447, 2790980, 2872900, 1772178, 2821778, 4958756]))
          (.branch
            (.leaf [
              707232, 531488, 4791328, 606240, 531904, 531905, 941541, 3750562, 466608,
              466609, 524768, 535022, 3025390, 934382, 2701984, 3025582, 3025583])
            (.leaf [
              936624, 2687424, 601537, 917984, 925184, 941573, 941583, 597536, 604704, 597537,
              5847586, 600622, 5709472, 932512, 597681, 604849, 335524])))))
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              3473902, 4063726, 1649326, 1985198, 3029474, 3029666, 5061295, 3029679, 1606114,
              264516, 4006564, 4459178, 4655786, 4661930, 3032546, 1318566])
            (.leaf [
              1311046, 2818374, 1777990, 5409354, 2460234, 5999178, 4560458, 4953674, 2862666,
              5705292, 1806927, 3510865, 2460298, 4927114, 3510929, 3279506, 3280530]))
          (.branch
            (.leaf [
              1412754, 2462354, 464266, 5997034, 1416746, 1519146, 2263105, 2328641, 4428865,
              1212513, 1540193, 1545313, 2163009, 5964097, 2328897, 5966145])
            (.leaf [
              5971265, 1212739, 360771, 365891, 164419, 361027, 492099, 366147, 497219,
              503363, 66122, 164426, 361034, 459338, 754250, 1509962, 1513034])))
        (.branch
          (.branch
            (.leaf [
              470602, 1817162, 4657745, 465985, 636993, 735297, 3886145, 1673346, 740513,
              740514, 773284, 5867585, 631237, 233057, 495201, 499297])
            (.leaf [
              101025, 232097, 233121, 232098, 2957989, 233139, 855731, 622689, 720993, 638049,
              736353, 740449, 491841, 1542465, 1547585, 1785153, 491843]))
          (.branch
            (.leaf [
              721219, 736579, 1671489, 1673537, 630081, 1685825, 5978433, 1789249, 740677,
              232961, 2558274, 1554849, 1817002, 1540641, 1547809, 1554977])
            (.leaf [
              1554989, 1215041, 1509953, 1542721, 1513025, 1545793, 1555009, 1215042, 1555021,
              1817165, 1818189, 1555025, 3277443, 5541312, 2027651, 5743744, 2008193]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              2755904, 900580, 960065, 960068, 2755968, 4033930, 2696928, 4111940, 331072,
              658922, 295492, 492100, 295140, 524516, 533732, 665924])
            (.leaf [
              671204, 502468, 666308, 928452, 671428, 933572, 3035844, 671439, 1979523,
              3002688, 4033920, 3002752, 978308, 900516, 953836, 931395, 435780]))
          (.branch
            (.leaf [
              3024452, 505412, 931396, 933444, 894688, 894692, 960228, 978660, 978668, 673295,
              2393280, 664769, 2892993, 5001409, 795937, 3941670])
            (.leaf [
              2393632, 3442214, 668367, 671044, 671012, 2637124, 2500937, 2599241, 2295136,
              1579364, 534890, 6035936, 2759140, 668137, 132640, 1836576, 791072])))
        (.branch
          (.branch
            (.leaf [
              1540644, 1573412, 1588772, 2637354, 1574443, 2501097, 2501098, 3671584, 3950152,
              2501193, 2501194, 3549775, 3942991, 4993615, 3441990, 402761])
            (.leaf [
              2958665, 864585, 3953126, 2958889, 2393642, 3671594, 3999274, 2631210, 5056042,
              787616, 1836224, 787653, 786693, 337225, 862537, 2958793, 5056046]))
          (.branch
            (.leaf [
              4868620, 570760, 607756, 1945889, 6214156, 3718470, 3065354, 4760902, 4998472,
              876873, 975177, 2025801, 2025865, 4007306, 3057034, 3074442, 975593])
            (.leaf [
              975594, 969452, 793320, 2899238, 501062, 795974, 2899270, 2899273, 867657,
              1852712, 672304, 1615142, 533824, 534048, 197824, 5056800, 2950464]))))))

/-- Ordered certificate data `cutsR0X10T10` for the quad cut8r0x10b case. -/
noncomputable def cutsR0X10T10 : List Nat := cutsR0X10T10Batch.toList
/-- Balanced list of cuts `cutsR0X10T11Batch` for the quad cut8r0x10b case. -/
noncomputable def cutsR0X10T11Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.leaf [
            564385, 563557, 596325, 607589, 561573, 596453, 526895, 592431, 606767, 201285,
            561733, 563781, 563787, 528973, 561741, 574029, 4725327, 529069, 672433, 529074,
            590304, 360935, 133679, 594479])
          (.leaf [
            133807, 363183, 365231, 133809, 528877, 2630215, 2630311, 2630322, 532135,
            1683552, 393376, 400547, 1711267, 1716387, 622816, 629987, 229605, 590053,
            2694373, 1638757, 1311079, 590183, 1900903, 1646951, 870759]))
        (.branch
          (.leaf [
            623072, 1638885, 590311, 623079, 4835815, 66027, 1638891, 675331, 3777031,
            1716771, 1716773, 860711, 264747, 854571, 664112, 398912, 860743, 860747, 402001,
            860753, 864849, 671271, 1548807, 2735623])
          (.leaf [
            864803, 4018723, 1548839, 166444, 3646000, 674501, 4597283, 2759377, 497960,
            399910, 498385, 671441, 2531552, 2531840, 1483271, 434528, 434535, 434699,
            1881184, 3410641, 196768, 235683, 661667, 596132, 655589])))
      (.branch
        (.branch
          (.leaf [
            196960, 596324, 196965, 197088, 596452, 197093, 197099, 531012, 4694702, 5086273,
            6115651, 6098282, 6120842, 6115786, 3784160, 2363040, 4694688, 3777184, 5742247,
            5743271, 2735791, 3781728, 2362720, 675491])
          (.leaf [
            659114, 1314475, 166604, 4076212, 2995651, 4464071, 4693447, 5053895, 4694471,
            1909191, 5512878, 3041635, 5914048, 4066987, 1972583, 1973607, 568905, 667209,
            673353, 464486, 4461926, 695655, 696679, 1283691, 694919]))
        (.branch
          (.leaf [
            4037255, 906887, 905865, 3608260, 3035523, 668768, 2602464, 669152, 671200,
            5912035, 4858570, 1980067, 1619623, 1984171, 664263, 2771663, 663879, 4699656,
            4626984, 5815592, 2529536, 3971328, 5027072, 2667776, 3982592])
          (.leaf [
            835875, 2529696, 3709344, 2667936, 563624, 1582176, 1884256, 2163904, 1574080,
            1575104, 1586592, 3948966, 1837574, 5670432, 4732448, 3679651, 1619371, 4765355,
            1619629, 1579565, 930947, 1482084, 1482148, 1482155, 564651]))))
    (.branch
      (.branch
        (.branch
          (.leaf [
            2529408, 4069504, 5125248, 1982595, 200964, 299268, 301316, 201060, 233828,
            528740, 2333028, 1579364, 1580388, 2298216, 2897376, 2897440, 430628, 528932,
            538148, 1577515, 3936811, 1851947, 926851, 4077088])
          (.leaf [
            942624, 922148, 931364, 2897472, 964164, 6043217, 3277448, 807503, 3277352,
            2949672, 2953768, 807499, 669262, 2012750, 971342, 2949768, 2953864, 2130577,
            2228881, 2949777, 2229905, 3999377, 2953873, 3989172, 3880595]))
        (.branch
          (.leaf [
            3922579, 3988115, 636289, 4077196, 3038900, 3775944, 2867777, 532040, 770657,
            2998881, 6151777, 770674, 2867873, 2465448, 532136, 4824744, 536232, 5877416,
            3785384, 3031724, 2727598, 1580722, 2867890, 770739, 4054721])
          (.leaf [
            630472, 1679054, 3907282, 909011, 1679061, 3907285, 1822421, 1687944, 1684940,
            1586796, 1688236, 1986220, 234179, 1938115, 892611, 922339, 934636, 934645,
            907362, 892258, 5878152, 400971, 4076204, 401074, 3982055])))
      (.branch
        (.branch
          (.leaf [
            2634482, 3542368, 4076203, 1576672, 1585888, 2494187, 3977972, 4627905, 892353,
            1947073, 5086658, 433612, 400972, 401068, 925356, 901698, 925059, 3775880, 597443,
            630344, 433740, 630348, 636492, 433742])
          (.leaf [
            429710, 937056, 630016, 231682, 755970, 761090, 937344, 232002, 428610, 433730,
            887364, 232008, 537826, 796931, 806147, 1684867, 800131, 1979779, 806275, 942467,
            806280, 538178, 436803, 797251, 800323]))
        (.branch
          (.leaf [
            538183, 797256, 800332, 887105, 463236, 690753, 461386, 789098, 1181420, 460524,
            463596, 1682694, 896326, 1683110, 634248, 637388, 1587788, 536236, 634540, 929452,
            1981164, 466670, 925429, 5907849, 572841])
          (.leaf [
            2398921, 956936, 6200008, 6200016, 807338, 2533934, 2598509, 574064, 1720944,
            673392, 2632305, 501389, 501395, 432846, 1851117, 574192, 1852144, 804592,
            1588979, 573171, 574195, 787782, 802218, 3949062, 3817066])))))

/-- Ordered certificate data `cutsR0X10T11` for the quad cut8r0x10b case. -/
noncomputable def cutsR0X10T11 : List Nat := cutsR0X10T11Batch.toList
/-- Balanced list of cuts `cutsR0X10T12Batch` for the quad cut8r0x10b case. -/
noncomputable def cutsR0X10T12BatchPart0000 : CutBatch := (.leaf [
                3545285, 1644741, 2726085, 2732229, 3821004, 3814883, 3814892, 5673157,
                438469, 2797765, 4895941, 266821, 3838533, 696901, 3838534])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0001 : CutBatch := (.leaf [
                600129, 469153, 600577, 600578, 436517, 1651206, 472449, 4792898, 954956,
                5092579, 898439, 3582346, 1943946, 3608773, 6131909, 3848389])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0002 : CutBatch := (.branch
    cutsR0X10T12BatchPart0000 cutsR0X10T12BatchPart0001)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0003 : CutBatch := (.leaf [
                1947845, 6149317, 659877, 4886949, 709029, 4886950, 131685, 459365, 463461,
                463462, 758374, 768614, 889226, 602242, 2804933, 2019046])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0004 : CutBatch := (.leaf [
                3346629, 2429125, 1382597, 3840197, 1180229, 197189, 1638981, 1737285,
                1249861, 1643077, 1645125, 1743429, 1755717, 1249862, 1743430, 2963653])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0005 : CutBatch := (.branch
    cutsR0X10T12BatchPart0003 cutsR0X10T12BatchPart0004)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0006 : CutBatch := (.branch
    cutsR0X10T12BatchPart0002 cutsR0X10T12BatchPart0005)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0007 : CutBatch := (.leaf [
                911557, 623333, 3782853, 3852485, 600261, 469285, 403750, 2429349, 4893093,
                332198, 561574, 567718, 698790, 705958, 5837382, 2804294])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0008 : CutBatch := (.leaf [
                692813, 675301, 640486, 2729420, 1713612, 626018, 1689986, 1579649, 5840578,
                2704066, 4856515, 3742412, 5905100, 5917388, 1579732, 1642210])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0009 : CutBatch := (.branch
    cutsR0X10T12BatchPart0007 cutsR0X10T12BatchPart0008)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0010 : CutBatch := (.leaf [
                2701036, 4624111, 1645302, 3774924, 4856268, 669379, 669388, 4790658, 2700876,
                429377, 3749251, 569666, 569826, 438762, 569834, 4629057])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0011 : CutBatch := (.leaf [
                4596290, 4796994, 4592202, 4624970, 4633162, 964172, 969292, 438863, 1480867,
                1481093, 694661, 4896133, 268741, 694725, 696773, 1743308])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0012 : CutBatch := (.branch
    cutsR0X10T12BatchPart0010 cutsR0X10T12BatchPart0011)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0013 : CutBatch := (.branch
    cutsR0X10T12BatchPart0009 cutsR0X10T12BatchPart0012)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0014 : CutBatch := (.branch
    cutsR0X10T12BatchPart0006 cutsR0X10T12BatchPart0013)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0015 : CutBatch := (.leaf [
                1757644, 430668, 660044, 669260, 2529377, 2529665, 2704098, 5774070, 134895,
                430831, 3780108, 5604745, 525737, 5980649, 536073])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0016 : CutBatch := (.leaf [
                3878409, 737801, 3031561, 1989129, 3883535, 3981839, 3987983, 842320, 2623209,
                5965545, 5980905, 2835184, 1674503, 1871111, 1887495, 4066599])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0017 : CutBatch := (.branch
    cutsR0X10T12BatchPart0015 cutsR0X10T12BatchPart0016)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0018 : CutBatch := (.leaf [
                1871368, 2625033, 3018249, 3968583, 1871432, 3968592, 4082983, 4828553,
                1578213, 4719714, 4723938, 3310978, 1283458, 1676450, 806082, 234818])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0019 : CutBatch := (.leaf [
                3773762, 630082, 628037, 3020101, 937285, 2921799, 755017, 809154, 3989730,
                6052226, 809350, 5604643, 2589987, 2600227, 824839, 759306])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0020 : CutBatch := (.branch
    cutsR0X10T12BatchPart0018 cutsR0X10T12BatchPart0019)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0021 : CutBatch := (.branch
    cutsR0X10T12BatchPart0017 cutsR0X10T12BatchPart0020)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0022 : CutBatch := (.leaf [
                824842, 923146, 2940426, 3038730, 6186506, 2721315, 5033514, 821570, 2722115,
                5036522, 5134826, 821794, 2164259, 2722339, 2722346, 2918954])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0023 : CutBatch := (.leaf [
                789730, 6084930, 5134922, 6183503, 1992007, 722505, 1772106, 1870410, 1890890,
                67153, 820817, 821841, 5975785, 722674, 1115234, 526434])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0024 : CutBatch := (.branch
    cutsR0X10T12BatchPart0022 cutsR0X10T12BatchPart0023)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0025 : CutBatch := (.leaf [
                1115682, 5610889, 5128719, 3444107, 3753538, 4081218, 4082242, 4798178,
                3346156, 3749250, 2693507, 3441024, 2523523, 2752899, 3244427, 3441035])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0026 : CutBatch := (.leaf [
                3015232, 3445088, 3741794, 303458, 861249, 861569, 5055874, 4860298, 2531786,
                6108620, 6173760, 3571808, 4626818, 2294147, 6165056, 927296])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0027 : CutBatch := (.branch
    cutsR0X10T12BatchPart0025 cutsR0X10T12BatchPart0026)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0028 : CutBatch := (.branch
    cutsR0X10T12BatchPart0024 cutsR0X10T12BatchPart0027)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0029 : CutBatch := (.branch
    cutsR0X10T12BatchPart0021 cutsR0X10T12BatchPart0028)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0030 : CutBatch := (.branch
    cutsR0X10T12BatchPart0014 cutsR0X10T12BatchPart0029)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0031 : CutBatch := (.leaf [
                931392, 6174274, 2523715, 2392652, 328268, 337484, 436812, 927310, 4076640,
                923746, 4076642, 2197899, 2394507, 3041731, 2394699])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0032 : CutBatch := (.leaf [
                2962530, 3279168, 4622656, 661827, 5308768, 3443040, 65920, 3015040, 4491648,
                4622720, 919936, 4072832, 4076928, 5052802, 1972610, 2962818])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0033 : CutBatch := (.branch
    cutsR0X10T12BatchPart0031 cutsR0X10T12BatchPart0032)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0034 : CutBatch := (.leaf [
                931202, 3041666, 661898, 931264, 865730, 1993154, 931276, 944588, 4495916,
                858668, 6104620, 66112, 133696, 297536, 428608, 133706])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0035 : CutBatch := (.leaf [
                428618, 922240, 660106, 3035788, 4856194, 4760013, 2294316, 2392620, 5808686,
                5064238, 701536, 939104, 938082, 298336, 691552, 2794848])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0036 : CutBatch := (.branch
    cutsR0X10T12BatchPart0034 cutsR0X10T12BatchPart0035)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0037 : CutBatch := (.branch
    cutsR0X10T12BatchPart0033 cutsR0X10T12BatchPart0036)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0038 : CutBatch := (.leaf [
                298368, 429440, 691584, 2794880, 2798976, 701827, 708995, 5933451, 691595,
                2794891, 3576224, 538019, 298432, 691648, 921024, 697792])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0039 : CutBatch := (.leaf [
                939456, 704963, 868803, 934339, 873923, 939459, 298443, 691659, 697803,
                298444, 691660, 2794956, 573901, 134688, 298528, 429600])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0040 : CutBatch := (.branch
    cutsR0X10T12BatchPart0038 cutsR0X10T12BatchPart0039)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0041 : CutBatch := (.leaf [
                822816, 430624, 435744, 833056, 432674, 865827, 3244587, 4492843, 4394540,
                2395692, 429612, 432684, 435756, 430637, 265774, 298542])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0042 : CutBatch := (.leaf [
                855598, 3449390, 134720, 298560, 429632, 538179, 98891, 100939, 298571,
                100940, 298572, 429644, 430669, 528973, 538189, 298574])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0043 : CutBatch := (.branch
    cutsR0X10T12BatchPart0041 cutsR0X10T12BatchPart0042)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0044 : CutBatch := (.branch
    cutsR0X10T12BatchPart0040 cutsR0X10T12BatchPart0043)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0045 : CutBatch := (.branch
    cutsR0X10T12BatchPart0037 cutsR0X10T12BatchPart0044)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0046 : CutBatch := (.leaf [
                527950, 534094, 98897, 5374545, 426577, 134737, 298577, 429649, 4493905,
                430673, 435793, 3969440, 4723115, 3014752, 3974880])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0047 : CutBatch := (.leaf [
                3580642, 2395884, 3581676, 1614573, 1876717, 2934509, 3449582, 1615602,
                524643, 131627, 299563, 524867, 1573451, 4627170, 505581, 1619693])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0048 : CutBatch := (.branch
    cutsR0X10T12BatchPart0046 cutsR0X10T12BatchPart0047)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0049 : CutBatch := (.leaf [
                573165, 301809, 829169, 3683746, 662060, 823853, 2930413, 2532737, 4863203,
                832739, 839907, 1877088, 4753760, 4109706, 4491808, 2427274])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0050 : CutBatch := (.leaf [
                3075395, 4039303, 65568, 2662624, 3075299, 2361696, 2662752, 65889, 2662759,
                5080426, 1313312, 3449376, 1346083, 2663104, 2663111, 4039367])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0051 : CutBatch := (.branch
    cutsR0X10T12BatchPart0049 cutsR0X10T12BatchPart0050)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0052 : CutBatch := (.branch
    cutsR0X10T12BatchPart0048 cutsR0X10T12BatchPart0051)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0053 : CutBatch := (.leaf [
                4048583, 3711691, 4039371, 4048587, 4049123, 5163235, 1656423, 5146721,
                2361568, 5146849, 5052642, 2951395, 4032739, 3008739, 977123, 2991363])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0054 : CutBatch := (.leaf [
                3008835, 977219, 2787683, 4458855, 1608039, 2984295, 5080424, 4463143,
                2398760, 4753003, 5013632, 6075840, 832963, 878019, 264746, 297515])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0055 : CutBatch := (.branch
    cutsR0X10T12BatchPart0053 cutsR0X10T12BatchPart0054)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0056 : CutBatch := (.leaf [
                3449387, 1608320, 3803786, 1608331, 3441312, 3572384, 3581600, 3441323,
                2392748, 3572396, 3581612, 4051171, 427328, 2531655, 893255, 4104519])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0057 : CutBatch := (.leaf [
                3061063, 33120, 66912, 558432, 263530, 2762115, 2991491, 3002759, 3068295,
                5172615, 4030859, 3580128, 432455, 4622688, 898403, 2531687])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0058 : CutBatch := (.branch
    cutsR0X10T12BatchPart0056 cutsR0X10T12BatchPart0057)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0059 : CutBatch := (.branch
    cutsR0X10T12BatchPart0055 cutsR0X10T12BatchPart0058)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0060 : CutBatch := (.branch
    cutsR0X10T12BatchPart0052 cutsR0X10T12BatchPart0059)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0061 : CutBatch := (.branch
    cutsR0X10T12BatchPart0045 cutsR0X10T12BatchPart0060)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0062 : CutBatch := (.branch
    cutsR0X10T12BatchPart0030 cutsR0X10T12BatchPart0061)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0063 : CutBatch := (.leaf [
                427370, 5092714, 2958883, 910432, 832640, 910464, 432258, 832643, 910467,
                887104, 889152, 898368, 432452, 891204, 5081440])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0064 : CutBatch := (.leaf [
                2982244, 887146, 1245572, 2982276, 432516, 891268, 6141316, 891274, 559648,
                199210, 3716704, 6141536, 6145632, 6141548, 4043840, 2995330])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0065 : CutBatch := (.branch
    cutsR0X10T12BatchPart0063 cutsR0X10T12BatchPart0064)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0066 : CutBatch := (.leaf [
                889088, 1946882, 196868, 1474820, 884996, 2529540, 2988292, 1249608, 1478984,
                1481032, 435552, 2995554, 1474920, 885096, 1946984, 570816])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0067 : CutBatch := (.leaf [
                898496, 902592, 898498, 906691, 911811, 1947076, 898504, 701899, 5092811,
                197156, 4391464, 66091, 1475140, 1475144, 426571, 435787])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0068 : CutBatch := (.branch
    cutsR0X10T12BatchPart0066 cutsR0X10T12BatchPart0067)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0069 : CutBatch := (.branch
    cutsR0X10T12BatchPart0065 cutsR0X10T12BatchPart0068)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0070 : CutBatch := (.leaf [
                2995810, 874083, 1960547, 898664, 702059, 5101163, 570990, 702062, 4011630,
                5092974, 706158, 869998, 902766, 874094, 4057710, 1918577])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0071 : CutBatch := (.leaf [
                4057186, 5105890, 299264, 435456, 1179908, 4624644, 889156, 1914183, 33128,
                427368, 2662816, 5100963, 2662823, 2662944, 2662951, 6103591])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0072 : CutBatch := (.branch
    cutsR0X10T12BatchPart0070 cutsR0X10T12BatchPart0071)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0073 : CutBatch := (.leaf [
                5064231, 33320, 4489768, 33323, 911970, 3716711, 865895, 869991, 911975,
                427624, 865898, 911978, 1476203, 1934955, 902765, 558705])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0074 : CutBatch := (.leaf [
                853617, 428256, 4327776, 2363744, 1479012, 1937764, 428391, 430528, 758208,
                767424, 911810, 430532, 889284, 865735, 898503, 911815])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0075 : CutBatch := (.branch
    cutsR0X10T12BatchPart0073 cutsR0X10T12BatchPart0074)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0076 : CutBatch := (.branch
    cutsR0X10T12BatchPart0072 cutsR0X10T12BatchPart0075)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0077 : CutBatch := (.branch
    cutsR0X10T12BatchPart0069 cutsR0X10T12BatchPart0076)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0078 : CutBatch := (.leaf [
                430536, 430539, 889291, 1947204, 898631, 4044363, 4044366, 888960, 200964,
                5171426, 4464160, 911906, 894499, 911907, 893479])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0079 : CutBatch := (.leaf [
                911911, 236072, 302632, 891434, 911914, 886315, 893483, 893485, 1746499,
                1912130, 4042050, 3512648, 5090658, 2993514, 2361760, 4753824])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0080 : CutBatch := (.branch
    cutsR0X10T12BatchPart0078 cutsR0X10T12BatchPart0079)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0081 : CutBatch := (.leaf [
                4458919, 4753831, 2984359, 2328800, 3415264, 269664, 269671, 892263, 5611880,
                3710496, 2367015, 5053991, 3449384, 230955, 269867, 2363616])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0082 : CutBatch := (.leaf [
                889159, 954695, 4327783, 2363751, 889194, 4052555, 2787680, 2787712, 1350092,
                868813, 301614, 858670, 301806, 701504, 2789728, 3003744])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0083 : CutBatch := (.branch
    cutsR0X10T12BatchPart0081 cutsR0X10T12BatchPart0082)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0084 : CutBatch := (.branch
    cutsR0X10T12BatchPart0080 cutsR0X10T12BatchPart0083)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0085 : CutBatch := (.leaf [
                1935744, 1935755, 889248, 6141344, 898468, 434602, 889259, 1947052, 3003840,
                893389, 501291, 299595, 702048, 906848, 702050, 898669])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0086 : CutBatch := (.leaf [
                2907233, 810657, 761506, 774819, 3953315, 810659, 2867905, 6004418, 761557,
                3777921, 6167243, 639265, 901409, 904481, 5544289, 891265])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0087 : CutBatch := (.branch
    cutsR0X10T12BatchPart0085 cutsR0X10T12BatchPart0086)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0088 : CutBatch := (.leaf [
                904577, 904585, 806561, 891585, 901825, 1279683, 538313, 898761, 901833,
                891596, 3684066, 6169952, 1582657, 3677762, 3743298, 2703938])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0089 : CutBatch := (.leaf [
                3752690, 132192, 918720, 3346784, 921952, 924000, 629120, 629408, 924320,
                937632, 924331, 629420, 664965, 232005, 297541, 302661])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0090 : CutBatch := (.branch
    cutsR0X10T12BatchPart0088 cutsR0X10T12BatchPart0089)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0091 : CutBatch := (.branch
    cutsR0X10T12BatchPart0087 cutsR0X10T12BatchPart0090)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0092 : CutBatch := (.branch
    cutsR0X10T12BatchPart0084 cutsR0X10T12BatchPart0091)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0093 : CutBatch := (.branch
    cutsR0X10T12BatchPart0077 cutsR0X10T12BatchPart0092)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0094 : CutBatch := (.leaf [
                2631243, 3674859, 1577709, 526530, 301440, 737698, 525734, 2635501, 3982061,
                4121319, 5083366, 856294, 911590, 299270, 856326])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0095 : CutBatch := (.leaf [
                861446, 856327, 954631, 5171463, 626951, 4115719, 4124391, 4124394, 6114567,
                911686, 5171528, 859622, 892390, 911846, 912006, 4057735])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0096 : CutBatch := (.branch
    cutsR0X10T12BatchPart0094 cutsR0X10T12BatchPart0095)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0097 : CutBatch := (.leaf [
                4057738, 912015, 892646, 2989807, 888490, 633058, 2728199, 958727, 726658,
                4003466, 5574306, 2828962, 6204071, 978602, 1507426, 3614114])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0098 : CutBatch := (.leaf [
                3615138, 3848611, 4045219, 1714599, 2992551, 1954215, 4040333, 1508066,
                1508067, 1948387, 1948397, 2992455, 1384674, 6105314, 1942952, 6104706])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0099 : CutBatch := (.branch
    cutsR0X10T12BatchPart0097 cutsR0X10T12BatchPart0098)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0100 : CutBatch := (.branch
    cutsR0X10T12BatchPart0096 cutsR0X10T12BatchPart0099)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0101 : CutBatch := (.leaf [
                2828770, 2433511, 4039144, 4924047, 5055119, 731823, 862895, 5069487, 333218,
                365986, 6095586, 4005607, 5086951, 5106407, 5106410, 4008258])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0102 : CutBatch := (.leaf [
                4008263, 1351744, 567623, 4015431, 4048199, 3065159, 567719, 2993576, 567722,
                2992554, 2999722, 4763051, 4894123, 5538370, 1318528, 269959])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0103 : CutBatch := (.branch
    cutsR0X10T12BatchPart0101 cutsR0X10T12BatchPart0102)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0104 : CutBatch := (.leaf [
                2463970, 863458, 3447042, 366850, 366855, 368903, 2466151, 2665831, 2993511,
                1647015, 1656231, 1952167, 494914, 636423, 3643018, 734864])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0105 : CutBatch := (.leaf [
                898704, 907920, 2592418, 495274, 822954, 835242, 734896, 898736, 907952,
                505524, 734900, 898740, 2834100, 900788, 907956, 4116167])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0106 : CutBatch := (.branch
    cutsR0X10T12BatchPart0104 cutsR0X10T12BatchPart0105)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0107 : CutBatch := (.branch
    cutsR0X10T12BatchPart0103 cutsR0X10T12BatchPart0106)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0108 : CutBatch := (.branch
    cutsR0X10T12BatchPart0100 cutsR0X10T12BatchPart0107)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0109 : CutBatch := (.leaf [
                1545930, 4101834, 2014922, 1545940, 503509, 2728583, 5066375, 5058208, 953671,
                970247, 233127, 855719, 859815, 2019024, 1912512])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0110 : CutBatch := (.leaf [
                1920711, 4041186, 5053927, 567618, 4041026, 902466, 568674, 3473826, 557474,
                721314, 1966498, 567714, 2828706, 1976738, 738722, 935330])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0111 : CutBatch := (.branch
    cutsR0X10T12BatchPart0109 cutsR0X10T12BatchPart0110)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0112 : CutBatch := (.leaf [
                940450, 562603, 728544, 4038119, 2992618, 3877357, 729728, 728800, 557794,
                721634, 739042, 902882, 908002, 902890, 562923, 693995])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0113 : CutBatch := (.leaf [
                706283, 164589, 557805, 721645, 562925, 726765, 739053, 1744623, 728815,
                1908463, 743151, 1922799, 1955567, 875247, 908015, 1960687])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0114 : CutBatch := (.branch
    cutsR0X10T12BatchPart0112 cutsR0X10T12BatchPart0113)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0115 : CutBatch := (.branch
    cutsR0X10T12BatchPart0111 cutsR0X10T12BatchPart0114)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0116 : CutBatch := (.leaf [
                875252, 873952, 906730, 2793824, 5972384, 3476898, 264616, 4937184, 4937280,
                742991, 885986, 361826, 263527, 1613280, 1614304, 296418])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0117 : CutBatch := (.leaf [
                886242, 4040162, 230887, 263655, 591335, 853479, 886247, 2366951, 597479,
                598503, 4039143, 870887, 903655, 3449320, 1951210, 3409387])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0118 : CutBatch := (.branch
    cutsR0X10T12BatchPart0116 cutsR0X10T12BatchPart0117)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0119 : CutBatch := (.leaf [
                558571, 689643, 1614315, 1754603, 1614317, 598509, 696813, 607725, 706029,
                707053, 33346, 296514, 3835467, 688717, 296527, 689743])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0120 : CutBatch := (.leaf [
                697935, 3710176, 738720, 721485, 4007394, 5106146, 230959, 296495, 302639,
                859695, 861743, 3073349, 737344, 4053570, 4053583, 2983503])
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0121 : CutBatch := (.branch
    cutsR0X10T12BatchPart0119 cutsR0X10T12BatchPart0120)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0122 : CutBatch := (.branch
    cutsR0X10T12BatchPart0118 cutsR0X10T12BatchPart0121)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0123 : CutBatch := (.branch
    cutsR0X10T12BatchPart0115 cutsR0X10T12BatchPart0122)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0124 : CutBatch := (.branch
    cutsR0X10T12BatchPart0108 cutsR0X10T12BatchPart0123)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0125 : CutBatch := (.branch
    cutsR0X10T12BatchPart0093 cutsR0X10T12BatchPart0124)
/-- Generated certificate helper. -/
noncomputable def cutsR0X10T12BatchPart0126 : CutBatch := (.branch
    cutsR0X10T12BatchPart0062 cutsR0X10T12BatchPart0125)

/-- Generated certificate declaration `cutsR0X10T12Batch`. -/
noncomputable def cutsR0X10T12Batch : CutBatch := cutsR0X10T12BatchPart0126
/-- Ordered certificate data `cutsR0X10T12` for the quad cut8r0x10b case. -/
noncomputable def cutsR0X10T12 : List Nat := cutsR0X10T12Batch.toList
/-- Balanced list of cuts `cutsR0X10T13Batch` for the quad cut8r0x10b case. -/
noncomputable def cutsR0X10T13Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              4620675, 2467139, 2359691, 2494880, 2363818, 2494624, 659616, 1716384, 200896,
              269733, 400805, 401829, 5406916, 3899750])
            (.leaf [
              4563328, 3547552, 393412, 4596096, 766374, 3547564, 2724161, 401536, 663968,
              668064, 401828, 3813797, 565764, 3838533, 4002373]))
          (.branch
            (.leaf [
              3841605, 4019781, 3838534, 3851846, 4005573, 4018885, 1908434, 3279237, 1378693,
              2951557, 3477893, 2566533, 2501029, 4860325])
            (.leaf [
              3377637, 4048390, 5106188, 5474949, 2755205, 2951813, 4857477, 4005509, 4018821,
              1951366, 2951820, 2984588, 2329231, 1918608, 1951376])))
        (.branch
          (.branch
            (.leaf [
              3577029, 1378725, 1706405, 1378732, 1214949, 4429285, 2996614, 6141446, 6220432,
              3075728, 5709292, 5159404, 466540, 466543])
            (.leaf [
              1902220, 2983564, 1908364, 3074700, 3075724, 4851341, 663187, 1512645, 4108736,
              2987494, 2004462, 5478021, 2758277, 2954885, 2432645]))
          (.branch
            (.leaf [
              5909125, 2987654, 6204045, 6214285, 3544718, 2004622, 3060366, 3075727, 464357,
              466405, 1512934, 1948134, 1644175, 1646223])
            (.leaf [
              1952399, 2017935, 1514982, 2012685, 1941126, 2861249, 5574853, 3478725, 4892869,
              974534, 1999590, 2954437, 4008133, 2298438, 4002374]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              858694, 968434, 766048, 335011, 810179, 335491, 401027, 404099, 168581, 234117,
              332421, 168582, 889478, 761539])
            (.leaf [
              794307, 810691, 810694, 3743444, 2006767, 2006772, 404608, 403648, 569540,
              2533573, 764257, 436581, 862565, 4011365, 328038]))
          (.branch
            (.leaf [
              426342, 436582, 764262, 767334, 470404, 568708, 571780, 2954629, 431494, 562566,
              570758, 2962827, 695460, 688324])
            (.leaf [
              705732, 1216901, 1216902, 2501024, 1905228, 5938884, 709317, 333985, 230564,
              459940, 466084, 334017, 760001, 200901, 201925])))
        (.branch
          (.branch
            (.leaf [
              334021, 694469, 472453, 563777, 201285, 236101, 858693, 231108, 231109, 4653796,
              557796, 572132, 463589, 1905381])
            (.leaf [
              867045, 1915628, 561906, 1905394, 870130, 268448, 661664, 663712, 860581,
              1988969, 4927112, 732809, 1414665, 1775337, 5117673]))
          (.branch
            (.leaf [
              1989353, 5117680, 2838888, 1215088, 727699, 1215155, 232545, 629891, 1838305,
              1990881, 3312867, 336100, 1412353, 1674499])
            (.leaf [
              724227, 740611, 232737, 920865, 232739, 920871, 630115, 728419, 740707, 335204,
              630116, 633188, 740712, 2661737, 942497])))))
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              628131, 791975, 923047, 942503, 924073, 2764289, 3026433, 330244, 333319,
              928263, 1714699, 398861, 923149, 930317])
            (.leaf [
              1416801, 235107, 2333289, 202349, 398957, 399981, 1414768, 398960, 405104,
              2362020, 1316519, 399021, 395952, 399024, 399027]))
          (.branch
            (.leaf [
              232577, 232579, 1707265, 1715457, 1412609, 1707521, 1216003, 100868, 1216007,
              1969671, 1412616, 1707528, 2627081, 3031561])
            (.leaf [
              3031785, 3031792, 2989409, 1755463, 903527, 3003751, 361923, 362147, 2459310,
              899399, 899434, 903530, 689639, 637479, 3750442])))
        (.branch
          (.branch
            (.leaf [
              3750443, 460455, 722607, 732917, 5033186, 5033282, 2734407, 2931015, 1882471,
              1882474, 844231, 2928075, 637482, 1926818])
            (.leaf [
              877220, 4020901, 3608231, 790183, 3968679, 801447, 2931367, 844455, 3979946,
              470699, 2928299, 1882795, 798382, 2928302, 844462]))
          (.branch
            (.leaf [
              4020965, 722671, 722677, 853749, 2972405, 841890, 860324, 877765, 5868770,
              724194, 6065378, 740578, 841954, 841957])
            (.leaf [
              3989734, 878085, 878086, 3968674, 828069, 860837, 878245, 6121126, 6067888,
              857776, 878256, 937287, 3976551, 1977703, 5137767]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              5137770, 3976647, 1977799, 1992135, 4089290, 4074955, 4089291, 3509927, 5025447,
              929511, 929515, 929518, 944880, 863989])
            (.leaf [
              4361891, 3968675, 2922147, 842050, 940354, 167602, 1984874, 1992202, 1985258,
              4082411, 688355, 825730, 2802055, 4888971, 836012]))
          (.branch
            (.leaf [
              561773, 2230931, 496365, 1577511, 4887079, 1753639, 1753644, 3279463, 662176,
              840354, 3672743, 3345065, 2919081, 2923177])
            (.leaf [
              2298592, 1708768, 1710816, 840418, 826089, 367349, 2759413, 826101, 667381,
              831221, 840437, 435459, 795907, 763140, 1846531])))
        (.branch
          (.branch
            (.leaf [
              3984778, 3747139, 6151595, 1774125, 3932803, 4981411, 4326068, 2884276, 4985524,
              791179, 3000675, 5965475, 1413539, 4959656])
            (.leaf [
              4788867, 791171, 6015627, 791203, 689859, 702147, 743107, 463497, 230084,
              4883140, 734921, 689379, 132739, 591491, 1643147]))
          (.branch
            (.leaf [
              5964488, 707275, 725545, 427721, 722633, 743121, 3838577, 33480, 722632,
              3802402, 430304, 432416, 4856096, 668960, 1706274])
            (.leaf [
              4622631, 2820391, 1744263, 2331175, 4919847, 1777191, 3377767, 1739367, 695911,
              695916, 430720, 3574407, 5673607, 3574409, 2820711]))))))

/-- Ordered certificate data `cutsR0X10T13` for the quad cut8r0x10b case. -/
noncomputable def cutsR0X10T13 : List Nat := cutsR0X10T13Batch.toList
/-- Balanced list of cuts `cutsR0X10T14Batch` for the quad cut8r0x10b case. -/
noncomputable def cutsR0X10T14Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              4086115, 959908, 690893, 264842, 264906, 264916, 66244, 5407108, 4658564,
              264909, 1753740, 1575636, 2719940, 5880196, 2931076, 2936196, 821668, 1870404,
              5018188, 133709])
            (.leaf [
              821837, 4012417, 2920837, 823717, 688582, 821733, 463461, 463468, 604321,
              2265285, 1544389, 1545413, 1752261, 2265477, 1544581, 2561413, 497029, 1554821,
              2593158, 3642758]))
          (.branch
            (.leaf [
              133541, 166373, 592357, 1644005, 5845509, 6205961, 969231, 871105, 166597,
              592581, 166607, 592591, 595663, 871120, 1867972, 1868260, 1870308, 2916838,
              976454, 3967567])
            (.leaf [
              670316, 3985836, 3074569, 4124174, 6219145, 3074441, 5106188, 977420, 978444,
              1643717, 1650981, 3750277, 2935173, 605574, 1447365, 4108745, 969193, 602633,
              2017801, 963086])))
        (.branch
          (.branch
            (.leaf [
              1653349, 2017897, 1653356, 969327, 2017904, 977616, 1182020, 1905028, 3740037,
              3642822, 2866566, 772620, 837763, 5019012, 838339, 2694852, 2924228, 3984068,
              758476, 824012])
            (.leaf [
              3609764, 491716, 496836, 497028, 506244, 834948, 497284, 693893, 497286, 693894,
              704134, 497292, 661132, 671372, 661196, 661204, 836739, 834947, 165573, 591557]))
          (.branch
            (.leaf [
              853701, 2954949, 3920588, 562916, 2265829, 3314406, 604291, 833667, 604323,
              627876, 637092, 641188, 627908, 1675461, 1676485, 1756357, 670083, 833923,
              840067, 594629])
            (.leaf [
              824013, 604899, 670435, 834275, 674531, 838371, 840419, 4658916, 595684, 628452,
              825060, 604900, 637668, 834276, 641764, 838372, 839396, 3609317, 594661, 627429,
              2561765]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              595685, 628453, 604901, 637669, 641765, 627430, 628454, 3314412, 3609324,
              660204, 824044, 4658924, 661228, 825068, 670444, 834284, 840428, 824045, 856813,
              878317])
            (.leaf [
              661236, 594678, 824054, 838390, 708044, 3853804, 634350, 708078, 1739407,
              690797, 690835, 592595, 3246538, 2806220, 695788, 229967, 232015, 3211887,
              3211890, 3246794]))
          (.branch
            (.leaf [
              2198222, 2971084, 976460, 819791, 819826, 2788813, 695789, 4852366, 4852371,
              233165, 232143, 232146, 363119, 364238, 363215, 363219, 2530892, 637484,
              1784451, 637580])
            (.leaf [
              1686161, 1825524, 269571, 923041, 263587, 263843, 165549, 198317, 263853,
              202413, 267949, 268973, 936292, 4719011, 3680941, 4358467, 4915523, 699716,
              765252, 775492, 367978])))
        (.branch
          (.branch
            (.leaf [
              754090, 2465322, 368171, 1973803, 929323, 2867885, 3604803, 5707075, 4929859,
              765380, 1824202, 3612202, 3610275, 539299, 464554, 768682, 4358242, 524386,
              5980323, 164162])
            (.leaf [
              229698, 2873669, 1514890, 3612204, 5772962, 5773026, 6013669, 4724469, 4953845,
              740515, 496963, 506179, 736579, 874821, 875845, 867690, 944869, 857834, 867050,
              2561781]))
          (.branch
            (.leaf [
              2734403, 740675, 2837829, 2736611, 737763, 740835, 2837989, 5983722, 464426,
              1316514, 1982821, 3916197, 165986, 3672162, 4833765, 4932069, 3444160, 4489824,
              3736160, 2696800])
            (.leaf [
              2687731, 3476928, 3476940, 921920, 495086, 527820, 2632140, 298560, 534087,
              527948, 1576526, 3968384, 1878400, 834988, 337344, 1376864, 698990, 830080,
              335500, 827020, 830092])))))
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              699022, 699027, 3244768, 3444448, 3968736, 495340, 823020, 835308, 2395886,
              295666, 2794848, 196967, 229735, 295271, 235879, 1349991, 302439, 2794944,
              2794955, 2795040])
            (.leaf [
              1877536, 1889824, 229927, 295463, 302631, 229931, 295467, 688683, 302635,
              695851, 1746475, 5940782, 230023, 230027, 688779, 695947, 230033, 688785,
              695953, 1344231]))
          (.branch
            (.leaf [
              1540839, 1550055, 295659, 1344241, 1868529, 1877745, 530793, 1351111, 1586761,
              4011233, 1914241, 1914247, 2995594, 4011457, 2962887, 2995658, 1914316, 2995660,
              1960396, 2995521])
            (.leaf [
              2995585, 2998666, 2995649, 3580362, 909344, 909536, 4047175, 886464, 5768454,
              2670854, 2900231, 263488, 5103969, 2670950, 1851751, 1950055, 3948904, 2998634,
              891207, 891591])))
        (.branch
          (.branch
            (.leaf [
              891594, 934282, 889152, 266562, 2997707, 1546795, 3718603, 1546598, 1579366,
              1588582, 2665931, 1351214, 302528, 695744, 3850691, 3850699, 531917, 302624,
              695840, 705059])
            (.leaf [
              532013, 532014, 1744430, 534062, 705070, 1737329, 1746656, 1746670, 1737457,
              1746673, 688883, 697568, 704739, 691552, 1579367, 694631, 704871, 836007,
              1740224, 399815]))
          (.branch
            (.leaf [
              530887, 694727, 537031, 700871, 704967, 200139, 1576395, 691659, 530891, 694731,
              1347104, 691744, 697895, 5023271, 841255, 691755, 691758, 2494030, 495182,
              1552974])
            (.leaf [
              691936, 695015, 826087, 841447, 200427, 691947, 695019, 200430, 495342, 691950,
              498414, 695022, 704238, 691953, 823025, 1890033, 495346, 268610, 891202, 893250,
              268642]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              891234, 893282, 268650, 498026, 891242, 1548650, 1949034, 1949130, 498218,
              5084614, 4124398, 3062512, 2898663, 2996967, 909542, 726278, 1925441, 4003142,
              874982, 2898407])
            (.leaf [
              2974186, 726534, 726536, 735759, 2898671, 791878, 595272, 798186, 863722,
              912042, 866991, 2996981, 365826, 2907329, 1925345, 2893415, 878049, 3008970,
              1910247, 1909025]))
          (.branch
            (.leaf [
              860481, 860489, 370144, 565610, 369131, 800832, 2734304, 806208, 801248,
              3946978, 636423, 595594, 792202, 824970, 805514, 838282, 844426, 2996896,
              1555106, 801504])
            (.leaf [
              2996960, 910048, 1555170, 6044386, 1851106, 1893098, 844532, 1555189, 1882869,
              2932469, 1949429, 3008245, 806114, 598272, 958720, 968960, 970240, 894208,
              303584, 894624, 894632])))
        (.branch
          (.branch
            (.leaf [
              890600, 1672416, 886016, 893184, 1738208, 1836519, 296424, 591488, 624256,
              1934976, 641664, 903808, 904832, 910981, 624263, 820871, 839303, 1345160,
              886408, 894600])
            (.leaf [
              296591, 4052640, 3008165, 2795183, 829108, 894644, 911028, 4031648, 1934560,
              1836261, 885989, 909541, 886021, 886023, 4457832, 689728, 886336, 4052544,
              788037, 886341]))
          (.branch
            (.leaf [
              909893, 788039, 886343, 4055623, 886344, 689739, 808527, 789157, 887461, 909989,
              1958567, 1752747, 796335, 808623, 808626, 906930, 1958578, 1836295, 3933768,
              4762918])
            (.leaf [
              1950048, 3714406, 3714409, 1944937, 1951081, 4763078, 568777, 896457, 902601,
              896459, 787717, 3671392, 3671400, 1852742, 5801288, 3949896, 1770848, 1778016,
              4752742, 1956416, 1791563]))))))

/-- Ordered certificate data `cutsR0X10T14` for the quad cut8r0x10b case. -/
noncomputable def cutsR0X10T14 : List Nat := cutsR0X10T14Batch.toList
/-- Balanced list of cuts `cutsR0X10T15Batch` for the quad cut8r0x10b case. -/
noncomputable def cutsR0X10T15Batch : CutBatch :=
  (.branch
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              674912, 4862112, 6069411, 6082723, 3979651, 269829, 4595205, 401925, 501923,
              670883, 495813, 3739845, 504005, 3748037, 2797765, 605381, 703685, 2803909,
              3746085, 2795813, 2804005, 3477893, 854540])
            (.leaf [
              3836620, 665987, 3815811, 604780, 5646499, 4862115, 4698307, 2863299, 3914947,
              3605891, 2852227, 3914115, 3740037, 772486, 2973196, 4654275, 2701702, 132259,
              1442979, 5640355, 4988421, 4665539, 2697609, 862601]))
          (.branch
            (.leaf [
              2806474, 3377872, 4016588, 1922508, 434702, 598542, 603662, 3842766, 270032,
              3685770, 526860, 395824, 3818186, 401104, 532176, 402128, 533200, 537296,
              491872, 622950, 503168, 834955, 3346629])
            (.leaf [
              3840197, 3347013, 5575237, 1741381, 3480133, 694853, 1747525, 2298438, 3772998,
              1741382, 2726470, 694854, 1756742, 2429516, 1905228, 1911372, 2724003, 2730147,
              2732195, 2772131, 2732227, 2735299, 773315, 2732229])))
        (.branch
          (.branch
            (.leaf [
              3853509, 790917, 805253, 758150, 810508, 877068, 2928108, 2432163, 2497699,
              1689797, 1449475, 2726083, 839139, 2431555, 2726467, 2730563, 3772997, 2730565,
              3807328, 4391072, 4587680, 4849824, 5642400])
            (.leaf [
              3807392, 2758819, 1874083, 393408, 3276997, 4587717, 4817093, 3834053, 266629,
              692613, 1872261, 696709, 827781, 841093, 692614, 98624, 658752, 2621834,
              3834250, 658880, 2788810, 2806218, 1717699, 3672620]))
          (.branch
            (.leaf [
              2933292, 4459054, 3922276, 2869675, 5967364, 4971012, 2873867, 466445, 2858509,
              2865677, 3881552, 5705360, 5102155, 2869995, 6015725, 755109, 66988, 755205,
              722444, 755213, 722508, 722512, 99984, 1773136])
            (.leaf [
              591275, 755115, 722443, 755211, 460301, 722507, 886347, 460365, 460368, 460429,
              460432, 460434, 1739073, 2801991, 1950023, 1955143, 2795879, 1943911, 1955175,
              3845482, 2993514, 3003754, 2460202, 2558506]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              2567722, 65857, 360769, 721217, 1411393, 1771841, 1781057, 732513, 1584490,
              732522, 737642, 901482, 907626, 721345, 5964234, 1411617, 592426, 601642,
              2567723, 100676, 724297, 888137, 907593])
            (.leaf [
              362858, 526698, 887146, 2621930, 590314, 606698, 1411627, 1509931, 1655530,
              606959, 4918793, 4733675, 606955, 855333, 597314, 601417, 732489, 863561,
              5982537, 870729, 874825, 470377, 863593, 866665]))
          (.branch
            (.leaf [
              2960746, 2702057, 4930281, 867049, 5982953, 871145, 875241, 1788650, 2968298,
              1923818, 2964203, 2837218, 2984290, 362852, 2993513, 732905, 888386, 470770,
              732914, 735986, 1956130, 4959588, 907842, 724553])
            (.leaf [
              888393, 1814244, 1650411, 1814251, 1817332, 664010, 3998188, 1281377, 4075874,
              3015011, 5769609, 2787721, 4899209, 3981705, 5035401, 2925097, 397922, 1610338,
              5812834, 5638761, 2787945, 701033, 396907, 4885100])))
        (.branch
          (.branch
            (.leaf [
              532809, 696649, 1753417, 2965897, 1922441, 534922, 698762, 928138, 6177162,
              3036554, 328172, 862700, 925922, 401698, 827682, 925986, 1880354, 4075810,
              1991970, 264487, 2787623, 3016999, 696615])
            (.leaf [
              925991, 4085031, 1749353, 2787719, 266658, 2527650, 1872290, 434594, 827810,
              1881506, 565671, 1876393, 2629035, 2933164, 827938, 1318445, 3972653, 1876525,
              706151, 1740395, 4893292, 4756077, 3715810, 2668258]))
          (.branch
            (.leaf [
              2532067, 1445611, 3973873, 3715827, 5124322, 438562, 5125410, 4732195, 701731,
              5125411, 704803, 6177059, 939299, 395559, 700711, 4075815, 4895079, 5779817,
              704873, 1753475, 3683747, 3683753, 832937, 3981737])
            (.leaf [
              6079017, 2933293, 2493031, 2536169, 2930409, 4019657, 1586274, 1982562, 934146,
              704771, 934147, 939267, 704872, 700811, 3683746, 531880, 573867, 3850787,
              705064, 573995, 3850795, 706091, 5816877, 428610])))))
    (.branch
      (.branch
        (.branch
          (.branch
            (.leaf [
              526914, 538178, 538179, 537163, 538189, 569963, 395890, 395655, 700807, 697895,
              2629165, 1613357, 3543618, 2527810, 3584578, 2492999, 395852, 2527821, 528973,
              706155, 706161, 2527970, 2527981])
            (.leaf [
              2495218, 2527986, 2536178, 1509704, 3888523, 3036555, 3037579, 1574570, 3836228,
              534855, 698695, 371050, 698730, 731498, 895338, 742762, 5778087, 535210, 470566,
              132774, 919206, 922278, 934572, 538316]))
          (.branch
            (.leaf [
              972132, 919940, 921990, 534919, 332169, 535212, 3025580, 469703, 535239, 539335,
              535244, 1583829, 2632363, 371049, 1509928, 1688229, 633513, 371083, 2730213,
              4522146, 2719906, 3778722, 3778786, 861831])
            (.leaf [
              230101, 1508053, 2563797, 2400903, 4694666, 5744308, 2433735, 2973187, 4529797,
              4988549, 2894469, 4988560, 1351312, 1844880, 4522213, 1638629, 1648869, 2696839,
              877859, 859657, 5745258, 841161, 3058122, 972494])))
        (.branch
          (.branch
            (.leaf [
              786661, 2894053, 953666, 796295, 960135, 3072647, 328386, 950978, 331458,
              954050, 5571269, 5578437, 328391, 950983, 954058, 958154, 5160258, 503202,
              5156258, 966050, 3072423, 695721, 826793])
            (.leaf [
              841129, 1382082, 2004674, 235209, 693961, 825033, 2793161, 827081, 841417,
              696013, 1875661, 841421, 972493, 2025165, 3955333, 2892423, 2696871, 3024564,
              3030708, 499114, 957866, 331202, 953794, 960962]))
          (.branch
            (.leaf [
              600519, 960967, 2017735, 3640778, 4099530, 4111818, 4111821, 5843559, 5163623,
              4693610, 3055210, 5160554, 368237, 499309, 958061, 503405, 962157, 2599534,
              2702958, 3063406, 3066478, 4121229, 966286, 5160595])
            (.leaf [
              331470, 691918, 954062, 699086, 961230, 1854183, 1548010, 302829, 499437,
              794349, 501485, 796397, 1851117, 605934, 1548019, 1646323, 1654515, 501492,
              796404, 1851124, 503074, 367910, 1550658, 2009410]))))
      (.branch
        (.branch
          (.branch
            (.leaf [
              4106567, 371298, 1550946, 503394, 368230, 368233, 499305, 695913, 503401,
              700009, 704105, 698990, 707182, 2009802, 696019, 699091, 303719, 2695783,
              3973735, 599655, 829031, 2935399, 4464234])
            (.leaf [
              2695815, 5022343, 2926215, 2935431, 303763, 3744403, 2826899, 2925203, 599699,
              730771, 829075, 5982867, 3984019, 5036691, 2926247, 302771, 3972787, 829107,
              3040948, 1994420, 2825839, 5086895, 5840563, 599731]))
          (.branch
            (.leaf [
              838323, 2696884, 2935476, 3001012, 2894021, 1383909, 1777125, 1842661, 1780197,
              1845733, 1858021, 3942886, 1384037, 1777253, 1780325, 1385063, 1780335, 844422,
              2893455, 2906767, 835252, 335567, 3058090, 4529642])
            (.leaf [
              5580269, 796141, 797165, 335466, 3058282, 4073101, 4079245, 4088461, 4125325,
              699087, 728815, 3073254, 978245, 2592070, 3050822, 3063110, 2000199, 1312359,
              1640039, 2000487, 3056231, 835206, 1312391, 591495])))
        (.branch
          (.branch
            (.leaf [
              820871, 1541770, 1934986, 1949322, 2991759, 1312403, 591507, 2935463, 2991791,
              1377510, 2000102, 2009318, 3048774, 2428230, 3935558, 3057990, 3072326, 1377607,
              331174, 363942, 495014, 953766, 1550758])
            (.leaf [
              3058086, 1551782, 2010534, 3063206, 331178, 495018, 953770, 3942890, 4041194,
              3006954, 3933766, 3049030, 3072582, 951879, 3933770, 3007050, 3075658, 927309,
              960077, 697935, 730703, 796239, 894543, 808527]))
          (.branch
            (.leaf [
              3003983, 2906703, 3007055, 3475046, 3049062, 3058278, 3063398, 1377895, 3475050,
              5736042, 1851046, 4996778, 1949354, 1958570, 4695725, 2893487, 1958575, 796338,
              894642, 910002, 4800179, 3006792, 3474918, 2991592])
            (.leaf [
              3474922, 4031978, 1999431, 796232, 894536, 3007048, 296527, 2983503, 2426479,
              5543629, 3941864, 3006952, 689733, 886341, 906821, 1943208, 303720, 2426048,
              2426336, 3933670, 3933674, 722496, 2885199, 2426464]))))))

/-- Ordered certificate data `cutsR0X10T15` for the quad cut8r0x10b case. -/
noncomputable def cutsR0X10T15 : List Nat := cutsR0X10T15Batch.toList

theorem ok_r0_x10_t8 :
    validCell 24 30 moves L0 L1 10 8 cutsR0X10T8 = true := by
  exact validCell_of_batch 24 30 moves L0 L1 10 8
    cutsR0X10T8Batch (by decide +kernel)
theorem ok_r0_x10_t9 :
    validCell 24 30 moves L0 L1 10 9 cutsR0X10T9 = true := by
  exact validCell_of_batch 24 30 moves L0 L1 10 9
    cutsR0X10T9Batch (by decide +kernel)
theorem ok_r0_x10_t10 :
    validCell 24 30 moves L0 L1 10 10 cutsR0X10T10 = true := by
  exact validCell_of_batch 24 30 moves L0 L1 10 10
    cutsR0X10T10Batch (by decide +kernel)
theorem ok_r0_x10_t11 :
    validCell 24 30 moves L0 L1 10 11 cutsR0X10T11 = true := by
  exact validCell_of_batch 24 30 moves L0 L1 10 11
    cutsR0X10T11Batch (by decide +kernel)
theorem ok_r0_x10_t12 :
    validCell 24 30 moves L0 L1 10 12 cutsR0X10T12 = true := by
  exact validCell_of_batch 24 30 moves L0 L1 10 12
    cutsR0X10T12Batch (by decide +kernel)
theorem ok_r0_x10_t13 :
    validCell 24 30 moves L0 L1 10 13 cutsR0X10T13 = true := by
  exact validCell_of_batch 24 30 moves L0 L1 10 13
    cutsR0X10T13Batch (by decide +kernel)
theorem ok_r0_x10_t14 :
    validCell 24 30 moves L0 L1 10 14 cutsR0X10T14 = true := by
  exact validCell_of_batch 24 30 moves L0 L1 10 14
    cutsR0X10T14Batch (by decide +kernel)
theorem ok_r0_x10_t15 :
    validCell 24 30 moves L0 L1 10 15 cutsR0X10T15 = true := by
  exact validCell_of_batch 24 30 moves L0 L1 10 15
    cutsR0X10T15Batch (by decide +kernel)

end Sun273568.Quad.Prune8
