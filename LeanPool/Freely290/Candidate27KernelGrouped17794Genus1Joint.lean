/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27KernelGrouped17794Genus1Classes
public import LeanPool.Freely290.Candidate27KernelGrouped17794Genus1Signature1
public import LeanPool.Freely290.Candidate27KernelGrouped17794Genus1Signature2
public import LeanPool.Freely290.Candidate27KernelGrouped17794Genus1Signature3
public import LeanPool.Freely290.Candidate27KernelGrouped17794Genus1Signature4
public import LeanPool.Freely290.Candidate27KernelGrouped17794Genus1Signature5
public import LeanPool.Freely290.Candidate27KernelGrouped17794Genus1Signature6
public import LeanPool.Freely290.Candidate27KernelGrouped17794Genus1Signature7
public import LeanPool.Freely290.GroupedCosetCommonMask

/-! # Candidate 27 kernel grouped 17794 genus 1 joint

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

theorem candidate27KernelGrouped17794Genus1JointSmallKey0 :
    groupedCosetKeyValid 328 candidate27KernelGrouped17794Genus1Factor14ClassesGroup
        candidate27KernelGrouped17794Genus1Factor31ClassesGroup
        candidate27KernelGrouped17794Genus1Factor41ClassesGroup (0, 0, 0) =
      true :=
  by
  apply
      groupedJointSet_of_common_mask
        freelyPackedNat%[
            0xfe00000000fffe0000,
            0x000001fffe0000000000003834ff3e000000000007ffffff00000000000003ff
          ] <;>
    decide +kernel

private def candidate27KernelGrouped17794Genus1Keys : List GroupedCosetKey :=
  [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1)]
private theorem candidate27KernelGrouped17794Genus1AllKeys :
    ∀ key ∈ candidate27KernelGrouped17794Genus1Keys,
      groupedCosetKeyValid 328 candidate27KernelGrouped17794Genus1Factor14ClassesGroup
          candidate27KernelGrouped17794Genus1Factor31ClassesGroup
          candidate27KernelGrouped17794Genus1Factor41ClassesGroup key =
        true :=
  by
  intro key hk
  simp only [candidate27KernelGrouped17794Genus1Keys, List.mem_cons, List.not_mem_nil,
    or_false] at hk
  rcases hk with h | h | h | h | h | h | h | h
  · subst key; exact candidate27KernelGrouped17794Genus1JointSmallKey0
  · subst key; exact candidate27KernelGrouped17794Genus1Key1
  · subst key; exact candidate27KernelGrouped17794Genus1Key2
  · subst key; exact candidate27KernelGrouped17794Genus1Key3
  · subst key; exact candidate27KernelGrouped17794Genus1Key4
  · subst key; exact candidate27KernelGrouped17794Genus1Key5
  · subst key; exact candidate27KernelGrouped17794Genus1Key6
  · subst key; exact candidate27KernelGrouped17794Genus1Key7
private def candidate27KernelGrouped17794Genus1CoversResidues (xs : List ℕ) : Bool :=
  groupedCosetSignatureCoverage xs 8897 2 candidate27KernelGrouped17794Genus1Keys
    (fun r ↦
      (candidate27KernelGrouped17794Genus1Factor14ClassesIndex (r % 14),
        candidate27KernelGrouped17794Genus1Factor31ClassesIndex (r % 31),
        candidate27KernelGrouped17794Genus1Factor41ClassesIndex (r % 41)))
private theorem candidate27KernelGrouped17794Genus1AppendCovered {xs ys : List ℕ}
    (hx : candidate27KernelGrouped17794Genus1CoversResidues xs = true)
    (hy : candidate27KernelGrouped17794Genus1CoversResidues ys = true) :
    candidate27KernelGrouped17794Genus1CoversResidues (xs ++ ys) = true :=
  by
  unfold candidate27KernelGrouped17794Genus1CoversResidues
    groupedCosetSignatureCoverage at *
  rw [List.all_append, hx, hy, Bool.true_and]
private theorem candidate27KernelGrouped17794Genus1CoveredFrom0 :
    candidate27KernelGrouped17794Genus1CoversResidues
        [0, 5, 10, 20, 31, 33, 40, 41, 45, 49, 59, 62, 66, 80, 82, 87, 90, 98, 103, 118,
          124, 125, 131, 132, 133, 143, 159, 160, 164, 173, 174, 180, 187, 195, 196, 206,
          236, 237, 245, 248, 250, 255, 262, 264, 266, 279, 283, 286, 287, 297, 307, 318,
          320, 328, 329, 346, 348, 349, 360, 369, 374, 377, 390, 392] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped17794Genus1CoveredFrom64 :
    candidate27KernelGrouped17794Genus1CoversResidues
        [405, 411, 412, 419, 441, 453, 467, 469, 472, 474, 483, 490, 493, 496, 497, 500,
          510, 524, 528, 531, 532, 535, 537, 558, 565, 566, 572, 574, 594, 605, 607, 614,
          636, 640, 651, 656, 658, 661, 665, 679, 689, 692, 696, 698, 707, 713, 717, 720,
          733, 738, 748, 754, 763, 769, 775, 777, 780, 783, 784, 789, 810, 811, 815,
          822] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped17794Genus1CoveredFrom128 :
    candidate27KernelGrouped17794Genus1CoversResidues
        [824, 825, 838, 845, 853, 857, 882, 901, 903, 906, 927, 934, 938, 944, 948, 966,
          979, 980, 986, 992, 993, 994, 1000, 1020, 1025, 1027, 1041, 1043, 1048, 1056,
          1062, 1064, 1070, 1074, 1099, 1105, 1116, 1123, 1125, 1130, 1132, 1144, 1147,
          1148, 1179, 1188, 1197, 1209, 1210, 1214, 1225, 1228, 1272, 1273, 1279, 1280,
          1281, 1287, 1291, 1302, 1307, 1312, 1316, 1321] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped17794Genus1CoveredFrom192 :
    candidate27KernelGrouped17794Genus1CoversResidues
        [1322, 1330, 1333, 1335, 1337, 1343, 1349, 1351, 1358, 1361, 1371, 1378, 1384,
          1389, 1392, 1396, 1399, 1403, 1414, 1426, 1427, 1431, 1433, 1434, 1435, 1440,
          1445, 1466, 1475, 1476, 1477, 1496, 1497, 1508, 1519, 1526, 1533, 1538, 1550,
          1554, 1557, 1559, 1560, 1566, 1568, 1578, 1581, 1589, 1595, 1599, 1601, 1609,
          1617, 1620, 1622, 1630, 1631, 1644, 1645, 1648, 1650, 1671, 1676, 1679] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped17794Genus1CoveredFrom256 :
    candidate27KernelGrouped17794Genus1CoversResidues
        [1683, 1690, 1699, 1706, 1713, 1714, 1721, 1743, 1755, 1764, 1767, 1771, 1781,
          1783, 1795, 1799, 1802, 1805, 1806, 1812, 1837, 1847, 1854, 1861, 1865, 1868,
          1876, 1888, 1895, 1896, 1907, 1909, 1911, 1923, 1931, 1932, 1958, 1960, 1963,
          1967, 1972, 1973, 1984, 1986, 1988, 1991, 1993, 2000, 2009, 2019, 2029, 2040,
          2050, 2051, 2054, 2071, 2082, 2086, 2091, 2093, 2096, 2112, 2124, 2127] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped17794Genus1CoveredFrom320 :
    candidate27KernelGrouped17794Genus1CoversResidues
        [2128, 2133, 2140, 2141, 2148, 2155, 2175, 2177, 2189, 2198, 2205, 2210, 2215,
          2219, 2232, 2239, 2246, 2250, 2257, 2260, 2264, 2271, 2273, 2288, 2294, 2295,
          2296, 2301, 2327, 2329, 2341, 2345, 2357, 2358, 2376, 2387, 2394, 2401, 2415,
          2418, 2420, 2427, 2428, 2450, 2456, 2469, 2481, 2485, 2499, 2505, 2511, 2519,
          2544, 2546, 2547, 2551, 2558, 2560, 2562, 2567, 2574, 2575, 2581, 2582] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped17794Genus1CoveredFrom384 :
    candidate27KernelGrouped17794Genus1CoversResidues
        [2583, 2593, 2604, 2614, 2623, 2624, 2632, 2642, 2644, 2645, 2649, 2660, 2663,
          2666, 2667, 2670, 2673, 2674, 2686, 2698, 2701, 2702, 2705, 2707, 2715, 2716,
          2722, 2729, 2737, 2742, 2747, 2756, 2763, 2768, 2778, 2779, 2784, 2792, 2798,
          2806, 2821, 2828, 2831, 2849, 2852, 2854, 2861, 2862, 2866, 2868, 2870, 2880,
          2890, 2891, 2901, 2903, 2911, 2915, 2919, 2932, 2947, 2950, 2952, 2953] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped17794Genus1CoveredFrom448 :
    candidate27KernelGrouped17794Genus1CoversResidues
        [2954, 2961, 2973, 2985, 2992, 2994, 2995, 3001, 3009, 3016, 3038, 3043, 3052,
          3057, 3066, 3071, 3073, 3076, 3079, 3083, 3085, 3100, 3107, 3108, 3114, 3118,
          3120, 3125, 3132, 3136, 3139, 3141, 3149, 3156, 3162, 3167, 3178, 3190, 3197,
          3198, 3202, 3218, 3234, 3240, 3244, 3255, 3260, 3262, 3275, 3288, 3290, 3296,
          3300, 3311, 3317, 3321, 3325, 3331, 3337, 3342, 3352, 3353, 3358, 3366] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped17794Genus1CoveredFrom512 :
    candidate27KernelGrouped17794Genus1CoversResidues
        [3367, 3380, 3387, 3393, 3395, 3398, 3407, 3412, 3419, 3426, 3428, 3435, 3442,
          3443, 3449, 3477, 3486, 3503, 3505, 3510, 3517, 3521, 3528, 3531, 3534, 3535,
          3542, 3559, 3562, 3566, 3569, 3575, 3583, 3590, 3598, 3603, 3604, 3610, 3612,
          3624, 3629, 3631, 3645, 3647, 3659, 3667, 3674, 3689, 3694, 3699, 3708, 3722,
          3727, 3729, 3730, 3736, 3751, 3752, 3771, 3776, 3790, 3792, 3813, 3814] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped17794Genus1CoveredFrom576 :
    candidate27KernelGrouped17794Genus1CoversResidues
        [3815, 3818, 3821, 3822, 3829, 3846, 3849, 3853, 3862, 3863, 3864, 3877, 3885,
          3891, 3895, 3911, 3913, 3916, 3920, 3926, 3934, 3937, 3941, 3944, 3946, 3968,
          3969, 3972, 3975, 3976, 3982, 3986, 3993, 4000, 4009, 4017, 4018, 4038, 4039,
          4049, 4058, 4063, 4077, 4079, 4080, 4100, 4101, 4102, 4108, 4123, 4133, 4137,
          4142, 4143, 4151, 4161, 4164, 4172, 4182, 4186, 4192, 4203, 4205, 4213] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped17794Genus1CoveredFrom640 :
    candidate27KernelGrouped17794Genus1CoversResidues
        [4221, 4224, 4241, 4248, 4254, 4255, 4256, 4263, 4266, 4280, 4282, 4287, 4296,
          4297, 4303, 4310, 4325, 4345, 4347, 4350, 4354, 4371, 4378, 4385, 4387, 4389,
          4396, 4403, 4410, 4420, 4427, 4430, 4437, 4438, 4451, 4464, 4465, 4469, 4471,
          4473, 4478, 4492, 4500, 4511, 4514, 4515, 4520, 4528, 4535, 4542, 4546, 4567,
          4571, 4576, 4588, 4590, 4592, 4597, 4602, 4613, 4623, 4633, 4637, 4651] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped17794Genus1CoveredFrom704 :
    candidate27KernelGrouped17794Genus1CoversResidues
        [4654, 4658, 4669, 4675, 4682, 4683, 4690, 4695, 4697, 4714, 4716, 4717, 4731,
          4751, 4752, 4774, 4779, 4781, 4788, 4793, 4802, 4805, 4807, 4815, 4830, 4833,
          4836, 4837, 4840, 4843, 4854, 4856, 4861, 4871, 4875, 4877, 4899, 4900, 4912,
          4938, 4945, 4961, 4962, 4969, 4970, 4998, 5001, 5010, 5011, 5022, 5038, 5047,
          5053, 5061, 5085, 5088, 5089, 5092, 5094, 5102, 5109, 5115, 5116, 5117] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped17794Genus1CoveredFrom768 :
    candidate27KernelGrouped17794Genus1CoversResidues
        [5120, 5123, 5124, 5129, 5134, 5143, 5148, 5150, 5162, 5164, 5165, 5166, 5171,
          5186, 5187, 5197, 5208, 5215, 5227, 5228, 5239, 5243, 5246, 5248, 5249, 5253,
          5257, 5264, 5271, 5284, 5288, 5290, 5298, 5305, 5309, 5320, 5326, 5332, 5334,
          5339, 5340, 5346, 5348, 5351, 5367, 5372, 5379, 5381, 5396, 5402, 5403, 5404,
          5410, 5414, 5430, 5432, 5435, 5444, 5445, 5453, 5458, 5463, 5474, 5484] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped17794Genus1CoveredFrom832 :
    candidate27KernelGrouped17794Genus1CoversResidues
        [5494, 5495, 5512, 5515, 5519, 5526, 5536, 5537, 5543, 5551, 5556, 5558, 5568,
          5577, 5584, 5585, 5596, 5599, 5612, 5613, 5619, 5621, 5627, 5642, 5649, 5656,
          5662, 5683, 5689, 5691, 5698, 5701, 5704, 5708, 5722, 5724, 5732, 5736, 5739,
          5740, 5745, 5760, 5771, 5773, 5780, 5782, 5785, 5799, 5801, 5802, 5806, 5813,
          5817, 5822, 5830, 5838, 5859, 5864, 5873, 5879, 5894, 5899, 5900, 5904] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped17794Genus1CoveredFrom896 :
    candidate27KernelGrouped17794Genus1CoversResidues
        [5906, 5908, 5922, 5925, 5929, 5935, 5941, 5946, 5949, 5953, 5970, 5977, 5984,
          5985, 5988, 5990, 5991, 6002, 6011, 6018, 6019, 6023, 6032, 6047, 6076, 6086,
          6104, 6107, 6109, 6111, 6114, 6117, 6125, 6132, 6142, 6145, 6146, 6152, 6158,
          6166, 6170, 6173, 6187, 6200, 6201, 6207, 6209, 6214, 6216, 6228, 6233, 6236,
          6240, 6250, 6263, 6264, 6271, 6272, 6278, 6282, 6293, 6298, 6312, 6313] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped17794Genus1CoveredFrom960 :
    candidate27KernelGrouped17794Genus1CoversResidues
        [6324, 6334, 6355, 6356, 6359, 6363, 6373, 6375, 6380, 6387, 6391, 6394, 6396,
          6404, 6405, 6417, 6419, 6433, 6436, 6445, 6453, 6457, 6468, 6473, 6480, 6487,
          6488, 6499, 6510, 6515, 6517, 6520, 6524, 6529, 6550, 6551, 6555, 6559, 6569,
          6576, 6580, 6592, 6597, 6600, 6611, 6621, 6622, 6634, 6641, 6642, 6643, 6650,
          6662, 6667, 6674, 6681, 6683, 6684, 6685, 6704, 6706, 6716, 6732, 6734] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped17794Genus1CoveredFrom1024 :
    candidate27KernelGrouped17794Genus1CoversResidues
        [6747, 6755, 6760, 6765, 6767, 6774, 6783, 6786, 6790, 6796, 6797, 6807, 6814,
          6824, 6838, 6839, 6845, 6851, 6852, 6856, 6865, 6867, 6870, 6879, 6884, 6886,
          6887, 6898, 6921, 6929, 6933, 6949, 6954, 6972, 6975, 6979, 6991, 6993, 7003,
          7006, 7007, 7010, 7013, 7020, 7031, 7034, 7042, 7047, 7056, 7062, 7068, 7070,
          7073, 7075, 7077, 7084, 7101, 7103, 7118, 7124, 7132, 7138, 7139, 7150] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped17794Genus1CoveredFrom1088 :
    candidate27KernelGrouped17794Genus1CoversResidues
        [7166, 7171, 7175, 7180, 7196, 7206, 7208, 7217, 7220, 7224, 7237, 7241, 7248,
          7255, 7258, 7259, 7262, 7273, 7290, 7293, 7294, 7299, 7318, 7321, 7334, 7335,
          7341, 7348, 7349, 7355, 7357, 7378, 7385, 7388, 7398, 7411, 7413, 7416, 7419,
          7423, 7425, 7437, 7441, 7444, 7454, 7458, 7460, 7472, 7502, 7503, 7504, 7507,
          7511, 7521, 7535, 7542, 7549, 7552, 7553, 7565, 7580, 7584, 7595, 7605] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped17794Genus1CoveredFrom1152 :
    candidate27KernelGrouped17794Genus1CoversResidues
        [7626, 7628, 7630, 7635, 7636, 7642, 7644, 7651, 7657, 7658, 7665, 7671, 7675,
          7677, 7685, 7692, 7698, 7706, 7707, 7713, 7724, 7726, 7728, 7733, 7747, 7754,
          7759, 7769, 7770, 7782, 7789, 7790, 7791, 7822, 7826, 7831, 7832, 7840, 7847,
          7852, 7868, 7871, 7874, 7881, 7882, 7888, 7892, 7909, 7913, 7915, 7923, 7936,
          7938, 7944, 7945, 7950, 7952, 7955, 7964, 7972, 7985, 7986, 7987, 7999] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped17794Genus1CoveredFrom1216 :
    candidate27KernelGrouped17794Genus1CoversResidues
        [8000, 8018, 8034, 8036, 8057, 8067, 8069, 8076, 8078, 8085, 8095, 8098, 8109,
          8116, 8119, 8123, 8126, 8127, 8141, 8154, 8155, 8158, 8160, 8161, 8167, 8169,
          8200, 8202, 8204, 8209, 8216, 8223, 8225, 8231, 8246, 8251, 8266, 8274, 8277,
          8281, 8284, 8286, 8287, 8291, 8302, 8305, 8315, 8322, 8328, 8333, 8343, 8344,
          8364, 8372, 8384, 8389, 8403, 8405, 8406, 8410, 8421, 8426, 8441, 8442] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped17794Genus1CoveredFrom1280 :
    candidate27KernelGrouped17794Genus1CoversResidues
        [8448, 8477, 8482, 8483, 8491, 8496, 8503, 8508, 8510, 8512, 8519, 8526, 8529,
          8532, 8533, 8553, 8560, 8561, 8564, 8574, 8587, 8589, 8592, 8594, 8601, 8606,
          8615, 8620, 8643, 8650, 8651, 8659, 8669, 8687, 8690, 8694, 8700, 8708, 8713,
          8715, 8725, 8729, 8742, 8743, 8749, 8756, 8770, 8774, 8778, 8783, 8792, 8805,
          8806, 8811, 8813, 8820, 8823, 8840, 8851, 8854, 8855, 8860, 8874, 8876] =
      true :=
  by decide +kernel
/-- Admissible residues for the genus-one coset certificate. -/
def candidate27KernelGrouped17794Genus1AcceptedResidues : List ℕ :=
  (
    (
      (
        (
          [0, 5, 10, 20, 31, 33, 40, 41, 45, 49, 59, 62, 66, 80, 82, 87, 90, 98, 103, 118, 124,
            125, 131, 132, 133, 143, 159, 160, 164, 173, 174, 180, 187, 195, 196, 206, 236,
            237, 245, 248, 250, 255, 262, 264, 266, 279, 283, 286, 287, 297, 307, 318, 320,
            328, 329, 346, 348, 349, 360, 369, 374, 377, 390, 392] ++
          [405, 411, 412, 419, 441, 453, 467, 469, 472, 474, 483, 490, 493, 496, 497, 500, 510,
            524, 528, 531, 532, 535, 537, 558, 565, 566, 572, 574, 594, 605, 607, 614, 636,
            640, 651, 656, 658, 661, 665, 679, 689, 692, 696, 698, 707, 713, 717, 720, 733,
            738, 748, 754, 763, 769, 775, 777, 780, 783, 784, 789, 810, 811, 815, 822]
        ) ++
        (
          [824, 825, 838, 845, 853, 857, 882, 901, 903, 906, 927, 934, 938, 944, 948, 966, 979,
            980, 986, 992, 993, 994, 1000, 1020, 1025, 1027, 1041, 1043, 1048, 1056, 1062,
            1064, 1070, 1074, 1099, 1105, 1116, 1123, 1125, 1130, 1132, 1144, 1147, 1148, 1179,
            1188, 1197, 1209, 1210, 1214, 1225, 1228, 1272, 1273, 1279, 1280, 1281, 1287, 1291,
            1302, 1307, 1312, 1316, 1321] ++
          (
            [1322, 1330, 1333, 1335, 1337, 1343, 1349, 1351, 1358, 1361, 1371, 1378, 1384,
              1389, 1392, 1396, 1399, 1403, 1414, 1426, 1427, 1431, 1433, 1434, 1435, 1440,
              1445, 1466, 1475, 1476, 1477, 1496, 1497, 1508, 1519, 1526, 1533, 1538, 1550,
              1554, 1557, 1559, 1560, 1566, 1568, 1578, 1581, 1589, 1595, 1599, 1601, 1609,
              1617, 1620, 1622, 1630, 1631, 1644, 1645, 1648, 1650, 1671, 1676, 1679] ++
            [1683, 1690, 1699, 1706, 1713, 1714, 1721, 1743, 1755, 1764, 1767, 1771, 1781,
              1783, 1795, 1799, 1802, 1805, 1806, 1812, 1837, 1847, 1854, 1861, 1865, 1868,
              1876, 1888, 1895, 1896, 1907, 1909, 1911, 1923, 1931, 1932, 1958, 1960, 1963,
              1967, 1972, 1973, 1984, 1986, 1988, 1991, 1993, 2000, 2009, 2019, 2029, 2040,
              2050, 2051, 2054, 2071, 2082, 2086, 2091, 2093, 2096, 2112, 2124, 2127]
          )
        )
      ) ++
      (
        (
          [2128, 2133, 2140, 2141, 2148, 2155, 2175, 2177, 2189, 2198, 2205, 2210, 2215, 2219,
            2232, 2239, 2246, 2250, 2257, 2260, 2264, 2271, 2273, 2288, 2294, 2295, 2296, 2301,
            2327, 2329, 2341, 2345, 2357, 2358, 2376, 2387, 2394, 2401, 2415, 2418, 2420, 2427,
            2428, 2450, 2456, 2469, 2481, 2485, 2499, 2505, 2511, 2519, 2544, 2546, 2547, 2551,
            2558, 2560, 2562, 2567, 2574, 2575, 2581, 2582] ++
          [2583, 2593, 2604, 2614, 2623, 2624, 2632, 2642, 2644, 2645, 2649, 2660, 2663, 2666,
            2667, 2670, 2673, 2674, 2686, 2698, 2701, 2702, 2705, 2707, 2715, 2716, 2722, 2729,
            2737, 2742, 2747, 2756, 2763, 2768, 2778, 2779, 2784, 2792, 2798, 2806, 2821, 2828,
            2831, 2849, 2852, 2854, 2861, 2862, 2866, 2868, 2870, 2880, 2890, 2891, 2901, 2903,
            2911, 2915, 2919, 2932, 2947, 2950, 2952, 2953]
        ) ++
        (
          [2954, 2961, 2973, 2985, 2992, 2994, 2995, 3001, 3009, 3016, 3038, 3043, 3052, 3057,
            3066, 3071, 3073, 3076, 3079, 3083, 3085, 3100, 3107, 3108, 3114, 3118, 3120, 3125,
            3132, 3136, 3139, 3141, 3149, 3156, 3162, 3167, 3178, 3190, 3197, 3198, 3202, 3218,
            3234, 3240, 3244, 3255, 3260, 3262, 3275, 3288, 3290, 3296, 3300, 3311, 3317, 3321,
            3325, 3331, 3337, 3342, 3352, 3353, 3358, 3366] ++
          (
            [3367, 3380, 3387, 3393, 3395, 3398, 3407, 3412, 3419, 3426, 3428, 3435, 3442,
              3443, 3449, 3477, 3486, 3503, 3505, 3510, 3517, 3521, 3528, 3531, 3534, 3535,
              3542, 3559, 3562, 3566, 3569, 3575, 3583, 3590, 3598, 3603, 3604, 3610, 3612,
              3624, 3629, 3631, 3645, 3647, 3659, 3667, 3674, 3689, 3694, 3699, 3708, 3722,
              3727, 3729, 3730, 3736, 3751, 3752, 3771, 3776, 3790, 3792, 3813, 3814] ++
            [3815, 3818, 3821, 3822, 3829, 3846, 3849, 3853, 3862, 3863, 3864, 3877, 3885,
              3891, 3895, 3911, 3913, 3916, 3920, 3926, 3934, 3937, 3941, 3944, 3946, 3968,
              3969, 3972, 3975, 3976, 3982, 3986, 3993, 4000, 4009, 4017, 4018, 4038, 4039,
              4049, 4058, 4063, 4077, 4079, 4080, 4100, 4101, 4102, 4108, 4123, 4133, 4137,
              4142, 4143, 4151, 4161, 4164, 4172, 4182, 4186, 4192, 4203, 4205, 4213]
          )
        )
      )
    ) ++
    (
      (
        (
          [4221, 4224, 4241, 4248, 4254, 4255, 4256, 4263, 4266, 4280, 4282, 4287, 4296, 4297,
            4303, 4310, 4325, 4345, 4347, 4350, 4354, 4371, 4378, 4385, 4387, 4389, 4396, 4403,
            4410, 4420, 4427, 4430, 4437, 4438, 4451, 4464, 4465, 4469, 4471, 4473, 4478, 4492,
            4500, 4511, 4514, 4515, 4520, 4528, 4535, 4542, 4546, 4567, 4571, 4576, 4588, 4590,
            4592, 4597, 4602, 4613, 4623, 4633, 4637, 4651] ++
          [4654, 4658, 4669, 4675, 4682, 4683, 4690, 4695, 4697, 4714, 4716, 4717, 4731, 4751,
            4752, 4774, 4779, 4781, 4788, 4793, 4802, 4805, 4807, 4815, 4830, 4833, 4836, 4837,
            4840, 4843, 4854, 4856, 4861, 4871, 4875, 4877, 4899, 4900, 4912, 4938, 4945, 4961,
            4962, 4969, 4970, 4998, 5001, 5010, 5011, 5022, 5038, 5047, 5053, 5061, 5085, 5088,
            5089, 5092, 5094, 5102, 5109, 5115, 5116, 5117]
        ) ++
        (
          [5120, 5123, 5124, 5129, 5134, 5143, 5148, 5150, 5162, 5164, 5165, 5166, 5171, 5186,
            5187, 5197, 5208, 5215, 5227, 5228, 5239, 5243, 5246, 5248, 5249, 5253, 5257, 5264,
            5271, 5284, 5288, 5290, 5298, 5305, 5309, 5320, 5326, 5332, 5334, 5339, 5340, 5346,
            5348, 5351, 5367, 5372, 5379, 5381, 5396, 5402, 5403, 5404, 5410, 5414, 5430, 5432,
            5435, 5444, 5445, 5453, 5458, 5463, 5474, 5484] ++
          (
            [5494, 5495, 5512, 5515, 5519, 5526, 5536, 5537, 5543, 5551, 5556, 5558, 5568,
              5577, 5584, 5585, 5596, 5599, 5612, 5613, 5619, 5621, 5627, 5642, 5649, 5656,
              5662, 5683, 5689, 5691, 5698, 5701, 5704, 5708, 5722, 5724, 5732, 5736, 5739,
              5740, 5745, 5760, 5771, 5773, 5780, 5782, 5785, 5799, 5801, 5802, 5806, 5813,
              5817, 5822, 5830, 5838, 5859, 5864, 5873, 5879, 5894, 5899, 5900, 5904] ++
            [5906, 5908, 5922, 5925, 5929, 5935, 5941, 5946, 5949, 5953, 5970, 5977, 5984,
              5985, 5988, 5990, 5991, 6002, 6011, 6018, 6019, 6023, 6032, 6047, 6076, 6086,
              6104, 6107, 6109, 6111, 6114, 6117, 6125, 6132, 6142, 6145, 6146, 6152, 6158,
              6166, 6170, 6173, 6187, 6200, 6201, 6207, 6209, 6214, 6216, 6228, 6233, 6236,
              6240, 6250, 6263, 6264, 6271, 6272, 6278, 6282, 6293, 6298, 6312, 6313]
          )
        )
      ) ++
      (
        (
          [6324, 6334, 6355, 6356, 6359, 6363, 6373, 6375, 6380, 6387, 6391, 6394, 6396, 6404,
            6405, 6417, 6419, 6433, 6436, 6445, 6453, 6457, 6468, 6473, 6480, 6487, 6488, 6499,
            6510, 6515, 6517, 6520, 6524, 6529, 6550, 6551, 6555, 6559, 6569, 6576, 6580, 6592,
            6597, 6600, 6611, 6621, 6622, 6634, 6641, 6642, 6643, 6650, 6662, 6667, 6674, 6681,
            6683, 6684, 6685, 6704, 6706, 6716, 6732, 6734] ++
          (
            [6747, 6755, 6760, 6765, 6767, 6774, 6783, 6786, 6790, 6796, 6797, 6807, 6814,
              6824, 6838, 6839, 6845, 6851, 6852, 6856, 6865, 6867, 6870, 6879, 6884, 6886,
              6887, 6898, 6921, 6929, 6933, 6949, 6954, 6972, 6975, 6979, 6991, 6993, 7003,
              7006, 7007, 7010, 7013, 7020, 7031, 7034, 7042, 7047, 7056, 7062, 7068, 7070,
              7073, 7075, 7077, 7084, 7101, 7103, 7118, 7124, 7132, 7138, 7139, 7150] ++
            [7166, 7171, 7175, 7180, 7196, 7206, 7208, 7217, 7220, 7224, 7237, 7241, 7248,
              7255, 7258, 7259, 7262, 7273, 7290, 7293, 7294, 7299, 7318, 7321, 7334, 7335,
              7341, 7348, 7349, 7355, 7357, 7378, 7385, 7388, 7398, 7411, 7413, 7416, 7419,
              7423, 7425, 7437, 7441, 7444, 7454, 7458, 7460, 7472, 7502, 7503, 7504, 7507,
              7511, 7521, 7535, 7542, 7549, 7552, 7553, 7565, 7580, 7584, 7595, 7605]
          )
        ) ++
        (
          [7626, 7628, 7630, 7635, 7636, 7642, 7644, 7651, 7657, 7658, 7665, 7671, 7675, 7677,
            7685, 7692, 7698, 7706, 7707, 7713, 7724, 7726, 7728, 7733, 7747, 7754, 7759, 7769,
            7770, 7782, 7789, 7790, 7791, 7822, 7826, 7831, 7832, 7840, 7847, 7852, 7868, 7871,
            7874, 7881, 7882, 7888, 7892, 7909, 7913, 7915, 7923, 7936, 7938, 7944, 7945, 7950,
            7952, 7955, 7964, 7972, 7985, 7986, 7987, 7999] ++
          (
            [8000, 8018, 8034, 8036, 8057, 8067, 8069, 8076, 8078, 8085, 8095, 8098, 8109,
              8116, 8119, 8123, 8126, 8127, 8141, 8154, 8155, 8158, 8160, 8161, 8167, 8169,
              8200, 8202, 8204, 8209, 8216, 8223, 8225, 8231, 8246, 8251, 8266, 8274, 8277,
              8281, 8284, 8286, 8287, 8291, 8302, 8305, 8315, 8322, 8328, 8333, 8343, 8344,
              8364, 8372, 8384, 8389, 8403, 8405, 8406, 8410, 8421, 8426, 8441, 8442] ++
            [8448, 8477, 8482, 8483, 8491, 8496, 8503, 8508, 8510, 8512, 8519, 8526, 8529,
              8532, 8533, 8553, 8560, 8561, 8564, 8574, 8587, 8589, 8592, 8594, 8601, 8606,
              8615, 8620, 8643, 8650, 8651, 8659, 8669, 8687, 8690, 8694, 8700, 8708, 8713,
              8715, 8725, 8729, 8742, 8743, 8749, 8756, 8770, 8774, 8778, 8783, 8792, 8805,
              8806, 8811, 8813, 8820, 8823, 8840, 8851, 8854, 8855, 8860, 8874, 8876]
          )
        )
      )
    )
  )

private theorem candidate27KernelGrouped17794Genus1KeyCoverage :
    groupedCosetSignatureCoverage
        candidate27KernelGrouped17794Genus1AcceptedResidues
        8897 2 candidate27KernelGrouped17794Genus1Keys
        (fun r ↦
          (candidate27KernelGrouped17794Genus1Factor14ClassesIndex (r % 14),
            candidate27KernelGrouped17794Genus1Factor31ClassesIndex (r % 31),
            candidate27KernelGrouped17794Genus1Factor41ClassesIndex (r % 41))) =
      true :=
  (candidate27KernelGrouped17794Genus1AppendCovered
    (candidate27KernelGrouped17794Genus1AppendCovered
      (candidate27KernelGrouped17794Genus1AppendCovered
        (candidate27KernelGrouped17794Genus1AppendCovered
          candidate27KernelGrouped17794Genus1CoveredFrom0
          candidate27KernelGrouped17794Genus1CoveredFrom64)
        (candidate27KernelGrouped17794Genus1AppendCovered
          candidate27KernelGrouped17794Genus1CoveredFrom128
          (candidate27KernelGrouped17794Genus1AppendCovered
            candidate27KernelGrouped17794Genus1CoveredFrom192
            candidate27KernelGrouped17794Genus1CoveredFrom256)))
      (candidate27KernelGrouped17794Genus1AppendCovered
        (candidate27KernelGrouped17794Genus1AppendCovered
          candidate27KernelGrouped17794Genus1CoveredFrom320
          candidate27KernelGrouped17794Genus1CoveredFrom384)
        (candidate27KernelGrouped17794Genus1AppendCovered
          candidate27KernelGrouped17794Genus1CoveredFrom448
          (candidate27KernelGrouped17794Genus1AppendCovered
            candidate27KernelGrouped17794Genus1CoveredFrom512
            candidate27KernelGrouped17794Genus1CoveredFrom576))))
    (candidate27KernelGrouped17794Genus1AppendCovered
      (candidate27KernelGrouped17794Genus1AppendCovered
        (candidate27KernelGrouped17794Genus1AppendCovered
          candidate27KernelGrouped17794Genus1CoveredFrom640
          candidate27KernelGrouped17794Genus1CoveredFrom704)
        (candidate27KernelGrouped17794Genus1AppendCovered
          candidate27KernelGrouped17794Genus1CoveredFrom768
          (candidate27KernelGrouped17794Genus1AppendCovered
            candidate27KernelGrouped17794Genus1CoveredFrom832
            candidate27KernelGrouped17794Genus1CoveredFrom896)))
      (candidate27KernelGrouped17794Genus1AppendCovered
        (candidate27KernelGrouped17794Genus1AppendCovered
          candidate27KernelGrouped17794Genus1CoveredFrom960
          (candidate27KernelGrouped17794Genus1AppendCovered
            candidate27KernelGrouped17794Genus1CoveredFrom1024
            candidate27KernelGrouped17794Genus1CoveredFrom1088))
        (candidate27KernelGrouped17794Genus1AppendCovered
          candidate27KernelGrouped17794Genus1CoveredFrom1152
          (candidate27KernelGrouped17794Genus1AppendCovered
            candidate27KernelGrouped17794Genus1CoveredFrom1216
            candidate27KernelGrouped17794Genus1CoveredFrom1280)))))
theorem candidate27KernelGrouped17794Genus1Joint :
    ∀ r : Fin 17794,
      groupedCosetJointCheck 328 14 31 41 8897
          candidate27KernelGrouped17794Genus1AcceptedResidues
          candidate27KernelGrouped17794Genus1Factor14Classes
          candidate27KernelGrouped17794Genus1Factor31Classes
          candidate27KernelGrouped17794Genus1Factor41Classes r.val =
        true :=
  groupedCosetJointCheck_of_signatures (count := 328) (q₀ := 14) (q₁ := 31) (q₂ := 41)
    (period := 8897) (copies := 2) (by decide) (by decide)
    candidate27KernelGrouped17794Genus1AcceptedResidues
    candidate27KernelGrouped17794Genus1Factor14ClassesIndex
    candidate27KernelGrouped17794Genus1Factor31ClassesIndex
    candidate27KernelGrouped17794Genus1Factor41ClassesIndex
    candidate27KernelGrouped17794Genus1Factor14ClassesGroup
    candidate27KernelGrouped17794Genus1Factor31ClassesGroup
    candidate27KernelGrouped17794Genus1Factor41ClassesGroup
    candidate27KernelGrouped17794Genus1Keys candidate27KernelGrouped17794Genus1AllKeys
    candidate27KernelGrouped17794Genus1KeyCoverage

end Freely290
