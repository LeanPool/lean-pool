/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27KernelGrouped20254Genus1Signature0
public import LeanPool.Freely290.Candidate27KernelGrouped20254Genus1Signature1
public import LeanPool.Freely290.Candidate27KernelGrouped20254Genus1Signature2
public import LeanPool.Freely290.Candidate27KernelGrouped20254Genus1Signature3
public import LeanPool.Freely290.Candidate27KernelGrouped20254Genus1Signature4
public import LeanPool.Freely290.Candidate27KernelGrouped20254Genus1Signature5
public import LeanPool.Freely290.Candidate27KernelGrouped20254Genus1Signature6

/-! # Candidate 27 kernel grouped 20254 genus 1 joint

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

private def candidate27KernelGrouped20254Genus1Keys : List GroupedCosetKey :=
  [(0, 0, 1), (0, 2, 0), (0, 2, 1), (1, 0, 0), (1, 0, 1), (1, 2, 0), (1, 2, 1)]
private theorem candidate27KernelGrouped20254Genus1AllKeys :
    ∀ key ∈ candidate27KernelGrouped20254Genus1Keys,
      groupedCosetKeyValid 450 candidate27KernelGrouped20254Genus1Factor19ClassesGroup
          candidate27KernelGrouped20254Genus1Factor26ClassesGroup
          candidate27KernelGrouped20254Genus1Factor41ClassesGroup key =
        true :=
  by
  intro key hk
  simp only [candidate27KernelGrouped20254Genus1Keys, List.mem_cons, List.not_mem_nil,
    or_false] at hk
  rcases hk with h | h | h | h | h | h | h
  · subst key; exact candidate27KernelGrouped20254Genus1Key0
  · subst key; exact candidate27KernelGrouped20254Genus1Key1
  · subst key; exact candidate27KernelGrouped20254Genus1Key2
  · subst key; exact candidate27KernelGrouped20254Genus1Key3
  · subst key; exact candidate27KernelGrouped20254Genus1Key4
  · subst key; exact candidate27KernelGrouped20254Genus1Key5
  · subst key; exact candidate27KernelGrouped20254Genus1Key6
private def candidate27KernelGrouped20254Genus1CoversResidues (xs : List ℕ) : Bool :=
  groupedCosetSignatureCoverage xs 10127 2 candidate27KernelGrouped20254Genus1Keys
    (fun r ↦
      (candidate27KernelGrouped20254Genus1Factor19ClassesIndex (r % 19),
        candidate27KernelGrouped20254Genus1Factor26ClassesIndex (r % 26),
        candidate27KernelGrouped20254Genus1Factor41ClassesIndex (r % 41)))
private theorem candidate27KernelGrouped20254Genus1AppendCovered {xs ys : List ℕ}
    (hx : candidate27KernelGrouped20254Genus1CoversResidues xs = true)
    (hy : candidate27KernelGrouped20254Genus1CoversResidues ys = true) :
    candidate27KernelGrouped20254Genus1CoversResidues (xs ++ ys) = true :=
  by
  unfold candidate27KernelGrouped20254Genus1CoversResidues
    groupedCosetSignatureCoverage at *
  rw [List.all_append, hx, hy, Bool.true_and]
private theorem candidate27KernelGrouped20254Genus1CoveredFrom0 :
    candidate27KernelGrouped20254Genus1CoversResidues
        [5, 20, 39, 45, 57, 73, 80, 83, 102, 115, 119, 123, 125, 156, 163, 169, 180, 182,
          187, 195, 197, 201, 206, 210, 213, 214, 215, 226, 228, 245, 247, 254, 266, 267,
          271, 286, 291, 292, 305, 310, 320, 323, 327, 330, 332, 346, 349, 351, 353, 359,
          370, 377, 385, 405, 408, 410, 418, 435, 442, 453, 460, 461, 476, 492] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped20254Genus1CoveredFrom64 :
    candidate27KernelGrouped20254Genus1CoversResidues
        [494, 500, 501, 513, 533, 538, 541, 551, 570, 574, 579, 590, 605, 606, 613, 617,
          619, 624, 631, 652, 655, 657, 665, 674, 676, 681, 689, 695, 707, 720, 722, 728,
          733, 739, 746, 747, 748, 761, 769, 780, 788, 795, 799, 804, 821, 824, 840, 843,
          845, 852, 853, 856, 860, 866, 871, 879, 897, 902, 904, 910, 912, 918, 923,
          938] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped20254Genus1CoveredFrom128 :
    candidate27KernelGrouped20254Genus1CoversResidues
        [942, 947, 951, 975, 980, 986, 988, 993, 994, 1007, 1016, 1027, 1033, 1035, 1045,
          1046, 1061, 1064, 1068, 1071, 1084, 1087, 1099, 1103, 1107, 1111, 1125, 1138,
          1144, 1146, 1149, 1157, 1164, 1168, 1185, 1189, 1194, 1198, 1214, 1220, 1222,
          1235, 1240, 1246, 1255, 1261, 1263, 1279, 1280, 1289, 1292, 1308, 1311, 1320,
          1328, 1337, 1354, 1358, 1373, 1384, 1385, 1393, 1396, 1398] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped20254Genus1CoveredFrom192 :
    candidate27KernelGrouped20254Genus1CoversResidues
        [1404, 1410, 1412, 1415, 1417, 1425, 1430, 1436, 1445, 1451, 1467, 1474, 1480,
          1501, 1508, 1521, 1526, 1527, 1540, 1558, 1562, 1567, 1578, 1581, 1594, 1597,
          1601, 1607, 1619, 1620, 1631, 1632, 1638, 1640, 1645, 1658, 1672, 1677, 1679,
          1683, 1697, 1714, 1721, 1727, 1740, 1753, 1755, 1768, 1773, 1783, 1786, 1802,
          1805, 1809, 1812, 1814, 1822, 1825, 1835, 1840, 1841, 1844, 1854, 1866] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped20254Genus1CoveredFrom256 :
    candidate27KernelGrouped20254Genus1CoversResidues
        [1878, 1885, 1887, 1890, 1904, 1906, 1909, 1911, 1917, 1919, 1926, 1935, 1943,
          1945, 1958, 1963, 1968, 1976, 2000, 2004, 2030, 2034, 2049, 2052, 2059, 2075,
          2082, 2087, 2091, 2095, 2099, 2101, 2114, 2132, 2134, 2137, 2152, 2153, 2163,
          2164, 2171, 2173, 2177, 2182, 2189, 2191, 2204, 2205, 2210, 2215, 2223, 2230,
          2234, 2247, 2251, 2280, 2286, 2296, 2306, 2316, 2319, 2327, 2329, 2335] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped20254Genus1CoveredFrom320 :
    candidate27KernelGrouped20254Genus1CoversResidues
        [2338, 2342, 2346, 2353, 2360, 2373, 2379, 2386, 2394, 2398, 2399, 2403, 2410,
          2411, 2418, 2420, 2424, 2429, 2437, 2439, 2451, 2452, 2455, 2462, 2468, 2470,
          2476, 2481, 2496, 2509, 2517, 2524, 2533, 2543, 2546, 2550, 2563, 2574, 2581,
          2582, 2585, 2593, 2608, 2619, 2620, 2626, 2628, 2633, 2645, 2647, 2657, 2660,
          2665, 2667, 2683, 2685, 2686, 2696, 2698, 2702, 2704, 2715, 2722, 2724] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped20254Genus1CoveredFrom384 :
    candidate27KernelGrouped20254Genus1CoversResidues
        [2737, 2743, 2745, 2756, 2780, 2790, 2793, 2797, 2813, 2819, 2821, 2828, 2829,
          2847, 2854, 2866, 2875, 2878, 2880, 2886, 2888, 2893, 2907, 2912, 2927, 2931,
          2932, 2943, 2951, 2956, 2962, 2970, 2975, 2983, 2984, 2988, 2992, 3003, 3009,
          3011, 3018, 3044, 3057, 3066, 3070, 3075, 3076, 3079, 3083, 3114, 3120, 3125,
          3139, 3141, 3152, 3159, 3161, 3165, 3177, 3178, 3180, 3190, 3193, 3196] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped20254Genus1CoveredFrom448 :
    candidate27KernelGrouped20254Genus1CoversResidues
        [3198, 3203, 3216, 3218, 3230, 3231, 3235, 3237, 3239, 3255, 3284, 3296, 3313,
          3317, 3322, 3323, 3326, 3330, 3341, 3360, 3361, 3367, 3372, 3380, 3382, 3387,
          3393, 3398, 3399, 3401, 3408, 3412, 3421, 3424, 3426, 3439, 3440, 3443, 3445,
          3464, 3465, 3469, 3477, 3484, 3486, 3503, 3505, 3516, 3521, 3531, 3534, 3551,
          3557, 3562, 3569, 3577, 3583, 3588, 3607, 3608, 3616, 3629, 3633, 3640] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped20254Genus1CoveredFrom512 :
    candidate27KernelGrouped20254Genus1CoversResidues
        [3645, 3648, 3653, 3659, 3672, 3674, 3686, 3690, 3692, 3710, 3711, 3729, 3731,
          3733, 3749, 3752, 3762, 3763, 3768, 3781, 3788, 3790, 3804, 3809, 3811, 3817,
          3854, 3855, 3863, 3874, 3885, 3887, 3893, 3895, 3900, 3911, 3915, 3918, 3920,
          3931, 3934, 3937, 3944, 3952, 3957, 3959, 3972, 3976, 3978, 3997, 4009, 4010,
          4028, 4051, 4054, 4058, 4063, 4064, 4067, 4075, 4077, 4082, 4090, 4101] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped20254Genus1CoveredFrom576 :
    candidate27KernelGrouped20254Genus1CoversResidues
        [4102, 4108, 4110, 4121, 4123, 4132, 4139, 4140, 4142, 4149, 4162, 4166, 4178,
          4180, 4181, 4184, 4186, 4191, 4205, 4218, 4219, 4223, 4225, 4227, 4243, 4244,
          4246, 4256, 4262, 4272, 4282, 4284, 4295, 4301, 4303, 4305, 4310, 4314, 4336,
          4337, 4348, 4355, 4362, 4379, 4386, 4387, 4389, 4396, 4405, 4412, 4427, 4428,
          4433, 4438, 4444, 4446, 4451, 4453, 4465, 4470, 4474, 4485, 4490, 4500] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped20254Genus1CoveredFrom640 :
    candidate27KernelGrouped20254Genus1CoversResidues
        [4509, 4519, 4526, 4531, 4542, 4550, 4552, 4561, 4569, 4571, 4576, 4583, 4584,
          4596, 4602, 4615, 4617, 4623, 4628, 4633, 4634, 4641, 4643, 4656, 4672, 4674,
          4675, 4678, 4699, 4713, 4717, 4719, 4738, 4740, 4747, 4751, 4756, 4766, 4776,
          4789, 4792, 4795, 4797, 4799, 4805, 4818, 4830, 4842, 4843, 4854, 4856, 4869,
          4870, 4875, 4880, 4881, 4883, 4888, 4899, 4919, 4921, 4922, 4925, 4938] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped20254Genus1CoveredFrom704 :
    candidate27KernelGrouped20254Genus1CoversResidues
        [4940, 4945, 4951, 4959, 4960, 4966, 4979, 4984, 4994, 4997, 4998, 5003, 5020,
          5023, 5025, 5033, 5039, 5042, 5044, 5051, 5052, 5059, 5063, 5089, 5109, 5115,
          5116, 5117, 5120, 5127, 5130, 5135, 5141, 5146, 5150, 5156, 5166, 5168, 5174,
          5187, 5198, 5206, 5207, 5211, 5215, 5232, 5244, 5250, 5280, 5289, 5291, 5293,
          5298, 5299, 5310, 5312, 5325, 5348, 5350, 5362, 5363, 5367, 5369, 5375] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped20254Genus1CoveredFrom768 :
    candidate27KernelGrouped20254Genus1CoversResidues
        [5402, 5403, 5413, 5416, 5421, 5432, 5445, 5453, 5454, 5458, 5462, 5473, 5478,
          5492, 5510, 5514, 5517, 5519, 5527, 5530, 5533, 5536, 5540, 5545, 5553, 5571,
          5572, 5584, 5592, 5597, 5609, 5616, 5621, 5622, 5635, 5640, 5648, 5649, 5650,
          5660, 5662, 5663, 5666, 5668, 5679, 5681, 5700, 5701, 5707, 5709, 5720, 5735,
          5738, 5739, 5744, 5761, 5777, 5780, 5783, 5785, 5804, 5806, 5818, 5830] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped20254Genus1CoveredFrom832 :
    candidate27KernelGrouped20254Genus1CoversResidues
        [5831, 5842, 5858, 5861, 5863, 5868, 5871, 5894, 5895, 5896, 5909, 5913, 5920,
          5935, 5947, 5954, 5982, 5985, 5986, 5991, 6004, 6011, 6027, 6032, 6043, 6047,
          6058, 6066, 6077, 6078, 6084, 6086, 6089, 6091, 6099, 6104, 6105, 6108, 6110,
          6118, 6125, 6129, 6134, 6141, 6142, 6154, 6160, 6173, 6175, 6181, 6182, 6186,
          6195, 6199, 6201, 6214, 6222, 6232, 6233, 6248, 6255, 6268, 6271, 6274] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped20254Genus1CoveredFrom896 :
    candidate27KernelGrouped20254Genus1CoversResidues
        [6277, 6281, 6294, 6298, 6305, 6312, 6313, 6324, 6346, 6350, 6351, 6355, 6357,
          6363, 6365, 6376, 6388, 6391, 6401, 6404, 6414, 6427, 6428, 6429, 6433, 6441,
          6442, 6446, 6469, 6476, 6479, 6480, 6498, 6515, 6518, 6521, 6524, 6528, 6537,
          6552, 6559, 6560, 6578, 6580, 6583, 6585, 6591, 6593, 6597, 6599, 6602, 6609,
          6610, 6617, 6619, 6632, 6637, 6638, 6650, 6651, 6667, 6674, 6675, 6688] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped20254Genus1CoveredFrom960 :
    candidate27KernelGrouped20254Genus1CoversResidues
        [6693, 6708, 6714, 6716, 6723, 6726, 6732, 6742, 6745, 6749, 6765, 6773, 6775,
          6781, 6788, 6806, 6807, 6827, 6838, 6845, 6846, 6849, 6851, 6856, 6857, 6870,
          6879, 6883, 6884, 6897, 6898, 6908, 6921, 6927, 6960, 6961, 6970, 6974, 6979,
          7001, 7009, 7012, 7015, 7020, 7027, 7031, 7053, 7054, 7072, 7077, 7085, 7091,
          7092, 7093, 7098, 7103, 7111, 7113, 7126, 7129, 7130, 7132, 7142, 7144] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped20254Genus1CoveredFrom1024 :
    candidate27KernelGrouped20254Genus1CoversResidues
        [7150, 7155, 7170, 7174, 7183, 7191, 7207, 7208, 7217, 7220, 7221, 7226, 7236,
          7239, 7248, 7256, 7259, 7262, 7265, 7267, 7275, 7278, 7282, 7288, 7293, 7300,
          7319, 7321, 7334, 7338, 7339, 7340, 7343, 7360, 7364, 7376, 7378, 7379, 7389,
          7416, 7417, 7421, 7429, 7430, 7454, 7457, 7464, 7467, 7483, 7493, 7495, 7503,
          7512, 7521, 7535, 7540, 7548, 7560, 7581, 7585, 7586, 7587, 7590, 7605] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped20254Genus1CoveredFrom1088 :
    candidate27KernelGrouped20254Genus1CoversResidues
        [7616, 7624, 7625, 7626, 7636, 7642, 7644, 7649, 7657, 7662, 7663, 7668, 7676,
          7677, 7683, 7685, 7704, 7733, 7740, 7750, 7753, 7759, 7769, 7772, 7780, 7782,
          7794, 7795, 7806, 7813, 7815, 7826, 7832, 7833, 7839, 7847, 7852, 7854, 7863,
          7867, 7870, 7871, 7872, 7873, 7904, 7909, 7911, 7915, 7923, 7949, 7958, 7962,
          7977, 7987, 7997, 8000, 8003, 8015, 8016, 8027, 8034, 8041, 8054, 8067] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped20254Genus1CoveredFrom1152 :
    candidate27KernelGrouped20254Genus1CoversResidues
        [8073, 8075, 8079, 8081, 8086, 8110, 8114, 8117, 8118, 8119, 8120, 8136, 8138,
          8143, 8149, 8151, 8157, 8158, 8175, 8177, 8179, 8190, 8195, 8196, 8198, 8205,
          8208, 8209, 8231, 8236, 8250, 8257, 8262, 8266, 8274, 8281, 8300, 8307, 8314,
          8322, 8327, 8328, 8331, 8333, 8339, 8341, 8346, 8348, 8364, 8365, 8366, 8380,
          8385, 8396, 8403, 8404, 8405, 8409, 8426, 8437, 8442, 8445, 8455, 8456] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped20254Genus1CoveredFrom1216 :
    candidate27KernelGrouped20254Genus1CoversResidues
        [8471, 8478, 8483, 8491, 8497, 8510, 8523, 8528, 8536, 8548, 8559, 8561, 8567,
          8569, 8573, 8574, 8578, 8585, 8608, 8611, 8612, 8614, 8626, 8630, 8643, 8650,
          8651, 8652, 8656, 8669, 8671, 8684, 8690, 8692, 8702, 8708, 8725, 8728, 8738,
          8741, 8749, 8751, 8756, 8764, 8770, 8775, 8782, 8783, 8794, 8795, 8806, 8814,
          8816, 8820, 8825, 8833, 8835, 8840, 8846, 8851, 8855, 8858, 8860, 8861] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped20254Genus1CoveredFrom1280 :
    candidate27KernelGrouped20254Genus1CoversResidues
        [8874, 8877, 8879, 8892, 8897, 8898, 8899, 8918, 8920, 8936, 8937, 8939, 8946,
          8975, 8977, 8988, 9004, 9011, 9015, 9022, 9029, 9030, 9041, 9053, 9061, 9063,
          9069, 9079, 9082, 9093, 9098, 9102, 9106, 9107, 9118, 9120, 9139, 9144, 9145,
          9159, 9163, 9183, 9184, 9186, 9193, 9202, 9215, 9224, 9235, 9241, 9243, 9245,
          9250, 9258, 9262, 9264, 9276, 9289, 9297, 9302, 9308, 9315, 9316, 9327] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped20254Genus1CoveredFrom1344 :
    candidate27KernelGrouped20254Genus1CoversResidues
        [9340, 9349, 9352, 9353, 9368, 9371, 9373, 9384, 9391, 9393, 9397, 9405, 9410,
          9412, 9414, 9425, 9430, 9431, 9440, 9462, 9466, 9469, 9471, 9479, 9492, 9511,
          9516, 9535, 9544, 9549, 9555, 9557, 9561, 9562, 9563, 9573, 9574, 9576, 9592,
          9596, 9599, 9602, 9612, 9614, 9615, 9625, 9631, 9633, 9639, 9640, 9644, 9653,
          9672, 9677, 9678, 9680, 9696, 9709, 9713, 9716, 9718, 9726, 9735, 9737] =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped20254Genus1CoveredFrom1408 :
    candidate27KernelGrouped20254Genus1CoversResidues
        [9748, 9756, 9758, 9763, 9783, 9789, 9791, 9794, 9804, 9808, 9809, 9815, 9820,
          9830, 9839, 9848, 9849, 9861, 9865, 9872, 9880, 9885, 9886, 9891, 9899, 9904,
          9906, 9924, 9927, 9938, 9943, 9953, 9963, 9965, 9973, 9979, 9984, 9986, 9995,
          9999, 10003, 10005, 10029, 10036, 10041, 10043, 10049, 10055, 10068, 10070,
          10077, 10081, 10086, 10090, 10094, 10095, 10096, 10106, 10109, 10119, 10125] =
      true :=
  by decide +kernel
/-- Admissible residues for the genus-one coset certificate. -/
def candidate27KernelGrouped20254Genus1AcceptedResidues : List ℕ :=
  (
    (
      (
        (
          [5, 20, 39, 45, 57, 73, 80, 83, 102, 115, 119, 123, 125, 156, 163, 169, 180, 182,
            187, 195, 197, 201, 206, 210, 213, 214, 215, 226, 228, 245, 247, 254, 266, 267,
            271, 286, 291, 292, 305, 310, 320, 323, 327, 330, 332, 346, 349, 351, 353, 359,
            370, 377, 385, 405, 408, 410, 418, 435, 442, 453, 460, 461, 476, 492] ++
          [494, 500, 501, 513, 533, 538, 541, 551, 570, 574, 579, 590, 605, 606, 613, 617, 619,
            624, 631, 652, 655, 657, 665, 674, 676, 681, 689, 695, 707, 720, 722, 728, 733,
            739, 746, 747, 748, 761, 769, 780, 788, 795, 799, 804, 821, 824, 840, 843, 845,
            852, 853, 856, 860, 866, 871, 879, 897, 902, 904, 910, 912, 918, 923, 938]
        ) ++
        (
          [942, 947, 951, 975, 980, 986, 988, 993, 994, 1007, 1016, 1027, 1033, 1035, 1045,
            1046, 1061, 1064, 1068, 1071, 1084, 1087, 1099, 1103, 1107, 1111, 1125, 1138, 1144,
            1146, 1149, 1157, 1164, 1168, 1185, 1189, 1194, 1198, 1214, 1220, 1222, 1235, 1240,
            1246, 1255, 1261, 1263, 1279, 1280, 1289, 1292, 1308, 1311, 1320, 1328, 1337, 1354,
            1358, 1373, 1384, 1385, 1393, 1396, 1398] ++
          (
            [1404, 1410, 1412, 1415, 1417, 1425, 1430, 1436, 1445, 1451, 1467, 1474, 1480,
              1501, 1508, 1521, 1526, 1527, 1540, 1558, 1562, 1567, 1578, 1581, 1594, 1597,
              1601, 1607, 1619, 1620, 1631, 1632, 1638, 1640, 1645, 1658, 1672, 1677, 1679,
              1683, 1697, 1714, 1721, 1727, 1740, 1753, 1755, 1768, 1773, 1783, 1786, 1802,
              1805, 1809, 1812, 1814, 1822, 1825, 1835, 1840, 1841, 1844, 1854, 1866] ++
            [1878, 1885, 1887, 1890, 1904, 1906, 1909, 1911, 1917, 1919, 1926, 1935, 1943,
              1945, 1958, 1963, 1968, 1976, 2000, 2004, 2030, 2034, 2049, 2052, 2059, 2075,
              2082, 2087, 2091, 2095, 2099, 2101, 2114, 2132, 2134, 2137, 2152, 2153, 2163,
              2164, 2171, 2173, 2177, 2182, 2189, 2191, 2204, 2205, 2210, 2215, 2223, 2230,
              2234, 2247, 2251, 2280, 2286, 2296, 2306, 2316, 2319, 2327, 2329, 2335]
          )
        )
      ) ++
      (
        (
          [2338, 2342, 2346, 2353, 2360, 2373, 2379, 2386, 2394, 2398, 2399, 2403, 2410, 2411,
            2418, 2420, 2424, 2429, 2437, 2439, 2451, 2452, 2455, 2462, 2468, 2470, 2476, 2481,
            2496, 2509, 2517, 2524, 2533, 2543, 2546, 2550, 2563, 2574, 2581, 2582, 2585, 2593,
            2608, 2619, 2620, 2626, 2628, 2633, 2645, 2647, 2657, 2660, 2665, 2667, 2683, 2685,
            2686, 2696, 2698, 2702, 2704, 2715, 2722, 2724] ++
          (
            [2737, 2743, 2745, 2756, 2780, 2790, 2793, 2797, 2813, 2819, 2821, 2828, 2829,
              2847, 2854, 2866, 2875, 2878, 2880, 2886, 2888, 2893, 2907, 2912, 2927, 2931,
              2932, 2943, 2951, 2956, 2962, 2970, 2975, 2983, 2984, 2988, 2992, 3003, 3009,
              3011, 3018, 3044, 3057, 3066, 3070, 3075, 3076, 3079, 3083, 3114, 3120, 3125,
              3139, 3141, 3152, 3159, 3161, 3165, 3177, 3178, 3180, 3190, 3193, 3196] ++
            [3198, 3203, 3216, 3218, 3230, 3231, 3235, 3237, 3239, 3255, 3284, 3296, 3313,
              3317, 3322, 3323, 3326, 3330, 3341, 3360, 3361, 3367, 3372, 3380, 3382, 3387,
              3393, 3398, 3399, 3401, 3408, 3412, 3421, 3424, 3426, 3439, 3440, 3443, 3445,
              3464, 3465, 3469, 3477, 3484, 3486, 3503, 3505, 3516, 3521, 3531, 3534, 3551,
              3557, 3562, 3569, 3577, 3583, 3588, 3607, 3608, 3616, 3629, 3633, 3640]
          )
        ) ++
        (
          [3645, 3648, 3653, 3659, 3672, 3674, 3686, 3690, 3692, 3710, 3711, 3729, 3731, 3733,
            3749, 3752, 3762, 3763, 3768, 3781, 3788, 3790, 3804, 3809, 3811, 3817, 3854, 3855,
            3863, 3874, 3885, 3887, 3893, 3895, 3900, 3911, 3915, 3918, 3920, 3931, 3934, 3937,
            3944, 3952, 3957, 3959, 3972, 3976, 3978, 3997, 4009, 4010, 4028, 4051, 4054, 4058,
            4063, 4064, 4067, 4075, 4077, 4082, 4090, 4101] ++
          (
            [4102, 4108, 4110, 4121, 4123, 4132, 4139, 4140, 4142, 4149, 4162, 4166, 4178,
              4180, 4181, 4184, 4186, 4191, 4205, 4218, 4219, 4223, 4225, 4227, 4243, 4244,
              4246, 4256, 4262, 4272, 4282, 4284, 4295, 4301, 4303, 4305, 4310, 4314, 4336,
              4337, 4348, 4355, 4362, 4379, 4386, 4387, 4389, 4396, 4405, 4412, 4427, 4428,
              4433, 4438, 4444, 4446, 4451, 4453, 4465, 4470, 4474, 4485, 4490, 4500] ++
            [4509, 4519, 4526, 4531, 4542, 4550, 4552, 4561, 4569, 4571, 4576, 4583, 4584,
              4596, 4602, 4615, 4617, 4623, 4628, 4633, 4634, 4641, 4643, 4656, 4672, 4674,
              4675, 4678, 4699, 4713, 4717, 4719, 4738, 4740, 4747, 4751, 4756, 4766, 4776,
              4789, 4792, 4795, 4797, 4799, 4805, 4818, 4830, 4842, 4843, 4854, 4856, 4869,
              4870, 4875, 4880, 4881, 4883, 4888, 4899, 4919, 4921, 4922, 4925, 4938]
          )
        )
      )
    ) ++
    (
      (
        (
          [4940, 4945, 4951, 4959, 4960, 4966, 4979, 4984, 4994, 4997, 4998, 5003, 5020, 5023,
            5025, 5033, 5039, 5042, 5044, 5051, 5052, 5059, 5063, 5089, 5109, 5115, 5116, 5117,
            5120, 5127, 5130, 5135, 5141, 5146, 5150, 5156, 5166, 5168, 5174, 5187, 5198, 5206,
            5207, 5211, 5215, 5232, 5244, 5250, 5280, 5289, 5291, 5293, 5298, 5299, 5310, 5312,
            5325, 5348, 5350, 5362, 5363, 5367, 5369, 5375] ++
          (
            [5402, 5403, 5413, 5416, 5421, 5432, 5445, 5453, 5454, 5458, 5462, 5473, 5478,
              5492, 5510, 5514, 5517, 5519, 5527, 5530, 5533, 5536, 5540, 5545, 5553, 5571,
              5572, 5584, 5592, 5597, 5609, 5616, 5621, 5622, 5635, 5640, 5648, 5649, 5650,
              5660, 5662, 5663, 5666, 5668, 5679, 5681, 5700, 5701, 5707, 5709, 5720, 5735,
              5738, 5739, 5744, 5761, 5777, 5780, 5783, 5785, 5804, 5806, 5818, 5830] ++
            [5831, 5842, 5858, 5861, 5863, 5868, 5871, 5894, 5895, 5896, 5909, 5913, 5920,
              5935, 5947, 5954, 5982, 5985, 5986, 5991, 6004, 6011, 6027, 6032, 6043, 6047,
              6058, 6066, 6077, 6078, 6084, 6086, 6089, 6091, 6099, 6104, 6105, 6108, 6110,
              6118, 6125, 6129, 6134, 6141, 6142, 6154, 6160, 6173, 6175, 6181, 6182, 6186,
              6195, 6199, 6201, 6214, 6222, 6232, 6233, 6248, 6255, 6268, 6271, 6274]
          )
        ) ++
        (
          [6277, 6281, 6294, 6298, 6305, 6312, 6313, 6324, 6346, 6350, 6351, 6355, 6357, 6363,
            6365, 6376, 6388, 6391, 6401, 6404, 6414, 6427, 6428, 6429, 6433, 6441, 6442, 6446,
            6469, 6476, 6479, 6480, 6498, 6515, 6518, 6521, 6524, 6528, 6537, 6552, 6559, 6560,
            6578, 6580, 6583, 6585, 6591, 6593, 6597, 6599, 6602, 6609, 6610, 6617, 6619, 6632,
            6637, 6638, 6650, 6651, 6667, 6674, 6675, 6688] ++
          (
            [6693, 6708, 6714, 6716, 6723, 6726, 6732, 6742, 6745, 6749, 6765, 6773, 6775,
              6781, 6788, 6806, 6807, 6827, 6838, 6845, 6846, 6849, 6851, 6856, 6857, 6870,
              6879, 6883, 6884, 6897, 6898, 6908, 6921, 6927, 6960, 6961, 6970, 6974, 6979,
              7001, 7009, 7012, 7015, 7020, 7027, 7031, 7053, 7054, 7072, 7077, 7085, 7091,
              7092, 7093, 7098, 7103, 7111, 7113, 7126, 7129, 7130, 7132, 7142, 7144] ++
            [7150, 7155, 7170, 7174, 7183, 7191, 7207, 7208, 7217, 7220, 7221, 7226, 7236,
              7239, 7248, 7256, 7259, 7262, 7265, 7267, 7275, 7278, 7282, 7288, 7293, 7300,
              7319, 7321, 7334, 7338, 7339, 7340, 7343, 7360, 7364, 7376, 7378, 7379, 7389,
              7416, 7417, 7421, 7429, 7430, 7454, 7457, 7464, 7467, 7483, 7493, 7495, 7503,
              7512, 7521, 7535, 7540, 7548, 7560, 7581, 7585, 7586, 7587, 7590, 7605]
          )
        )
      ) ++
      (
        (
          [7616, 7624, 7625, 7626, 7636, 7642, 7644, 7649, 7657, 7662, 7663, 7668, 7676, 7677,
            7683, 7685, 7704, 7733, 7740, 7750, 7753, 7759, 7769, 7772, 7780, 7782, 7794, 7795,
            7806, 7813, 7815, 7826, 7832, 7833, 7839, 7847, 7852, 7854, 7863, 7867, 7870, 7871,
            7872, 7873, 7904, 7909, 7911, 7915, 7923, 7949, 7958, 7962, 7977, 7987, 7997, 8000,
            8003, 8015, 8016, 8027, 8034, 8041, 8054, 8067] ++
          (
            [8073, 8075, 8079, 8081, 8086, 8110, 8114, 8117, 8118, 8119, 8120, 8136, 8138,
              8143, 8149, 8151, 8157, 8158, 8175, 8177, 8179, 8190, 8195, 8196, 8198, 8205,
              8208, 8209, 8231, 8236, 8250, 8257, 8262, 8266, 8274, 8281, 8300, 8307, 8314,
              8322, 8327, 8328, 8331, 8333, 8339, 8341, 8346, 8348, 8364, 8365, 8366, 8380,
              8385, 8396, 8403, 8404, 8405, 8409, 8426, 8437, 8442, 8445, 8455, 8456] ++
            [8471, 8478, 8483, 8491, 8497, 8510, 8523, 8528, 8536, 8548, 8559, 8561, 8567,
              8569, 8573, 8574, 8578, 8585, 8608, 8611, 8612, 8614, 8626, 8630, 8643, 8650,
              8651, 8652, 8656, 8669, 8671, 8684, 8690, 8692, 8702, 8708, 8725, 8728, 8738,
              8741, 8749, 8751, 8756, 8764, 8770, 8775, 8782, 8783, 8794, 8795, 8806, 8814,
              8816, 8820, 8825, 8833, 8835, 8840, 8846, 8851, 8855, 8858, 8860, 8861]
          )
        ) ++
        (
          [8874, 8877, 8879, 8892, 8897, 8898, 8899, 8918, 8920, 8936, 8937, 8939, 8946, 8975,
            8977, 8988, 9004, 9011, 9015, 9022, 9029, 9030, 9041, 9053, 9061, 9063, 9069, 9079,
            9082, 9093, 9098, 9102, 9106, 9107, 9118, 9120, 9139, 9144, 9145, 9159, 9163, 9183,
            9184, 9186, 9193, 9202, 9215, 9224, 9235, 9241, 9243, 9245, 9250, 9258, 9262, 9264,
            9276, 9289, 9297, 9302, 9308, 9315, 9316, 9327] ++
          (
            [9340, 9349, 9352, 9353, 9368, 9371, 9373, 9384, 9391, 9393, 9397, 9405, 9410,
              9412, 9414, 9425, 9430, 9431, 9440, 9462, 9466, 9469, 9471, 9479, 9492, 9511,
              9516, 9535, 9544, 9549, 9555, 9557, 9561, 9562, 9563, 9573, 9574, 9576, 9592,
              9596, 9599, 9602, 9612, 9614, 9615, 9625, 9631, 9633, 9639, 9640, 9644, 9653,
              9672, 9677, 9678, 9680, 9696, 9709, 9713, 9716, 9718, 9726, 9735, 9737] ++
            [9748, 9756, 9758, 9763, 9783, 9789, 9791, 9794, 9804, 9808, 9809, 9815, 9820,
              9830, 9839, 9848, 9849, 9861, 9865, 9872, 9880, 9885, 9886, 9891, 9899, 9904,
              9906, 9924, 9927, 9938, 9943, 9953, 9963, 9965, 9973, 9979, 9984, 9986, 9995,
              9999, 10003, 10005, 10029, 10036, 10041, 10043, 10049, 10055, 10068, 10070,
              10077, 10081, 10086, 10090, 10094, 10095, 10096, 10106, 10109, 10119, 10125]
          )
        )
      )
    )
  )

private theorem candidate27KernelGrouped20254Genus1KeyCoverage :
    groupedCosetSignatureCoverage
        candidate27KernelGrouped20254Genus1AcceptedResidues
        10127 2 candidate27KernelGrouped20254Genus1Keys
        (fun r ↦
          (candidate27KernelGrouped20254Genus1Factor19ClassesIndex (r % 19),
            candidate27KernelGrouped20254Genus1Factor26ClassesIndex (r % 26),
            candidate27KernelGrouped20254Genus1Factor41ClassesIndex (r % 41))) =
      true :=
  (candidate27KernelGrouped20254Genus1AppendCovered
    (candidate27KernelGrouped20254Genus1AppendCovered
      (candidate27KernelGrouped20254Genus1AppendCovered
        (candidate27KernelGrouped20254Genus1AppendCovered
          candidate27KernelGrouped20254Genus1CoveredFrom0
          candidate27KernelGrouped20254Genus1CoveredFrom64)
        (candidate27KernelGrouped20254Genus1AppendCovered
          candidate27KernelGrouped20254Genus1CoveredFrom128
          (candidate27KernelGrouped20254Genus1AppendCovered
            candidate27KernelGrouped20254Genus1CoveredFrom192
            candidate27KernelGrouped20254Genus1CoveredFrom256)))
      (candidate27KernelGrouped20254Genus1AppendCovered
        (candidate27KernelGrouped20254Genus1AppendCovered
          candidate27KernelGrouped20254Genus1CoveredFrom320
          (candidate27KernelGrouped20254Genus1AppendCovered
            candidate27KernelGrouped20254Genus1CoveredFrom384
            candidate27KernelGrouped20254Genus1CoveredFrom448))
        (candidate27KernelGrouped20254Genus1AppendCovered
          candidate27KernelGrouped20254Genus1CoveredFrom512
          (candidate27KernelGrouped20254Genus1AppendCovered
            candidate27KernelGrouped20254Genus1CoveredFrom576
            candidate27KernelGrouped20254Genus1CoveredFrom640))))
    (candidate27KernelGrouped20254Genus1AppendCovered
      (candidate27KernelGrouped20254Genus1AppendCovered
        (candidate27KernelGrouped20254Genus1AppendCovered
          candidate27KernelGrouped20254Genus1CoveredFrom704
          (candidate27KernelGrouped20254Genus1AppendCovered
            candidate27KernelGrouped20254Genus1CoveredFrom768
            candidate27KernelGrouped20254Genus1CoveredFrom832))
        (candidate27KernelGrouped20254Genus1AppendCovered
          candidate27KernelGrouped20254Genus1CoveredFrom896
          (candidate27KernelGrouped20254Genus1AppendCovered
            candidate27KernelGrouped20254Genus1CoveredFrom960
            candidate27KernelGrouped20254Genus1CoveredFrom1024)))
      (candidate27KernelGrouped20254Genus1AppendCovered
        (candidate27KernelGrouped20254Genus1AppendCovered
          candidate27KernelGrouped20254Genus1CoveredFrom1088
          (candidate27KernelGrouped20254Genus1AppendCovered
            candidate27KernelGrouped20254Genus1CoveredFrom1152
            candidate27KernelGrouped20254Genus1CoveredFrom1216))
        (candidate27KernelGrouped20254Genus1AppendCovered
          candidate27KernelGrouped20254Genus1CoveredFrom1280
          (candidate27KernelGrouped20254Genus1AppendCovered
            candidate27KernelGrouped20254Genus1CoveredFrom1344
            candidate27KernelGrouped20254Genus1CoveredFrom1408)))))
theorem candidate27KernelGrouped20254Genus1Joint :
    ∀ r : Fin 20254,
      groupedCosetJointCheck 450 19 26 41 10127
          candidate27KernelGrouped20254Genus1AcceptedResidues
          candidate27KernelGrouped20254Genus1Factor19Classes
          candidate27KernelGrouped20254Genus1Factor26Classes
          candidate27KernelGrouped20254Genus1Factor41Classes r.val =
        true :=
  groupedCosetJointCheck_of_signatures (count := 450) (q₀ := 19) (q₁ := 26) (q₂ := 41)
    (period := 10127) (copies := 2) (by decide) (by decide)
    candidate27KernelGrouped20254Genus1AcceptedResidues
    candidate27KernelGrouped20254Genus1Factor19ClassesIndex
    candidate27KernelGrouped20254Genus1Factor26ClassesIndex
    candidate27KernelGrouped20254Genus1Factor41ClassesIndex
    candidate27KernelGrouped20254Genus1Factor19ClassesGroup
    candidate27KernelGrouped20254Genus1Factor26ClassesGroup
    candidate27KernelGrouped20254Genus1Factor41ClassesGroup
    candidate27KernelGrouped20254Genus1Keys candidate27KernelGrouped20254Genus1AllKeys
    candidate27KernelGrouped20254Genus1KeyCoverage

end Freely290
