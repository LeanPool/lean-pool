/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.TwentySevenLines.TripleStabilizer

/-!
# The orbits of the stabiliser of three disjoint trihedral pairs on the skew triples

Let `T` be a partition of the twenty-seven lines into three trihedral pairs and `G_T` its
stabiliser, of order `1296` (`card_tripleStabilizer`). A skew triple `t` meets the three
trihedral pairs of `T` in `3 + 0 + 0`, `2 + 1 + 0` or `1 + 1 + 1` lines. In the second case, the
two lines `x, y` of `t` in the trihedral pair `Z ∈ T` are skew, so they lie in different rows and
columns of `Z`, and the array `Z` has exactly one line `c` skew to both: `t` is of one kind or the
other according as the third line of `t` meets `c` or not. The invariant `tripleInvariant T t`
records this: the sum of the squares of the numbers `|t ∩ Z|`, and the number of `Z ∈ T` in
which the line `c` exists and meets a line of `t`.

## Main results

* `orbit_tripleStabilizer`: two skew triples lie in one orbit of `G_T` if and only if they have the
  same invariant;
* `card_tripleInvariant`, `tripleInvariant_cases`: the invariant takes the four values
  `(9, 0), (5, 1), (3, 0), (5, 0)`, on `18`, `162`, `216` and `324` skew triples: `G_T` has four
  orbits on the `720` skew triples;
* `card_skewJoined_by_invariant`, `card_skewMatched_by_invariant`: the two skew triples
  skew-joined to a skew triple, and the two skew triples skew-matched to it, are distributed
  among the four orbits according to the table `neighbourTable`, the same for both relations.
  For instance, of the two skew triples skew-joined to a triple of the orbit of size `324`, one
  lies in that orbit and one in the orbit of size `162`; a triangle of pairwise skew-matched
  triples is formed of three triples of the orbit of size `18`, or of three of the orbit of size
  `216`, or of two of the orbit of size `324` and one of the orbit of size `162`.

## Implementation notes

For `T = {pair₀, pair₁, pair₂}`, transitivity on each orbit is checked by the kernel on
spanning trees of the four orbits under three explicit generators of `G_T`
(`generatorTable`); a skew triple is encoded by the number `729 a + 27 b + c` of its lines
`a < b < c`. The four computed orbits are disjoint, since the invariant separates them, and
have `720` elements in all, so they are all the skew triples. The general case is moved by the
automorphisms, which are transitive on the partitions into three trihedral pairs
(`exists_iso_trihedralTriple`).
-/

@[expose] public section

namespace LeanPool.TwentySevenLines

open Function

/-! ## Generators of the stabiliser of `baseTrihedralTriple` -/

/-- Three generators of the stabiliser of `baseTrihedralTriple` (the first is `cycleTable`), as
tables (found by a program). -/
def generatorTable : Fin 3 → Fin 27 → Fin 27 :=
  ![![3, 9, 26, 15, 19, 22, 4, 10, 25, 14, 18, 21, 24, 11,
      6, 7, 8, 5, 0, 1, 2, 17, 13, 12, 23, 20, 16],
    ![2, 12, 8, 19, 20, 18, 1, 13, 7, 22, 23, 21, 6, 17,
      10, 11, 9, 0, 25, 24, 26, 4, 5, 3, 14, 16, 15],
    ![10, 9, 11, 12, 13, 17, 25, 26, 24, 2, 1, 0, 5, 3,
      22, 19, 15, 4, 21, 18, 14, 23, 20, 16, 6, 7, 8]]

/-- Spanning tree of the orbit 0: `(t, k, p)` means that the triple of code `t`
is the image of the triple of code `p` by `generatorTable k`. -/
def spanningTree0 : List (ℕ × ℕ × ℕ) :=
  [(2456, 0, 29), (1686, 1, 29), (6842, 2, 29), (10627, 0, 2456), (11470, 1, 2456),
    (18197, 0, 1686), (4571, 1, 1686), (3966, 2, 1686), (10713, 0, 6842), (15926, 1, 6842),
    (931, 0, 11470), (13655, 2, 11470), (12227, 0, 18197), (3211, 0, 4571), (179, 2, 3966),
    (9116, 0, 15926), (2300, 1, 15926)]

/-- Spanning tree of the orbit 1: `(t, k, p)` means that the triple of code `t`
is the image of the triple of code `p` by `generatorTable k`. -/
def spanningTree1 : List (ℕ × ℕ × ℕ) :=
  [(2447, 0, 48), (1578, 1, 48), (6854, 2, 48), (4038, 0, 2447), (535, 1, 2447), (14525, 0, 1578),
    (4610, 1, 1578), (3955, 2, 1578), (9144, 0, 6854), (2804, 1, 6854), (799, 2, 6854),
    (4585, 0, 4038), (7605, 1, 4038), (12928, 2, 4038), (823, 0, 535), (1617, 1, 535),
    (7796, 2, 535), (1184, 0, 14525), (10635, 1, 14525), (4608, 2, 14525), (1591, 0, 4610),
    (944, 1, 4610), (10879, 2, 4610), (8608, 0, 3955), (12900, 1, 3955), (98, 2, 3955),
    (186, 0, 9144), (4669, 1, 9144), (4234, 2, 9144), (9114, 0, 2804), (2341, 1, 2804),
    (9200, 2, 2804), (6101, 0, 799), (6087, 1, 799), (6873, 2, 799), (3199, 0, 4585),
    (877, 1, 4585), (15281, 2, 4585), (507, 0, 7605), (15955, 1, 7605), (159, 1, 12928),
    (3422, 2, 12928), (9226, 1, 823), (2442, 2, 823), (16685, 0, 1617), (6228, 1, 1617),
    (4688, 2, 1617), (72, 0, 7796), (17468, 1, 7796), (1128, 2, 7796), (6982, 2, 1184),
    (4586, 0, 10635), (7601, 1, 10635), (4909, 2, 10635), (133, 0, 4608), (943, 1, 4608),
    (15982, 2, 4608), (14417, 0, 1591), (6284, 1, 1591), (5413, 2, 1591), (6847, 0, 944),
    (4937, 0, 10879), (7684, 1, 10879), (9957, 0, 8608), (3072, 1, 8608), (563, 2, 8608),
    (152, 0, 12900), (3506, 2, 12900), (2337, 0, 98), (73, 1, 98), (3198, 2, 98), (2318, 0, 186),
    (797, 1, 186), (9958, 0, 4234), (3069, 1, 4234), (12956, 2, 4234), (5424, 0, 9114),
    (1156, 0, 2341), (13659, 1, 2341), (9225, 2, 2341), (1698, 0, 9200), (4643, 1, 9200),
    (10663, 0, 6101), (5530, 1, 6101), (5502, 0, 6873), (8524, 0, 3199), (6880, 0, 877),
    (1910, 0, 15281), (11393, 1, 15281), (5333, 2, 15281), (7880, 2, 507), (9227, 0, 15955),
    (2311, 1, 15955), (5558, 2, 15955), (1854, 1, 159), (4661, 2, 159), (9876, 2, 3422),
    (888, 0, 9226), (1605, 2, 2442), (9115, 0, 16685), (187, 0, 6228), (5398, 1, 6228),
    (15927, 2, 6228), (107, 0, 72), (1699, 1, 72), (7608, 2, 72), (2608, 1, 17468),
    (5335, 2, 17468), (4634, 0, 1128), (7178, 2, 1128), (1882, 2, 6982), (12365, 2, 4586),
    (4881, 0, 7601), (49, 2, 7601), (850, 0, 4909), (13687, 2, 4909), (2720, 0, 133),
    (5386, 2, 133), (6851, 0, 943), (5372, 2, 943), (3310, 1, 15982), (11609, 1, 14417),
    (798, 2, 6847), (836, 1, 4937), (3959, 0, 9957), (125, 1, 9957), (9959, 2, 3072),
    (1551, 0, 563), (1565, 1, 563), (2344, 0, 152), (3203, 2, 152), (2315, 1, 3506),
    (9932, 2, 3506), (9172, 0, 2318), (6114, 1, 797), (188, 2, 5424), (5359, 0, 1156),
    (3954, 1, 1156), (7094, 2, 1156), (50, 0, 13659), (4695, 2, 1698), (74, 2, 6880),
    (1700, 0, 1910), (8412, 2, 1910), (6256, 2, 11393), (16712, 2, 5333), (3065, 2, 9227),
    (2443, 1, 5558), (6127, 1, 1854), (862, 2, 4661), (6153, 0, 9115), (5334, 0, 2608),
    (6877, 1, 2608), (9113, 0, 7178), (9904, 1, 5372), (4609, 0, 3310), (6141, 1, 798),
    (4150, 1, 2344), (942, 0, 9172), (13795, 0, 6114), (4584, 0, 8412)]

/-- Spanning tree of the orbit 2: `(t, k, p)` means that the triple of code `t`
is the image of the triple of code `p` by `generatorTable k`. -/
def spanningTree2 : List (ℕ × ℕ × ℕ) :=
  [(825, 0, 100), (1995, 1, 100), (7632, 2, 100), (5361, 0, 825), (8362, 1, 825), (6904, 2, 825),
    (1376, 0, 1995), (6234, 1, 1995), (4689, 2, 1995), (510, 0, 7632), (5020, 1, 7632),
    (885, 2, 7632), (5387, 0, 5361), (8392, 1, 5361), (1997, 2, 5361), (1320, 0, 8362),
    (4965, 1, 8362), (153, 2, 8362), (1131, 0, 6904), (4992, 1, 6904), (1611, 2, 6904),
    (6901, 0, 1376), (2526, 1, 1376), (6091, 2, 1376), (129, 0, 4689), (1321, 1, 4689),
    (592, 2, 4689), (104, 0, 510), (1861, 1, 510), (4665, 2, 510), (3260, 0, 5020), (826, 1, 5020),
    (5560, 2, 5020), (7042, 0, 885), (3258, 1, 885), (7043, 2, 885), (4662, 0, 5387),
    (7664, 1, 5387), (1349, 2, 5387), (8391, 0, 8392), (4125, 1, 8392), (101, 2, 8392),
    (1187, 0, 1997), (6261, 1, 1997), (6147, 2, 1997), (3254, 1, 1320), (4640, 2, 1320),
    (3398, 0, 4965), (851, 1, 4965), (103, 0, 153), (1969, 1, 153), (7770, 2, 153),
    (7628, 1, 1131), (4639, 2, 1131), (3290, 0, 4992), (878, 1, 4992), (4939, 2, 4992),
    (620, 0, 1611), (6343, 1, 1611), (8499, 2, 1611), (1608, 2, 6901), (5532, 0, 2526),
    (4690, 1, 2526), (3988, 2, 2526), (6235, 0, 6091), (5368, 1, 6091), (1887, 2, 6091),
    (2665, 0, 129), (1586, 1, 129), (7040, 0, 1321), (3256, 1, 1321), (5369, 2, 1321),
    (2666, 0, 592), (1582, 1, 592), (5396, 2, 592), (1558, 1, 104), (7630, 2, 104),
    (4940, 0, 1861), (6118, 1, 1861), (5422, 2, 1861), (3393, 0, 4665), (860, 1, 4665),
    (1375, 2, 4665), (4010, 2, 3260), (6090, 0, 826), (6900, 2, 826), (6122, 0, 5560),
    (6928, 1, 5560), (5534, 2, 5560), (157, 1, 7042), (537, 0, 3258), (4017, 2, 3258),
    (3983, 0, 7043), (126, 0, 4662), (8361, 0, 7664), (2669, 1, 7664), (3984, 1, 1349),
    (6095, 2, 1349), (3396, 1, 8391), (4126, 0, 4125), (1554, 0, 101), (5749, 0, 6261),
    (5414, 1, 6261), (4911, 2, 6261), (5695, 1, 6147), (591, 2, 6147), (4664, 1, 3254),
    (4018, 2, 3254), (832, 1, 4640), (1915, 2, 4640), (3283, 2, 3398), (4636, 0, 851),
    (7634, 1, 851), (6934, 2, 851), (2553, 0, 103), (1612, 1, 103), (566, 0, 1969),
    (6289, 1, 1969), (5421, 2, 1969), (4122, 0, 7770), (131, 1, 7770), (4884, 0, 7628),
    (4667, 1, 7628), (886, 2, 7628), (3281, 0, 4639), (2023, 2, 4639), (2554, 2, 3290),
    (5506, 2, 4939), (565, 0, 6343), (5694, 2, 6343), (5723, 0, 1608), (8497, 2, 1608),
    (8384, 1, 5532), (4913, 2, 5532), (858, 0, 4690), (511, 2, 4690), (1347, 0, 3988),
    (5389, 1, 6235), (5721, 2, 6235), (7655, 0, 5368), (2024, 2, 5368), (5750, 0, 1887),
    (6143, 1, 1887), (879, 0, 2665), (6398, 1, 1586), (1607, 0, 7040), (1580, 2, 7040),
    (6369, 0, 3256), (4637, 1, 3256), (4011, 2, 3256), (2560, 1, 5369), (1916, 2, 5369),
    (539, 1, 2666), (6371, 0, 1582), (8385, 2, 1582), (2561, 1, 5396), (1160, 0, 1558),
    (6342, 0, 7630), (1158, 2, 6118), (7662, 0, 5422), (154, 0, 3393), (3288, 2, 3393),
    (2531, 1, 860), (6905, 0, 1375), (2527, 1, 1375), (5362, 2, 1375), (4693, 0, 4010),
    (7767, 1, 4010), (2668, 2, 4010), (5505, 0, 6900), (7769, 2, 157), (833, 0, 537),
    (1860, 1, 537), (8500, 0, 4017), (4966, 1, 8361), (156, 2, 8361), (4123, 2, 3984),
    (128, 1, 3396), (3395, 2, 4126), (6148, 1, 1554), (5561, 2, 5749), (4885, 2, 4911),
    (1584, 0, 4664), (1132, 2, 4664), (6927, 0, 832), (5415, 2, 1915), (1968, 0, 7634),
    (5021, 1, 7634), (1559, 2, 6934), (2530, 2, 2553), (8496, 2, 1612), (1555, 0, 566),
    (1889, 1, 566), (6116, 2, 566), (6397, 0, 6289), (647, 2, 5421), (7657, 2, 131),
    (1186, 2, 4667), (3987, 1, 886), (6290, 1, 2023), (6144, 0, 2554), (7039, 1, 2554),
    (7772, 0, 5694), (4692, 0, 8384), (853, 0, 4913), (6935, 2, 858), (5394, 2, 511),
    (6120, 0, 5389), (6263, 1, 2024), (618, 2, 6143), (4994, 0, 1607), (8358, 0, 2561),
    (6094, 2, 1160), (646, 0, 6342), (8357, 1, 1158)]

/-- Spanning tree of the orbit 3: `(t, k, p)` means that the triple of code `t`
is the image of the triple of code `p` by `generatorTable k`. -/
def spanningTree3 : List (ℕ × ℕ × ℕ) :=
  [(2445, 0, 30), (1801, 1, 30), (6843, 2, 30), (5496, 0, 2445), (8554, 1, 2445), (1403, 0, 1801),
    (4614, 1, 1801), (3960, 2, 1801), (10716, 0, 6843), (4991, 1, 6843), (788, 2, 6843),
    (4573, 0, 5496), (7600, 1, 5496), (14471, 2, 5496), (1101, 0, 8554), (4236, 1, 8554),
    (506, 2, 8554), (7016, 0, 1403), (9141, 1, 1403), (4599, 2, 1403), (3562, 0, 4614),
    (932, 1, 4614), (5047, 2, 4614), (589, 0, 3960), (13714, 1, 3960), (480, 2, 3960),
    (185, 0, 10716), (7693, 1, 10716), (4963, 2, 10716), (3253, 0, 4991), (815, 1, 4991),
    (12229, 2, 4991), (7181, 0, 788), (6174, 1, 788), (6875, 2, 788), (3204, 0, 4573),
    (1103, 1, 4573), (1430, 2, 4573), (8526, 0, 7600), (12983, 1, 7600), (1096, 0, 14471),
    (4074, 1, 14471), (6338, 2, 14471), (3257, 1, 1101), (2453, 2, 1101), (13010, 0, 4236),
    (3312, 1, 4236), (4856, 2, 4236), (57, 0, 506), (2159, 1, 506), (7689, 2, 506),
    (6170, 0, 7016), (2452, 1, 7016), (1879, 2, 7016), (4587, 0, 9141), (4655, 1, 9141),
    (4180, 2, 9141), (3319, 0, 4599), (940, 1, 4599), (2131, 2, 4599), (9281, 0, 3562),
    (2639, 1, 3562), (5470, 2, 3562), (4627, 0, 932), (7627, 1, 932), (3479, 0, 5047),
    (1123, 1, 5047), (4588, 2, 5047), (2555, 0, 589), (1571, 1, 589), (7853, 2, 589),
    (479, 0, 13714), (3373, 1, 13714), (5693, 2, 13714), (2339, 0, 480), (58, 1, 480),
    (3209, 2, 480), (2307, 0, 185), (786, 1, 185), (7747, 2, 185), (4880, 0, 7693),
    (7745, 1, 7693), (3284, 0, 4963), (842, 1, 4963), (15226, 2, 4963), (8556, 0, 3253),
    (4853, 1, 3253), (2335, 2, 3253), (6988, 0, 815), (9253, 1, 815), (6902, 2, 815),
    (1694, 0, 12229), (7019, 1, 12229), (9871, 0, 7181), (4072, 1, 7181), (673, 0, 6174),
    (4044, 0, 6875), (505, 0, 3204), (6870, 0, 1103), (2528, 1, 1103), (2446, 2, 1103),
    (7013, 0, 1430), (9169, 1, 1430), (5328, 2, 1430), (3508, 1, 8526), (590, 2, 8526),
    (3986, 0, 12983), (85, 1, 12983), (3371, 2, 12983), (6086, 0, 1096), (5720, 0, 4074),
    (8415, 1, 4074), (4852, 2, 4074), (79, 0, 6338), (5804, 1, 6338), (10797, 2, 6338),
    (4182, 0, 3257), (182, 1, 3257), (3064, 2, 3257), (2722, 1, 2453), (1798, 2, 2453),
    (3982, 0, 13010), (86, 1, 13010), (3368, 2, 13010), (181, 0, 3312), (7855, 1, 3312),
    (10066, 2, 3312), (3063, 0, 4856), (2618, 0, 57), (1693, 1, 57), (7599, 2, 57),
    (12230, 0, 2159), (6253, 1, 2159), (5330, 2, 2159), (4851, 0, 7689), (1346, 2, 7689),
    (4263, 2, 6170), (9870, 0, 2452), (1802, 2, 2452), (5345, 0, 1879), (8443, 2, 1879),
    (1094, 1, 4587), (5075, 2, 4587), (3423, 0, 4655), (1319, 1, 4655), (52, 2, 4655),
    (1102, 0, 4180), (4155, 1, 4180), (12899, 2, 4180), (4907, 0, 3319), (7742, 1, 3319),
    (5476, 2, 3319), (6844, 0, 940), (7127, 2, 940), (15227, 0, 2131), (6226, 1, 2131),
    (4574, 2, 2131), (807, 0, 9281), (5048, 1, 9281), (4041, 2, 9281), (1689, 0, 2639),
    (7100, 1, 2639), (6113, 0, 5470), (6929, 1, 5470), (808, 2, 4627), (8529, 0, 7627),
    (2753, 1, 3479), (3206, 0, 4588), (3957, 0, 2555), (478, 1, 2555), (8387, 2, 1571),
    (1800, 0, 7853), (2834, 1, 7853), (1544, 0, 479), (80, 1, 479), (3200, 2, 479),
    (6365, 0, 3373), (5469, 2, 3373), (7631, 0, 5693), (2308, 1, 5693), (12311, 2, 5693),
    (2726, 0, 58), (2750, 1, 3209), (11472, 0, 2307), (6992, 0, 786), (6175, 1, 786),
    (933, 2, 7747), (10798, 2, 4880), (1150, 2, 7745), (3961, 0, 3284), (7096, 0, 842),
    (9254, 1, 842), (2645, 1, 15226), (5497, 2, 15226), (180, 2, 8556), (53, 1, 4853),
    (8446, 0, 2335), (12898, 1, 2335), (5468, 0, 6988), (3964, 1, 6988), (1991, 2, 6988),
    (51, 0, 9253), (4152, 2, 9253), (4047, 0, 6902), (184, 1, 6902), (8421, 2, 1694),
    (4601, 0, 9871), (6848, 1, 9871), (2614, 2, 9871), (12926, 2, 4072), (1852, 1, 673),
    (4855, 0, 4044), (7797, 2, 505), (59, 2, 6870), (6225, 0, 2446), (1797, 2, 2446),
    (1688, 0, 7013), (1851, 2, 7013), (5343, 0, 9169), (4628, 1, 9169), (4069, 2, 9169),
    (2132, 2, 5328), (5477, 2, 3508), (1543, 1, 590), (3068, 2, 3986), (2611, 0, 85),
    (2450, 1, 3371), (9898, 2, 3371), (5692, 1, 6086), (78, 2, 6086), (183, 0, 8415),
    (7882, 1, 8415), (3427, 2, 4852), (1690, 1, 79), (5384, 2, 79), (809, 1, 182), (1095, 0, 2722),
    (6506, 0, 1798), (8637, 0, 3982), (1963, 1, 86), (814, 0, 181), (7801, 2, 181),
    (1964, 0, 7855), (14469, 0, 3063), (4013, 2, 3063), (5524, 0, 2618), (13713, 0, 7599),
    (4964, 1, 7599), (32, 2, 7599), (5344, 0, 6253), (5357, 1, 6253), (5475, 1, 5330),
    (674, 2, 5330), (113, 0, 4851), (6898, 0, 1346), (2334, 1, 1346), (10094, 0, 4263),
    (7604, 1, 9870), (4616, 1, 1802), (3956, 2, 1802), (939, 0, 8443), (8610, 1, 8443),
    (3481, 1, 3423), (10067, 2, 3423), (5356, 2, 52), (6871, 0, 1102), (617, 0, 4155),
    (10717, 1, 4155), (4854, 2, 4155), (701, 1, 12899), (3315, 2, 12899), (787, 0, 4907),
    (1692, 0, 7742), (7208, 1, 7742), (1122, 2, 7742), (11555, 1, 7127), (4615, 0, 6226),
    (11553, 2, 6226), (3207, 0, 4574), (12982, 2, 4041), (481, 1, 6929), (6172, 1, 808),
    (11474, 1, 2753), (3963, 0, 8387), (6337, 1, 1544), (8360, 2, 1544), (4879, 0, 3200),
    (5777, 1, 6365), (2524, 2, 2308), (9142, 2, 2750), (941, 0, 11472), (1402, 0, 6175),
    (8356, 1, 933), (3202, 1, 10798), (6985, 2, 1150), (1318, 0, 3961), (477, 2, 3961),
    (6171, 2, 2645), (4600, 0, 5497), (6085, 2, 53), (533, 2, 8446), (7658, 1, 5468),
    (2807, 2, 5468), (1796, 1, 51), (7686, 1, 4047), (5329, 1, 1688), (4589, 0, 1851),
    (7936, 0, 5343), (2312, 0, 183), (6533, 0, 1690), (8448, 2, 1690), (2449, 2, 1095),
    (12310, 0, 6506), (6505, 1, 1963), (8418, 2, 1964), (482, 0, 13713), (2642, 0, 674),
    (31, 2, 7604), (6176, 1, 787), (4572, 0, 1122), (934, 1, 4615), (5776, 2, 4615),
    (7124, 0, 1402)]



theorem generatorTable_spec : ∀ k,
    (∀ u v, generatorTable k u = generatorTable k v → u = v) ∧
      ∀ u v, meetB (generatorTable k u) (generatorTable k v) = meetB u v := by
  decide +kernel

/-- The generator `generatorTable k` as an automorphism. -/
noncomputable def generator (k : Fin 3) : meetGraph ≃g meetGraph :=
  isoOf (generatorTable k) (fun u v h => (generatorTable_spec k).1 u v h)
    (generatorTable_spec k).2

/-- The permutation of the trihedral pairs `basePair` induced by the generators. -/
def generatorPerm : Fin 3 → Fin 3 → Fin 3 := ![![1, 2, 0], ![2, 1, 0], ![0, 2, 1]]

theorem generatorTable_basePair : ∀ k l,
    (basePair l).image (generatorTable k) = basePair (generatorPerm k l) := by
  decide +kernel

theorem generator_mem (k : Fin 3) : generator k ∈ tripleStabilizer baseTrihedralTriple := by
  have sub : moveFamily (generator k) baseTrihedralTriple ⊆ baseTrihedralTriple := fun W hW => by
    obtain ⟨V, hV, rfl⟩ := Finset.mem_image.1 hW
    obtain ⟨l, rfl⟩ := mem_baseTrihedralTriple.1 hV
    exact mem_baseTrihedralTriple.2 ⟨_, (generatorTable_basePair k l).symm⟩
  exact Finset.eq_of_subset_of_card_le sub (Finset.card_image_of_injective _
    (Finset.image_injective (generator k).injective)).ge

/-! ## Spanning trees of the orbits -/

/-- The skew triple of code `n = 729 a + 27 b + c`. -/
def decode (n : ℕ) : Finset (Fin 27) :=
  {Fin.ofNat 27 (n / 729), Fin.ofNat 27 (n / 27), Fin.ofNat 27 n}

/-- Check of a spanning tree: each entry `(t, k, p)` has its parent `p` already reached, and the
triple of code `t` is the image of the triple of code `p` by `generatorTable k`. -/
def checkTree : List (ℕ × ℕ × ℕ) → List ℕ → Bool
  | [], _ => true
  | (t, k, p) :: L, seen =>
    (decide (p ∈ seen) &&
      decide ((decode p).image (generatorTable (Fin.ofNat 3 k)) = decode t)) &&
        checkTree L (t :: seen)

theorem checkTree_sound (r : Finset (Fin 27)) :
    ∀ (L : List (ℕ × ℕ × ℕ)) (seen : List ℕ), checkTree L seen = true →
      (∀ s ∈ seen, ∃ g ∈ tripleStabilizer baseTrihedralTriple, decode s = r.image g) →
      ∀ e ∈ L, ∃ g ∈ tripleStabilizer baseTrihedralTriple, decode e.1 = r.image g := by
  intro L
  induction L with
  | nil => exact fun _ _ _ e he => absurd he List.not_mem_nil
  | cons e L ih =>
    intro seen h hs
    obtain ⟨t, k, p⟩ := e
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hp, himg⟩, hL⟩ := h
    have ht : ∃ g ∈ tripleStabilizer baseTrihedralTriple, decode t = r.image g := by
      obtain ⟨g, hg, e⟩ := hs p hp
      refine ⟨generator (Fin.ofNat 3 k) * g, mul_mem (generator_mem _) hg, ?_⟩
      rw [← himg, e, image_mul_apply]
      rfl
    have hs' : ∀ s ∈ t :: seen, ∃ g ∈ tripleStabilizer baseTrihedralTriple,
        decode s = r.image g := fun s hs' => by
      rcases List.mem_cons.1 hs' with rfl | hs'
      exacts [ht, hs s hs']
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    exacts [ht, ih (t :: seen) hL hs' e he]

/-- Codes of the four representatives. -/
def orbitRoot : Fin 4 → ℕ := ![29, 48, 100, 30]

/-- The four spanning trees. -/
def spanningTree : Fin 4 → List (ℕ × ℕ × ℕ) :=
  ![spanningTree0, spanningTree1, spanningTree2, spanningTree3]

/-- The codes of the four orbits. -/
def orbitCodes (i : Fin 4) : List ℕ := orbitRoot i :: (spanningTree i).map Prod.fst

/-- The four orbits, as computed. -/
def baseOrbit (i : Fin 4) : Finset (Finset (Fin 27)) := ((orbitCodes i).map decode).toFinset

theorem mem_baseOrbit {i : Fin 4} {t : Finset (Fin 27)} :
    t ∈ baseOrbit i ↔ ∃ n ∈ orbitCodes i, decode n = t := by
  rw [baseOrbit, List.mem_toFinset, List.mem_map]

theorem checkTree_all : ∀ i, checkTree (spanningTree i) [orbitRoot i] = true := by
  decide +kernel

theorem baseOrbit_sub {i : Fin 4} {t : Finset (Fin 27)} (ht : t ∈ baseOrbit i) :
    ∃ g ∈ tripleStabilizer baseTrihedralTriple, t = (decode (orbitRoot i)).image g := by
  obtain ⟨n, hn, rfl⟩ := mem_baseOrbit.1 ht
  rcases List.mem_cons.1 hn with rfl | hn
  · exact ⟨1, one_mem _, Finset.image_id.symm⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hn
    refine checkTree_sound (decode (orbitRoot i)) (spanningTree i) [orbitRoot i]
      (checkTree_all i) (fun s hs => ?_) e he
    rw [List.mem_singleton.1 hs]
    exact ⟨1, one_mem _, Finset.image_id.symm⟩

/-- A code with three increasing digits in base `27`. -/
def ValidCode (n : ℕ) : Prop := n < 19683 ∧ n / 729 < n / 27 % 27 ∧ n / 27 % 27 < n % 27

instance : DecidablePred ValidCode := fun _ => inferInstanceAs (Decidable (_ ∧ _))

theorem decode_injective {n m : ℕ} (hn : ValidCode n) (hm : ValidCode m)
    (e : decode n = decode m) : n = m := by
  have mem : ∀ x, x ∈ decode n ↔ x ∈ decode m := fun x => by rw [e]
  have h1 := (mem (Fin.ofNat 27 (n / 729))).1 (by
    simp only [decode, Finset.mem_insert, Finset.mem_singleton, true_or])
  have h2 := (mem (Fin.ofNat 27 (n / 27))).1 (by
    simp only [decode, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
  have h3 := (mem (Fin.ofNat 27 n)).1 (by
    simp only [decode, Finset.mem_insert, Finset.mem_singleton, or_true])
  have h4 := (mem (Fin.ofNat 27 (m / 729))).2 (by
    simp only [decode, Finset.mem_insert, Finset.mem_singleton, true_or])
  have h5 := (mem (Fin.ofNat 27 (m / 27))).2 (by
    simp only [decode, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
  have h6 := (mem (Fin.ofNat 27 m)).2 (by
    simp only [decode, Finset.mem_insert, Finset.mem_singleton, or_true])
  clear mem e
  simp only [decode, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_ofNat] at *
  obtain ⟨n1, n2, n3⟩ := hn
  obtain ⟨m1, m2, m3⟩ := hm
  have dn : n / 27 / 27 = n / 729 := Nat.div_div_eq_div_mul n 27 27
  have dm : m / 27 / 27 = m / 729 := Nat.div_div_eq_div_mul m 27 27
  have dn' : n / 729 / 27 = 0 := Nat.div_eq_of_lt (by omega)
  have dm' : m / 729 / 27 = 0 := Nat.div_eq_of_lt (by omega)
  omega

theorem orbitCodes_nodup_zero : (orbitCodes 0).Nodup := by
  decide +kernel

theorem orbitCodes_nodup_one : (orbitCodes 1).Nodup := by
  decide +kernel

theorem orbitCodes_nodup_two : (orbitCodes 2).Nodup := by
  decide +kernel

theorem orbitCodes_nodup_three : (orbitCodes 3).Nodup := by
  decide +kernel

theorem orbitCodes_validCode : ∀ i, ∀ n ∈ orbitCodes i, ValidCode n := by
  decide +kernel

theorem orbitCodes_valid (i : Fin 4) : (orbitCodes i).Nodup ∧ ∀ n ∈ orbitCodes i, ValidCode n := by
  refine ⟨?_, orbitCodes_validCode i⟩
  match i with
  | 0 => exact orbitCodes_nodup_zero
  | 1 => exact orbitCodes_nodup_one
  | 2 => exact orbitCodes_nodup_two
  | 3 => exact orbitCodes_nodup_three

theorem card_baseOrbit' (i : Fin 4) : (baseOrbit i).card = (orbitCodes i).length := by
  rw [baseOrbit, List.toFinset_card_of_nodup, List.length_map]
  exact (orbitCodes_valid i).1.map_on fun n hn m hm e =>
    decode_injective ((orbitCodes_valid i).2 n hn) ((orbitCodes_valid i).2 m hm) e

/-- The sizes of the four orbits. -/
def orbitSize : Fin 4 → ℕ := ![18, 162, 216, 324]

theorem card_baseOrbit (i : Fin 4) : (baseOrbit i).card = orbitSize i := by
  rw [card_baseOrbit']
  revert i
  decide +kernel

/-! ## The invariant -/

/-- The sum of the squares of the numbers of lines of `t` in the members of `T`. -/
def squareSum (T : Finset (Finset (Fin 27))) (t : Finset (Fin 27)) : ℕ :=
  ∑ Z ∈ T, (t ∩ Z).card ^ 2

/-- The number of members `Z` of `T` meeting `t` in two lines, such that a line `c ∈ Z` outside
`t` skew to both meets a line of `t`. -/
def completionCount (T : Finset (Finset (Fin 27))) (t : Finset (Fin 27)) : ℕ :=
  (T.filter fun Z => (t ∩ Z).card = 2 ∧
    ∃ c ∈ Z, c ∉ t ∧ (∀ y ∈ t ∩ Z, ¬ meetGraph.Adj c y) ∧
      ∃ w ∈ t, meetGraph.Adj w c).card

/-- The invariant of a skew triple `t` relative to a partition `T` into three trihedral pairs. -/
def tripleInvariant (T : Finset (Finset (Fin 27))) (t : Finset (Fin 27)) : ℕ × ℕ :=
  (squareSum T t, completionCount T t)

/-- Its values on the four orbits. -/
def invariantValue : Fin 4 → ℕ × ℕ := ![(9, 0), (5, 1), (3, 0), (5, 0)]

theorem tripleInvariant_root : ∀ i,
    tripleInvariant baseTrihedralTriple (decode (orbitRoot i)) = invariantValue i := by
  decide +kernel

theorem invariantValue_injective : Injective invariantValue := fun i j h => by
  revert i j
  decide

theorem tripleInvariant_image (h : meetGraph ≃g meetGraph) (T : Finset (Finset (Fin 27)))
    (t : Finset (Fin 27)) : tripleInvariant (moveFamily h T) (t.image h) = tripleInvariant T t := by
  have inj : Set.InjOn (Finset.image h) T := fun _ _ _ _ e =>
    Finset.image_injective h.injective e
  refine Prod.ext ?_ ?_
  · change ∑ Z ∈ T.image (Finset.image h), (t.image h ∩ Z).card ^ 2 =
      ∑ Z ∈ T, (t ∩ Z).card ^ 2
    rw [Finset.sum_image inj]
    refine Finset.sum_congr rfl fun Z _ => ?_
    rw [inter_image, Finset.card_image_of_injective _ h.injective]
  · change ((T.image (Finset.image h)).filter _).card = (T.filter _).card
    rw [Finset.filter_image,
      Finset.card_image_of_injOn (inj.mono fun _ hx => (Finset.mem_filter.1 hx).1)]
    refine congrArg Finset.card (Finset.filter_congr fun Z _ => ?_)
    rw [inter_image, Finset.card_image_of_injective _ h.injective]
    simp only [Finset.exists_mem_image, Finset.forall_mem_image, h.injective.mem_finset_image,
      h.map_adj_iff]

theorem tripleInvariant_of_mem_baseOrbit {i : Fin 4} {t : Finset (Fin 27)}
    (ht : t ∈ baseOrbit i) : tripleInvariant baseTrihedralTriple t = invariantValue i := by
  obtain ⟨g, hg, rfl⟩ := baseOrbit_sub ht
  have e := tripleInvariant_image g baseTrihedralTriple (decode (orbitRoot i))
  rw [mem_tripleStabilizer.1 hg] at e
  rw [e]
  exact tripleInvariant_root i

/-! ## The four orbits of the stabiliser of `baseTrihedralTriple` -/

theorem root_mem_skewTriples : ∀ i, decode (orbitRoot i) ∈ skewTriples := by
  intro i
  rw [mem_skewTriples]
  revert i
  decide +kernel

theorem baseOrbit_skewTriples {i : Fin 4} {t : Finset (Fin 27)} (ht : t ∈ baseOrbit i) :
    t ∈ skewTriples := by
  obtain ⟨g, -, rfl⟩ := baseOrbit_sub ht
  exact image_mem_skewTriples g (root_mem_skewTriples i)

theorem baseOrbit_disjoint {i j : Fin 4} (hij : i ≠ j) : Disjoint (baseOrbit i) (baseOrbit j) :=
  Finset.disjoint_left.2 fun _ hi hj => hij (invariantValue_injective
    ((tripleInvariant_of_mem_baseOrbit hi).symm.trans (tripleInvariant_of_mem_baseOrbit hj)))

theorem skewTriples_eq_biUnion : skewTriples = Finset.univ.biUnion baseOrbit := by
  refine (Finset.eq_of_subset_of_card_le (fun t ht => ?_) ?_).symm
  · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 ht
    exact baseOrbit_skewTriples hi
  · rw [card_skewTriples, Finset.card_biUnion fun i _ j _ hij => baseOrbit_disjoint hij,
      Finset.sum_congr rfl fun i _ => card_baseOrbit i]
    decide

theorem exists_baseOrbit {t : Finset (Fin 27)} (ht : t ∈ skewTriples) :
    ∃ i, t ∈ baseOrbit i := by
  rw [skewTriples_eq_biUnion] at ht
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 ht
  exact ⟨i, hi⟩

theorem mem_baseOrbit_iff {t : Finset (Fin 27)} (ht : t ∈ skewTriples) (i : Fin 4) :
    t ∈ baseOrbit i ↔ tripleInvariant baseTrihedralTriple t = invariantValue i := by
  obtain ⟨j, hj⟩ := exists_baseOrbit ht
  rw [tripleInvariant_of_mem_baseOrbit hj]
  refine ⟨fun h => ?_, fun h => by rw [← invariantValue_injective h]; exact hj⟩
  rw [← invariantValue_injective ((tripleInvariant_of_mem_baseOrbit h).symm.trans
    (tripleInvariant_of_mem_baseOrbit hj))]

theorem baseOrbit_trans {i : Fin 4} {t t' : Finset (Fin 27)} (ht : t ∈ baseOrbit i)
    (ht' : t' ∈ baseOrbit i) :
    ∃ g ∈ tripleStabilizer baseTrihedralTriple, t.image g = t' := by
  obtain ⟨g₁, h₁, rfl⟩ := baseOrbit_sub ht
  obtain ⟨g₂, h₂, rfl⟩ := baseOrbit_sub ht'
  refine ⟨g₂ * g₁⁻¹, mul_mem h₂ (inv_mem h₁), ?_⟩
  rw [image_mul_apply, show g₁⁻¹ = g₁.symm from rfl, image_symm]

theorem orbit_baseTrihedralTriple {t t' : Finset (Fin 27)} (ht : t ∈ skewTriples)
    (ht' : t' ∈ skewTriples) :
    (∃ g ∈ tripleStabilizer baseTrihedralTriple, t.image g = t') ↔
      tripleInvariant baseTrihedralTriple t = tripleInvariant baseTrihedralTriple t' := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    rw [← tripleInvariant_image g baseTrihedralTriple t, mem_tripleStabilizer.1 hg]
  · intro e
    obtain ⟨i, hi⟩ := exists_baseOrbit ht
    have hi' : t' ∈ baseOrbit i := by
      rw [mem_baseOrbit_iff ht', ← e, ← mem_baseOrbit_iff ht]
      exact hi
    exact baseOrbit_trans hi hi'

/-! ## Transport to every partition -/

/-- An automorphism `h` permutes the skew triples: a family of skew triples defined by `P` has as
many members as the family of their images by `h⁻¹`. -/
theorem card_skewTriples_transport (h : meetGraph ≃g meetGraph) (P Q : Finset (Fin 27) → Prop)
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ t, P (t.image h) ↔ Q t) :
    (skewTriples.filter P).card = (skewTriples.filter Q).card := by
  refine Finset.card_nbij' (fun t => t.image h.symm) (fun t => t.image h) ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_coe, Finset.mem_filter] at ht ⊢
    refine ⟨image_mem_skewTriples h.symm ht.1, (hPQ _).1 ?_⟩
    rw [symm_image]
    exact ht.2
  · intro t ht
    rw [Finset.mem_coe, Finset.mem_filter] at ht ⊢
    exact ⟨image_mem_skewTriples h ht.1, (hPQ t).2 ht.2⟩
  · intro t _
    exact symm_image h t
  · intro t _
    exact image_symm h t

/-- **The orbits of the stabiliser of a partition into three trihedral pairs.** Two skew triples
lie in one orbit of the stabiliser of `T` if and only if they have the same invariant
`tripleInvariant T`. -/
theorem orbit_tripleStabilizer {T : Finset (Finset (Fin 27))} (hT : T ∈ trihedralTriples)
    {t t' : Finset (Fin 27)} (ht : t ∈ skewTriples) (ht' : t' ∈ skewTriples) :
    (∃ g ∈ tripleStabilizer T, t.image g = t') ↔
      tripleInvariant T t = tripleInvariant T t' := by
  obtain ⟨h, rfl⟩ := exists_iso_trihedralTriple hT
  have es : ∀ s : Finset (Fin 27), s = (s.image h.symm).image h := fun s => (symm_image h s).symm
  rw [es t, es t', tripleInvariant_image, tripleInvariant_image,
    ← orbit_baseTrihedralTriple (image_mem_skewTriples h.symm ht)
      (image_mem_skewTriples h.symm ht')]
  constructor
  · rintro ⟨g, hg, e⟩
    refine ⟨h⁻¹ * g * h, ?_, ?_⟩
    · have := conj_mem_tripleStabilizer hg h⁻¹
      rwa [inv_inv, ← moveFamily_mul, inv_mul_cancel, moveFamily_one] at this
    · rw [← es t] at e
      rw [image_mul_apply, image_mul_apply, symm_image, e, ← es t']
      rfl
  · rintro ⟨g, hg, e⟩
    refine ⟨h * g * h⁻¹, conj_mem_tripleStabilizer hg h, ?_⟩
    rw [image_mul_apply, image_mul_apply, show h⁻¹ = h.symm from rfl, image_symm, e]

/-- **The four orbits.** For a partition `T` of the lines into three trihedral pairs, the invariant
of every skew triple is one of `invariantValue 0, …, invariantValue 3`, that is `(9, 0)`,
`(5, 1)`, `(3, 0)`, `(5, 0)`, taken by `18`, `162`, `216` and `324` skew triples: the stabiliser of
`T` has four orbits on the `720` skew triples. -/
theorem card_tripleInvariant {T : Finset (Finset (Fin 27))} (hT : T ∈ trihedralTriples)
    (i : Fin 4) :
    (skewTriples.filter fun t => tripleInvariant T t = invariantValue i).card = orbitSize i := by
  obtain ⟨h, rfl⟩ := exists_iso_trihedralTriple hT
  rw [card_skewTriples_transport h _ (fun t => tripleInvariant baseTrihedralTriple t =
    invariantValue i) fun t => by rw [tripleInvariant_image], ← card_baseOrbit i]
  congr 1
  ext t
  rw [Finset.mem_filter]
  exact ⟨fun ⟨ht, e⟩ => (mem_baseOrbit_iff ht i).2 e,
    fun hb => ⟨baseOrbit_skewTriples hb,
      (mem_baseOrbit_iff (baseOrbit_skewTriples hb) i).1 hb⟩⟩

theorem tripleInvariant_cases {T : Finset (Finset (Fin 27))} (hT : T ∈ trihedralTriples)
    {t : Finset (Fin 27)} (ht : t ∈ skewTriples) :
    ∃ i, tripleInvariant T t = invariantValue i := by
  obtain ⟨h, rfl⟩ := exists_iso_trihedralTriple hT
  obtain ⟨i, hi⟩ := exists_baseOrbit (image_mem_skewTriples h.symm ht)
  refine ⟨i, ?_⟩
  rw [← symm_image h t, tripleInvariant_image]
  exact tripleInvariant_of_mem_baseOrbit hi

/-! ## Skew-joined and skew-matched triples -/

instance (τ σ : Finset (Fin 27)) : Decidable (SkewJoined τ σ) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (τ σ : Finset (Fin 27)) : Decidable (SkewMatched meetGraph τ σ) :=
  decidable_of_iff _ (skewMatched_iff τ σ).symm

theorem skewJoined_image_iff (g : meetGraph ≃g meetGraph) (τ σ : Finset (Fin 27)) :
    SkewJoined (τ.image g) (σ.image g) ↔ SkewJoined τ σ := by
  refine ⟨fun h => ?_, fun h => h.image g⟩
  have := h.image g.symm
  rwa [image_symm, image_symm] at this

theorem skewMatched_image_iff (g : meetGraph ≃g meetGraph) (τ σ : Finset (Fin 27)) :
    SkewMatched meetGraph (τ.image g) (σ.image g) ↔ SkewMatched meetGraph τ σ := by
  refine ⟨fun h => ?_, fun h => h.image g⟩
  have := h.image g.symm
  rwa [image_symm, image_symm] at this

/-- The numbers of skew triples skew-joined, or skew-matched, to a skew triple of the orbit `i`
lying in the orbit `j`. -/
def neighbourTable : Fin 4 → Fin 4 → ℕ :=
  ![![2, 0, 0, 0], ![0, 0, 0, 2], ![0, 0, 2, 0], ![0, 1, 0, 1]]

/-- The skew triples related to `τ` by a relation `R` whose related triples lie in `levelSet k τ`
are found among the `3`-subsets of `levelSet k τ`. -/
theorem skewTriples_filter_eq (R : Finset (Fin 27) → Finset (Fin 27) → Prop)
    [∀ τ σ, Decidable (R τ σ)] (τ : Finset (Fin 27)) (k : ℕ)
    (hk : ∀ σ, R τ σ → σ ⊆ levelSet k τ) :
    skewTriples.filter (R τ) = ((levelSet k τ).powersetCard 3).filter
      fun σ => (∀ x ∈ σ, ∀ y ∈ σ, ¬ meetGraph.Adj x y) ∧ R τ σ := by
  ext σ
  simp only [Finset.mem_filter, Finset.mem_powersetCard, mem_skewTriples]
  constructor
  · rintro ⟨⟨h3, hs⟩, hr⟩
    exact ⟨⟨hk σ hr, h3⟩, hs, hr⟩
  · rintro ⟨⟨-, h3⟩, hs, hr⟩
    exact ⟨⟨h3, hs⟩, hr⟩

theorem SkewJoined.subset_levelSet {τ σ : Finset (Fin 27)} (h : SkewJoined τ σ) :
    σ ⊆ levelSet 0 τ := fun y hy => by
  rw [mem_levelSet]
  refine ⟨Finset.disjoint_right.1 h.1 hy, Finset.card_eq_zero.2
    (Finset.filter_eq_empty_iff.2 fun x hx => ?_)⟩
  exact h.2 y (Finset.mem_union_right _ hy) x (Finset.mem_union_left _ hx)

theorem SkewMatched.subset_levelSet {τ σ : Finset (Fin 27)} (hτ : τ.card = 3)
    (h : SkewMatched meetGraph τ σ) : σ ⊆ levelSet 2 τ := fun y hy => by
  obtain ⟨hd, -, -, -, hrl⟩ := (skewMatched_iff τ σ).1 h
  rw [mem_levelSet]
  refine ⟨Finset.disjoint_right.1 hd hy, ?_⟩
  have e := Finset.card_filter_add_card_filter_not (s := τ) (meetGraph.Adj y)
  have e2 : τ.filter (fun x => ¬ meetGraph.Adj y x) = τ.filter fun x => ¬ meetGraph.Adj x y :=
    Finset.filter_congr fun x _ => by rw [meetGraph.adj_comm]
  rw [e2, hrl y hy, hτ] at e
  omega

theorem skewJoined_root : ∀ i j, ((skewTriples.filter (SkewJoined (decode (orbitRoot i)))).filter
    fun σ => tripleInvariant baseTrihedralTriple σ = invariantValue j).card =
      neighbourTable i j := by
  intro i j
  rw [skewTriples_filter_eq SkewJoined _ 0 fun σ h => h.subset_levelSet]
  revert i j
  decide +kernel

theorem skewMatched_root : ∀ i j, ((skewTriples.filter
    (SkewMatched meetGraph (decode (orbitRoot i)))).filter
    fun σ => tripleInvariant baseTrihedralTriple σ = invariantValue j).card =
      neighbourTable i j := by
  intro i j
  rw [skewTriples_filter_eq (SkewMatched meetGraph) _ 2 fun σ h =>
    h.subset_levelSet (mem_skewTriples.1 (root_mem_skewTriples i)).1]
  revert i j
  decide +kernel

theorem card_neighbours_transport (R : Finset (Fin 27) → Finset (Fin 27) → Prop)
    [∀ τ σ, Decidable (R τ σ)]
    (hR : ∀ g : meetGraph ≃g meetGraph, ∀ τ σ, R (τ.image g) (σ.image g) ↔ R τ σ)
    {T : Finset (Finset (Fin 27))} (h : meetGraph ≃g meetGraph) (τ : Finset (Fin 27))
    (v : ℕ × ℕ) :
    ((skewTriples.filter (R (τ.image h))).filter
      fun σ => tripleInvariant (moveFamily h T) σ = v).card =
        ((skewTriples.filter (R τ)).filter fun σ => tripleInvariant T σ = v).card := by
  rw [Finset.filter_filter, Finset.filter_filter]
  refine card_skewTriples_transport h _ _ fun σ => ?_
  rw [hR, tripleInvariant_image]

theorem card_neighbours_base (R : Finset (Fin 27) → Finset (Fin 27) → Prop)
    [∀ τ σ, Decidable (R τ σ)]
    (hR : ∀ g : meetGraph ≃g meetGraph, ∀ τ σ, R (τ.image g) (σ.image g) ↔ R τ σ)
    (hroot : ∀ i j, ((skewTriples.filter (R (decode (orbitRoot i)))).filter
      fun σ => tripleInvariant baseTrihedralTriple σ = invariantValue j).card =
        neighbourTable i j)
    {T : Finset (Finset (Fin 27))} (hT : T ∈ trihedralTriples) {i : Fin 4} {τ : Finset (Fin 27)}
    (hτ : τ ∈ skewTriples) (hi : tripleInvariant T τ = invariantValue i) (j : Fin 4) :
    ((skewTriples.filter (R τ)).filter fun σ => tripleInvariant T σ = invariantValue j).card =
      neighbourTable i j := by
  obtain ⟨h, rfl⟩ := exists_iso_trihedralTriple hT
  rw [← symm_image h τ, tripleInvariant_image] at hi
  rw [← symm_image h τ, card_neighbours_transport R hR h]
  have hb : τ.image h.symm ∈ baseOrbit i :=
    (mem_baseOrbit_iff (image_mem_skewTriples h.symm hτ) i).2 hi
  obtain ⟨g, hg, e⟩ := baseOrbit_sub hb
  have hg' := card_neighbours_transport R hR g (T := baseTrihedralTriple) (decode (orbitRoot i))
    (invariantValue j)
  rw [mem_tripleStabilizer.1 hg] at hg'
  rw [e, hg', hroot i j]

/-- **Skew-joined triples and the orbits.** For a skew triple `τ` of the orbit `i` of the
stabiliser of `T`, the number of skew triples skew-joined to `τ` in the orbit `j` is
`neighbourTable i j`. -/
theorem card_skewJoined_by_invariant {T : Finset (Finset (Fin 27))} (hT : T ∈ trihedralTriples)
    {i : Fin 4} {τ : Finset (Fin 27)} (hτ : τ ∈ skewTriples)
    (hi : tripleInvariant T τ = invariantValue i) (j : Fin 4) :
    ((skewTriples.filter (SkewJoined τ)).filter
      fun σ => tripleInvariant T σ = invariantValue j).card = neighbourTable i j :=
  card_neighbours_base SkewJoined (fun g => skewJoined_image_iff g) skewJoined_root hT hτ hi j

/-- **Skew-matched triples and the orbits.** For a skew triple `τ` of the orbit `i` of the
stabiliser of `T`, the number of skew triples skew-matched to `τ` in the orbit `j` is
`neighbourTable i j`, as for skew-joined triples. -/
theorem card_skewMatched_by_invariant {T : Finset (Finset (Fin 27))} (hT : T ∈ trihedralTriples)
    {i : Fin 4} {τ : Finset (Fin 27)} (hτ : τ ∈ skewTriples)
    (hi : tripleInvariant T τ = invariantValue i) (j : Fin 4) :
    ((skewTriples.filter (SkewMatched meetGraph τ)).filter
      fun σ => tripleInvariant T σ = invariantValue j).card = neighbourTable i j :=
  card_neighbours_base (SkewMatched meetGraph) (fun g => skewMatched_image_iff g) skewMatched_root
    hT hτ hi j

end LeanPool.TwentySevenLines
