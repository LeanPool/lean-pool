/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadMoves5
public import LeanPool.SunFourSquareCubic.A273568QuadLayers5

/-! # Quad Cut5r3 -/

@[expose] public section

namespace Sun273568.Quad.Prune5
open Sun273568.Quad Sun273568.Quad.Lite



/-- Ordered certificate data `quadCut5r3_cuts_r3_x0` for the quad cut5r3 case. -/
noncomputable def quadCut5r3_cuts_r3_x0 : List (List Nat) :=
  [[], [], [], [], [], [], [], [5942627], [5841156], [], [], [], [], [], [], [], [], [], [], [],
    [540101], [537063, 540135], [766336, 769408], [766370]]
theorem cut_r3_x0 : validRepRound 20 24 moves L3 L4 0 quadCut5r3_cuts_r3_x0 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut5r3_cuts_r3_x1` for the quad cut5r3 case. -/
noncomputable def quadCut5r3_cuts_r3_x1 : List (List Nat) :=
  [[], [1723617, 5840428], [463076, 460004], [], [], [731297, 632993], [1246372, 4791852], [], [],
    [1246306, 4883023], [566466, 664770], [], [], [429152, 432224], [1723584, 5931599], [],
    [1755266], [2788864, 5735814], [5642721, 2691687], [1755299], [1277984], [2825669, 4861508],
    [2654626, 4825635], [1278182]]
theorem cut_r3_x1 : validRepRound 20 24 moves L3 L4 1 quadCut5r3_cuts_r3_x1 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut5r3_cuts_r3_x2` for the quad cut5r3 case. -/
noncomputable def quadCut5r3_cuts_r3_x2 : List (List Nat) :=
  [[], [], [767298, 771466], [2490592], [], [], [], [], [], [494160, 2722216], [], [633260,
    2722378], [268548, 197128], [2663617], [], [], [], [3411171, 630947, 5874117], [405006], [],
    [468524], [], [], [2700449, 428195, 4622883]]
theorem cut_r3_x2 : validRepRound 20 24 moves L3 L4 2 quadCut5r3_cuts_r3_x2 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut5r3_cuts_r3_x3` for the quad cut5r3 case. -/
noncomputable def quadCut5r3_cuts_r3_x3 : List (List Nat) :=
  [[469443, 5571938], [], [1618440, 564744, 2760200, 1449539], [], [], [], [1721736, 2770444], [],
    [], [], [], [], [3474786], [2426210], [], [], [], [1376648, 524873, 459272], [3704400,
    4867585], [], [], [], [675112], []]
theorem cut_r3_x3 : validRepRound 20 24 moves L3 L4 3 quadCut5r3_cuts_r3_x3 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut5r3_cuts_r3_x4` for the quad cut5r3 case. -/
noncomputable def quadCut5r3_cuts_r3_x4 : List (List Nat) :=
  [[364906, 601696, 365163, 667173, 370026], [399980, 2633324], [], [1549634, 764299], [],
    [3677645], [], [], [], [], [1345024, 606753], [770594, 533858, 1352239], [], [], [], [], [],
    [], [], [], [503402, 656803], [405100], [468544, 693412], [4562246]]
theorem cut_r3_x4 : validRepRound 20 24 moves L3 L4 4 quadCut5r3_cuts_r3_x4 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut5r3_cuts_r3_x5` for the quad cut5r3 case. -/
noncomputable def quadCut5r3_cuts_r3_x5 : List (List Nat) :=
  [[4950145], [], [331048, 328296, 593513], [], [5998721], [571720, 702920, 564682], [], [],
    [3508842], [], [566889], [2295971, 1378851], [3912137], [429514], [], [2871526, 1816966], [],
    [], [], [], [], [], [], []]
theorem cut_r3_x5 : validRepRound 20 24 moves L3 L4 5 quadCut5r3_cuts_r3_x5 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut5r3_cuts_r3_x6` for the quad cut5r3 case. -/
noncomputable def quadCut5r3_cuts_r3_x6 : List (List Nat) :=
  [[337258, 501098, 295269], [], [], [], [], [637511], [], [362913], [], [], [], [], [], [],
    [403752, 504104, 569635], [], [2397540], [], [], [], [], [], [2765090], []]
theorem cut_r3_x6 : validRepRound 20 24 moves L3 L4 6 quadCut5r3_cuts_r3_x6 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut5r3_cuts_r3_x7` for the quad cut5r3 case. -/
noncomputable def quadCut5r3_cuts_r3_x7 : List (List Nat) :=
  [[], [4760008], [4901028], [], [669225], [], [2332097, 369002, 655841], [], [], [329295], [],
    [], [], [], [], [], [], [470602, 365162], [3879303], [], [764363], [], [2657871], []]
theorem cut_r3_x7 : validRepRound 20 24 moves L3 L4 7 quadCut5r3_cuts_r3_x7 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut5r3_cuts_r3_x8` for the quad cut5r3 case. -/
noncomputable def quadCut5r3_cuts_r3_x8 : List (List Nat) :=
  [[], [], [], [656744], [401769, 3580457, 1487140], [], [435561, 3580363, 1352034], [],
    [1810658], [], [1480833], [], [], [529737], [], [], [766496], [], [699850], [], [463400], [],
    [301510], []]
theorem cut_r3_x8 : validRepRound 20 24 moves L3 L4 8 quadCut5r3_cuts_r3_x8 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut5r3_cuts_r3_x9` for the quad cut5r3 case. -/
noncomputable def quadCut5r3_cuts_r3_x9 : List (List Nat) :=
  [[], [1448545], [], [], [2789634], [637538, 470338, 2636399, 233602, 728551], [3671521],
    [1577285, 528547, 528707, 528899, 528963, 2626128, 1577482, 528579, 1577286, 528803, 5771686,
    1577386, 3674630, 3674637, 5771846, 1577546, 5771853, 4722885, 4723109, 3674629, 4723269], [],
    [], [1683874], [625229, 640589, 664042], [], [], [1738947], [], [], [], [], [], [], [2558210,
    235023], [1516104], []]
theorem cut_r3_x9 : validRepRound 20 24 moves L3 L4 9 quadCut5r3_cuts_r3_x9 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut5r3_cuts_r3_x10` for the quad cut5r3 case. -/
noncomputable def quadCut5r3_cuts_r3_x10 : List (List Nat) :=
  [[], [197190, 295366, 295502], [667811, 1540674], [4495971], [], [], [], [], [], [], [],
    [2862630], [667872], [], [], [], [5506598], [], [], [], [], [], [1809924, 761156, 5742088,
    499209], [3645002]]
theorem cut_r3_x10 : validRepRound 20 24 moves L3 L4 10 quadCut5r3_cuts_r3_x10 = true := by
  decide +kernel

/-- Ordered certificate data `quadCut5r3_cuts_r3_x11` for the quad cut5r3 case. -/
noncomputable def quadCut5r3_cuts_r3_x11 : List (List Nat) :=
  [[], [459074], [2868843], [5870160], [], [2197963], [698656], [4916717], [], [], [], [], [], [],
    [], [], [], [], [], [5968101], [], [], [], [4919525]]
theorem cut_r3_x11 : validRepRound 20 24 moves L3 L4 11 quadCut5r3_cuts_r3_x11 = true := by
  decide +kernel

end Sun273568.Quad.Prune5
