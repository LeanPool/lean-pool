/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568GeoDefs

/-! # Moves -/

@[expose] public section

namespace Sun273568.Geo


/-- Checked rotation data `a0` for the moves case. -/
def a0 : Move := ⟨((27,36,0),(-36,27,0),(0,0,45)),(0,0,0),(0,0,0),(1,3,0),(2,4,0)⟩
/-- Checked rotation data `a1` for the moves case. -/
def a1 : Move := ⟨((36,27,0),(-27,36,0),(0,0,-45)),(0,0,0),(0,0,0),(1,2,0),(1,3,0)⟩
/-- Checked rotation data `a2` for the moves case. -/
def a2 : Move := ⟨((45,0,0),(0,-27,-36),(0,-36,27)),(0,0,0),(0,0,0),(0,1,3),(0,3,4)⟩
/-- Checked rotation data `a3` for the moves case. -/
def a3 : Move := ⟨((13,40,16),(-16,20,-37),(40,-5,-20)),(1,1,4),(4,2,4),(1,0,2),(3,4,0)⟩
/-- Checked rotation data `a4` for the moves case. -/
def a4 : Move := ⟨((40,-20,-5),(5,20,-40),(20,35,20)),(1,4,1),(4,5,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a5` for the moves case. -/
def a5 : Move := ⟨((29,20,28),(-28,35,4),(-20,-20,35)),(1,1,5),(2,8,7),(1,0,2),(4,2,0)⟩
/-- Checked rotation data `a6` for the moves case. -/
def a6 : Move := ⟨((40,-5,20),(-13,-40,16),(16,-20,-37)),(1,1,5),(4,5,7),(1,0,3),(0,2,1)⟩
/-- Checked rotation data `a7` for the moves case. -/
def a7 : Move := ⟨((28,-20,29),(-35,-20,20),(-4,35,28)),(1,7,2),(1,1,5),(1,0,3),(3,0,1)⟩
/-- Checked rotation data `a8` for the moves case. -/
def a8 : Move := ⟨((40,-20,5),(-19,-40,-8),(8,5,-44)),(1,4,8),(4,8,8),(1,0,2),(0,1,3)⟩
/-- Checked rotation data `a9` for the moves case. -/
def a9 : Move := ⟨((5,20,40),(-20,37,-16),(40,16,-13)),(1,4,8),(5,7,4),(0,1,2),(0,2,1)⟩
/-- Checked rotation data `a10` for the moves case. -/
def a10 : Move := ⟨((40,20,-5),(5,-20,-40),(-20,35,-20)),(1,5,1),(4,5,7),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a11` for the moves case. -/
def a11 : Move := ⟨((20,40,5),(-5,8,-44),(40,-19,-8)),(1,2,7),(2,4,4),(0,1,2),(0,3,1)⟩
/-- Checked rotation data `a12` for the moves case. -/
def a12 : Move := ⟨((35,28,-4),(-20,20,-35),(20,-29,-28)),(1,8,4),(8,7,2),(0,1,2),(3,0,1)⟩
/-- Checked rotation data `a13` for the moves case. -/
def a13 : Move := ⟨((15,30,30),(-30,-15,30),(30,-30,15)),(6,3,3),(1,1,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a14` for the moves case. -/
def a14 : Move := ⟨((45,0,0),(0,0,-45),(0,45,0)),(0,0,0),(0,0,0),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a15` for the moves case. -/
def a15 : Move := ⟨((36,0,-27),(0,45,0),(-27,0,-36)),(0,0,0),(0,0,0),(1,0,3),(1,0,3)⟩
/-- Checked rotation data `a16` for the moves case. -/
def a16 : Move := ⟨((36,27,0),(0,0,45),(27,-36,0)),(0,0,0),(0,0,0),(1,2,0),(1,0,2)⟩
/-- Checked rotation data `a17` for the moves case. -/
def a17 : Move := ⟨((0,-36,-27),(0,-27,36),(45,0,0)),(0,0,0),(0,0,0),(0,1,2),(4,3,0)⟩
/-- Checked rotation data `a18` for the moves case. -/
def a18 : Move := ⟨((30,-15,30),(-15,30,30),(30,30,-15)),(3,3,3),(1,1,1),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a19` for the moves case. -/
def a19 : Move := ⟨((35,20,-20),(20,5,40),(20,-40,-5)),(1,7,2),(8,2,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a20` for the moves case. -/
def a20 : Move := ⟨((6,-42,15),(-30,-15,-30),(33,-6,-30)),(6,3,6),(1,1,1),(1,3,0),(1,0,3)⟩
/-- Checked rotation data `a21` for the moves case. -/
def a21 : Move := ⟨((20,-5,-40),(-40,-8,-19),(5,-44,8)),(1,2,7),(2,5,5),(0,1,3),(0,2,1)⟩
/-- Checked rotation data `a22` for the moves case. -/
def a22 : Move := ⟨((35,-20,20),(-28,-20,29),(-4,-35,-28)),(1,2,7),(8,8,5),(1,0,2),(0,2,1)⟩
/-- Checked rotation data `a23` for the moves case. -/
def a23 : Move := ⟨((20,-20,-35),(-40,-5,-20),(5,40,-20)),(1,8,5),(2,5,5),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a24` for the moves case. -/
def a24 : Move := ⟨((27,0,36),(0,-45,0),(36,0,-27)),(0,0,0),(0,0,0),(1,0,3),(2,0,1)⟩
/-- Checked rotation data `a25` for the moves case. -/
def a25 : Move := ⟨((30,30,15),(-15,-6,42),(30,-33,6)),(3,3,6),(1,1,1),(0,1,3),(0,4,2)⟩
/-- Checked rotation data `a26` for the moves case. -/
def a26 : Move := ⟨((40,-5,20),(-20,-20,35),(-5,40,20)),(1,1,5),(4,7,4),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a27` for the moves case. -/
def a27 : Move := ⟨((33,-6,-30),(-30,-15,-30),(6,-42,15)),(6,3,6),(1,1,1),(1,3,0),(3,0,1)⟩
/-- Checked rotation data `a28` for the moves case. -/
def a28 : Move := ⟨((33,-6,30),(6,-42,-15),(30,15,-30)),(6,3,3),(1,1,2),(1,3,0),(3,1,0)⟩
/-- Checked rotation data `a29` for the moves case. -/
def a29 : Move := ⟨((0,0,-45),(-45,0,0),(0,-45,0)),(0,0,0),(0,0,0),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a30` for the moves case. -/
def a30 : Move := ⟨((0,-45,0),(-27,0,36),(36,0,27)),(0,0,0),(0,0,0),(1,0,2),(0,3,1)⟩
/-- Checked rotation data `a31` for the moves case. -/
def a31 : Move := ⟨((15,-30,-30),(30,30,-15),(30,-15,30)),(6,6,6),(1,2,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a32` for the moves case. -/
def a32 : Move := ⟨((19,-8,-40),(-8,-44,5),(40,-5,20)),(1,1,5),(1,1,4),(1,3,0),(4,2,0)⟩
/-- Checked rotation data `a33` for the moves case. -/
def a33 : Move := ⟨((29,-28,-20),(20,35,-20),(-28,-4,-35)),(1,4,8),(2,2,8),(1,3,0),(4,0,2)⟩
/-- Checked rotation data `a34` for the moves case. -/
def a34 : Move := ⟨((5,-20,-40),(40,20,-5),(20,-35,20)),(1,5,1),(5,4,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a35` for the moves case. -/
def a35 : Move := ⟨((20,-20,35),(-40,-5,20),(-5,-40,-20)),(1,8,4),(2,5,4),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a36` for the moves case. -/
def a36 : Move := ⟨((30,-15,-30),(-33,-6,-30),(6,42,-15)),(3,3,6),(1,1,2),(1,2,0),(0,2,1)⟩
/-- Checked rotation data `a37` for the moves case. -/
def a37 : Move := ⟨((5,8,-44),(-20,40,5),(40,19,8)),(1,7,2),(5,7,4),(0,1,2),(3,0,4)⟩
/-- Checked rotation data `a38` for the moves case. -/
def a38 : Move := ⟨((16,40,-13),(-20,-5,-40),(37,-20,-16)),(1,7,2),(7,7,1),(1,0,2),(1,0,2)⟩
/-- Checked rotation data `a39` for the moves case. -/
def a39 : Move := ⟨((42,-15,6),(-15,-30,30),(-6,-30,-33)),(6,3,6),(1,2,2),(1,0,3),(2,0,4)⟩
/-- Checked rotation data `a40` for the moves case. -/
def a40 : Move := ⟨((29,28,20),(-20,35,-20),(28,-4,-35)),(1,5,1),(2,7,1),(1,2,0),(4,0,3)⟩
/-- Checked rotation data `a41` for the moves case. -/
def a41 : Move := ⟨((20,28,29),(20,-35,20),(35,4,-28)),(1,5,1),(2,2,8),(0,1,3),(3,0,4)⟩
/-- Checked rotation data `a42` for the moves case. -/
def a42 : Move := ⟨((20,37,-16),(-5,20,40),(40,-16,13)),(1,5,1),(2,4,4),(0,1,2),(2,0,4)⟩
/-- Checked rotation data `a43` for the moves case. -/
def a43 : Move := ⟨((8,40,-19),(5,-20,-40),(44,-5,8)),(1,5,1),(8,5,8),(1,0,2),(3,0,4)⟩
/-- Checked rotation data `a44` for the moves case. -/
def a44 : Move := ⟨((20,40,5),(16,-13,40),(37,-16,-20)),(1,2,7),(2,7,1),(1,2,0),(0,1,2)⟩
/-- Checked rotation data `a45` for the moves case. -/
def a45 : Move := ⟨((35,28,-4),(-20,29,28),(20,-20,35)),(1,8,4),(8,7,2),(0,1,2),(3,4,0)⟩
/-- Checked rotation data `a46` for the moves case. -/
def a46 : Move := ⟨((40,5,-20),(13,-40,16),(-16,-20,-37)),(1,8,4),(4,4,2),(1,0,2),(0,3,4)⟩
/-- Checked rotation data `a47` for the moves case. -/
def a47 : Move := ⟨((33,30,-6),(-30,30,-15),(-6,15,42)),(6,3,3),(1,1,2),(1,0,3),(3,0,4)⟩
/-- Checked rotation data `a48` for the moves case. -/
def a48 : Move := ⟨((29,28,-20),(-20,35,20),(-28,4,-35)),(1,5,8),(2,7,8),(1,2,0),(4,0,2)⟩
/-- Checked rotation data `a49` for the moves case. -/
def a49 : Move := ⟨((15,42,-6),(-30,15,30),(-30,6,-33)),(6,6,3),(1,1,1),(0,1,2),(2,0,1)⟩
/-- Checked rotation data `a50` for the moves case. -/
def a50 : Move := ⟨((37,-20,-16),(-16,-40,13),(-20,-5,-40)),(1,7,2),(1,2,7),(1,0,2),(2,4,0)⟩
/-- Checked rotation data `a51` for the moves case. -/
def a51 : Move := ⟨((-36,27,0),(27,36,0),(0,0,-45)),(0,0,0),(0,0,0),(1,3,0),(4,2,0)⟩
/-- Checked rotation data `a52` for the moves case. -/
def a52 : Move := ⟨((-27,36,0),(36,27,0),(0,0,45)),(0,0,0),(0,0,0),(1,2,0),(3,1,0)⟩
/-- Checked rotation data `a53` for the moves case. -/
def a53 : Move := ⟨((-45,0,0),(0,-27,-36),(0,-36,27)),(0,0,0),(0,0,0),(0,1,3),(0,3,4)⟩
/-- Checked rotation data `a54` for the moves case. -/
def a54 : Move := ⟨((-15,30,30),(30,-15,30),(-30,-30,15)),(3,3,3),(1,1,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a55` for the moves case. -/
def a55 : Move := ⟨((-35,28,-4),(20,20,-35),(-20,-29,-28)),(1,1,5),(1,2,7),(0,1,2),(3,0,1)⟩
/-- Checked rotation data `a56` for the moves case. -/
def a56 : Move := ⟨((-20,40,5),(5,8,-44),(-40,-19,-8)),(1,7,2),(7,5,5),(0,1,2),(0,3,1)⟩
/-- Checked rotation data `a57` for the moves case. -/
def a57 : Move := ⟨((-40,20,-5),(-5,-20,-40),(20,35,-20)),(1,4,8),(5,4,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a58` for the moves case. -/
def a58 : Move := ⟨((-40,-20,5),(19,-40,-8),(-8,5,-44)),(1,5,1),(5,1,1),(1,0,3),(0,4,2)⟩
/-- Checked rotation data `a59` for the moves case. -/
def a59 : Move := ⟨((-5,20,40),(20,37,-16),(-40,16,-13)),(1,5,1),(4,2,5),(0,1,2),(0,2,1)⟩
/-- Checked rotation data `a60` for the moves case. -/
def a60 : Move := ⟨((-28,-20,29),(35,-20,20),(4,35,28)),(1,2,7),(8,8,4),(1,0,2),(2,0,4)⟩
/-- Checked rotation data `a61` for the moves case. -/
def a61 : Move := ⟨((-40,-5,20),(13,-40,16),(-16,-20,-37)),(1,8,4),(5,4,2),(1,0,2),(0,3,4)⟩
/-- Checked rotation data `a62` for the moves case. -/
def a62 : Move := ⟨((-29,20,28),(28,35,4),(20,-20,35)),(1,8,4),(7,1,2),(1,0,3),(1,3,0)⟩
/-- Checked rotation data `a63` for the moves case. -/
def a63 : Move := ⟨((-40,-20,-5),(-5,20,-40),(-20,35,20)),(1,5,8),(5,4,7),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a64` for the moves case. -/
def a64 : Move := ⟨((-13,40,16),(16,20,-37),(-40,-5,-20)),(1,8,5),(5,7,5),(1,0,3),(2,1,0)⟩
/-- Checked rotation data `a65` for the moves case. -/
def a65 : Move := ⟨((-45,0,0),(0,0,-45),(0,45,0)),(0,0,0),(0,0,0),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a66` for the moves case. -/
def a66 : Move := ⟨((-36,27,0),(0,0,45),(-27,-36,0)),(0,0,0),(0,0,0),(1,3,0),(4,0,3)⟩
/-- Checked rotation data `a67` for the moves case. -/
def a67 : Move := ⟨((-36,0,-27),(0,45,0),(27,0,-36)),(0,0,0),(0,0,0),(1,0,2),(4,0,2)⟩
/-- Checked rotation data `a68` for the moves case. -/
def a68 : Move := ⟨((0,-36,-27),(0,-27,36),(-45,0,0)),(0,0,0),(0,0,0),(0,1,2),(4,3,0)⟩
/-- Checked rotation data `a69` for the moves case. -/
def a69 : Move := ⟨((-20,-20,-35),(40,-5,-20),(-5,40,-20)),(1,1,4),(7,4,4),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a70` for the moves case. -/
def a70 : Move := ⟨((-6,-42,15),(30,-15,-30),(-33,-6,-30)),(3,3,6),(1,1,1),(1,2,0),(4,0,2)⟩
/-- Checked rotation data `a71` for the moves case. -/
def a71 : Move := ⟨((-20,-5,-40),(40,-8,-19),(-5,-44,8)),(1,7,2),(7,4,4),(0,1,3),(0,2,1)⟩
/-- Checked rotation data `a72` for the moves case. -/
def a72 : Move := ⟨((-35,-20,20),(28,-20,29),(4,-35,-28)),(1,7,2),(1,1,4),(1,0,3),(0,3,4)⟩
/-- Checked rotation data `a73` for the moves case. -/
def a73 : Move := ⟨((-35,20,-20),(-20,5,40),(-20,-40,-5)),(1,2,7),(1,7,7),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a74` for the moves case. -/
def a74 : Move := ⟨((-30,-15,30),(15,30,30),(-30,30,-15)),(6,3,3),(1,1,1),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a75` for the moves case. -/
def a75 : Move := ⟨((-27,0,36),(0,-45,0),(-36,0,-27)),(0,0,0),(0,0,0),(1,0,2),(3,0,4)⟩
/-- Checked rotation data `a76` for the moves case. -/
def a76 : Move := ⟨((-33,-6,30),(-6,-42,-15),(-30,15,-30)),(3,3,3),(1,1,2),(1,2,0),(2,4,0)⟩
/-- Checked rotation data `a77` for the moves case. -/
def a77 : Move := ⟨((-33,-6,-30),(30,-15,-30),(-6,-42,15)),(3,3,6),(1,1,1),(1,2,0),(2,0,4)⟩
/-- Checked rotation data `a78` for the moves case. -/
def a78 : Move := ⟨((-30,30,15),(15,-6,42),(-30,-33,6)),(6,3,6),(1,1,1),(0,1,3),(0,4,2)⟩
/-- Checked rotation data `a79` for the moves case. -/
def a79 : Move := ⟨((-40,-5,20),(20,-20,35),(5,40,20)),(1,8,4),(5,2,5),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a80` for the moves case. -/
def a80 : Move := ⟨((0,0,-45),(45,0,0),(0,-45,0)),(0,0,0),(0,0,0),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a81` for the moves case. -/
def a81 : Move := ⟨((0,-45,0),(27,0,36),(-36,0,27)),(0,0,0),(0,0,0),(1,0,3),(0,2,4)⟩
/-- Checked rotation data `a82` for the moves case. -/
def a82 : Move := ⟨((-30,15,-30),(-30,6,33),(-15,-42,-6)),(6,6,6),(1,1,2),(0,1,3),(0,1,3)⟩
/-- Checked rotation data `a83` for the moves case. -/
def a83 : Move := ⟨((-20,-5,40),(-20,40,-5),(-35,-20,-20)),(1,7,7),(7,7,1),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a84` for the moves case. -/
def a84 : Move := ⟨((-20,-20,35),(40,-5,20),(5,-40,-20)),(1,1,5),(7,4,5),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a85` for the moves case. -/
def a85 : Move := ⟨((-5,-20,-40),(-40,20,-5),(-20,-35,20)),(1,4,8),(4,5,7),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a86` for the moves case. -/
def a86 : Move := ⟨((-29,-28,-20),(-20,35,-20),(28,-4,-35)),(1,5,1),(7,7,1),(1,2,0),(1,0,3)⟩
/-- Checked rotation data `a87` for the moves case. -/
def a87 : Move := ⟨((-19,-8,-40),(8,-44,5),(-40,-5,20)),(1,8,4),(8,8,5),(1,2,0),(1,3,0)⟩
/-- Checked rotation data `a88` for the moves case. -/
def a88 : Move := ⟨((-15,-30,-30),(-30,30,-15),(-30,-15,30)),(3,6,6),(1,2,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a89` for the moves case. -/
def a89 : Move := ⟨((-33,30,-6),(30,30,-15),(6,15,42)),(3,3,3),(1,1,2),(1,0,2),(2,0,1)⟩
/-- Checked rotation data `a90` for the moves case. -/
def a90 : Move := ⟨((-29,28,-20),(20,35,20),(28,4,-35)),(1,4,1),(7,2,1),(1,3,0),(1,0,3)⟩
/-- Checked rotation data `a91` for the moves case. -/
def a91 : Move := ⟨((-42,-15,6),(15,-30,30),(6,-30,-33)),(3,3,6),(1,2,2),(1,0,2),(3,0,1)⟩
/-- Checked rotation data `a92` for the moves case. -/
def a92 : Move := ⟨((-40,5,-20),(-13,-40,16),(16,-20,-37)),(1,1,5),(5,5,7),(1,0,3),(0,2,1)⟩
/-- Checked rotation data `a93` for the moves case. -/
def a93 : Move := ⟨((-35,28,-4),(20,29,28),(-20,-20,35)),(1,1,5),(1,2,7),(0,1,2),(3,4,0)⟩
/-- Checked rotation data `a94` for the moves case. -/
def a94 : Move := ⟨((-20,40,5),(-16,-13,40),(-37,-16,-20)),(1,7,2),(7,2,8),(1,3,0),(0,4,3)⟩
/-- Checked rotation data `a95` for the moves case. -/
def a95 : Move := ⟨((-20,28,29),(-20,-35,20),(-35,4,-28)),(1,4,8),(7,7,1),(0,1,3),(3,0,4)⟩
/-- Checked rotation data `a96` for the moves case. -/
def a96 : Move := ⟨((-29,28,20),(20,35,-20),(-28,-4,-35)),(1,4,8),(7,2,8),(1,3,0),(1,0,2)⟩
/-- Checked rotation data `a97` for the moves case. -/
def a97 : Move := ⟨((-20,37,-16),(5,20,40),(-40,-16,13)),(1,4,8),(7,5,5),(0,1,2),(2,0,4)⟩
/-- Checked rotation data `a98` for the moves case. -/
def a98 : Move := ⟨((-8,40,-19),(-5,-20,-40),(-44,-5,8)),(1,4,8),(1,4,1),(1,0,3),(2,0,1)⟩
/-- Checked rotation data `a99` for the moves case. -/
def a99 : Move := ⟨((-30,-15,-30),(33,-6,-30),(-6,42,-15)),(6,3,6),(1,1,2),(1,3,0),(0,3,4)⟩
/-- Checked rotation data `a100` for the moves case. -/
def a100 : Move := ⟨((-16,40,-13),(20,-5,-40),(-37,-20,-16)),(1,2,7),(2,2,8),(1,0,3),(4,0,3)⟩
/-- Checked rotation data `a101` for the moves case. -/
def a101 : Move := ⟨((-5,8,-44),(20,40,5),(-40,19,8)),(1,2,7),(4,2,5),(0,1,2),(3,0,4)⟩
/-- Checked rotation data `a102` for the moves case. -/
def a102 : Move := ⟨((-30,-30,15),(30,-33,-6),(-15,-6,-42)),(6,6,6),(1,2,2),(0,1,2),(0,2,4)⟩
/-- Checked rotation data `a103` for the moves case. -/
def a103 : Move := ⟨((-40,5,20),(5,-40,20),(20,20,35)),(1,1,4),(5,5,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a104` for the moves case. -/
def a104 : Move := ⟨((-15,42,-6),(30,15,30),(30,6,-33)),(3,6,3),(1,1,1),(0,1,2),(2,0,1)⟩
/-- Checked rotation data `a105` for the moves case. -/
def a105 : Move := ⟨((-37,-20,-16),(16,-40,13),(20,-5,-40)),(1,2,7),(8,7,2),(1,0,3),(3,1,0)⟩
/-- Checked rotation data `a106` for the moves case. -/
def a106 : Move := ⟨((6,42,15),(30,-15,30),(33,6,-30)),(6,6,6),(1,2,1),(1,2,0),(1,0,3)⟩
/-- Checked rotation data `a107` for the moves case. -/
def a107 : Move := ⟨((-6,30,-33),(-42,-15,-6),(-15,30,30)),(3,3,3),(1,1,1),(1,0,3),(4,3,0)⟩
/-- Checked rotation data `a108` for the moves case. -/
def a108 : Move := ⟨((20,35,20),(-5,-20,40),(-40,20,5)),(1,4,1),(2,4,5),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a109` for the moves case. -/
def a109 : Move := ⟨((35,20,20),(-20,-5,40),(-20,40,-5)),(1,7,7),(8,7,7),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a110` for the moves case. -/
def a110 : Move := ⟨((-15,30,-30),(-30,-30,-15),(30,-15,-30)),(3,3,6),(1,2,1),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a111` for the moves case. -/
def a111 : Move := ⟨((15,30,-30),(30,-30,-15),(-30,-15,-30)),(6,3,6),(1,2,1),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a112` for the moves case. -/
def a112 : Move := ⟨((-30,30,-15),(-15,-30,-30),(30,15,-30)),(6,3,3),(1,2,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a113` for the moves case. -/
def a113 : Move := ⟨((30,30,-15),(15,-30,-30),(-30,15,-30)),(3,3,3),(1,2,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a114` for the moves case. -/
def a114 : Move := ⟨((-20,-20,35),(-40,5,-20),(5,-40,-20)),(1,1,5),(7,5,5),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a115` for the moves case. -/
def a115 : Move := ⟨((20,5,40),(35,20,-20),(20,-40,-5)),(1,7,2),(2,8,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a116` for the moves case. -/
def a116 : Move := ⟨((-20,-35,20),(-40,20,-5),(-5,-20,-40)),(1,4,8),(7,5,4),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a117` for the moves case. -/
def a117 : Move := ⟨((30,-30,-15),(15,30,-30),(30,15,30)),(3,6,3),(1,2,1),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a118` for the moves case. -/
def a118 : Move := ⟨((-15,-42,-6),(-30,15,-30),(30,-6,-33)),(3,3,3),(1,2,1),(0,1,3),(3,0,4)⟩
/-- Checked rotation data `a119` for the moves case. -/
def a119 : Move := ⟨((33,-30,6),(6,15,42),(-30,-30,15)),(6,6,6),(1,1,1),(1,0,2),(3,1,0)⟩
/-- Checked rotation data `a120` for the moves case. -/
def a120 : Move := ⟨((-8,-44,-5),(40,-5,-20),(19,-8,40)),(1,1,4),(1,4,1),(1,3,0),(2,0,4)⟩
/-- Checked rotation data `a121` for the moves case. -/
def a121 : Move := ⟨((-5,-20,40),(20,35,20),(40,-20,-5)),(1,4,1),(4,2,4),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a122` for the moves case. -/
def a122 : Move := ⟨((-20,-5,40),(35,20,20),(20,-40,5)),(1,7,7),(7,8,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a123` for the moves case. -/
def a123 : Move := ⟨((-30,-30,-15),(-15,30,-30),(-30,15,30)),(6,6,3),(1,2,1),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a124` for the moves case. -/
def a124 : Move := ⟨((20,-35,20),(40,20,-5),(5,-20,-40)),(1,5,1),(2,4,5),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a125` for the moves case. -/
def a125 : Move := ⟨((-20,5,40),(-35,20,-20),(-20,-40,-5)),(1,2,7),(7,1,7),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a126` for the moves case. -/
def a126 : Move := ⟨((20,-20,35),(40,5,-20),(-5,-40,-20)),(1,8,4),(2,4,4),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a127` for the moves case. -/
def a127 : Move := ⟨((-8,40,19),(5,20,-40),(44,5,8)),(1,4,1),(1,5,8),(1,0,2),(2,0,4)⟩
/-- Checked rotation data `a128` for the moves case. -/
def a128 : Move := ⟨((-30,15,30),(-30,-30,-15),(15,-30,30)),(6,6,3),(1,1,1),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a129` for the moves case. -/
def a129 : Move := ⟨((6,-15,42),(-33,-30,-6),(-30,30,15)),(6,3,6),(1,2,1),(1,0,2),(1,2,0)⟩
/-- Checked rotation data `a130` for the moves case. -/
def a130 : Move := ⟨((-20,5,40),(-35,20,-20),(20,40,5)),(1,2,7),(7,1,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a131` for the moves case. -/
def a131 : Move := ⟨((15,30,30),(-6,33,-30),(42,-6,-15)),(6,3,3),(1,2,1),(1,2,0),(0,4,2)⟩
/-- Checked rotation data `a132` for the moves case. -/
def a132 : Move := ⟨((-20,20,35),(-35,-28,-4),(20,-29,28)),(1,8,5),(7,1,2),(0,1,3),(0,2,1)⟩
/-- Checked rotation data `a133` for the moves case. -/
def a133 : Move := ⟨((0,45,0),(-36,0,-27),(-27,0,36)),(0,0,0),(0,0,0),(1,0,2),(0,4,3)⟩
/-- Checked rotation data `a134` for the moves case. -/
def a134 : Move := ⟨((-30,6,33),(-30,15,-30),(15,42,6)),(6,6,6),(1,1,1),(0,1,3),(1,0,2)⟩
/-- Checked rotation data `a135` for the moves case. -/
def a135 : Move := ⟨((16,37,-20),(40,-20,-5),(13,16,40)),(1,4,1),(7,4,4),(1,2,0),(1,0,3)⟩
/-- Checked rotation data `a136` for the moves case. -/
def a136 : Move := ⟨((5,44,8),(20,5,-40),(-40,8,-19)),(1,7,7),(5,2,5),(0,1,2),(4,0,3)⟩
/-- Checked rotation data `a137` for the moves case. -/
def a137 : Move := ⟨((30,15,30),(30,-30,-15),(-15,-30,30)),(3,6,3),(1,1,1),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a138` for the moves case. -/
def a138 : Move := ⟨((-5,44,8),(-20,5,-40),(40,8,-19)),(1,2,2),(4,7,4),(0,1,2),(4,0,3)⟩
/-- Checked rotation data `a139` for the moves case. -/
def a139 : Move := ⟨((40,5,20),(-5,-40,20),(-20,20,35)),(1,8,5),(4,4,7),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a140` for the moves case. -/
def a140 : Move := ⟨((-20,40,-5),(-20,-5,40),(35,20,20)),(1,7,7),(7,7,8),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a141` for the moves case. -/
def a141 : Move := ⟨((20,40,-5),(20,-5,40),(-35,20,20)),(1,2,2),(2,2,1),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a142` for the moves case. -/
def a142 : Move := ⟨((0,-27,36),(0,-36,-27),(45,0,0)),(0,0,0),(0,0,0),(0,1,2),(3,4,0)⟩
/-- Checked rotation data `a143` for the moves case. -/
def a143 : Move := ⟨((5,-40,20),(-44,-8,-5),(-8,19,40)),(1,1,4),(5,1,1),(1,2,0),(0,1,2)⟩
/-- Checked rotation data `a144` for the moves case. -/
def a144 : Move := ⟨((-4,-28,35),(-35,-20,-20),(-28,29,20)),(1,7,7),(5,1,8),(1,2,0),(1,0,2)⟩
/-- Checked rotation data `a145` for the moves case. -/
def a145 : Move := ⟨((6,15,42),(33,-30,6),(30,30,-15)),(6,6,6),(1,1,2),(1,0,2),(1,3,0)⟩
/-- Checked rotation data `a146` for the moves case. -/
def a146 : Move := ⟨((0,0,45),(-36,27,0),(27,36,0)),(0,0,0),(0,0,0),(1,3,0),(0,4,2)⟩
/-- Checked rotation data `a147` for the moves case. -/
def a147 : Move := ⟨((0,-27,36),(0,-36,-27),(-45,0,0)),(0,0,0),(0,0,0),(0,1,2),(3,4,0)⟩
/-- Checked rotation data `a148` for the moves case. -/
def a148 : Move := ⟨((40,16,13),(-20,37,16),(-5,-20,40)),(1,4,1),(4,7,4),(0,1,3),(1,2,0)⟩
/-- Checked rotation data `a149` for the moves case. -/
def a149 : Move := ⟨((13,-40,16),(40,5,-20),(16,20,37)),(1,8,4),(4,4,7),(1,0,2),(3,0,1)⟩
/-- Checked rotation data `a150` for the moves case. -/
def a150 : Move := ⟨((30,6,33),(30,15,-30),(-15,42,6)),(3,6,6),(1,1,1),(0,1,3),(1,0,2)⟩
/-- Checked rotation data `a151` for the moves case. -/
def a151 : Move := ⟨((-4,-35,28),(-28,-20,-29),(35,-20,-20)),(1,2,2),(5,8,8),(1,0,3),(1,2,0)⟩
/-- Checked rotation data `a152` for the moves case. -/
def a152 : Move := ⟨((19,-40,8),(40,20,5),(-8,5,44)),(1,5,8),(1,4,1),(1,0,2),(4,0,2)⟩
/-- Checked rotation data `a153` for the moves case. -/
def a153 : Move := ⟨((0,0,45),(36,27,0),(-27,36,0)),(0,0,0),(0,0,0),(1,2,0),(0,1,3)⟩
/-- Checked rotation data `a154` for the moves case. -/
def a154 : Move := ⟨((-19,-40,8),(-40,20,5),(8,5,44)),(1,4,1),(8,5,8),(1,0,3),(1,0,3)⟩
/-- Checked rotation data `a155` for the moves case. -/
def a155 : Move := ⟨((20,-5,40),(20,40,-5),(35,-20,-20)),(1,2,2),(2,2,8),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a156` for the moves case. -/
def a156 : Move := ⟨((28,-35,4),(-29,-20,28),(20,20,35)),(1,1,4),(1,7,2),(1,0,3),(3,1,0)⟩
/-- Checked rotation data `a157` for the moves case. -/
def a157 : Move := ⟨((5,-20,40),(-20,35,20),(-40,-20,-5)),(1,5,8),(5,7,5),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a158` for the moves case. -/
def a158 : Move := ⟨((5,-40,20),(-40,5,20),(-20,-20,-35)),(1,1,4),(5,5,7),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a159` for the moves case. -/
def a159 : Move := ⟨((20,-5,40),(-35,20,20),(-20,-40,5)),(1,2,2),(2,1,7),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a160` for the moves case. -/
def a160 : Move := ⟨((-15,30,30),(6,33,-30),(-42,-6,-15)),(3,3,3),(1,2,1),(1,3,0),(0,1,3)⟩
/-- Checked rotation data `a161` for the moves case. -/
def a161 : Move := ⟨((20,20,35),(35,-28,-4),(-20,-29,28)),(1,1,4),(2,8,7),(0,1,3),(0,2,1)⟩
/-- Checked rotation data `a162` for the moves case. -/
def a162 : Move := ⟨((-6,-15,42),(33,-30,-6),(30,30,15)),(3,3,6),(1,2,1),(1,0,3),(4,3,0)⟩
/-- Checked rotation data `a163` for the moves case. -/
def a163 : Move := ⟨((20,5,40),(35,20,-20),(-20,40,5)),(1,7,2),(2,8,7),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a164` for the moves case. -/
def a164 : Move := ⟨((8,40,19),(-5,20,-40),(-44,5,8)),(1,5,8),(8,4,1),(1,0,3),(3,0,1)⟩
/-- Checked rotation data `a165` for the moves case. -/
def a165 : Move := ⟨((0,45,0),(36,0,-27),(27,0,36)),(0,0,0),(0,0,0),(1,0,3),(0,1,2)⟩
/-- Checked rotation data `a166` for the moves case. -/
def a166 : Move := ⟨((4,-35,28),(28,-20,-29),(-35,-20,-20)),(1,7,7),(4,1,1),(1,0,2),(4,3,0)⟩
/-- Checked rotation data `a167` for the moves case. -/
def a167 : Move := ⟨((-13,-40,16),(-40,5,-20),(-16,20,37)),(1,1,5),(5,5,2),(1,0,3),(2,0,4)⟩
/-- Checked rotation data `a168` for the moves case. -/
def a168 : Move := ⟨((4,-28,35),(35,-20,-20),(28,29,20)),(1,2,2),(4,8,1),(1,3,0),(4,0,3)⟩
/-- Checked rotation data `a169` for the moves case. -/
def a169 : Move := ⟨((-40,16,13),(20,37,16),(5,-20,40)),(1,5,8),(5,2,5),(0,1,3),(1,2,0)⟩
/-- Checked rotation data `a170` for the moves case. -/
def a170 : Move := ⟨((-5,-40,20),(44,-8,-5),(8,19,40)),(1,8,5),(4,8,8),(1,3,0),(0,4,3)⟩
/-- Checked rotation data `a171` for the moves case. -/
def a171 : Move := ⟨((-29,-20,28),(28,-35,4),(-20,-20,-35)),(1,1,4),(7,1,7),(1,0,3),(1,3,0)⟩
/-- Checked rotation data `a172` for the moves case. -/
def a172 : Move := ⟨((-5,-40,20),(40,5,20),(20,-20,-35)),(1,8,5),(4,4,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a173` for the moves case. -/
def a173 : Move := ⟨((-20,-20,-35),(-28,35,-4),(29,20,-28)),(1,1,4),(7,8,2),(1,0,3),(0,2,4)⟩
/-- Checked rotation data `a174` for the moves case. -/
def a174 : Move := ⟨((-19,8,-40),(-40,5,20),(-8,-44,-5)),(1,1,4),(8,5,1),(1,3,0),(1,0,2)⟩
/-- Checked rotation data `a175` for the moves case. -/
def a175 : Move := ⟨((35,-28,-4),(20,20,35),(20,29,-28)),(1,1,4),(8,2,2),(0,1,3),(2,0,4)⟩
/-- Checked rotation data `a176` for the moves case. -/
def a176 : Move := ⟨((-8,-5,-44),(-40,20,5),(19,40,-8)),(1,4,1),(1,5,1),(1,0,3),(2,0,4)⟩
/-- Checked rotation data `a177` for the moves case. -/
def a177 : Move := ⟨((5,20,-40),(-8,40,19),(-44,-5,-8)),(1,4,1),(5,1,1),(1,0,2),(0,2,1)⟩
/-- Checked rotation data `a178` for the moves case. -/
def a178 : Move := ⟨((-5,-8,-44),(-40,-19,8),(-20,40,-5)),(1,7,7),(4,5,7),(0,1,3),(2,1,0)⟩
/-- Checked rotation data `a179` for the moves case. -/
def a179 : Move := ⟨((20,5,-40),(16,40,13),(-37,20,-16)),(1,7,7),(2,7,8),(1,0,3),(0,1,3)⟩
/-- Checked rotation data `a180` for the moves case. -/
def a180 : Move := ⟨((20,-40,5),(-37,-16,20),(-16,-13,-40)),(1,7,7),(2,8,2),(1,3,0),(0,3,4)⟩
/-- Checked rotation data `a181` for the moves case. -/
def a181 : Move := ⟨((28,-20,-29),(4,-35,28),(35,20,20)),(1,7,7),(1,4,8),(1,0,2),(3,4,0)⟩
/-- Checked rotation data `a182` for the moves case. -/
def a182 : Move := ⟨((6,-30,-33),(15,-30,30),(-42,-15,6)),(6,6,3),(1,1,2),(1,0,2),(1,0,3)⟩
/-- Checked rotation data `a183` for the moves case. -/
def a183 : Move := ⟨((30,-30,-15),(30,15,30),(15,30,-30)),(3,6,3),(1,1,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a184` for the moves case. -/
def a184 : Move := ⟨((30,15,-30),(30,6,33),(15,-42,-6)),(3,6,6),(1,1,2),(0,1,3),(0,1,3)⟩
/-- Checked rotation data `a185` for the moves case. -/
def a185 : Move := ⟨((-15,-30,-30),(-42,6,15),(-6,33,-30)),(3,6,6),(1,1,1),(1,2,0),(0,3,4)⟩
/-- Checked rotation data `a186` for the moves case. -/
def a186 : Move := ⟨((-20,5,-40),(-16,40,13),(37,20,-16)),(1,2,2),(7,2,1),(1,0,2),(0,4,2)⟩
/-- Checked rotation data `a187` for the moves case. -/
def a187 : Move := ⟨((-5,20,-40),(-40,-20,-5),(20,-35,-20)),(1,5,8),(4,5,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a188` for the moves case. -/
def a188 : Move := ⟨((44,-8,-5),(-5,-40,20),(-8,-19,-40)),(1,8,5),(8,4,1),(1,3,0),(4,0,2)⟩
/-- Checked rotation data `a189` for the moves case. -/
def a189 : Move := ⟨((15,-30,-30),(42,6,15),(6,33,-30)),(6,6,6),(1,1,1),(1,3,0),(0,2,1)⟩
/-- Checked rotation data `a190` for the moves case. -/
def a190 : Move := ⟨((-44,-8,-5),(5,-40,20),(8,-19,-40)),(1,1,4),(1,5,8),(1,2,0),(1,0,3)⟩
/-- Checked rotation data `a191` for the moves case. -/
def a191 : Move := ⟨((5,20,-40),(40,-20,-5),(-20,-35,-20)),(1,4,1),(5,4,7),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a192` for the moves case. -/
def a192 : Move := ⟨((-30,-30,-15),(-30,15,30),(-15,30,-30)),(6,6,3),(1,1,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a193` for the moves case. -/
def a193 : Move := ⟨((-6,-30,-33),(-15,-30,30),(42,-15,6)),(3,6,3),(1,1,2),(1,0,3),(4,0,2)⟩
/-- Checked rotation data `a194` for the moves case. -/
def a194 : Move := ⟨((-20,-40,5),(37,-16,20),(16,-13,-40)),(1,2,2),(7,1,7),(1,2,0),(0,2,1)⟩
/-- Checked rotation data `a195` for the moves case. -/
def a195 : Move := ⟨((5,-8,-44),(40,-19,8),(20,40,-5)),(1,2,2),(5,4,2),(0,1,3),(2,1,0)⟩
/-- Checked rotation data `a196` for the moves case. -/
def a196 : Move := ⟨((-28,-20,-29),(-4,-35,28),(-35,20,20)),(1,2,2),(8,5,1),(1,0,3),(2,1,0)⟩
/-- Checked rotation data `a197` for the moves case. -/
def a197 : Move := ⟨((8,-5,-44),(40,20,5),(-19,40,-8)),(1,5,8),(8,4,8),(1,0,2),(3,0,1)⟩
/-- Checked rotation data `a198` for the moves case. -/
def a198 : Move := ⟨((-5,20,-40),(8,40,19),(44,-5,-8)),(1,5,8),(4,8,8),(1,0,3),(0,3,4)⟩
/-- Checked rotation data `a199` for the moves case. -/
def a199 : Move := ⟨((-35,-28,-4),(-20,20,35),(-20,29,-28)),(1,8,5),(1,7,7),(0,1,3),(2,0,4)⟩
/-- Checked rotation data `a200` for the moves case. -/
def a200 : Move := ⟨((19,8,-40),(40,5,20),(8,-44,-5)),(1,8,5),(1,4,8),(1,2,0),(4,0,3)⟩
/-- Checked rotation data `a201` for the moves case. -/
def a201 : Move := ⟨((20,-20,-35),(28,35,-4),(-29,20,-28)),(1,8,5),(2,1,7),(1,0,2),(0,3,1)⟩
/-- Checked rotation data `a202` for the moves case. -/
def a202 : Move := ⟨((40,-5,-20),(-16,20,-37),(13,40,16)),(1,1,4),(4,2,4),(1,0,2),(0,4,3)⟩
/-- Checked rotation data `a203` for the moves case. -/
def a203 : Move := ⟨((40,-20,-5),(-16,-37,20),(13,16,40)),(1,4,1),(4,2,4),(1,2,0),(0,4,3)⟩
/-- Checked rotation data `a204` for the moves case. -/
def a204 : Move := ⟨((16,40,13),(-37,20,-16),(20,5,-40)),(1,7,7),(7,8,2),(1,0,3),(1,3,0)⟩
/-- Checked rotation data `a205` for the moves case. -/
def a205 : Move := ⟨((16,13,40),(-37,-16,20),(20,-40,5)),(1,7,7),(7,8,2),(1,3,0),(1,3,0)⟩
/-- Checked rotation data `a206` for the moves case. -/
def a206 : Move := ⟨((30,30,15),(-30,15,30),(-15,30,-30)),(3,3,6),(1,2,1),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a207` for the moves case. -/
def a207 : Move := ⟨((30,15,30),(-30,30,15),(-15,-30,30)),(3,6,3),(1,2,1),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a208` for the moves case. -/
def a208 : Move := ⟨((37,-16,20),(-20,-40,5),(16,-13,-40)),(1,2,2),(1,7,7),(1,2,0),(2,0,1)⟩
/-- Checked rotation data `a209` for the moves case. -/
def a209 : Move := ⟨((37,20,-16),(-20,5,-40),(16,-40,-13)),(1,2,2),(1,7,7),(1,0,2),(2,0,1)⟩
/-- Checked rotation data `a210` for the moves case. -/
def a210 : Move := ⟨((20,-5,40),(-40,-8,19),(-5,44,8)),(1,2,2),(2,5,4),(0,1,2),(0,2,4)⟩
/-- Checked rotation data `a211` for the moves case. -/
def a211 : Move := ⟨((20,40,-5),(-40,19,-8),(-5,8,44)),(1,2,2),(2,5,4),(0,1,3),(0,4,3)⟩
/-- Checked rotation data `a212` for the moves case. -/
def a212 : Move := ⟨((0,45,0),(0,0,45),(45,0,0)),(0,0,0),(0,0,0),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a213` for the moves case. -/
def a213 : Move := ⟨((45,0,0),(0,-36,27),(0,-27,-36)),(0,0,0),(0,0,0),(0,1,3),(0,4,3)⟩
/-- Checked rotation data `a214` for the moves case. -/
def a214 : Move := ⟨((45,0,0),(0,27,-36),(0,-36,-27)),(0,0,0),(0,0,0),(0,1,2),(0,2,4)⟩
/-- Checked rotation data `a215` for the moves case. -/
def a215 : Move := ⟨((30,-15,30),(-6,-42,-15),(-33,-6,30)),(3,3,3),(1,1,1),(1,2,0),(0,4,2)⟩
/-- Checked rotation data `a216` for the moves case. -/
def a216 : Move := ⟨((30,30,-15),(-6,-15,-42),(-33,30,-6)),(3,3,3),(1,1,1),(1,0,2),(0,4,2)⟩
/-- Checked rotation data `a217` for the moves case. -/
def a217 : Move := ⟨((30,30,15),(-30,15,30),(15,-30,30)),(3,3,6),(1,2,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a218` for the moves case. -/
def a218 : Move := ⟨((30,15,30),(-30,30,15),(15,30,-30)),(3,6,3),(1,2,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a219` for the moves case. -/
def a219 : Move := ⟨((35,-20,-20),(-20,5,-40),(20,40,-5)),(1,2,2),(8,7,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a220` for the moves case. -/
def a220 : Move := ⟨((20,-35,-20),(-5,20,-40),(40,20,5)),(1,5,8),(2,4,4),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a221` for the moves case. -/
def a221 : Move := ⟨((20,-20,-35),(-5,-40,20),(40,5,20)),(1,8,5),(2,4,4),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a222` for the moves case. -/
def a222 : Move := ⟨((0,0,45),(0,45,0),(45,0,0)),(0,0,0),(0,0,0),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a223` for the moves case. -/
def a223 : Move := ⟨((42,15,6),(6,-30,33),(15,-30,-30)),(6,6,6),(1,1,1),(1,0,3),(2,1,0)⟩
/-- Checked rotation data `a224` for the moves case. -/
def a224 : Move := ⟨((42,6,15),(6,33,-30),(15,-30,-30)),(6,6,6),(1,1,1),(1,3,0),(2,1,0)⟩
/-- Checked rotation data `a225` for the moves case. -/
def a225 : Move := ⟨((20,5,-40),(-35,-20,-20),(20,-40,5)),(1,7,7),(2,1,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a226` for the moves case. -/
def a226 : Move := ⟨((30,-6,33),(-15,-42,6),(30,-15,-30)),(3,3,6),(1,1,1),(0,1,2),(4,3,0)⟩
/-- Checked rotation data `a227` for the moves case. -/
def a227 : Move := ⟨((42,6,-15),(-15,30,-30),(6,33,30)),(6,6,3),(1,2,1),(1,3,0),(2,0,1)⟩
/-- Checked rotation data `a228` for the moves case. -/
def a228 : Move := ⟨((5,-40,-20),(-40,5,-20),(20,20,-35)),(1,1,5),(5,5,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a229` for the moves case. -/
def a229 : Move := ⟨((35,20,-20),(-28,20,-29),(4,-35,-28)),(1,7,2),(8,8,4),(1,0,3),(0,2,4)⟩
/-- Checked rotation data `a230` for the moves case. -/
def a230 : Move := ⟨((-5,-20,-40),(-20,-35,20),(40,-20,5)),(1,4,8),(4,7,4),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a231` for the moves case. -/
def a231 : Move := ⟨((30,33,-6),(-15,6,-42),(30,-30,-15)),(3,6,3),(1,1,1),(0,1,3),(3,1,0)⟩
/-- Checked rotation data `a232` for the moves case. -/
def a232 : Move := ⟨((42,-15,6),(-15,-30,30),(6,30,33)),(6,3,6),(1,2,1),(1,0,3),(2,0,1)⟩
/-- Checked rotation data `a233` for the moves case. -/
def a233 : Move := ⟨((5,-20,-40),(-40,-20,5),(20,-35,20)),(1,5,1),(5,5,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a234` for the moves case. -/
def a234 : Move := ⟨((35,-20,20),(-28,-29,20),(4,-28,-35)),(1,2,7),(8,8,4),(1,3,0),(0,2,4)⟩
/-- Checked rotation data `a235` for the moves case. -/
def a235 : Move := ⟨((-5,-40,-20),(-20,20,-35),(40,5,-20)),(1,8,4),(4,7,4),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a236` for the moves case. -/
def a236 : Move := ⟨((37,-16,20),(-16,13,40),(20,40,-5)),(1,2,2),(1,2,2),(1,2,0),(2,4,0)⟩
/-- Checked rotation data `a237` for the moves case. -/
def a237 : Move := ⟨((15,-30,-30),(-30,15,-30),(-30,-30,15)),(6,6,6),(1,1,1),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a238` for the moves case. -/
def a238 : Move := ⟨((15,6,-42),(-30,33,-6),(30,30,15)),(6,6,3),(1,1,2),(0,1,3),(1,3,0)⟩
/-- Checked rotation data `a239` for the moves case. -/
def a239 : Move := ⟨((33,-30,-6),(-6,-15,42),(30,30,15)),(6,6,3),(1,2,2),(1,0,3),(3,4,0)⟩
/-- Checked rotation data `a240` for the moves case. -/
def a240 : Move := ⟨((28,-29,20),(-35,-20,20),(4,28,35)),(1,7,2),(1,1,4),(1,2,0),(3,0,4)⟩
/-- Checked rotation data `a241` for the moves case. -/
def a241 : Move := ⟨((15,-42,6),(-30,-6,33),(30,15,30)),(6,3,6),(1,1,2),(0,1,2),(3,4,0)⟩
/-- Checked rotation data `a242` for the moves case. -/
def a242 : Move := ⟨((33,-6,-30),(-6,42,-15),(30,15,30)),(6,3,6),(1,2,2),(1,3,0),(3,4,0)⟩
/-- Checked rotation data `a243` for the moves case. -/
def a243 : Move := ⟨((28,20,-29),(-35,20,-20),(4,35,28)),(1,2,7),(1,1,4),(1,0,2),(3,0,4)⟩
/-- Checked rotation data `a244` for the moves case. -/
def a244 : Move := ⟨((6,30,-33),(15,30,30),(42,-15,-6)),(6,3,3),(1,1,1),(1,0,2),(1,0,2)⟩
/-- Checked rotation data `a245` for the moves case. -/
def a245 : Move := ⟨((6,-33,30),(15,30,30),(42,-6,-15)),(6,3,3),(1,1,1),(1,2,0),(1,0,2)⟩
/-- Checked rotation data `a246` for the moves case. -/
def a246 : Move := ⟨((0,0,-45),(27,36,0),(36,-27,0)),(0,0,0),(0,0,0),(1,3,0),(0,2,1)⟩
/-- Checked rotation data `a247` for the moves case. -/
def a247 : Move := ⟨((0,-45,0),(27,0,36),(36,0,-27)),(0,0,0),(0,0,0),(1,0,3),(0,2,1)⟩
/-- Checked rotation data `a248` for the moves case. -/
def a248 : Move := ⟨((0,-45,0),(-27,0,36),(-36,0,-27)),(0,0,0),(0,0,0),(1,0,2),(0,3,4)⟩
/-- Checked rotation data `a249` for the moves case. -/
def a249 : Move := ⟨((0,0,-45),(-27,36,0),(-36,-27,0)),(0,0,0),(0,0,0),(1,2,0),(0,3,4)⟩
/-- Checked rotation data `a250` for the moves case. -/
def a250 : Move := ⟨((35,-20,-20),(-20,-40,5),(20,-5,40)),(1,2,2),(8,7,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a251` for the moves case. -/
def a251 : Move := ⟨((-5,8,-44),(-40,19,8),(20,40,5)),(1,2,7),(4,5,2),(0,1,2),(3,4,0)⟩
/-- Checked rotation data `a252` for the moves case. -/
def a252 : Move := ⟨((30,15,-30),(-15,-30,-30),(-30,30,-15)),(3,6,6),(1,1,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a253` for the moves case. -/
def a253 : Move := ⟨((27,0,-36),(36,0,27),(0,45,0)),(0,0,0),(0,0,0),(1,0,2),(2,1,0)⟩
/-- Checked rotation data `a254` for the moves case. -/
def a254 : Move := ⟨((36,27,0),(27,-36,0),(0,0,-45)),(0,0,0),(0,0,0),(1,2,0),(1,2,0)⟩
/-- Checked rotation data `a255` for the moves case. -/
def a255 : Move := ⟨((0,27,-36),(-45,0,0),(0,36,27)),(0,0,0),(0,0,0),(0,1,2),(2,0,1)⟩
/-- Checked rotation data `a256` for the moves case. -/
def a256 : Move := ⟨((-15,-30,-30),(30,-30,15),(30,15,-30)),(3,6,6),(1,1,1),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a257` for the moves case. -/
def a257 : Move := ⟨((37,-20,-16),(16,40,-13),(20,5,40)),(1,7,2),(1,7,2),(1,0,2),(2,1,0)⟩
/-- Checked rotation data `a258` for the moves case. -/
def a258 : Move := ⟨((-5,-44,8),(-40,8,19),(20,5,40)),(1,7,2),(4,5,2),(0,1,3),(1,3,0)⟩
/-- Checked rotation data `a259` for the moves case. -/
def a259 : Move := ⟨((30,-30,15),(-15,-30,-30),(-30,-15,30)),(3,6,6),(1,1,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a260` for the moves case. -/
def a260 : Move := ⟨((27,-36,0),(36,27,0),(0,0,45)),(0,0,0),(0,0,0),(1,2,0),(2,1,0)⟩
/-- Checked rotation data `a261` for the moves case. -/
def a261 : Move := ⟨((37,-16,-20),(16,-13,40),(20,40,5)),(1,2,7),(1,7,2),(1,2,0),(2,1,0)⟩
/-- Checked rotation data `a262` for the moves case. -/
def a262 : Move := ⟨((0,-36,27),(-45,0,0),(0,27,36)),(0,0,0),(0,0,0),(0,1,3),(4,0,2)⟩
/-- Checked rotation data `a263` for the moves case. -/
def a263 : Move := ⟨((-15,-30,-30),(30,15,-30),(30,-30,15)),(3,6,6),(1,1,1),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a264` for the moves case. -/
def a264 : Move := ⟨((-20,40,-5),(40,19,-8),(5,8,44)),(1,7,7),(7,4,5),(0,1,3),(0,4,3)⟩
/-- Checked rotation data `a265` for the moves case. -/
def a265 : Move := ⟨((-20,-5,40),(40,-8,19),(5,44,8)),(1,7,7),(7,4,5),(0,1,2),(0,2,4)⟩
/-- Checked rotation data `a266` for the moves case. -/
def a266 : Move := ⟨((-37,20,-16),(20,5,-40),(-16,-40,-13)),(1,7,7),(8,2,2),(1,0,3),(3,0,4)⟩
/-- Checked rotation data `a267` for the moves case. -/
def a267 : Move := ⟨((-37,-16,20),(20,-40,5),(-16,-13,-40)),(1,7,7),(8,2,2),(1,3,0),(3,0,4)⟩
/-- Checked rotation data `a268` for the moves case. -/
def a268 : Move := ⟨((-30,15,30),(30,30,15),(15,-30,30)),(6,6,3),(1,2,1),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a269` for the moves case. -/
def a269 : Move := ⟨((-30,30,15),(30,15,30),(15,30,-30)),(6,3,6),(1,2,1),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a270` for the moves case. -/
def a270 : Move := ⟨((-16,13,40),(37,-16,20),(-20,-40,5)),(1,2,2),(2,1,7),(1,2,0),(4,2,0)⟩
/-- Checked rotation data `a271` for the moves case. -/
def a271 : Move := ⟨((-16,40,13),(37,20,-16),(-20,5,-40)),(1,2,2),(2,1,7),(1,0,2),(4,2,0)⟩
/-- Checked rotation data `a272` for the moves case. -/
def a272 : Move := ⟨((-40,-20,-5),(16,-37,20),(-13,16,40)),(1,5,8),(5,7,5),(1,3,0),(0,1,2)⟩
/-- Checked rotation data `a273` for the moves case. -/
def a273 : Move := ⟨((-40,-5,-20),(16,20,-37),(-13,40,16)),(1,8,5),(5,7,5),(1,0,3),(0,1,2)⟩
/-- Checked rotation data `a274` for the moves case. -/
def a274 : Move := ⟨((0,45,0),(0,0,45),(-45,0,0)),(0,0,0),(0,0,0),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a275` for the moves case. -/
def a275 : Move := ⟨((-45,0,0),(0,-36,27),(0,-27,-36)),(0,0,0),(0,0,0),(0,1,3),(0,4,3)⟩
/-- Checked rotation data `a276` for the moves case. -/
def a276 : Move := ⟨((-45,0,0),(0,27,-36),(0,-36,-27)),(0,0,0),(0,0,0),(0,1,2),(0,2,4)⟩
/-- Checked rotation data `a277` for the moves case. -/
def a277 : Move := ⟨((-20,-20,-35),(5,-40,20),(-40,5,20)),(1,1,4),(7,5,5),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a278` for the moves case. -/
def a278 : Move := ⟨((-20,-35,-20),(5,20,-40),(-40,20,5)),(1,4,1),(7,5,5),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a279` for the moves case. -/
def a279 : Move := ⟨((-35,-20,-20),(20,5,-40),(-20,40,-5)),(1,7,7),(1,2,7),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a280` for the moves case. -/
def a280 : Move := ⟨((0,0,45),(0,45,0),(-45,0,0)),(0,0,0),(0,0,0),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a281` for the moves case. -/
def a281 : Move := ⟨((-16,20,-37),(40,-5,-20),(-13,-40,-16)),(1,1,4),(2,4,5),(1,0,2),(4,0,2)⟩
/-- Checked rotation data `a282` for the moves case. -/
def a282 : Move := ⟨((-44,-8,-5),(-8,19,40),(-5,40,-20)),(1,1,4),(1,1,4),(1,2,0),(1,2,0)⟩
/-- Checked rotation data `a283` for the moves case. -/
def a283 : Move := ⟨((-16,-37,20),(40,-20,-5),(-13,-16,-40)),(1,4,1),(2,4,5),(1,2,0),(4,0,2)⟩
/-- Checked rotation data `a284` for the moves case. -/
def a284 : Move := ⟨((-44,-5,-8),(-8,40,19),(-5,-20,40)),(1,4,1),(1,1,4),(1,0,2),(1,2,0)⟩
/-- Checked rotation data `a285` for the moves case. -/
def a285 : Move := ⟨((-37,-16,20),(16,13,40),(-20,40,-5)),(1,7,7),(8,7,7),(1,3,0),(3,1,0)⟩
/-- Checked rotation data `a286` for the moves case. -/
def a286 : Move := ⟨((-30,33,-6),(15,6,-42),(-30,-30,-15)),(6,6,3),(1,1,1),(0,1,3),(3,1,0)⟩
/-- Checked rotation data `a287` for the moves case. -/
def a287 : Move := ⟨((-42,-15,6),(15,-30,30),(-6,30,33)),(3,3,6),(1,2,1),(1,0,2),(3,0,4)⟩
/-- Checked rotation data `a288` for the moves case. -/
def a288 : Move := ⟨((5,-40,-20),(20,20,-35),(-40,5,-20)),(1,1,5),(5,2,5),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a289` for the moves case. -/
def a289 : Move := ⟨((-35,-20,20),(28,-29,20),(-4,-28,-35)),(1,7,2),(1,1,5),(1,2,0),(0,3,1)⟩
/-- Checked rotation data `a290` for the moves case. -/
def a290 : Move := ⟨((-5,-20,-40),(40,-20,5),(-20,-35,20)),(1,4,8),(4,4,7),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a291` for the moves case. -/
def a291 : Move := ⟨((-30,-6,33),(15,-42,6),(-30,-15,-30)),(6,3,6),(1,1,1),(0,1,2),(4,3,0)⟩
/-- Checked rotation data `a292` for the moves case. -/
def a292 : Move := ⟨((-42,6,-15),(15,30,-30),(-6,33,30)),(3,6,3),(1,2,1),(1,2,0),(3,0,4)⟩
/-- Checked rotation data `a293` for the moves case. -/
def a293 : Move := ⟨((5,-20,-40),(20,-35,20),(-40,-20,5)),(1,5,1),(5,2,5),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a294` for the moves case. -/
def a294 : Move := ⟨((-35,20,-20),(28,20,-29),(-4,-35,-28)),(1,2,7),(1,1,5),(1,0,2),(0,3,1)⟩
/-- Checked rotation data `a295` for the moves case. -/
def a295 : Move := ⟨((-5,-40,-20),(40,5,-20),(-20,20,-35)),(1,8,4),(4,4,7),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a296` for the moves case. -/
def a296 : Move := ⟨((-42,15,6),(-6,-30,33),(-15,-30,-30)),(3,6,6),(1,1,1),(1,0,2),(3,4,0)⟩
/-- Checked rotation data `a297` for the moves case. -/
def a297 : Move := ⟨((-42,6,15),(-6,33,-30),(-15,-30,-30)),(3,6,6),(1,1,1),(1,2,0),(3,4,0)⟩
/-- Checked rotation data `a298` for the moves case. -/
def a298 : Move := ⟨((-20,5,-40),(35,-20,-20),(-20,-40,5)),(1,2,2),(7,8,7),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a299` for the moves case. -/
def a299 : Move := ⟨((-6,30,-33),(-15,30,30),(-42,-15,-6)),(3,3,3),(1,1,1),(1,0,3),(4,0,3)⟩
/-- Checked rotation data `a300` for the moves case. -/
def a300 : Move := ⟨((-6,-33,30),(-15,30,30),(-42,-6,-15)),(3,3,3),(1,1,1),(1,3,0),(4,0,3)⟩
/-- Checked rotation data `a301` for the moves case. -/
def a301 : Move := ⟨((-33,-6,-30),(6,42,-15),(-30,15,30)),(3,3,6),(1,2,2),(1,2,0),(2,1,0)⟩
/-- Checked rotation data `a302` for the moves case. -/
def a302 : Move := ⟨((-15,-42,6),(30,-6,33),(-30,15,30)),(3,3,6),(1,1,2),(0,1,2),(3,4,0)⟩
/-- Checked rotation data `a303` for the moves case. -/
def a303 : Move := ⟨((-28,20,-29),(35,20,-20),(-4,35,28)),(1,7,2),(8,8,5),(1,0,3),(2,0,1)⟩
/-- Checked rotation data `a304` for the moves case. -/
def a304 : Move := ⟨((-33,-30,-6),(6,-15,42),(-30,30,15)),(3,6,3),(1,2,2),(1,0,2),(2,1,0)⟩
/-- Checked rotation data `a305` for the moves case. -/
def a305 : Move := ⟨((-15,6,-42),(30,33,-6),(-30,30,15)),(3,6,3),(1,1,2),(0,1,3),(1,3,0)⟩
/-- Checked rotation data `a306` for the moves case. -/
def a306 : Move := ⟨((-28,-29,20),(35,-20,20),(-4,28,35)),(1,2,7),(8,8,5),(1,3,0),(2,0,1)⟩
/-- Checked rotation data `a307` for the moves case. -/
def a307 : Move := ⟨((-35,-20,-20),(20,-40,5),(-20,-5,40)),(1,7,7),(1,2,7),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a308` for the moves case. -/
def a308 : Move := ⟨((-30,15,-30),(15,-30,-30),(30,30,-15)),(6,6,6),(1,1,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a309` for the moves case. -/
def a309 : Move := ⟨((5,8,-44),(40,19,8),(-20,40,5)),(1,7,2),(5,4,7),(0,1,2),(3,4,0)⟩
/-- Checked rotation data `a310` for the moves case. -/
def a310 : Move := ⟨((-36,27,0),(-27,-36,0),(0,0,-45)),(0,0,0),(0,0,0),(1,3,0),(4,3,0)⟩
/-- Checked rotation data `a311` for the moves case. -/
def a311 : Move := ⟨((-27,0,-36),(-36,0,27),(0,45,0)),(0,0,0),(0,0,0),(1,0,3),(3,4,0)⟩
/-- Checked rotation data `a312` for the moves case. -/
def a312 : Move := ⟨((0,27,-36),(45,0,0),(0,36,27)),(0,0,0),(0,0,0),(0,1,2),(2,0,1)⟩
/-- Checked rotation data `a313` for the moves case. -/
def a313 : Move := ⟨((15,-30,-30),(-30,-30,15),(-30,15,-30)),(6,6,6),(1,1,1),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a314` for the moves case. -/
def a314 : Move := ⟨((-37,-20,-16),(-16,40,-13),(-20,5,40)),(1,2,7),(8,2,7),(1,0,3),(3,4,0)⟩
/-- Checked rotation data `a315` for the moves case. -/
def a315 : Move := ⟨((-30,-30,15),(15,-30,-30),(30,-15,30)),(6,6,6),(1,1,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a316` for the moves case. -/
def a316 : Move := ⟨((5,-44,8),(40,8,19),(-20,5,40)),(1,2,7),(5,4,7),(0,1,3),(1,3,0)⟩
/-- Checked rotation data `a317` for the moves case. -/
def a317 : Move := ⟨((-27,-36,0),(-36,27,0),(0,0,45)),(0,0,0),(0,0,0),(1,3,0),(3,4,0)⟩
/-- Checked rotation data `a318` for the moves case. -/
def a318 : Move := ⟨((-37,-16,-20),(-16,-13,40),(-20,40,5)),(1,7,2),(8,2,7),(1,3,0),(3,4,0)⟩
/-- Checked rotation data `a319` for the moves case. -/
def a319 : Move := ⟨((0,-36,27),(45,0,0),(0,27,36)),(0,0,0),(0,0,0),(0,1,3),(4,0,2)⟩
/-- Checked rotation data `a320` for the moves case. -/
def a320 : Move := ⟨((-27,36,0),(0,0,-45),(36,27,0)),(0,0,0),(0,0,0),(1,2,0),(3,0,1)⟩
/-- Checked rotation data `a321` for the moves case. -/
def a321 : Move := ⟨((30,30,-15),(33,-30,6),(6,15,42)),(3,3,3),(1,2,2),(1,0,2),(0,3,1)⟩
/-- Checked rotation data `a322` for the moves case. -/
def a322 : Move := ⟨((-15,30,30),(-6,-33,30),(42,6,15)),(3,3,3),(1,1,2),(1,3,0),(0,4,2)⟩
/-- Checked rotation data `a323` for the moves case. -/
def a323 : Move := ⟨((20,20,35),(5,-40,20),(-40,5,20)),(1,1,4),(2,5,5),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a324` for the moves case. -/
def a324 : Move := ⟨((8,5,44),(40,-20,-5),(19,40,-8)),(1,4,1),(8,4,1),(1,0,3),(3,0,4)⟩
/-- Checked rotation data `a325` for the moves case. -/
def a325 : Move := ⟨((-20,40,-5),(-40,-19,8),(5,8,44)),(1,7,7),(7,5,5),(0,1,3),(0,1,3)⟩
/-- Checked rotation data `a326` for the moves case. -/
def a326 : Move := ⟨((42,6,-15),(15,-30,30),(6,33,30)),(6,6,3),(1,1,1),(1,3,0),(2,0,1)⟩
/-- Checked rotation data `a327` for the moves case. -/
def a327 : Move := ⟨((40,-5,20),(16,-20,-37),(13,40,-16)),(1,1,5),(4,7,4),(1,0,3),(0,1,3)⟩
/-- Checked rotation data `a328` for the moves case. -/
def a328 : Move := ⟨((5,44,-8),(-20,-5,-40),(-40,8,19)),(1,7,2),(5,7,5),(0,1,3),(4,0,3)⟩
/-- Checked rotation data `a329` for the moves case. -/
def a329 : Move := ⟨((20,35,-20),(-35,4,-28),(-20,28,29)),(1,4,8),(2,1,7),(0,1,3),(0,4,3)⟩
/-- Checked rotation data `a330` for the moves case. -/
def a330 : Move := ⟨((5,20,40),(-40,-16,13),(-20,37,-16)),(1,4,8),(5,5,7),(0,1,2),(0,4,2)⟩
/-- Checked rotation data `a331` for the moves case. -/
def a331 : Move := ⟨((33,30,6),(30,-30,-15),(6,-15,42)),(6,3,6),(1,2,1),(1,0,2),(3,0,1)⟩
/-- Checked rotation data `a332` for the moves case. -/
def a332 : Move := ⟨((-15,42,-6),(-30,-15,-30),(-30,-6,33)),(3,6,3),(1,2,2),(0,1,2),(2,0,4)⟩
/-- Checked rotation data `a333` for the moves case. -/
def a333 : Move := ⟨((-20,35,-20),(35,4,-28),(20,28,29)),(1,5,1),(7,8,2),(0,1,3),(0,4,3)⟩
/-- Checked rotation data `a334` for the moves case. -/
def a334 : Move := ⟨((40,20,-5),(-13,16,-40),(-16,37,20)),(1,5,1),(4,5,2),(1,3,0),(0,2,4)⟩
/-- Checked rotation data `a335` for the moves case. -/
def a335 : Move := ⟨((37,20,16),(20,-5,-40),(-16,40,-13)),(1,2,7),(1,2,2),(1,0,3),(2,0,4)⟩
/-- Checked rotation data `a336` for the moves case. -/
def a336 : Move := ⟨((28,35,4),(29,-20,-28),(-20,20,-35)),(1,8,4),(1,2,7),(1,0,3),(3,4,0)⟩
/-- Checked rotation data `a337` for the moves case. -/
def a337 : Move := ⟨((5,40,20),(-40,13,-16),(-20,-16,37)),(1,8,4),(5,5,7),(0,1,3),(0,3,4)⟩
/-- Checked rotation data `a338` for the moves case. -/
def a338 : Move := ⟨((30,33,6),(15,-6,-42),(30,-30,15)),(3,6,6),(1,2,1),(0,1,2),(3,4,0)⟩
/-- Checked rotation data `a339` for the moves case. -/
def a339 : Move := ⟨((-20,35,20),(-5,20,-40),(40,20,5)),(1,5,8),(7,4,4),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a340` for the moves case. -/
def a340 : Move := ⟨((-20,20,35),(-5,-40,20),(40,5,20)),(1,8,5),(7,4,4),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a341` for the moves case. -/
def a341 : Move := ⟨((27,36,0),(0,0,-45),(-36,27,0)),(0,0,0),(0,0,0),(1,3,0),(2,0,4)⟩
/-- Checked rotation data `a342` for the moves case. -/
def a342 : Move := ⟨((27,0,36),(0,-45,0),(-36,0,27)),(0,0,0),(0,0,0),(1,0,3),(2,0,4)⟩
/-- Checked rotation data `a343` for the moves case. -/
def a343 : Move := ⟨((20,35,20),(5,20,-40),(-40,20,5)),(1,4,1),(2,5,5),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a344` for the moves case. -/
def a344 : Move := ⟨((15,42,-6),(30,-15,-30),(30,-6,33)),(6,6,3),(1,2,2),(0,1,2),(2,0,4)⟩
/-- Checked rotation data `a345` for the moves case. -/
def a345 : Move := ⟨((15,-6,42),(30,-30,-15),(30,33,-6)),(6,3,6),(1,2,2),(0,1,3),(4,0,3)⟩
/-- Checked rotation data `a346` for the moves case. -/
def a346 : Move := ⟨((30,6,33),(15,-42,-6),(30,15,-30)),(3,6,6),(1,2,1),(0,1,3),(1,3,0)⟩
/-- Checked rotation data `a347` for the moves case. -/
def a347 : Move := ⟨((-20,37,16),(-40,-16,-13),(-5,-20,40)),(1,4,1),(7,5,4),(0,1,3),(2,4,0)⟩
/-- Checked rotation data `a348` for the moves case. -/
def a348 : Move := ⟨((-28,35,4),(-29,-20,-28),(20,20,-35)),(1,1,5),(8,7,2),(1,0,2),(2,1,0)⟩
/-- Checked rotation data `a349` for the moves case. -/
def a349 : Move := ⟨((-37,20,16),(-20,-5,-40),(16,40,-13)),(1,7,2),(8,7,7),(1,0,2),(3,0,1)⟩
/-- Checked rotation data `a350` for the moves case. -/
def a350 : Move := ⟨((5,20,40),(44,5,-8),(-8,40,-19)),(1,4,8),(5,8,1),(1,0,3),(0,4,2)⟩
/-- Checked rotation data `a351` for the moves case. -/
def a351 : Move := ⟨((-30,30,-15),(-33,-30,6),(-6,15,42)),(6,3,3),(1,2,2),(1,0,3),(0,2,4)⟩
/-- Checked rotation data `a352` for the moves case. -/
def a352 : Move := ⟨((20,20,-35),(5,-40,-20),(40,-5,20)),(1,1,5),(2,5,4),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a353` for the moves case. -/
def a353 : Move := ⟨((40,-20,5),(-8,-5,44),(19,40,8)),(1,4,8),(4,1,1),(1,0,2),(0,2,4)⟩
/-- Checked rotation data `a354` for the moves case. -/
def a354 : Move := ⟨((-27,0,36),(0,-45,0),(36,0,27)),(0,0,0),(0,0,0),(1,0,2),(3,0,1)⟩
/-- Checked rotation data `a355` for the moves case. -/
def a355 : Move := ⟨((-15,-6,42),(-30,-30,-15),(-30,33,-6)),(3,3,6),(1,2,2),(0,1,3),(4,0,3)⟩
/-- Checked rotation data `a356` for the moves case. -/
def a356 : Move := ⟨((-33,30,6),(-30,-30,-15),(-6,-15,42)),(3,3,6),(1,2,1),(1,0,3),(2,0,4)⟩
/-- Checked rotation data `a357` for the moves case. -/
def a357 : Move := ⟨((-30,15,-30),(-30,6,33),(15,42,6)),(6,6,6),(1,1,1),(0,1,3),(0,1,2)⟩
/-- Checked rotation data `a358` for the moves case. -/
def a358 : Move := ⟨((-30,6,33),(-15,-42,-6),(-30,15,-30)),(6,6,6),(1,2,1),(0,1,3),(1,3,0)⟩
/-- Checked rotation data `a359` for the moves case. -/
def a359 : Move := ⟨((-30,33,6),(-15,-6,-42),(-30,-30,15)),(6,6,6),(1,2,1),(0,1,2),(3,4,0)⟩
/-- Checked rotation data `a360` for the moves case. -/
def a360 : Move := ⟨((-5,40,20),(40,13,-16),(20,-16,37)),(1,1,5),(4,4,2),(0,1,3),(0,3,4)⟩
/-- Checked rotation data `a361` for the moves case. -/
def a361 : Move := ⟨((-40,20,-5),(13,16,-40),(16,37,20)),(1,4,8),(5,4,7),(1,2,0),(0,3,1)⟩
/-- Checked rotation data `a362` for the moves case. -/
def a362 : Move := ⟨((-42,6,-15),(-15,-30,30),(-6,33,30)),(3,6,3),(1,1,1),(1,2,0),(3,0,4)⟩
/-- Checked rotation data `a363` for the moves case. -/
def a363 : Move := ⟨((-5,20,40),(40,-16,13),(20,37,-16)),(1,5,1),(4,4,2),(0,1,2),(0,4,2)⟩
/-- Checked rotation data `a364` for the moves case. -/
def a364 : Move := ⟨((-5,44,-8),(20,-5,-40),(40,8,19)),(1,2,7),(4,2,4),(0,1,3),(4,0,3)⟩
/-- Checked rotation data `a365` for the moves case. -/
def a365 : Move := ⟨((-40,-5,20),(-16,-20,-37),(-13,40,-16)),(1,8,4),(5,2,5),(1,0,2),(0,4,2)⟩
/-- Checked rotation data `a366` for the moves case. -/
def a366 : Move := ⟨((15,30,30),(6,-33,30),(-42,6,15)),(6,3,3),(1,1,2),(1,2,0),(0,1,3)⟩
/-- Checked rotation data `a367` for the moves case. -/
def a367 : Move := ⟨((20,40,-5),(40,-19,8),(-5,8,44)),(1,2,2),(2,4,4),(0,1,3),(0,1,3)⟩
/-- Checked rotation data `a368` for the moves case. -/
def a368 : Move := ⟨((-8,5,44),(-40,-20,-5),(-19,40,-8)),(1,5,8),(1,5,8),(1,0,2),(2,0,1)⟩
/-- Checked rotation data `a369` for the moves case. -/
def a369 : Move := ⟨((-5,20,40),(-44,5,-8),(8,40,-19)),(1,5,1),(4,1,8),(1,0,2),(0,1,3)⟩
/-- Checked rotation data `a370` for the moves case. -/
def a370 : Move := ⟨((20,37,16),(40,-16,-13),(5,-20,40)),(1,5,8),(2,4,5),(0,1,3),(2,4,0)⟩
/-- Checked rotation data `a371` for the moves case. -/
def a371 : Move := ⟨((30,15,-30),(30,6,33),(-15,42,6)),(3,6,6),(1,1,1),(0,1,3),(0,1,2)⟩
/-- Checked rotation data `a372` for the moves case. -/
def a372 : Move := ⟨((-20,20,-35),(-5,-40,-20),(-40,-5,20)),(1,8,4),(7,4,5),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a373` for the moves case. -/
def a373 : Move := ⟨((-40,-20,5),(8,-5,44),(-19,40,8)),(1,5,1),(5,8,8),(1,0,3),(0,3,1)⟩
/-- Checked rotation data `a374` for the moves case. -/
def a374 : Move := ⟨((36,0,27),(27,0,-36),(0,-45,0)),(0,0,0),(0,0,0),(1,0,2),(1,2,0)⟩
/-- Checked rotation data `a375` for the moves case. -/
def a375 : Move := ⟨((-16,-13,40),(-37,-16,-20),(20,-40,-5)),(1,7,2),(2,8,2),(1,3,0),(4,3,0)⟩
/-- Checked rotation data `a376` for the moves case. -/
def a376 : Move := ⟨((28,-29,20),(35,20,-20),(4,28,35)),(1,7,2),(1,8,4),(1,2,0),(3,0,4)⟩
/-- Checked rotation data `a377` for the moves case. -/
def a377 : Move := ⟨((40,-16,13),(-5,20,40),(-20,-37,16)),(1,5,1),(4,4,7),(0,1,2),(4,0,3)⟩
/-- Checked rotation data `a378` for the moves case. -/
def a378 : Move := ⟨((30,-15,-30),(33,6,30),(-6,-42,15)),(3,3,6),(1,2,1),(1,2,0),(0,3,4)⟩
/-- Checked rotation data `a379` for the moves case. -/
def a379 : Move := ⟨((40,-20,5),(-5,-20,-40),(20,35,-20)),(1,4,8),(4,4,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a380` for the moves case. -/
def a380 : Move := ⟨((-15,-30,30),(-42,6,-15),(6,-33,-30)),(3,6,3),(1,1,2),(1,2,0),(0,3,1)⟩
/-- Checked rotation data `a381` for the moves case. -/
def a381 : Move := ⟨((42,-15,6),(15,30,-30),(6,30,33)),(6,3,6),(1,1,1),(1,0,3),(2,0,1)⟩
/-- Checked rotation data `a382` for the moves case. -/
def a382 : Move := ⟨((-35,-20,20),(-28,20,-29),(4,-35,-28)),(1,7,2),(1,8,4),(1,0,3),(0,2,4)⟩
/-- Checked rotation data `a383` for the moves case. -/
def a383 : Move := ⟨((-40,-16,13),(5,20,40),(20,-37,16)),(1,4,8),(5,5,2),(0,1,2),(4,0,3)⟩
/-- Checked rotation data `a384` for the moves case. -/
def a384 : Move := ⟨((44,5,-8),(5,20,40),(8,-40,19)),(1,4,8),(8,5,8),(1,0,3),(4,0,3)⟩
/-- Checked rotation data `a385` for the moves case. -/
def a385 : Move := ⟨((-36,0,27),(-27,0,-36),(0,-45,0)),(0,0,0),(0,0,0),(1,0,3),(4,3,0)⟩
/-- Checked rotation data `a386` for the moves case. -/
def a386 : Move := ⟨((-15,-42,-6),(-30,6,33),(30,-15,30)),(3,3,3),(1,2,1),(0,1,3),(3,1,0)⟩
/-- Checked rotation data `a387` for the moves case. -/
def a387 : Move := ⟨((5,-40,20),(20,20,35),(40,-5,-20)),(1,1,4),(5,2,4),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a388` for the moves case. -/
def a388 : Move := ⟨((40,-20,-5),(8,5,44),(-19,-40,8)),(1,4,1),(4,8,8),(1,0,3),(0,3,1)⟩
/-- Checked rotation data `a389` for the moves case. -/
def a389 : Move := ⟨((-30,-30,-15),(-15,-6,42),(30,-33,6)),(6,6,3),(1,2,2),(0,1,3),(0,4,2)⟩
/-- Checked rotation data `a390` for the moves case. -/
def a390 : Move := ⟨((-13,-40,16),(40,-5,20),(16,-20,-37)),(1,1,5),(5,4,7),(1,0,3),(2,0,1)⟩
/-- Checked rotation data `a391` for the moves case. -/
def a391 : Move := ⟨((-20,-28,-29),(-20,35,-20),(35,4,-28)),(1,5,1),(7,7,8),(0,1,3),(2,0,4)⟩
/-- Checked rotation data `a392` for the moves case. -/
def a392 : Move := ⟨((20,-5,-40),(37,20,16),(16,-40,13)),(1,2,7),(2,1,7),(1,0,3),(0,2,1)⟩
/-- Checked rotation data `a393` for the moves case. -/
def a393 : Move := ⟨((6,-15,-42),(-30,30,-15),(-33,-30,6)),(6,3,3),(1,1,2),(1,0,3),(1,0,2)⟩
/-- Checked rotation data `a394` for the moves case. -/
def a394 : Move := ⟨((40,-19,8),(20,40,-5),(5,-8,-44)),(1,2,2),(4,2,5),(0,1,3),(1,0,2)⟩
/-- Checked rotation data `a395` for the moves case. -/
def a395 : Move := ⟨((40,-16,-13),(20,37,16),(-5,20,-40)),(1,5,8),(4,2,4),(0,1,3),(4,2,0)⟩
/-- Checked rotation data `a396` for the moves case. -/
def a396 : Move := ⟨((20,-5,-40),(-5,44,-8),(-40,-8,-19)),(1,2,7),(2,4,5),(0,1,3),(0,4,2)⟩
/-- Checked rotation data `a397` for the moves case. -/
def a397 : Move := ⟨((30,-30,-15),(15,-6,42),(-30,-33,6)),(3,6,3),(1,2,2),(0,1,3),(0,4,2)⟩
/-- Checked rotation data `a398` for the moves case. -/
def a398 : Move := ⟨((-30,-30,-15),(-33,30,6),(6,15,-42)),(6,6,3),(1,2,1),(1,0,3),(0,2,1)⟩
/-- Checked rotation data `a399` for the moves case. -/
def a399 : Move := ⟨((-6,-15,-42),(30,30,-15),(33,-30,6)),(3,3,3),(1,1,2),(1,0,2),(4,0,3)⟩
/-- Checked rotation data `a400` for the moves case. -/
def a400 : Move := ⟨((-40,-16,-13),(-20,37,16),(5,20,-40)),(1,4,1),(5,7,5),(0,1,3),(4,2,0)⟩
/-- Checked rotation data `a401` for the moves case. -/
def a401 : Move := ⟨((-40,-19,8),(-20,40,-5),(-5,-8,-44)),(1,7,7),(5,7,4),(0,1,3),(1,0,2)⟩
/-- Checked rotation data `a402` for the moves case. -/
def a402 : Move := ⟨((-20,-5,-40),(-37,20,16),(-16,-40,13)),(1,7,2),(7,8,2),(1,0,2),(0,3,4)⟩
/-- Checked rotation data `a403` for the moves case. -/
def a403 : Move := ⟨((20,-28,-29),(20,35,-20),(-35,4,-28)),(1,4,8),(2,2,1),(0,1,3),(2,0,4)⟩
/-- Checked rotation data `a404` for the moves case. -/
def a404 : Move := ⟨((13,-40,16),(-40,-5,20),(-16,-20,-37)),(1,8,4),(4,5,2),(1,0,2),(3,0,4)⟩
/-- Checked rotation data `a405` for the moves case. -/
def a405 : Move := ⟨((15,-42,-6),(30,6,33),(-30,-15,30)),(6,3,3),(1,2,1),(0,1,3),(3,1,0)⟩
/-- Checked rotation data `a406` for the moves case. -/
def a406 : Move := ⟨((-40,-20,-5),(-8,5,44),(19,-40,8)),(1,5,8),(5,1,1),(1,0,2),(0,2,4)⟩
/-- Checked rotation data `a407` for the moves case. -/
def a407 : Move := ⟨((-5,-40,20),(-20,20,35),(-40,-5,-20)),(1,8,5),(4,7,5),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a408` for the moves case. -/
def a408 : Move := ⟨((30,-30,-15),(33,30,6),(-6,15,-42)),(3,6,3),(1,2,1),(1,0,2),(0,3,4)⟩
/-- Checked rotation data `a409` for the moves case. -/
def a409 : Move := ⟨((-20,-5,-40),(5,44,-8),(40,-8,-19)),(1,7,2),(7,5,4),(0,1,3),(0,4,2)⟩
/-- Checked rotation data `a410` for the moves case. -/
def a410 : Move := ⟨((16,-13,40),(37,-16,-20),(-20,-40,-5)),(1,2,7),(7,1,7),(1,2,0),(1,2,0)⟩
/-- Checked rotation data `a411` for the moves case. -/
def a411 : Move := ⟨((-28,-29,20),(-35,20,-20),(-4,28,35)),(1,2,7),(8,1,5),(1,3,0),(2,0,1)⟩
/-- Checked rotation data `a412` for the moves case. -/
def a412 : Move := ⟨((-42,-15,6),(-15,30,-30),(-6,30,33)),(3,3,6),(1,1,1),(1,0,2),(3,0,4)⟩
/-- Checked rotation data `a413` for the moves case. -/
def a413 : Move := ⟨((-44,5,-8),(-5,20,40),(-8,-40,19)),(1,5,1),(1,4,1),(1,0,2),(1,0,2)⟩
/-- Checked rotation data `a414` for the moves case. -/
def a414 : Move := ⟨((35,-20,20),(28,20,-29),(-4,-35,-28)),(1,2,7),(8,1,5),(1,0,2),(0,3,1)⟩
/-- Checked rotation data `a415` for the moves case. -/
def a415 : Move := ⟨((15,-30,30),(42,6,-15),(-6,-33,-30)),(6,6,3),(1,1,2),(1,3,0),(0,2,4)⟩
/-- Checked rotation data `a416` for the moves case. -/
def a416 : Move := ⟨((-30,-15,-30),(-33,6,30),(6,-42,15)),(6,3,6),(1,2,1),(1,3,0),(0,2,1)⟩
/-- Checked rotation data `a417` for the moves case. -/
def a417 : Move := ⟨((-40,-20,5),(5,-20,-40),(-20,35,-20)),(1,5,1),(5,5,7),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a418` for the moves case. -/
def a418 : Move := ⟨((30,-15,30),(33,6,-30),(6,42,15)),(3,3,3),(1,2,2),(1,2,0),(0,3,1)⟩
/-- Checked rotation data `a419` for the moves case. -/
def a419 : Move := ⟨((-15,30,30),(-6,30,-33),(42,15,6)),(3,3,3),(1,1,2),(1,0,3),(0,4,2)⟩
/-- Checked rotation data `a420` for the moves case. -/
def a420 : Move := ⟨((8,44,5),(40,-5,-20),(19,-8,40)),(1,1,4),(8,4,1),(1,3,0),(3,0,4)⟩
/-- Checked rotation data `a421` for the moves case. -/
def a421 : Move := ⟨((-20,-5,40),(-40,8,-19),(5,44,8)),(1,7,7),(7,5,5),(0,1,2),(0,3,4)⟩
/-- Checked rotation data `a422` for the moves case. -/
def a422 : Move := ⟨((33,6,30),(30,-15,-30),(6,42,-15)),(6,6,3),(1,2,1),(1,2,0),(3,0,1)⟩
/-- Checked rotation data `a423` for the moves case. -/
def a423 : Move := ⟨((40,-5,20),(-13,-40,16),(-16,20,37)),(1,1,5),(4,5,2),(1,0,3),(0,2,4)⟩
/-- Checked rotation data `a424` for the moves case. -/
def a424 : Move := ⟨((-20,-20,35),(35,-28,4),(20,29,28)),(1,1,5),(7,8,2),(0,1,2),(0,2,4)⟩
/-- Checked rotation data `a425` for the moves case. -/
def a425 : Move := ⟨((37,16,20),(20,-40,-5),(-16,-13,40)),(1,7,2),(1,2,2),(1,3,0),(2,0,4)⟩
/-- Checked rotation data `a426` for the moves case. -/
def a426 : Move := ⟨((28,4,35),(29,-28,-20),(-20,-35,20)),(1,4,8),(1,2,7),(1,3,0),(3,4,0)⟩
/-- Checked rotation data `a427` for the moves case. -/
def a427 : Move := ⟨((40,20,-5),(16,-37,-20),(13,-16,40)),(1,5,1),(4,7,4),(1,3,0),(0,1,3)⟩
/-- Checked rotation data `a428` for the moves case. -/
def a428 : Move := ⟨((5,-8,44),(-20,-40,-5),(-40,19,8)),(1,2,7),(5,7,5),(0,1,2),(2,0,4)⟩
/-- Checked rotation data `a429` for the moves case. -/
def a429 : Move := ⟨((20,-20,35),(-35,-28,4),(-20,29,28)),(1,8,4),(2,1,7),(0,1,2),(0,2,4)⟩
/-- Checked rotation data `a430` for the moves case. -/
def a430 : Move := ⟨((-20,16,37),(-40,-13,-16),(-5,40,-20)),(1,1,4),(7,5,4),(0,1,2),(1,2,0)⟩
/-- Checked rotation data `a431` for the moves case. -/
def a431 : Move := ⟨((-28,4,35),(-29,-28,-20),(20,-35,20)),(1,5,1),(8,7,2),(1,2,0),(2,1,0)⟩
/-- Checked rotation data `a432` for the moves case. -/
def a432 : Move := ⟨((-37,16,20),(-20,-40,-5),(16,-13,40)),(1,2,7),(8,7,7),(1,2,0),(3,0,1)⟩
/-- Checked rotation data `a433` for the moves case. -/
def a433 : Move := ⟨((5,40,20),(44,-8,5),(-8,-19,40)),(1,8,4),(5,8,1),(1,3,0),(0,4,2)⟩
/-- Checked rotation data `a434` for the moves case. -/
def a434 : Move := ⟨((-30,-15,30),(-33,6,-30),(-6,42,15)),(6,3,3),(1,2,2),(1,3,0),(0,2,4)⟩
/-- Checked rotation data `a435` for the moves case. -/
def a435 : Move := ⟨((20,-35,20),(5,-20,-40),(40,20,-5)),(1,5,1),(2,5,4),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a436` for the moves case. -/
def a436 : Move := ⟨((40,5,-20),(-8,44,-5),(19,8,40)),(1,8,4),(4,1,1),(1,2,0),(0,2,4)⟩
/-- Checked rotation data `a437` for the moves case. -/
def a437 : Move := ⟨((-33,6,30),(-30,-15,-30),(-6,42,-15)),(3,6,3),(1,2,1),(1,3,0),(2,0,4)⟩
/-- Checked rotation data `a438` for the moves case. -/
def a438 : Move := ⟨((-30,-30,15),(-30,33,6),(15,6,42)),(6,6,6),(1,1,1),(0,1,2),(0,3,1)⟩
/-- Checked rotation data `a439` for the moves case. -/
def a439 : Move := ⟨((-5,-8,44),(20,-40,-5),(40,19,8)),(1,7,2),(4,2,4),(0,1,2),(2,0,4)⟩
/-- Checked rotation data `a440` for the moves case. -/
def a440 : Move := ⟨((-40,20,-5),(-16,-37,-20),(-13,-16,40)),(1,4,8),(5,2,5),(1,2,0),(0,4,2)⟩
/-- Checked rotation data `a441` for the moves case. -/
def a441 : Move := ⟨((-40,-5,20),(13,-40,16),(16,20,37)),(1,8,4),(5,4,7),(1,0,2),(0,3,1)⟩
/-- Checked rotation data `a442` for the moves case. -/
def a442 : Move := ⟨((15,30,30),(6,30,-33),(-42,15,6)),(6,3,3),(1,1,2),(1,0,2),(0,1,3)⟩
/-- Checked rotation data `a443` for the moves case. -/
def a443 : Move := ⟨((20,-5,40),(40,8,-19),(-5,44,8)),(1,2,2),(2,4,4),(0,1,2),(0,3,4)⟩
/-- Checked rotation data `a444` for the moves case. -/
def a444 : Move := ⟨((-8,44,5),(-40,-5,-20),(-19,-8,40)),(1,8,5),(1,5,8),(1,2,0),(2,0,1)⟩
/-- Checked rotation data `a445` for the moves case. -/
def a445 : Move := ⟨((-5,40,20),(-44,-8,5),(8,-19,40)),(1,1,5),(4,1,8),(1,2,0),(0,1,3)⟩
/-- Checked rotation data `a446` for the moves case. -/
def a446 : Move := ⟨((20,16,37),(40,-13,-16),(5,40,-20)),(1,8,5),(2,4,5),(0,1,2),(1,2,0)⟩
/-- Checked rotation data `a447` for the moves case. -/
def a447 : Move := ⟨((30,-30,15),(30,33,6),(-15,6,42)),(3,6,6),(1,1,1),(0,1,2),(0,3,1)⟩
/-- Checked rotation data `a448` for the moves case. -/
def a448 : Move := ⟨((-20,-35,20),(-5,-20,-40),(-40,20,-5)),(1,4,8),(7,4,5),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a449` for the moves case. -/
def a449 : Move := ⟨((-40,5,-20),(8,44,-5),(-19,8,40)),(1,1,5),(5,8,8),(1,3,0),(0,3,1)⟩
/-- Checked rotation data `a450` for the moves case. -/
def a450 : Move := ⟨((40,13,-16),(-5,40,20),(-20,16,-37)),(1,1,5),(4,4,7),(0,1,3),(3,0,1)⟩
/-- Checked rotation data `a451` for the moves case. -/
def a451 : Move := ⟨((-16,40,-13),(-37,-20,-16),(20,-5,-40)),(1,2,7),(2,8,2),(1,0,3),(4,3,0)⟩
/-- Checked rotation data `a452` for the moves case. -/
def a452 : Move := ⟨((28,20,-29),(35,-20,20),(4,35,28)),(1,2,7),(1,8,4),(1,0,2),(3,0,4)⟩
/-- Checked rotation data `a453` for the moves case. -/
def a453 : Move := ⟨((-15,30,-30),(-42,-15,6),(6,-30,-33)),(3,3,6),(1,1,2),(1,0,2),(0,3,1)⟩
/-- Checked rotation data `a454` for the moves case. -/
def a454 : Move := ⟨((40,5,-20),(-5,-40,-20),(20,-20,35)),(1,8,4),(4,4,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a455` for the moves case. -/
def a455 : Move := ⟨((-35,20,-20),(-28,-29,20),(4,-28,-35)),(1,2,7),(1,8,4),(1,3,0),(0,2,4)⟩
/-- Checked rotation data `a456` for the moves case. -/
def a456 : Move := ⟨((44,-8,5),(5,40,20),(8,19,-40)),(1,8,4),(8,5,8),(1,3,0),(4,0,3)⟩
/-- Checked rotation data `a457` for the moves case. -/
def a457 : Move := ⟨((-40,13,-16),(5,40,20),(20,16,-37)),(1,8,4),(5,5,2),(0,1,3),(3,0,1)⟩
/-- Checked rotation data `a458` for the moves case. -/
def a458 : Move := ⟨((-15,-6,-42),(-30,33,6),(30,30,-15)),(3,3,3),(1,2,1),(0,1,2),(4,3,0)⟩
/-- Checked rotation data `a459` for the moves case. -/
def a459 : Move := ⟨((40,-5,-20),(8,44,5),(-19,8,-40)),(1,1,4),(4,8,8),(1,3,0),(0,3,1)⟩
/-- Checked rotation data `a460` for the moves case. -/
def a460 : Move := ⟨((5,20,-40),(20,35,20),(40,-20,-5)),(1,4,1),(5,2,4),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a461` for the moves case. -/
def a461 : Move := ⟨((-20,-29,-28),(-20,-20,35),(35,-28,4)),(1,1,5),(7,7,8),(0,1,2),(1,0,2)⟩
/-- Checked rotation data `a462` for the moves case. -/
def a462 : Move := ⟨((20,-40,-5),(37,16,20),(16,13,-40)),(1,7,2),(2,1,7),(1,3,0),(0,2,1)⟩
/-- Checked rotation data `a463` for the moves case. -/
def a463 : Move := ⟨((-30,-15,-30),(-15,42,-6),(30,6,-33)),(6,3,6),(1,2,2),(0,1,2),(0,2,1)⟩
/-- Checked rotation data `a464` for the moves case. -/
def a464 : Move := ⟨((-13,16,-40),(40,20,-5),(16,-37,-20)),(1,5,1),(5,4,7),(1,3,0),(2,0,1)⟩
/-- Checked rotation data `a465` for the moves case. -/
def a465 : Move := ⟨((6,-42,-15),(-30,-15,30),(-33,6,-30)),(6,3,3),(1,1,2),(1,3,0),(1,0,2)⟩
/-- Checked rotation data `a466` for the moves case. -/
def a466 : Move := ⟨((40,8,-19),(20,-5,40),(5,-44,-8)),(1,2,2),(4,2,5),(0,1,2),(3,0,1)⟩
/-- Checked rotation data `a467` for the moves case. -/
def a467 : Move := ⟨((40,-13,-16),(20,16,37),(-5,-40,20)),(1,8,5),(4,2,4),(0,1,2),(2,1,0)⟩
/-- Checked rotation data `a468` for the moves case. -/
def a468 : Move := ⟨((20,-40,-5),(-5,-8,44),(-40,-19,-8)),(1,7,2),(2,4,5),(0,1,2),(0,2,1)⟩
/-- Checked rotation data `a469` for the moves case. -/
def a469 : Move := ⟨((30,-15,-30),(15,42,-6),(-30,6,-33)),(3,3,6),(1,2,2),(0,1,2),(0,2,1)⟩
/-- Checked rotation data `a470` for the moves case. -/
def a470 : Move := ⟨((16,40,-13),(37,-20,-16),(-20,-5,-40)),(1,7,2),(7,1,7),(1,0,2),(1,2,0)⟩
/-- Checked rotation data `a471` for the moves case. -/
def a471 : Move := ⟨((-28,20,-29),(-35,-20,20),(-4,35,28)),(1,7,2),(8,1,5),(1,0,3),(2,0,1)⟩
/-- Checked rotation data `a472` for the moves case. -/
def a472 : Move := ⟨((-44,-8,5),(-5,40,20),(-8,19,-40)),(1,1,5),(1,4,1),(1,2,0),(1,0,2)⟩
/-- Checked rotation data `a473` for the moves case. -/
def a473 : Move := ⟨((35,20,-20),(28,-29,20),(-4,-28,-35)),(1,7,2),(8,1,5),(1,2,0),(0,3,1)⟩
/-- Checked rotation data `a474` for the moves case. -/
def a474 : Move := ⟨((-40,5,-20),(5,-40,-20),(-20,-20,35)),(1,1,5),(5,5,7),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a475` for the moves case. -/
def a475 : Move := ⟨((15,30,-30),(42,-15,6),(-6,-30,-33)),(6,3,6),(1,1,2),(1,0,3),(0,2,4)⟩
/-- Checked rotation data `a476` for the moves case. -/
def a476 : Move := ⟨((-6,-42,-15),(30,-15,30),(33,6,-30)),(3,3,3),(1,1,2),(1,2,0),(4,0,3)⟩
/-- Checked rotation data `a477` for the moves case. -/
def a477 : Move := ⟨((-40,-13,-16),(-20,16,37),(5,-40,20)),(1,1,4),(5,7,5),(0,1,2),(2,1,0)⟩
/-- Checked rotation data `a478` for the moves case. -/
def a478 : Move := ⟨((-40,8,-19),(-20,-5,40),(-5,-44,-8)),(1,7,7),(5,7,4),(0,1,2),(3,0,1)⟩
/-- Checked rotation data `a479` for the moves case. -/
def a479 : Move := ⟨((13,16,-40),(-40,20,-5),(-16,-37,-20)),(1,4,8),(4,5,2),(1,2,0),(3,0,4)⟩
/-- Checked rotation data `a480` for the moves case. -/
def a480 : Move := ⟨((-20,-40,-5),(-37,16,20),(-16,13,-40)),(1,2,7),(7,8,2),(1,2,0),(0,3,4)⟩
/-- Checked rotation data `a481` for the moves case. -/
def a481 : Move := ⟨((20,-29,-28),(20,-20,35),(-35,-28,4)),(1,8,4),(2,2,1),(0,1,2),(1,0,2)⟩
/-- Checked rotation data `a482` for the moves case. -/
def a482 : Move := ⟨((15,-6,-42),(30,33,6),(-30,30,-15)),(6,3,3),(1,2,1),(0,1,2),(4,3,0)⟩
/-- Checked rotation data `a483` for the moves case. -/
def a483 : Move := ⟨((-5,20,-40),(-20,35,20),(-40,-20,-5)),(1,5,8),(4,7,5),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a484` for the moves case. -/
def a484 : Move := ⟨((-40,-5,-20),(-8,44,5),(19,8,-40)),(1,8,5),(5,1,1),(1,2,0),(0,2,4)⟩
/-- Checked rotation data `a485` for the moves case. -/
def a485 : Move := ⟨((-20,-40,-5),(5,-8,44),(40,-19,-8)),(1,2,7),(7,5,4),(0,1,2),(0,2,1)⟩
/-- Checked rotation data `a486` for the moves case. -/
def a486 : Move := ⟨((45,0,0),(0,0,-45),(0,-45,0)),(0,0,0),(0,0,0),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a487` for the moves case. -/
def a487 : Move := ⟨((36,-27,0),(0,0,45),(-27,-36,0)),(0,0,0),(0,0,0),(1,3,0),(1,0,3)⟩
/-- Checked rotation data `a488` for the moves case. -/
def a488 : Move := ⟨((27,-36,0),(-36,-27,0),(0,0,45)),(0,0,0),(0,0,0),(1,2,0),(2,4,0)⟩
/-- Checked rotation data `a489` for the moves case. -/
def a489 : Move := ⟨((0,-27,-36),(0,36,-27),(45,0,0)),(0,0,0),(0,0,0),(0,1,3),(3,1,0)⟩
/-- Checked rotation data `a490` for the moves case. -/
def a490 : Move := ⟨((30,30,-15),(-15,30,30),(30,-15,30)),(3,3,3),(1,1,1),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a491` for the moves case. -/
def a491 : Move := ⟨((33,-30,-6),(-30,-30,-15),(-6,-15,42)),(6,6,3),(1,1,2),(1,0,3),(3,0,4)⟩
/-- Checked rotation data `a492` for the moves case. -/
def a492 : Move := ⟨((20,20,-35),(-40,5,-20),(5,-40,-20)),(1,1,5),(2,5,5),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a493` for the moves case. -/
def a493 : Move := ⟨((20,-40,-5),(-40,-19,-8),(5,8,-44)),(1,7,2),(2,5,5),(0,1,2),(0,1,3)⟩
/-- Checked rotation data `a494` for the moves case. -/
def a494 : Move := ⟨((44,-5,8),(-5,20,40),(8,40,-19)),(1,5,1),(8,4,8),(1,0,2),(4,0,3)⟩
/-- Checked rotation data `a495` for the moves case. -/
def a495 : Move := ⟨((35,-20,20),(4,35,28),(28,20,-29)),(1,2,7),(8,4,1),(1,0,2),(0,4,3)⟩
/-- Checked rotation data `a496` for the moves case. -/
def a496 : Move := ⟨((30,-30,15),(-15,6,42),(30,33,6)),(3,6,6),(1,1,1),(0,1,2),(0,1,3)⟩
/-- Checked rotation data `a497` for the moves case. -/
def a497 : Move := ⟨((40,20,5),(-19,40,-8),(8,-5,-44)),(1,5,8),(4,8,8),(1,0,2),(0,1,3)⟩
/-- Checked rotation data `a498` for the moves case. -/
def a498 : Move := ⟨((40,5,20),(-13,40,16),(16,20,-37)),(1,8,5),(4,5,7),(1,0,3),(0,2,1)⟩
/-- Checked rotation data `a499` for the moves case. -/
def a499 : Move := ⟨((27,0,36),(0,45,0),(36,0,-27)),(0,0,0),(0,0,0),(1,0,3),(2,0,1)⟩
/-- Checked rotation data `a500` for the moves case. -/
def a500 : Move := ⟨((36,0,27),(-27,0,36),(0,-45,0)),(0,0,0),(0,0,0),(1,0,2),(1,3,0)⟩
/-- Checked rotation data `a501` for the moves case. -/
def a501 : Move := ⟨((40,20,-5),(-20,35,-20),(-5,20,40)),(1,5,1),(4,7,4),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a502` for the moves case. -/
def a502 : Move := ⟨((30,30,-15),(15,-30,-30),(30,-15,30)),(3,3,3),(1,2,1),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a503` for the moves case. -/
def a503 : Move := ⟨((15,-30,30),(-30,15,30),(30,30,15)),(6,6,3),(1,1,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a504` for the moves case. -/
def a504 : Move := ⟨((0,-45,0),(-45,0,0),(0,0,-45)),(0,0,0),(0,0,0),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a505` for the moves case. -/
def a505 : Move := ⟨((15,42,-6),(-30,15,30),(30,-6,33)),(6,6,3),(1,1,2),(0,1,2),(2,0,4)⟩
/-- Checked rotation data `a506` for the moves case. -/
def a506 : Move := ⟨((30,6,-33),(15,-42,6),(-30,-15,-30)),(3,6,3),(1,2,2),(0,1,2),(1,3,0)⟩
/-- Checked rotation data `a507` for the moves case. -/
def a507 : Move := ⟨((0,27,-36),(-45,0,0),(0,-36,-27)),(0,0,0),(0,0,0),(0,1,2),(2,0,4)⟩
/-- Checked rotation data `a508` for the moves case. -/
def a508 : Move := ⟨((6,-30,-33),(-42,-15,6),(15,-30,30)),(6,6,3),(1,2,1),(1,0,2),(1,3,0)⟩
/-- Checked rotation data `a509` for the moves case. -/
def a509 : Move := ⟨((35,-20,-20),(20,-5,40),(20,40,-5)),(1,2,2),(8,2,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a510` for the moves case. -/
def a510 : Move := ⟨((8,-5,-44),(-40,-20,-5),(-19,40,-8)),(1,5,8),(8,5,8),(1,0,2),(3,0,1)⟩
/-- Checked rotation data `a511` for the moves case. -/
def a511 : Move := ⟨((20,40,5),(35,-20,20),(20,-5,-40)),(1,2,7),(2,8,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a512` for the moves case. -/
def a512 : Move := ⟨((-5,20,-40),(40,20,5),(20,-35,-20)),(1,5,8),(4,4,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a513` for the moves case. -/
def a513 : Move := ⟨((45,0,0),(0,-36,-27),(0,27,-36)),(0,0,0),(0,0,0),(0,1,2),(0,4,2)⟩
/-- Checked rotation data `a514` for the moves case. -/
def a514 : Move := ⟨((30,-15,-30),(30,30,15),(15,-30,30)),(3,3,6),(1,1,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a515` for the moves case. -/
def a515 : Move := ⟨((33,30,6),(6,-15,42),(-30,30,15)),(6,3,6),(1,1,1),(1,0,2),(3,1,0)⟩
/-- Checked rotation data `a516` for the moves case. -/
def a516 : Move := ⟨((-5,-40,-20),(-40,-5,20),(-20,20,-35)),(1,8,4),(4,5,7),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a517` for the moves case. -/
def a517 : Move := ⟨((36,-27,0),(0,0,45),(27,36,0)),(0,0,0),(0,0,0),(1,3,0),(1,0,2)⟩
/-- Checked rotation data `a518` for the moves case. -/
def a518 : Move := ⟨((0,0,-45),(-27,36,0),(36,27,0)),(0,0,0),(0,0,0),(1,2,0),(0,3,1)⟩
/-- Checked rotation data `a519` for the moves case. -/
def a519 : Move := ⟨((40,-20,-5),(-20,-35,-20),(5,20,-40)),(1,4,1),(4,7,5),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a520` for the moves case. -/
def a520 : Move := ⟨((20,5,-40),(-16,-40,-13),(37,-20,16)),(1,7,7),(2,2,1),(1,0,3),(0,4,2)⟩
/-- Checked rotation data `a521` for the moves case. -/
def a521 : Move := ⟨((35,20,20),(-28,20,29),(-4,35,-28)),(1,7,7),(8,8,5),(1,0,2),(0,2,1)⟩
/-- Checked rotation data `a522` for the moves case. -/
def a522 : Move := ⟨((30,30,15),(-30,33,-6),(15,6,-42)),(3,3,6),(1,2,2),(0,1,3),(0,3,1)⟩
/-- Checked rotation data `a523` for the moves case. -/
def a523 : Move := ⟨((30,33,-6),(-30,30,15),(-15,6,-42)),(3,6,3),(1,2,1),(0,1,3),(3,0,1)⟩
/-- Checked rotation data `a524` for the moves case. -/
def a524 : Move := ⟨((40,-16,13),(5,-20,-40),(20,37,-16)),(1,5,1),(4,5,2),(0,1,2),(4,0,2)⟩
/-- Checked rotation data `a525` for the moves case. -/
def a525 : Move := ⟨((33,30,-6),(-6,15,42),(-30,30,-15)),(6,3,3),(1,2,1),(1,0,3),(3,4,0)⟩
/-- Checked rotation data `a526` for the moves case. -/
def a526 : Move := ⟨((30,15,-30),(-30,-6,-33),(-15,42,6)),(3,6,6),(1,2,1),(0,1,3),(0,4,2)⟩
/-- Checked rotation data `a527` for the moves case. -/
def a527 : Move := ⟨((0,45,0),(-36,0,27),(27,0,36)),(0,0,0),(0,0,0),(1,0,3),(0,4,2)⟩
/-- Checked rotation data `a528` for the moves case. -/
def a528 : Move := ⟨((30,-6,-33),(-30,15,-30),(15,42,6)),(3,3,3),(1,2,2),(0,1,3),(4,0,2)⟩
/-- Checked rotation data `a529` for the moves case. -/
def a529 : Move := ⟨((15,30,-30),(30,-30,-15),(30,15,30)),(6,3,6),(1,2,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a530` for the moves case. -/
def a530 : Move := ⟨((33,-30,-6),(-30,-30,-15),(6,15,-42)),(6,6,3),(1,1,1),(1,0,3),(3,0,1)⟩
/-- Checked rotation data `a531` for the moves case. -/
def a531 : Move := ⟨((8,5,-44),(-19,-40,-8),(-40,20,-5)),(1,4,8),(8,8,5),(1,0,2),(3,1,0)⟩
/-- Checked rotation data `a532` for the moves case. -/
def a532 : Move := ⟨((-20,20,-35),(-28,-35,-4),(29,-20,-28)),(1,8,4),(7,8,2),(1,0,3),(0,2,4)⟩
/-- Checked rotation data `a533` for the moves case. -/
def a533 : Move := ⟨((15,30,30),(-6,-30,33),(42,-15,-6)),(6,3,3),(1,2,1),(1,0,2),(0,4,2)⟩
/-- Checked rotation data `a534` for the moves case. -/
def a534 : Move := ⟨((-20,-5,-40),(-16,-40,13),(37,-20,-16)),(1,7,2),(7,2,1),(1,0,2),(0,4,2)⟩
/-- Checked rotation data `a535` for the moves case. -/
def a535 : Move := ⟨((29,-20,-28),(20,-20,35),(-28,-35,-4)),(1,8,4),(2,2,8),(1,0,3),(4,0,2)⟩
/-- Checked rotation data `a536` for the moves case. -/
def a536 : Move := ⟨((0,36,-27),(0,-27,-36),(-45,0,0)),(0,0,0),(0,0,0),(0,1,3),(1,3,0)⟩
/-- Checked rotation data `a537` for the moves case. -/
def a537 : Move := ⟨((16,40,-13),(-20,-5,-40),(-37,20,16)),(1,7,2),(7,7,8),(1,0,2),(1,0,3)⟩
/-- Checked rotation data `a538` for the moves case. -/
def a538 : Move := ⟨((0,36,-27),(0,27,36),(-45,0,0)),(0,0,0),(0,0,0),(0,1,3),(1,2,0)⟩
/-- Checked rotation data `a539` for the moves case. -/
def a539 : Move := ⟨((0,0,-45),(45,0,0),(0,45,0)),(0,0,0),(0,0,0),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a540` for the moves case. -/
def a540 : Move := ⟨((40,20,-5),(5,-20,-40),(20,-35,20)),(1,5,1),(4,5,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a541` for the moves case. -/
def a541 : Move := ⟨((40,8,-19),(-20,5,-40),(5,-44,-8)),(1,2,2),(4,7,5),(0,1,2),(3,0,1)⟩
/-- Checked rotation data `a542` for the moves case. -/
def a542 : Move := ⟨((4,-28,35),(-35,20,20),(28,29,20)),(1,2,2),(4,1,1),(1,3,0),(4,0,3)⟩
/-- Checked rotation data `a543` for the moves case. -/
def a543 : Move := ⟨((13,-40,-16),(16,20,-37),(40,5,20)),(1,8,5),(4,7,4),(1,0,3),(3,1,0)⟩
/-- Checked rotation data `a544` for the moves case. -/
def a544 : Move := ⟨((29,-20,28),(-28,-35,4),(-20,20,35)),(1,8,5),(2,8,7),(1,0,2),(4,2,0)⟩
/-- Checked rotation data `a545` for the moves case. -/
def a545 : Move := ⟨((0,45,0),(27,0,36),(-36,0,27)),(0,0,0),(0,0,0),(1,0,3),(0,2,4)⟩
/-- Checked rotation data `a546` for the moves case. -/
def a546 : Move := ⟨((-27,0,36),(36,0,27),(0,45,0)),(0,0,0),(0,0,0),(1,0,2),(3,1,0)⟩
/-- Checked rotation data `a547` for the moves case. -/
def a547 : Move := ⟨((-15,30,30),(30,30,-15),(-30,15,-30)),(3,3,3),(1,1,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a548` for the moves case. -/
def a548 : Move := ⟨((-40,5,-20),(20,20,-35),(-5,40,20)),(1,1,5),(5,2,4),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a549` for the moves case. -/
def a549 : Move := ⟨((-40,-19,-8),(20,-40,-5),(-5,-8,44)),(1,7,2),(5,2,4),(0,1,2),(1,0,2)⟩
/-- Checked rotation data `a550` for the moves case. -/
def a550 : Move := ⟨((-40,20,-5),(13,16,-40),(-16,-37,-20)),(1,4,8),(5,4,2),(1,2,0),(0,3,4)⟩
/-- Checked rotation data `a551` for the moves case. -/
def a551 : Move := ⟨((-29,28,20),(28,4,35),(20,35,-20)),(1,4,8),(7,1,2),(1,3,0),(1,3,0)⟩
/-- Checked rotation data `a552` for the moves case. -/
def a552 : Move := ⟨((-30,30,15),(30,33,-6),(15,-6,42)),(6,3,6),(1,2,1),(0,1,3),(0,3,4)⟩
/-- Checked rotation data `a553` for the moves case. -/
def a553 : Move := ⟨((-40,-5,20),(-5,-40,-20),(20,-20,35)),(1,8,4),(5,4,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a554` for the moves case. -/
def a554 : Move := ⟨((-15,6,42),(30,-30,15),(-30,-33,-6)),(3,6,6),(1,1,2),(0,1,2),(1,0,2)⟩
/-- Checked rotation data `a555` for the moves case. -/
def a555 : Move := ⟨((-40,-5,-20),(-5,-40,20),(-20,20,35)),(1,8,5),(5,4,7),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a556` for the moves case. -/
def a556 : Move := ⟨((-45,0,0),(0,-45,0),(0,0,45)),(0,0,0),(0,0,0),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a557` for the moves case. -/
def a557 : Move := ⟨((-36,0,27),(0,45,0),(-27,0,-36)),(0,0,0),(0,0,0),(1,0,3),(4,0,3)⟩
/-- Checked rotation data `a558` for the moves case. -/
def a558 : Move := ⟨((-30,15,-30),(30,-6,-33),(-15,-42,-6)),(6,6,6),(1,2,2),(0,1,3),(0,4,3)⟩
/-- Checked rotation data `a559` for the moves case. -/
def a559 : Move := ⟨((-40,5,20),(20,20,35),(5,-40,20)),(1,1,4),(5,2,5),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a560` for the moves case. -/
def a560 : Move := ⟨((-20,-35,-20),(40,-20,-5),(-5,-20,40)),(1,4,1),(7,4,4),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a561` for the moves case. -/
def a561 : Move := ⟨((-30,15,30),(15,-30,30),(-30,-30,-15)),(6,6,3),(1,1,1),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a562` for the moves case. -/
def a562 : Move := ⟨((-6,15,-42),(30,-30,-15),(-33,-30,-6)),(3,6,3),(1,1,1),(1,0,2),(4,0,2)⟩
/-- Checked rotation data `a563` for the moves case. -/
def a563 : Move := ⟨((-29,-28,-20),(20,-35,20),(28,-4,-35)),(1,5,1),(7,2,1),(1,2,0),(1,0,3)⟩
/-- Checked rotation data `a564` for the moves case. -/
def a564 : Move := ⟨((-13,16,-40),(-16,37,20),(-40,-20,5)),(1,5,1),(5,2,5),(1,3,0),(2,4,0)⟩
/-- Checked rotation data `a565` for the moves case. -/
def a565 : Move := ⟨((-20,-40,-5),(16,-13,40),(-37,16,20)),(1,2,7),(7,7,8),(1,2,0),(0,1,3)⟩
/-- Checked rotation data `a566` for the moves case. -/
def a566 : Move := ⟨((-35,20,-20),(28,29,-20),(4,-28,-35)),(1,2,7),(1,1,4),(1,3,0),(0,3,4)⟩
/-- Checked rotation data `a567` for the moves case. -/
def a567 : Move := ⟨((-33,6,-30),(30,15,-30),(-6,42,15)),(3,6,6),(1,1,1),(1,3,0),(2,0,4)⟩
/-- Checked rotation data `a568` for the moves case. -/
def a568 : Move := ⟨((-30,-6,-33),(30,15,-30),(15,-42,-6)),(6,3,3),(1,2,1),(0,1,3),(4,0,3)⟩
/-- Checked rotation data `a569` for the moves case. -/
def a569 : Move := ⟨((-20,5,-40),(37,20,-16),(16,-40,-13)),(1,2,2),(7,1,7),(1,0,2),(0,2,1)⟩
/-- Checked rotation data `a570` for the moves case. -/
def a570 : Move := ⟨((-29,-28,20),(20,-35,-20),(-28,4,-35)),(1,5,8),(7,2,8),(1,2,0),(1,0,2)⟩
/-- Checked rotation data `a571` for the moves case. -/
def a571 : Move := ⟨((-28,-35,4),(29,-20,28),(20,-20,-35)),(1,8,5),(8,2,2),(1,0,2),(2,4,0)⟩
/-- Checked rotation data `a572` for the moves case. -/
def a572 : Move := ⟨((-27,36,0),(0,0,-45),(-36,-27,0)),(0,0,0),(0,0,0),(1,2,0),(3,0,4)⟩
/-- Checked rotation data `a573` for the moves case. -/
def a573 : Move := ⟨((-45,0,0),(0,27,-36),(0,36,27)),(0,0,0),(0,0,0),(0,1,2),(0,2,1)⟩
/-- Checked rotation data `a574` for the moves case. -/
def a574 : Move := ⟨((-15,-42,-6),(30,-15,30),(30,-6,-33)),(3,3,3),(1,1,1),(0,1,3),(3,0,4)⟩
/-- Checked rotation data `a575` for the moves case. -/
def a575 : Move := ⟨((-33,30,-6),(-6,-15,-42),(-30,-30,15)),(3,3,3),(1,1,2),(1,0,2),(2,4,0)⟩
/-- Checked rotation data `a576` for the moves case. -/
def a576 : Move := ⟨((-35,-4,28),(20,28,29),(-20,35,-20)),(1,5,1),(1,2,7),(0,1,3),(1,3,0)⟩
/-- Checked rotation data `a577` for the moves case. -/
def a577 : Move := ⟨((5,-44,8),(20,-5,-40),(-40,-8,-19)),(1,2,7),(5,2,5),(0,1,3),(1,0,2)⟩
/-- Checked rotation data `a578` for the moves case. -/
def a578 : Move := ⟨((-40,-5,20),(5,40,20),(20,-20,35)),(1,8,4),(5,5,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a579` for the moves case. -/
def a579 : Move := ⟨((-30,15,-30),(6,42,15),(-33,-6,30)),(6,6,6),(1,1,2),(1,2,0),(0,1,2)⟩
/-- Checked rotation data `a580` for the moves case. -/
def a580 : Move := ⟨((-35,-20,-20),(-4,35,-28),(28,-20,-29)),(1,7,7),(1,5,1),(1,0,2),(0,1,3)⟩
/-- Checked rotation data `a581` for the moves case. -/
def a581 : Move := ⟨((-15,-30,30),(6,-33,-30),(-42,6,-15)),(3,6,3),(1,2,1),(1,2,0),(0,1,3)⟩
/-- Checked rotation data `a582` for the moves case. -/
def a582 : Move := ⟨((-20,-40,-5),(-20,5,40),(35,-20,20)),(1,2,7),(7,7,8),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a583` for the moves case. -/
def a583 : Move := ⟨((-36,-27,0),(27,-36,0),(0,0,-45)),(0,0,0),(0,0,0),(1,2,0),(4,2,0)⟩
/-- Checked rotation data `a584` for the moves case. -/
def a584 : Move := ⟨((-30,-30,-15),(33,-30,-6),(-6,-15,42)),(6,6,3),(1,1,2),(1,0,3),(0,3,4)⟩
/-- Checked rotation data `a585` for the moves case. -/
def a585 : Move := ⟨((-40,5,-20),(19,-8,-40),(-8,-44,5)),(1,1,5),(5,1,1),(1,3,0),(0,4,2)⟩
/-- Checked rotation data `a586` for the moves case. -/
def a586 : Move := ⟨((-5,-44,8),(20,5,40),(-40,8,19)),(1,7,2),(4,2,5),(0,1,3),(1,0,3)⟩
/-- Checked rotation data `a587` for the moves case. -/
def a587 : Move := ⟨((-40,-20,5),(-13,16,-40),(16,-37,-20)),(1,5,1),(5,5,7),(1,3,0),(0,2,1)⟩
/-- Checked rotation data `a588` for the moves case. -/
def a588 : Move := ⟨((-20,5,40),(-16,40,-13),(-37,-20,-16)),(1,2,7),(7,2,8),(1,0,3),(0,4,3)⟩
/-- Checked rotation data `a589` for the moves case. -/
def a589 : Move := ⟨((-20,-16,37),(5,40,20),(-40,13,-16)),(1,8,4),(7,5,5),(0,1,3),(4,0,3)⟩
/-- Checked rotation data `a590` for the moves case. -/
def a590 : Move := ⟨((-20,-40,5),(5,-8,-44),(-40,19,-8)),(1,2,2),(7,5,5),(0,1,3),(0,2,4)⟩
/-- Checked rotation data `a591` for the moves case. -/
def a591 : Move := ⟨((-35,20,20),(-4,28,-35),(-28,-29,-20)),(1,2,2),(1,5,8),(1,3,0),(0,1,2)⟩
/-- Checked rotation data `a592` for the moves case. -/
def a592 : Move := ⟨((-44,5,8),(8,40,19),(-5,20,-40)),(1,5,8),(1,8,4),(1,0,3),(1,3,0)⟩
/-- Checked rotation data `a593` for the moves case. -/
def a593 : Move := ⟨((5,-20,40),(20,37,16),(-40,16,13)),(1,5,8),(5,2,5),(0,1,3),(0,2,1)⟩
/-- Checked rotation data `a594` for the moves case. -/
def a594 : Move := ⟨((-35,-28,-4),(20,-20,-35),(-20,29,-28)),(1,8,5),(1,2,7),(0,1,3),(2,0,4)⟩
/-- Checked rotation data `a595` for the moves case. -/
def a595 : Move := ⟨((-44,8,5),(5,40,-20),(-8,-19,-40)),(1,8,5),(1,5,1),(1,3,0),(1,0,2)⟩
/-- Checked rotation data `a596` for the moves case. -/
def a596 : Move := ⟨((0,0,45),(36,-27,0),(-27,-36,0)),(0,0,0),(0,0,0),(1,3,0),(0,1,3)⟩
/-- Checked rotation data `a597` for the moves case. -/
def a597 : Move := ⟨((-16,-40,-13),(20,5,-40),(-37,20,-16)),(1,7,7),(2,2,8),(1,0,3),(4,0,3)⟩
/-- Checked rotation data `a598` for the moves case. -/
def a598 : Move := ⟨((-30,-15,-30),(-15,-30,30),(-30,30,15)),(6,3,6),(1,2,1),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a599` for the moves case. -/
def a599 : Move := ⟨((15,-6,42),(-30,30,15),(-30,-33,6)),(6,3,6),(1,1,1),(0,1,3),(4,0,2)⟩
/-- Checked rotation data `a600` for the moves case. -/
def a600 : Move := ⟨((-30,-15,30),(-30,30,-15),(15,30,30)),(6,3,3),(1,1,1),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a601` for the moves case. -/
def a601 : Move := ⟨((0,0,45),(36,-27,0),(27,36,0)),(0,0,0),(0,0,0),(1,3,0),(0,1,2)⟩
/-- Checked rotation data `a602` for the moves case. -/
def a602 : Move := ⟨((6,42,-15),(-33,-6,-30),(-30,15,30)),(6,6,3),(1,2,1),(1,2,0),(1,2,0)⟩
/-- Checked rotation data `a603` for the moves case. -/
def a603 : Move := ⟨((20,5,40),(-35,-20,20),(-20,40,5)),(1,7,2),(2,1,7),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a604` for the moves case. -/
def a604 : Move := ⟨((5,20,40),(-20,-35,20),(-40,20,-5)),(1,4,8),(5,7,5),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a605` for the moves case. -/
def a605 : Move := ⟨((-20,35,20),(-40,-20,-5),(-5,20,-40)),(1,5,8),(7,5,4),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a606` for the moves case. -/
def a606 : Move := ⟨((-20,20,35),(-40,-5,-20),(5,40,-20)),(1,8,5),(7,5,5),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a607` for the moves case. -/
def a607 : Move := ⟨((0,27,36),(0,36,-27),(45,0,0)),(0,0,0),(0,0,0),(0,1,3),(2,1,0)⟩
/-- Checked rotation data `a608` for the moves case. -/
def a608 : Move := ⟨((30,30,15),(30,-15,-30),(-15,30,-30)),(3,3,6),(1,1,1),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a609` for the moves case. -/
def a609 : Move := ⟨((-6,30,33),(15,-30,30),(42,15,-6)),(3,3,6),(1,2,2),(1,0,2),(4,0,2)⟩
/-- Checked rotation data `a610` for the moves case. -/
def a610 : Move := ⟨((16,13,-40),(-37,-16,-20),(-20,40,5)),(1,7,2),(7,8,7),(1,3,0),(1,3,0)⟩
/-- Checked rotation data `a611` for the moves case. -/
def a611 : Move := ⟨((40,16,-13),(20,-37,16),(5,20,40)),(1,4,8),(4,2,5),(0,1,2),(1,3,0)⟩
/-- Checked rotation data `a612` for the moves case. -/
def a612 : Move := ⟨((-15,42,-6),(-30,-15,-30),(30,6,-33)),(3,6,3),(1,2,1),(0,1,2),(2,0,1)⟩
/-- Checked rotation data `a613` for the moves case. -/
def a613 : Move := ⟨((29,28,20),(20,-35,20),(28,-4,-35)),(1,5,1),(2,2,1),(1,2,0),(4,0,3)⟩
/-- Checked rotation data `a614` for the moves case. -/
def a614 : Move := ⟨((5,40,20),(-40,-5,20),(-20,20,-35)),(1,8,4),(5,5,7),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a615` for the moves case. -/
def a615 : Move := ⟨((-20,40,5),(-35,-20,20),(20,5,40)),(1,7,2),(7,1,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a616` for the moves case. -/
def a616 : Move := ⟨((20,35,-20),(40,-20,5),(-5,-20,-40)),(1,4,8),(2,4,4),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a617` for the moves case. -/
def a617 : Move := ⟨((20,35,20),(35,-4,-28),(-20,28,-29)),(1,4,1),(2,8,7),(0,1,2),(0,1,3)⟩
/-- Checked rotation data `a618` for the moves case. -/
def a618 : Move := ⟨((-40,20,5),(-19,-40,8),(8,5,44)),(1,4,1),(5,8,8),(1,0,3),(0,1,3)⟩
/-- Checked rotation data `a619` for the moves case. -/
def a619 : Move := ⟨((-20,-5,40),(-35,-20,-20),(-20,40,-5)),(1,7,7),(7,1,7),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a620` for the moves case. -/
def a620 : Move := ⟨((-20,5,40),(-20,-40,-5),(-35,20,-20)),(1,2,7),(7,7,1),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a621` for the moves case. -/
def a621 : Move := ⟨((-16,37,-20),(13,-16,-40),(40,20,5)),(1,5,8),(2,4,4),(1,3,0),(4,3,0)⟩
/-- Checked rotation data `a622` for the moves case. -/
def a622 : Move := ⟨((20,37,16),(5,-20,40),(-40,16,13)),(1,5,8),(2,5,5),(0,1,3),(2,0,1)⟩
/-- Checked rotation data `a623` for the moves case. -/
def a623 : Move := ⟨((20,16,37),(-5,-40,20),(-40,13,16)),(1,8,5),(2,4,5),(0,1,2),(1,0,3)⟩
/-- Checked rotation data `a624` for the moves case. -/
def a624 : Move := ⟨((-5,8,44),(-20,-40,5),(40,-19,8)),(1,2,2),(4,7,4),(0,1,3),(3,0,1)⟩
/-- Checked rotation data `a625` for the moves case. -/
def a625 : Move := ⟨((-5,-20,40),(40,16,13),(-20,37,16)),(1,4,1),(4,4,7),(0,1,3),(0,1,2)⟩
/-- Checked rotation data `a626` for the moves case. -/
def a626 : Move := ⟨((20,20,35),(-40,5,20),(-5,40,-20)),(1,1,4),(2,5,4),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a627` for the moves case. -/
def a627 : Move := ⟨((-30,33,6),(-15,-6,-42),(30,30,-15)),(6,6,6),(1,2,2),(0,1,2),(3,4,0)⟩
/-- Checked rotation data `a628` for the moves case. -/
def a628 : Move := ⟨((-29,28,-20),(-20,-35,-20),(28,4,-35)),(1,4,1),(7,7,1),(1,3,0),(1,0,3)⟩
/-- Checked rotation data `a629` for the moves case. -/
def a629 : Move := ⟨((19,40,-8),(8,5,44),(-40,20,5)),(1,4,1),(1,8,5),(1,0,3),(4,3,0)⟩
/-- Checked rotation data `a630` for the moves case. -/
def a630 : Move := ⟨((-42,15,-6),(-6,-30,-33),(15,30,-30)),(3,6,3),(1,1,2),(1,0,3),(3,4,0)⟩
/-- Checked rotation data `a631` for the moves case. -/
def a631 : Move := ⟨((-13,16,-40),(-40,-20,5),(-16,37,20)),(1,5,1),(5,5,2),(1,3,0),(2,0,4)⟩
/-- Checked rotation data `a632` for the moves case. -/
def a632 : Move := ⟨((15,-30,-30),(30,30,-15),(-30,15,-30)),(6,6,6),(1,2,1),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a633` for the moves case. -/
def a633 : Move := ⟨((6,-42,15),(30,15,30),(33,-6,-30)),(6,3,6),(1,2,1),(1,3,0),(1,0,3)⟩
/-- Checked rotation data `a634` for the moves case. -/
def a634 : Move := ⟨((-6,-30,-33),(-42,15,-6),(-15,-30,30)),(3,6,3),(1,1,1),(1,0,3),(4,3,0)⟩
/-- Checked rotation data `a635` for the moves case. -/
def a635 : Move := ⟨((-5,-40,20),(-40,-5,-20),(20,-20,-35)),(1,8,5),(4,5,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a636` for the moves case. -/
def a636 : Move := ⟨((-6,-33,-30),(-15,30,-30),(42,6,-15)),(3,3,6),(1,1,2),(1,3,0),(4,0,2)⟩
/-- Checked rotation data `a637` for the moves case. -/
def a637 : Move := ⟨((-35,-20,20),(20,5,40),(20,-40,-5)),(1,7,2),(1,2,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a638` for the moves case. -/
def a638 : Move := ⟨((-20,-35,20),(5,20,40),(40,-20,5)),(1,4,8),(7,5,4),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a639` for the moves case. -/
def a639 : Move := ⟨((30,-30,-15),(15,30,-30),(-30,-15,-30)),(3,6,3),(1,2,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a640` for the moves case. -/
def a640 : Move := ⟨((5,-44,-8),(40,8,-19),(20,-5,40)),(1,2,2),(5,4,2),(0,1,2),(1,3,0)⟩
/-- Checked rotation data `a641` for the moves case. -/
def a641 : Move := ⟨((-40,-20,-5),(-20,35,20),(5,-20,40)),(1,5,8),(5,7,5),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a642` for the moves case. -/
def a642 : Move := ⟨((-40,-5,-20),(-20,20,35),(-5,-40,20)),(1,8,5),(5,7,4),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a643` for the moves case. -/
def a643 : Move := ⟨((15,-30,30),(-6,30,33),(-42,-15,6)),(6,6,3),(1,2,2),(1,0,2),(0,4,3)⟩
/-- Checked rotation data `a644` for the moves case. -/
def a644 : Move := ⟨((0,-36,-27),(45,0,0),(0,-27,36)),(0,0,0),(0,0,0),(0,1,2),(4,0,3)⟩
/-- Checked rotation data `a645` for the moves case. -/
def a645 : Move := ⟨((-15,-30,30),(-30,-15,-30),(30,-30,-15)),(3,6,3),(1,2,1),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a646` for the moves case. -/
def a646 : Move := ⟨((-33,-6,-30),(6,42,-15),(30,-15,-30)),(3,3,6),(1,2,1),(1,2,0),(2,1,0)⟩
/-- Checked rotation data `a647` for the moves case. -/
def a647 : Move := ⟨((-13,-40,16),(16,-20,-37),(-40,5,-20)),(1,1,5),(5,7,5),(1,0,3),(2,1,0)⟩
/-- Checked rotation data `a648` for the moves case. -/
def a648 : Move := ⟨((-6,-33,30),(42,6,15),(-15,30,30)),(3,3,3),(1,2,1),(1,3,0),(4,2,0)⟩
/-- Checked rotation data `a649` for the moves case. -/
def a649 : Move := ⟨((-35,-20,20),(-20,40,5),(-20,-5,-40)),(1,7,2),(1,7,7),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a650` for the moves case. -/
def a650 : Move := ⟨((-16,-37,-20),(-40,20,-5),(-13,-16,40)),(1,4,8),(2,5,5),(1,2,0),(4,0,2)⟩
/-- Checked rotation data `a651` for the moves case. -/
def a651 : Move := ⟨((20,-35,20),(29,28,20),(-28,4,35)),(1,5,1),(2,2,8),(1,2,0),(0,4,2)⟩
/-- Checked rotation data `a652` for the moves case. -/
def a652 : Move := ⟨((15,-42,-6),(-30,-6,-33),(-30,-15,30)),(6,3,3),(1,1,1),(0,1,3),(3,4,0)⟩
/-- Checked rotation data `a653` for the moves case. -/
def a653 : Move := ⟨((-6,-30,33),(15,30,30),(-42,15,6)),(3,6,6),(1,2,1),(1,0,2),(4,0,3)⟩
/-- Checked rotation data `a654` for the moves case. -/
def a654 : Move := ⟨((0,-45,0),(-36,0,-27),(-27,0,36)),(0,0,0),(0,0,0),(1,0,2),(0,4,3)⟩
/-- Checked rotation data `a655` for the moves case. -/
def a655 : Move := ⟨((15,-30,-30),(42,15,6),(6,-30,33)),(6,6,6),(1,1,1),(1,0,3),(0,2,1)⟩
/-- Checked rotation data `a656` for the moves case. -/
def a656 : Move := ⟨((35,-20,20),(20,40,5),(-20,5,40)),(1,2,7),(8,2,7),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a657` for the moves case. -/
def a657 : Move := ⟨((-30,-15,30),(-15,-30,-30),(30,-30,15)),(6,3,3),(1,2,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a658` for the moves case. -/
def a658 : Move := ⟨((5,8,44),(-40,-19,8),(20,-40,5)),(1,7,7),(5,5,2),(0,1,3),(3,1,0)⟩
/-- Checked rotation data `a659` for the moves case. -/
def a659 : Move := ⟨((-35,-20,-20),(-20,-5,40),(20,-40,5)),(1,7,7),(1,7,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a660` for the moves case. -/
def a660 : Move := ⟨((30,-33,6),(-15,-6,42),(-30,-30,-15)),(3,3,6),(1,1,2),(0,1,3),(2,4,0)⟩
/-- Checked rotation data `a661` for the moves case. -/
def a661 : Move := ⟨((6,-15,42),(33,30,6),(30,-30,-15)),(6,3,6),(1,1,2),(1,0,2),(1,3,0)⟩
/-- Checked rotation data `a662` for the moves case. -/
def a662 : Move := ⟨((5,-40,-20),(8,-19,40),(-44,-8,5)),(1,1,5),(5,8,1),(1,2,0),(0,3,1)⟩
/-- Checked rotation data `a663` for the moves case. -/
def a663 : Move := ⟨((30,-15,30),(-33,-6,30),(-6,-42,-15)),(3,3,3),(1,1,1),(1,2,0),(0,2,4)⟩
/-- Checked rotation data `a664` for the moves case. -/
def a664 : Move := ⟨((-4,-35,-28),(28,20,-29),(35,-20,20)),(1,2,7),(5,1,8),(1,0,2),(1,3,0)⟩
/-- Checked rotation data `a665` for the moves case. -/
def a665 : Move := ⟨((-37,16,20),(20,40,5),(16,-13,40)),(1,2,7),(8,2,7),(1,2,0),(3,0,1)⟩
/-- Checked rotation data `a666` for the moves case. -/
def a666 : Move := ⟨((-42,6,-15),(15,30,-30),(6,-33,-30)),(3,6,3),(1,2,2),(1,2,0),(3,0,1)⟩
/-- Checked rotation data `a667` for the moves case. -/
def a667 : Move := ⟨((13,40,16),(40,-5,-20),(16,-20,37)),(1,1,4),(4,4,7),(1,0,2),(3,0,1)⟩
/-- Checked rotation data `a668` for the moves case. -/
def a668 : Move := ⟨((-20,16,37),(-40,-13,-16),(5,-40,20)),(1,1,4),(7,5,5),(0,1,2),(1,2,0)⟩
/-- Checked rotation data `a669` for the moves case. -/
def a669 : Move := ⟨((-15,-6,42),(30,-33,6),(30,30,15)),(3,3,6),(1,1,1),(0,1,3),(4,2,0)⟩
/-- Checked rotation data `a670` for the moves case. -/
def a670 : Move := ⟨((30,-6,33),(30,-15,-30),(-15,-42,6)),(3,3,6),(1,1,1),(0,1,2),(4,0,3)⟩
/-- Checked rotation data `a671` for the moves case. -/
def a671 : Move := ⟨((40,-5,20),(20,20,-35),(-5,40,20)),(1,1,5),(4,2,4),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a672` for the moves case. -/
def a672 : Move := ⟨((-4,35,28),(-28,20,-29),(35,20,-20)),(1,7,2),(5,8,8),(1,0,3),(1,2,0)⟩
/-- Checked rotation data `a673` for the moves case. -/
def a673 : Move := ⟨((19,40,8),(40,-20,5),(-8,-5,44)),(1,4,8),(1,4,1),(1,0,2),(4,0,2)⟩
/-- Checked rotation data `a674` for the moves case. -/
def a674 : Move := ⟨((16,-13,40),(-20,-40,-5),(37,-16,-20)),(1,2,7),(7,7,1),(1,2,0),(1,0,2)⟩
/-- Checked rotation data `a675` for the moves case. -/
def a675 : Move := ⟨((20,-20,35),(29,-20,-28),(28,35,4)),(1,8,4),(2,2,1),(1,0,3),(0,4,3)⟩
/-- Checked rotation data `a676` for the moves case. -/
def a676 : Move := ⟨((-30,33,6),(-30,-30,15),(15,6,42)),(6,6,6),(1,1,1),(0,1,2),(3,0,1)⟩
/-- Checked rotation data `a677` for the moves case. -/
def a677 : Move := ⟨((30,-15,30),(-15,-42,-6),(-30,6,33)),(3,3,3),(1,1,2),(0,1,3),(0,3,1)⟩
/-- Checked rotation data `a678` for the moves case. -/
def a678 : Move := ⟨((6,42,15),(-30,15,-30),(33,6,-30)),(6,6,6),(1,1,1),(1,2,0),(1,0,3)⟩
/-- Checked rotation data `a679` for the moves case. -/
def a679 : Move := ⟨((20,20,35),(-5,40,-20),(-40,5,20)),(1,1,4),(2,4,5),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a680` for the moves case. -/
def a680 : Move := ⟨((35,20,20),(-20,40,-5),(-20,-5,40)),(1,7,7),(8,7,7),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a681` for the moves case. -/
def a681 : Move := ⟨((6,30,33),(-42,15,-6),(-15,-30,30)),(6,3,6),(1,2,2),(1,0,3),(1,3,0)⟩
/-- Checked rotation data `a682` for the moves case. -/
def a682 : Move := ⟨((-20,29,28),(-20,20,-35),(-35,-28,4)),(1,8,4),(7,7,1),(0,1,2),(4,0,2)⟩
/-- Checked rotation data `a683` for the moves case. -/
def a683 : Move := ⟨((-8,44,-5),(40,5,-20),(19,8,40)),(1,8,4),(1,4,1),(1,2,0),(2,0,4)⟩
/-- Checked rotation data `a684` for the moves case. -/
def a684 : Move := ⟨((40,-20,5),(20,35,-20),(5,20,40)),(1,4,8),(4,2,5),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a685` for the moves case. -/
def a685 : Move := ⟨((-42,-6,15),(-15,30,-30),(6,33,30)),(3,3,6),(1,1,2),(1,3,0),(3,0,1)⟩
/-- Checked rotation data `a686` for the moves case. -/
def a686 : Move := ⟨((20,-28,29),(20,35,20),(35,-4,-28)),(1,4,1),(2,2,8),(0,1,2),(2,0,1)⟩
/-- Checked rotation data `a687` for the moves case. -/
def a687 : Move := ⟨((-6,-33,30),(42,6,15),(15,-30,-30)),(3,3,3),(1,2,2),(1,3,0),(4,2,0)⟩
/-- Checked rotation data `a688` for the moves case. -/
def a688 : Move := ⟨((-15,30,30),(42,15,6),(6,-30,33)),(3,3,3),(1,2,2),(1,0,3),(0,2,1)⟩
/-- Checked rotation data `a689` for the moves case. -/
def a689 : Move := ⟨((-40,5,20),(-19,8,-40),(-8,-44,-5)),(1,1,4),(5,8,1),(1,3,0),(0,1,2)⟩
/-- Checked rotation data `a690` for the moves case. -/
def a690 : Move := ⟨((16,13,40),(20,-40,5),(-37,-16,20)),(1,7,7),(7,2,8),(1,3,0),(1,0,3)⟩
/-- Checked rotation data `a691` for the moves case. -/
def a691 : Move := ⟨((5,20,40),(-20,37,-16),(-40,-16,13)),(1,4,8),(5,7,5),(0,1,2),(0,2,4)⟩
/-- Checked rotation data `a692` for the moves case. -/
def a692 : Move := ⟨((8,-40,19),(-5,-20,-40),(-44,-5,8)),(1,4,8),(8,4,1),(1,0,3),(3,0,1)⟩
/-- Checked rotation data `a693` for the moves case. -/
def a693 : Move := ⟨((-6,15,42),(33,30,-6),(30,-30,15)),(3,6,6),(1,2,1),(1,0,3),(4,3,0)⟩
/-- Checked rotation data `a694` for the moves case. -/
def a694 : Move := ⟨((6,-33,30),(42,-6,-15),(15,30,30)),(6,3,3),(1,1,1),(1,2,0),(1,2,0)⟩
/-- Checked rotation data `a695` for the moves case. -/
def a695 : Move := ⟨((20,-5,40),(35,-20,-20),(-20,-40,5)),(1,2,2),(2,8,7),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a696` for the moves case. -/
def a696 : Move := ⟨((-30,15,30),(15,42,-6),(-30,6,-33)),(6,6,3),(1,1,1),(0,1,2),(0,2,1)⟩
/-- Checked rotation data `a697` for the moves case. -/
def a697 : Move := ⟨((-5,40,20),(44,8,-5),(8,-19,40)),(1,1,5),(4,8,8),(1,2,0),(0,4,3)⟩
/-- Checked rotation data `a698` for the moves case. -/
def a698 : Move := ⟨((4,28,35),(35,20,-20),(28,-29,20)),(1,7,2),(4,8,1),(1,2,0),(4,0,3)⟩
/-- Checked rotation data `a699` for the moves case. -/
def a699 : Move := ⟨((8,-19,40),(5,-40,-20),(44,8,-5)),(1,1,5),(8,5,8),(1,2,0),(3,0,4)⟩
/-- Checked rotation data `a700` for the moves case. -/
def a700 : Move := ⟨((-6,-15,-42),(-33,30,-6),(30,30,-15)),(3,3,3),(1,1,1),(1,0,2),(4,2,0)⟩
/-- Checked rotation data `a701` for the moves case. -/
def a701 : Move := ⟨((-5,40,-20),(20,20,35),(40,-5,-20)),(1,1,4),(4,2,4),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a702` for the moves case. -/
def a702 : Move := ⟨((16,37,-20),(-40,20,5),(-13,-16,-40)),(1,4,1),(7,5,5),(1,2,0),(1,0,2)⟩
/-- Checked rotation data `a703` for the moves case. -/
def a703 : Move := ⟨((4,28,-35),(-28,29,20),(-35,-20,-20)),(1,7,7),(4,8,1),(1,2,0),(4,2,0)⟩
/-- Checked rotation data `a704` for the moves case. -/
def a704 : Move := ⟨((30,-15,-30),(30,-6,33),(15,42,-6)),(3,3,6),(1,1,2),(0,1,2),(0,4,2)⟩
/-- Checked rotation data `a705` for the moves case. -/
def a705 : Move := ⟨((-15,30,-30),(-42,-6,15),(-6,-33,-30)),(3,3,6),(1,1,1),(1,3,0),(0,3,4)⟩
/-- Checked rotation data `a706` for the moves case. -/
def a706 : Move := ⟨((16,-20,-37),(-13,-40,16),(-40,5,-20)),(1,1,5),(7,5,5),(1,0,3),(1,2,0)⟩
/-- Checked rotation data `a707` for the moves case. -/
def a707 : Move := ⟨((44,8,-5),(-5,40,20),(-8,19,-40)),(1,1,5),(8,4,1),(1,2,0),(4,0,2)⟩
/-- Checked rotation data `a708` for the moves case. -/
def a708 : Move := ⟨((-5,-20,-40),(8,-40,19),(44,5,-8)),(1,4,8),(4,8,8),(1,0,3),(0,3,4)⟩
/-- Checked rotation data `a709` for the moves case. -/
def a709 : Move := ⟨((-8,5,-44),(-40,-20,5),(19,-40,-8)),(1,5,1),(1,5,1),(1,0,3),(2,0,4)⟩
/-- Checked rotation data `a710` for the moves case. -/
def a710 : Move := ⟨((-20,20,-35),(-20,29,28),(35,28,-4)),(1,8,4),(7,7,8),(0,1,2),(0,4,3)⟩
/-- Checked rotation data `a711` for the moves case. -/
def a711 : Move := ⟨((-33,6,-30),(-6,42,15),(30,15,-30)),(3,6,6),(1,1,1),(1,3,0),(2,4,0)⟩
/-- Checked rotation data `a712` for the moves case. -/
def a712 : Move := ⟨((15,-6,-42),(30,-30,15),(-30,-33,-6)),(6,3,3),(1,2,1),(0,1,2),(4,0,2)⟩
/-- Checked rotation data `a713` for the moves case. -/
def a713 : Move := ⟨((6,30,-33),(15,30,30),(-42,15,6)),(6,3,3),(1,1,2),(1,0,2),(1,0,3)⟩
/-- Checked rotation data `a714` for the moves case. -/
def a714 : Move := ⟨((-36,0,-27),(0,-45,0),(27,0,-36)),(0,0,0),(0,0,0),(1,0,2),(4,0,2)⟩
/-- Checked rotation data `a715` for the moves case. -/
def a715 : Move := ⟨((20,20,-35),(40,-5,20),(5,-40,-20)),(1,1,5),(2,4,5),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a716` for the moves case. -/
def a716 : Move := ⟨((35,20,-20),(4,28,35),(-28,29,-20)),(1,7,2),(8,4,8),(1,2,0),(0,4,2)⟩
/-- Checked rotation data `a717` for the moves case. -/
def a717 : Move := ⟨((-20,35,-20),(40,20,-5),(5,-20,-40)),(1,5,1),(7,4,5),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a718` for the moves case. -/
def a718 : Move := ⟨((-19,-8,-40),(-8,44,-5),(40,5,-20)),(1,8,4),(8,1,4),(1,2,0),(1,2,0)⟩
/-- Checked rotation data `a719` for the moves case. -/
def a719 : Move := ⟨((5,20,-40),(40,-20,-5),(20,35,20)),(1,4,1),(5,4,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a720` for the moves case. -/
def a720 : Move := ⟨((-20,40,-5),(35,20,20),(20,5,-40)),(1,7,7),(7,8,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a721` for the moves case. -/
def a721 : Move := ⟨((-28,20,-29),(-4,35,28),(-35,-20,20)),(1,7,2),(8,5,1),(1,0,3),(2,1,0)⟩
/-- Checked rotation data `a722` for the moves case. -/
def a722 : Move := ⟨((-15,-30,-30),(-30,-15,30),(-30,30,-15)),(3,6,6),(1,2,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a723` for the moves case. -/
def a723 : Move := ⟨((45,0,0),(0,-45,0),(0,0,-45)),(0,0,0),(0,0,0),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a724` for the moves case. -/
def a724 : Move := ⟨((27,0,-36),(-36,0,-27),(0,45,0)),(0,0,0),(0,0,0),(1,0,2),(2,4,0)⟩
/-- Checked rotation data `a725` for the moves case. -/
def a725 : Move := ⟨((42,15,6),(-15,30,30),(-6,30,-33)),(6,6,6),(1,2,2),(1,0,3),(2,0,4)⟩
/-- Checked rotation data `a726` for the moves case. -/
def a726 : Move := ⟨((42,6,15),(-15,30,30),(-6,-33,30)),(6,6,6),(1,2,2),(1,3,0),(2,0,4)⟩
/-- Checked rotation data `a727` for the moves case. -/
def a727 : Move := ⟨((35,-28,-4),(-20,-29,28),(20,20,35)),(1,1,4),(8,7,2),(0,1,3),(2,1,0)⟩
/-- Checked rotation data `a728` for the moves case. -/
def a728 : Move := ⟨((20,-16,-37),(-5,40,-20),(40,13,16)),(1,1,4),(2,4,4),(0,1,2),(4,0,3)⟩
/-- Checked rotation data `a729` for the moves case. -/
def a729 : Move := ⟨((35,-4,-28),(-20,28,-29),(20,35,20)),(1,4,1),(8,7,2),(0,1,2),(1,3,0)⟩
/-- Checked rotation data `a730` for the moves case. -/
def a730 : Move := ⟨((20,-37,-16),(-5,-20,40),(40,16,13)),(1,4,1),(2,4,4),(0,1,3),(3,0,1)⟩
/-- Checked rotation data `a731` for the moves case. -/
def a731 : Move := ⟨((-5,-20,-40),(-20,37,-16),(40,16,-13)),(1,4,8),(4,7,4),(0,1,2),(0,2,1)⟩
/-- Checked rotation data `a732` for the moves case. -/
def a732 : Move := ⟨((33,-6,-30),(-30,-15,-30),(-6,42,-15)),(6,3,6),(1,1,2),(1,3,0),(3,0,4)⟩
/-- Checked rotation data `a733` for the moves case. -/
def a733 : Move := ⟨((20,-35,20),(-40,-20,5),(5,-20,-40)),(1,5,1),(2,5,5),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a734` for the moves case. -/
def a734 : Move := ⟨((-5,-40,-20),(-20,-16,37),(40,-13,16)),(1,8,4),(4,7,4),(0,1,3),(0,4,2)⟩
/-- Checked rotation data `a735` for the moves case. -/
def a735 : Move := ⟨((30,-30,15),(-33,-30,6),(6,-15,-42)),(3,6,6),(1,1,2),(1,0,3),(0,2,1)⟩
/-- Checked rotation data `a736` for the moves case. -/
def a736 : Move := ⟨((30,15,-30),(-33,6,-30),(6,-42,-15)),(3,6,6),(1,1,2),(1,3,0),(0,2,1)⟩
/-- Checked rotation data `a737` for the moves case. -/
def a737 : Move := ⟨((30,15,-30),(-15,42,6),(30,6,33)),(3,6,6),(1,1,1),(0,1,3),(0,2,1)⟩
/-- Checked rotation data `a738` for the moves case. -/
def a738 : Move := ⟨((27,36,0),(0,0,45),(36,-27,0)),(0,0,0),(0,0,0),(1,3,0),(2,0,1)⟩
/-- Checked rotation data `a739` for the moves case. -/
def a739 : Move := ⟨((20,-40,-5),(5,8,-44),(40,19,8)),(1,7,2),(2,5,4),(0,1,2),(0,3,4)⟩
/-- Checked rotation data `a740` for the moves case. -/
def a740 : Move := ⟨((30,15,30),(-30,-6,33),(15,-42,6)),(3,6,3),(1,2,2),(0,1,2),(0,4,3)⟩
/-- Checked rotation data `a741` for the moves case. -/
def a741 : Move := ⟨((20,-5,-40),(5,-44,8),(40,8,19)),(1,2,7),(2,5,4),(0,1,3),(0,1,3)⟩
/-- Checked rotation data `a742` for the moves case. -/
def a742 : Move := ⟨((36,0,-27),(0,45,0),(27,0,36)),(0,0,0),(0,0,0),(1,0,3),(1,0,2)⟩
/-- Checked rotation data `a743` for the moves case. -/
def a743 : Move := ⟨((-15,-6,-42),(30,30,-15),(30,-33,-6)),(3,3,3),(1,1,1),(0,1,2),(4,0,2)⟩
/-- Checked rotation data `a744` for the moves case. -/
def a744 : Move := ⟨((20,35,-20),(35,-4,28),(20,-28,-29)),(1,4,8),(2,8,2),(0,1,3),(0,1,2)⟩
/-- Checked rotation data `a745` for the moves case. -/
def a745 : Move := ⟨((20,-20,35),(35,28,-4),(20,-29,-28)),(1,8,4),(2,8,2),(0,1,2),(0,3,1)⟩
/-- Checked rotation data `a746` for the moves case. -/
def a746 : Move := ⟨((15,-6,-42),(-30,-33,-6),(-30,30,-15)),(6,3,3),(1,1,1),(0,1,2),(4,2,0)⟩
/-- Checked rotation data `a747` for the moves case. -/
def a747 : Move := ⟨((0,-36,27),(-45,0,0),(0,-27,-36)),(0,0,0),(0,0,0),(0,1,3),(4,0,3)⟩
/-- Checked rotation data `a748` for the moves case. -/
def a748 : Move := ⟨((40,-5,-20),(5,-40,20),(-20,-20,-35)),(1,1,4),(4,5,7),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a749` for the moves case. -/
def a749 : Move := ⟨((40,-5,20),(5,-40,-20),(20,20,-35)),(1,1,5),(4,5,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a750` for the moves case. -/
def a750 : Move := ⟨((15,30,-30),(-30,30,15),(30,15,30)),(6,3,6),(1,1,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a751` for the moves case. -/
def a751 : Move := ⟨((29,28,-20),(-28,4,-35),(-20,35,20)),(1,5,8),(2,8,7),(1,2,0),(4,2,0)⟩
/-- Checked rotation data `a752` for the moves case. -/
def a752 : Move := ⟨((40,5,20),(-19,-8,40),(8,-44,-5)),(1,8,5),(4,8,8),(1,2,0),(0,1,3)⟩
/-- Checked rotation data `a753` for the moves case. -/
def a753 : Move := ⟨((6,15,42),(-30,-30,15),(33,-30,6)),(6,6,6),(1,1,1),(1,0,2),(1,0,3)⟩
/-- Checked rotation data `a754` for the moves case. -/
def a754 : Move := ⟨((40,-20,-5),(5,20,-40),(-20,-35,-20)),(1,4,1),(4,5,7),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a755` for the moves case. -/
def a755 : Move := ⟨((20,-40,5),(-16,-13,-40),(37,16,-20)),(1,7,7),(2,2,1),(1,3,0),(0,4,2)⟩
/-- Checked rotation data `a756` for the moves case. -/
def a756 : Move := ⟨((33,-6,30),(-6,42,15),(-30,-15,30)),(6,3,3),(1,2,1),(1,3,0),(3,4,0)⟩
/-- Checked rotation data `a757` for the moves case. -/
def a757 : Move := ⟨((35,-20,-20),(20,40,-5),(20,-5,40)),(1,2,2),(8,2,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a758` for the moves case. -/
def a758 : Move := ⟨((0,0,45),(27,36,0),(-36,27,0)),(0,0,0),(0,0,0),(1,3,0),(0,2,4)⟩
/-- Checked rotation data `a759` for the moves case. -/
def a759 : Move := ⟨((-30,15,-30),(-6,-42,-15),(-33,-6,30)),(6,6,6),(1,2,2),(1,2,0),(0,4,2)⟩
/-- Checked rotation data `a760` for the moves case. -/
def a760 : Move := ⟨((-30,-30,15),(-6,-15,-42),(-33,30,-6)),(6,6,6),(1,2,2),(1,0,2),(0,4,2)⟩
/-- Checked rotation data `a761` for the moves case. -/
def a761 : Move := ⟨((-40,-13,-16),(-5,40,-20),(-20,16,37)),(1,1,4),(5,4,7),(0,1,2),(2,0,1)⟩
/-- Checked rotation data `a762` for the moves case. -/
def a762 : Move := ⟨((-40,-16,-13),(-5,-20,40),(-20,37,16)),(1,4,1),(5,4,7),(0,1,3),(4,0,2)⟩
/-- Checked rotation data `a763` for the moves case. -/
def a763 : Move := ⟨((-30,15,30),(30,-6,33),(15,42,-6)),(6,6,3),(1,2,1),(0,1,2),(0,4,2)⟩
/-- Checked rotation data `a764` for the moves case. -/
def a764 : Move := ⟨((-42,-15,6),(6,-30,-33),(-15,30,-30)),(3,3,6),(1,2,1),(1,0,2),(3,1,0)⟩
/-- Checked rotation data `a765` for the moves case. -/
def a765 : Move := ⟨((-42,6,-15),(6,-33,-30),(-15,-30,30)),(3,6,3),(1,2,1),(1,2,0),(3,1,0)⟩
/-- Checked rotation data `a766` for the moves case. -/
def a766 : Move := ⟨((-40,-20,5),(20,-35,20),(-5,20,40)),(1,5,1),(5,2,4),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a767` for the moves case. -/
def a767 : Move := ⟨((-15,42,6),(30,15,-30),(-30,-6,-33)),(3,6,6),(1,1,2),(0,1,3),(2,0,4)⟩
/-- Checked rotation data `a768` for the moves case. -/
def a768 : Move := ⟨((-16,13,40),(37,-16,20),(20,40,-5)),(1,2,2),(2,1,2),(1,2,0),(4,2,0)⟩
/-- Checked rotation data `a769` for the moves case. -/
def a769 : Move := ⟨((-16,40,13),(37,20,-16),(20,-5,40)),(1,2,2),(2,1,2),(1,0,2),(4,2,0)⟩
/-- Checked rotation data `a770` for the moves case. -/
def a770 : Move := ⟨((-19,40,-8),(40,20,5),(-8,5,44)),(1,5,8),(8,4,1),(1,0,2),(1,0,2)⟩
/-- Checked rotation data `a771` for the moves case. -/
def a771 : Move := ⟨((-19,-8,40),(40,5,20),(-8,44,5)),(1,8,5),(8,4,1),(1,2,0),(1,0,2)⟩
/-- Checked rotation data `a772` for the moves case. -/
def a772 : Move := ⟨((-45,0,0),(0,-36,27),(0,27,36)),(0,0,0),(0,0,0),(0,1,3),(0,4,2)⟩
/-- Checked rotation data `a773` for the moves case. -/
def a773 : Move := ⟨((-30,30,15),(15,30,-30),(-30,-15,-30)),(6,3,6),(1,1,1),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a774` for the moves case. -/
def a774 : Move := ⟨((-36,0,-27),(27,0,-36),(0,-45,0)),(0,0,0),(0,0,0),(1,0,2),(4,2,0)⟩
/-- Checked rotation data `a775` for the moves case. -/
def a775 : Move := ⟨((-40,20,5),(20,35,20),(5,20,-40)),(1,4,1),(5,2,5),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a776` for the moves case. -/
def a776 : Move := ⟨((-16,-13,-40),(20,-40,5),(-37,-16,20)),(1,7,7),(2,2,8),(1,3,0),(4,0,3)⟩
/-- Checked rotation data `a777` for the moves case. -/
def a777 : Move := ⟨((-29,20,-28),(20,-20,-35),(-28,-35,4)),(1,8,5),(7,2,8),(1,0,2),(1,0,2)⟩
/-- Checked rotation data `a778` for the moves case. -/
def a778 : Move := ⟨((0,-45,0),(45,0,0),(0,0,45)),(0,0,0),(0,0,0),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a779` for the moves case. -/
def a779 : Move := ⟨((-20,-20,-35),(-29,-20,28),(-28,35,-4)),(1,1,4),(7,7,8),(1,0,3),(0,1,2)⟩
/-- Checked rotation data `a780` for the moves case. -/
def a780 : Move := ⟨((-5,40,-20),(20,-16,-37),(-40,-13,-16)),(1,1,4),(4,2,5),(0,1,2),(0,4,2)⟩
/-- Checked rotation data `a781` for the moves case. -/
def a781 : Move := ⟨((-28,29,20),(35,20,20),(4,28,-35)),(1,7,7),(8,8,4),(1,2,0),(2,0,4)⟩
/-- Checked rotation data `a782` for the moves case. -/
def a782 : Move := ⟨((-13,16,-40),(16,-37,-20),(-40,-20,5)),(1,5,1),(5,7,5),(1,3,0),(2,1,0)⟩
/-- Checked rotation data `a783` for the moves case. -/
def a783 : Move := ⟨((-20,5,-40),(5,-44,-8),(-40,-8,19)),(1,2,2),(7,5,5),(0,1,2),(0,1,2)⟩
/-- Checked rotation data `a784` for the moves case. -/
def a784 : Move := ⟨((-35,20,20),(4,-28,35),(-28,-29,-20)),(1,2,2),(1,4,8),(1,3,0),(0,4,2)⟩
/-- Checked rotation data `a785` for the moves case. -/
def a785 : Move := ⟨((-35,-4,-28),(20,-35,-20),(-20,-28,29)),(1,5,8),(1,2,7),(0,1,2),(1,0,2)⟩
/-- Checked rotation data `a786` for the moves case. -/
def a786 : Move := ⟨((-15,30,30),(42,6,15),(6,33,-30)),(3,3,3),(1,2,2),(1,3,0),(0,2,1)⟩
/-- Checked rotation data `a787` for the moves case. -/
def a787 : Move := ⟨((-20,28,-29),(35,-4,-28),(-20,-35,-20)),(1,4,1),(7,8,7),(0,1,2),(3,1,0)⟩
/-- Checked rotation data `a788` for the moves case. -/
def a788 : Move := ⟨((-30,-6,33),(30,15,30),(-15,42,-6)),(6,3,6),(1,2,2),(0,1,2),(4,0,2)⟩
/-- Checked rotation data `a789` for the moves case. -/
def a789 : Move := ⟨((-35,20,-20),(20,40,5),(20,-5,-40)),(1,2,7),(1,2,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a790` for the moves case. -/
def a790 : Move := ⟨((8,19,-40),(-5,-40,-20),(-44,8,-5)),(1,8,4),(8,4,1),(1,3,0),(3,0,1)⟩
/-- Checked rotation data `a791` for the moves case. -/
def a791 : Move := ⟨((0,0,-45),(-36,-27,0),(-27,36,0)),(0,0,0),(0,0,0),(1,2,0),(0,4,3)⟩
/-- Checked rotation data `a792` for the moves case. -/
def a792 : Move := ⟨((-20,-35,-20),(-29,28,-20),(-28,-4,35)),(1,4,1),(7,7,8),(1,3,0),(0,1,2)⟩
/-- Checked rotation data `a793` for the moves case. -/
def a793 : Move := ⟨((-5,-20,40),(20,-37,-16),(-40,-16,-13)),(1,4,1),(4,2,5),(0,1,3),(0,3,4)⟩
/-- Checked rotation data `a794` for the moves case. -/
def a794 : Move := ⟨((-28,20,29),(35,20,20),(4,-35,28)),(1,7,7),(8,8,4),(1,0,2),(2,0,4)⟩
/-- Checked rotation data `a795` for the moves case. -/
def a795 : Move := ⟨((-35,20,20),(4,35,-28),(-28,-20,-29)),(1,2,2),(1,4,8),(1,0,3),(0,4,2)⟩
/-- Checked rotation data `a796` for the moves case. -/
def a796 : Move := ⟨((-20,-29,28),(35,-28,-4),(-20,-20,-35)),(1,1,4),(7,8,7),(0,1,3),(1,2,0)⟩
/-- Checked rotation data `a797` for the moves case. -/
def a797 : Move := ⟨((-30,33,-6),(30,30,15),(-15,-6,42)),(6,6,3),(1,2,2),(0,1,3),(3,0,4)⟩
/-- Checked rotation data `a798` for the moves case. -/
def a798 : Move := ⟨((-20,40,-5),(-35,-20,-20),(-20,-5,40)),(1,7,7),(7,1,7),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a799` for the moves case. -/
def a799 : Move := ⟨((5,20,40),(-40,20,-5),(-20,-35,20)),(1,4,8),(5,5,7),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a800` for the moves case. -/
def a800 : Move := ⟨((-30,6,33),(-15,-42,-6),(30,-15,30)),(6,6,6),(1,2,2),(0,1,3),(1,3,0)⟩
/-- Checked rotation data `a801` for the moves case. -/
def a801 : Move := ⟨((20,29,28),(-20,-20,35),(35,-28,4)),(1,1,5),(2,7,8),(0,1,2),(4,0,2)⟩
/-- Checked rotation data `a802` for the moves case. -/
def a802 : Move := ⟨((40,13,-16),(-20,16,-37),(-5,40,20)),(1,1,5),(4,7,4),(0,1,3),(3,1,0)⟩
/-- Checked rotation data `a803` for the moves case. -/
def a803 : Move := ⟨((-30,30,-15),(-30,-15,30),(15,30,30)),(6,3,3),(1,1,1),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a804` for the moves case. -/
def a804 : Move := ⟨((40,20,-5),(19,-40,-8),(-8,5,-44)),(1,5,1),(4,1,1),(1,0,3),(0,4,2)⟩
/-- Checked rotation data `a805` for the moves case. -/
def a805 : Move := ⟨((-20,35,-20),(-35,-4,28),(20,28,29)),(1,5,1),(7,1,2),(0,1,3),(0,1,3)⟩
/-- Checked rotation data `a806` for the moves case. -/
def a806 : Move := ⟨((0,36,27),(0,-27,36),(45,0,0)),(0,0,0),(0,0,0),(0,1,2),(1,3,0)⟩
/-- Checked rotation data `a807` for the moves case. -/
def a807 : Move := ⟨((0,45,0),(36,0,-27),(-27,0,-36)),(0,0,0),(0,0,0),(1,0,3),(0,1,3)⟩
/-- Checked rotation data `a808` for the moves case. -/
def a808 : Move := ⟨((20,20,35),(20,29,-28),(-35,28,4)),(1,1,4),(2,2,1),(0,1,3),(0,4,3)⟩
/-- Checked rotation data `a809` for the moves case. -/
def a809 : Move := ⟨((-29,28,-20),(-20,-35,-20),(-28,-4,35)),(1,4,1),(7,7,8),(1,3,0),(1,0,2)⟩
/-- Checked rotation data `a810` for the moves case. -/
def a810 : Move := ⟨((6,42,-15),(33,6,30),(-30,15,30)),(6,6,3),(1,1,1),(1,2,0),(1,3,0)⟩
/-- Checked rotation data `a811` for the moves case. -/
def a811 : Move := ⟨((-8,44,5),(19,8,-40),(40,5,20)),(1,8,5),(1,1,4),(1,2,0),(2,4,0)⟩
/-- Checked rotation data `a812` for the moves case. -/
def a812 : Move := ⟨((19,8,40),(40,5,-20),(-8,44,-5)),(1,8,4),(1,4,1),(1,2,0),(4,0,2)⟩
/-- Checked rotation data `a813` for the moves case. -/
def a813 : Move := ⟨((13,16,40),(40,-20,-5),(16,37,-20)),(1,4,1),(4,4,7),(1,2,0),(3,0,1)⟩
/-- Checked rotation data `a814` for the moves case. -/
def a814 : Move := ⟨((30,33,-6),(30,-30,-15),(-15,6,-42)),(3,6,3),(1,1,1),(0,1,3),(3,0,1)⟩
/-- Checked rotation data `a815` for the moves case. -/
def a815 : Move := ⟨((6,30,-33),(-15,-30,-30),(-42,15,6)),(6,3,3),(1,2,2),(1,0,2),(1,0,3)⟩
/-- Checked rotation data `a816` for the moves case. -/
def a816 : Move := ⟨((6,-30,-33),(-15,30,-30),(42,15,-6)),(6,6,3),(1,2,1),(1,0,2),(1,0,2)⟩
/-- Checked rotation data `a817` for the moves case. -/
def a817 : Move := ⟨((-20,-35,20),(-28,-4,-35),(29,-28,-20)),(1,4,8),(7,8,2),(1,3,0),(0,2,4)⟩
/-- Checked rotation data `a818` for the moves case. -/
def a818 : Move := ⟨((6,-33,-30),(-42,6,-15),(15,30,-30)),(6,3,6),(1,2,1),(1,2,0),(1,3,0)⟩
/-- Checked rotation data `a819` for the moves case. -/
def a819 : Move := ⟨((-15,-30,-30),(6,30,-33),(42,-15,-6)),(3,6,6),(1,2,2),(1,0,2),(0,1,2)⟩
/-- Checked rotation data `a820` for the moves case. -/
def a820 : Move := ⟨((13,-16,-40),(-16,37,-20),(-40,-20,-5)),(1,5,8),(4,2,5),(1,3,0),(3,4,0)⟩
/-- Checked rotation data `a821` for the moves case. -/
def a821 : Move := ⟨((-5,-40,20),(20,16,37),(40,-13,-16)),(1,8,5),(4,2,4),(0,1,2),(0,1,2)⟩
/-- Checked rotation data `a822` for the moves case. -/
def a822 : Move := ⟨((30,-15,-30),(15,-30,30),(-30,-30,-15)),(3,3,6),(1,2,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a823` for the moves case. -/
def a823 : Move := ⟨((-36,-27,0),(0,0,-45),(27,-36,0)),(0,0,0),(0,0,0),(1,2,0),(4,0,2)⟩
/-- Checked rotation data `a824` for the moves case. -/
def a824 : Move := ⟨((-6,-33,-30),(-42,-6,15),(-15,30,-30)),(3,3,6),(1,1,1),(1,3,0),(4,3,0)⟩
/-- Checked rotation data `a825` for the moves case. -/
def a825 : Move := ⟨((-13,-40,16),(-16,20,37),(-40,5,-20)),(1,1,5),(5,2,5),(1,0,3),(2,4,0)⟩
/-- Checked rotation data `a826` for the moves case. -/
def a826 : Move := ⟨((-30,-33,-6),(15,-6,-42),(30,-30,15)),(6,3,3),(1,1,2),(0,1,2),(2,4,0)⟩
/-- Checked rotation data `a827` for the moves case. -/
def a827 : Move := ⟨((0,-27,36),(0,36,27),(-45,0,0)),(0,0,0),(0,0,0),(0,1,2),(3,1,0)⟩
/-- Checked rotation data `a828` for the moves case. -/
def a828 : Move := ⟨((5,-40,20),(40,-5,-20),(20,20,35)),(1,1,4),(5,4,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a829` for the moves case. -/
def a829 : Move := ⟨((5,-40,-20),(40,-5,20),(-20,-20,35)),(1,1,5),(5,4,7),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a830` for the moves case. -/
def a830 : Move := ⟨((-5,-44,8),(40,-8,-19),(-20,-5,-40)),(1,7,2),(4,4,7),(0,1,3),(1,2,0)⟩
/-- Checked rotation data `a831` for the moves case. -/
def a831 : Move := ⟨((-37,-16,-20),(-20,40,5),(-16,-13,40)),(1,7,2),(8,7,2),(1,3,0),(3,0,4)⟩
/-- Checked rotation data `a832` for the moves case. -/
def a832 : Move := ⟨((-35,-4,28),(-20,35,-20),(-20,-28,-29)),(1,5,1),(1,7,7),(0,1,3),(1,0,2)⟩
/-- Checked rotation data `a833` for the moves case. -/
def a833 : Move := ⟨((-20,-40,-5),(-16,13,-40),(37,-16,-20)),(1,2,7),(7,2,1),(1,2,0),(0,4,2)⟩
/-- Checked rotation data `a834` for the moves case. -/
def a834 : Move := ⟨((-30,-15,30),(-30,30,-15),(-15,-30,-30)),(6,3,3),(1,1,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a835` for the moves case. -/
def a835 : Move := ⟨((30,-15,30),(15,-30,-30),(30,30,-15)),(3,3,3),(1,2,1),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a836` for the moves case. -/
def a836 : Move := ⟨((15,-30,30),(30,-15,-30),(30,30,15)),(6,6,3),(1,2,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a837` for the moves case. -/
def a837 : Move := ⟨((20,28,29),(-20,35,-20),(35,4,-28)),(1,5,1),(2,7,8),(0,1,3),(3,0,4)⟩
/-- Checked rotation data `a838` for the moves case. -/
def a838 : Move := ⟨((40,-16,13),(-20,-37,16),(-5,20,40)),(1,5,1),(4,7,4),(0,1,2),(4,3,0)⟩
/-- Checked rotation data `a839` for the moves case. -/
def a839 : Move := ⟨((20,40,5),(-35,20,-20),(-20,5,40)),(1,2,7),(2,1,7),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a840` for the moves case. -/
def a840 : Move := ⟨((5,40,20),(-20,20,-35),(-40,-5,20)),(1,8,4),(5,7,5),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a841` for the moves case. -/
def a841 : Move := ⟨((-15,-6,42),(-30,-30,-15),(30,-33,6)),(3,3,6),(1,2,1),(0,1,3),(4,0,2)⟩
/-- Checked rotation data `a842` for the moves case. -/
def a842 : Move := ⟨((40,-5,20),(19,-8,-40),(-8,-44,5)),(1,1,5),(4,1,1),(1,3,0),(0,4,2)⟩
/-- Checked rotation data `a843` for the moves case. -/
def a843 : Move := ⟨((-20,-20,35),(-35,28,-4),(20,29,28)),(1,1,5),(7,1,2),(0,1,2),(0,3,4)⟩
/-- Checked rotation data `a844` for the moves case. -/
def a844 : Move := ⟨((40,-13,16),(20,16,-37),(5,40,20)),(1,8,4),(4,2,5),(0,1,3),(2,1,0)⟩
/-- Checked rotation data `a845` for the moves case. -/
def a845 : Move := ⟨((-29,-20,28),(-20,-20,-35),(-28,35,-4)),(1,1,4),(7,7,8),(1,0,3),(1,0,2)⟩
/-- Checked rotation data `a846` for the moves case. -/
def a846 : Move := ⟨((20,35,20),(20,-28,29),(-35,4,28)),(1,4,1),(2,2,1),(0,1,2),(0,2,4)⟩
/-- Checked rotation data `a847` for the moves case. -/
def a847 : Move := ⟨((33,6,30),(6,42,-15),(-30,15,30)),(6,6,3),(1,1,1),(1,2,0),(3,1,0)⟩
/-- Checked rotation data `a848` for the moves case. -/
def a848 : Move := ⟨((-20,40,5),(-20,-5,-40),(-35,-20,20)),(1,7,2),(7,7,1),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a849` for the moves case. -/
def a849 : Move := ⟨((-8,-5,44),(40,-20,5),(19,40,8)),(1,4,8),(1,4,1),(1,0,2),(2,0,4)⟩
/-- Checked rotation data `a850` for the moves case. -/
def a850 : Move := ⟨((6,-15,42),(33,30,6),(-30,30,15)),(6,3,6),(1,1,1),(1,0,2),(1,3,0)⟩
/-- Checked rotation data `a851` for the moves case. -/
def a851 : Move := ⟨((-8,5,44),(19,-40,8),(40,20,5)),(1,5,8),(1,1,4),(1,0,2),(2,4,0)⟩
/-- Checked rotation data `a852` for the moves case. -/
def a852 : Move := ⟨((-16,-20,37),(13,-40,-16),(40,5,20)),(1,8,5),(2,4,4),(1,0,3),(4,3,0)⟩
/-- Checked rotation data `a853` for the moves case. -/
def a853 : Move := ⟨((20,16,37),(5,40,-20),(-40,13,16)),(1,8,5),(2,5,5),(0,1,2),(1,0,3)⟩
/-- Checked rotation data `a854` for the moves case. -/
def a854 : Move := ⟨((20,35,20),(-40,20,5),(-5,-20,40)),(1,4,1),(2,5,4),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a855` for the moves case. -/
def a855 : Move := ⟨((-33,-30,6),(30,-30,15),(-6,15,42)),(3,6,6),(1,1,1),(1,0,3),(2,0,4)⟩
/-- Checked rotation data `a856` for the moves case. -/
def a856 : Move := ⟨((6,-33,30),(-15,-30,-30),(-42,6,15)),(6,3,3),(1,2,2),(1,2,0),(1,0,3)⟩
/-- Checked rotation data `a857` for the moves case. -/
def a857 : Move := ⟨((15,-30,-30),(30,-15,30),(-30,-30,15)),(6,6,6),(1,2,1),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a858` for the moves case. -/
def a858 : Move := ⟨((6,15,-42),(30,30,15),(33,-30,-6)),(6,6,3),(1,2,1),(1,0,3),(1,0,3)⟩
/-- Checked rotation data `a859` for the moves case. -/
def a859 : Move := ⟨((-20,-5,-40),(-20,40,5),(35,20,-20)),(1,7,2),(7,7,8),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a860` for the moves case. -/
def a860 : Move := ⟨((6,-33,-30),(-15,-30,30),(42,-6,15)),(6,3,6),(1,2,1),(1,2,0),(1,0,2)⟩
/-- Checked rotation data `a861` for the moves case. -/
def a861 : Move := ⟨((-16,-20,-37),(-40,-5,20),(-13,40,-16)),(1,8,4),(2,5,5),(1,0,2),(4,0,2)⟩
/-- Checked rotation data `a862` for the moves case. -/
def a862 : Move := ⟨((-15,-30,-30),(6,-33,30),(42,-6,-15)),(3,6,6),(1,2,2),(1,2,0),(0,1,2)⟩
/-- Checked rotation data `a863` for the moves case. -/
def a863 : Move := ⟨((-5,20,-40),(20,37,16),(40,-16,-13)),(1,5,8),(4,2,4),(0,1,3),(0,2,4)⟩
/-- Checked rotation data `a864` for the moves case. -/
def a864 : Move := ⟨((13,-40,-16),(-16,-20,37),(-40,-5,-20)),(1,8,5),(4,2,5),(1,0,3),(3,4,0)⟩
/-- Checked rotation data `a865` for the moves case. -/
def a865 : Move := ⟨((-20,20,-35),(5,40,20),(40,5,-20)),(1,8,4),(7,5,4),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a866` for the moves case. -/
def a866 : Move := ⟨((-35,28,-4),(-20,-20,35),(-20,-29,-28)),(1,1,5),(1,7,7),(0,1,2),(3,0,1)⟩
/-- Checked rotation data `a867` for the moves case. -/
def a867 : Move := ⟨((5,8,-44),(20,-40,-5),(-40,-19,-8)),(1,7,2),(5,2,5),(0,1,2),(3,0,1)⟩
/-- Checked rotation data `a868` for the moves case. -/
def a868 : Move := ⟨((-40,20,-5),(5,20,40),(20,35,-20)),(1,4,8),(5,5,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a869` for the moves case. -/
def a869 : Move := ⟨((5,-20,-40),(40,20,-5),(-20,35,-20)),(1,5,1),(5,4,7),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a870` for the moves case. -/
def a870 : Move := ⟨((-37,-20,-16),(-20,5,40),(-16,40,-13)),(1,2,7),(8,7,2),(1,0,3),(3,0,4)⟩
/-- Checked rotation data `a871` for the moves case. -/
def a871 : Move := ⟨((-5,8,-44),(40,-19,-8),(-20,-40,-5)),(1,2,7),(4,4,7),(0,1,2),(3,1,0)⟩
/-- Checked rotation data `a872` for the moves case. -/
def a872 : Move := ⟨((-30,30,-15),(-30,-15,30),(-15,-30,-30)),(6,3,3),(1,1,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a873` for the moves case. -/
def a873 : Move := ⟨((27,36,0),(-36,27,0),(0,0,-45)),(0,0,0),(0,0,0),(1,3,0),(2,4,0)⟩
/-- Checked rotation data `a874` for the moves case. -/
def a874 : Move := ⟨((30,30,-15),(-15,-6,-42),(30,-33,-6)),(3,3,3),(1,1,1),(0,1,2),(0,4,2)⟩
/-- Checked rotation data `a875` for the moves case. -/
def a875 : Move := ⟨((30,-15,30),(-33,-6,30),(6,42,15)),(3,3,3),(1,1,2),(1,2,0),(0,2,1)⟩
/-- Checked rotation data `a876` for the moves case. -/
def a876 : Move := ⟨((40,-5,-20),(-13,-40,-16),(16,-20,37)),(1,1,4),(4,5,7),(1,0,2),(0,2,1)⟩
/-- Checked rotation data `a877` for the moves case. -/
def a877 : Move := ⟨((40,-20,-5),(-19,-40,8),(8,5,44)),(1,4,1),(4,8,8),(1,0,3),(0,1,3)⟩
/-- Checked rotation data `a878` for the moves case. -/
def a878 : Move := ⟨((5,8,44),(-20,40,-5),(40,19,-8)),(1,7,7),(5,7,4),(0,1,3),(3,0,4)⟩
/-- Checked rotation data `a879` for the moves case. -/
def a879 : Move := ⟨((44,8,-5),(-8,19,-40),(5,-40,-20)),(1,1,5),(8,1,5),(1,2,0),(4,2,0)⟩
/-- Checked rotation data `a880` for the moves case. -/
def a880 : Move := ⟨((-5,40,20),(-20,16,-37),(40,13,-16)),(1,1,5),(4,7,4),(0,1,3),(0,1,3)⟩
/-- Checked rotation data `a881` for the moves case. -/
def a881 : Move := ⟨((35,20,-20),(4,-35,-28),(28,-20,29)),(1,7,2),(8,4,1),(1,0,3),(0,4,3)⟩
/-- Checked rotation data `a882` for the moves case. -/
def a882 : Move := ⟨((42,-15,-6),(-15,-30,-30),(-6,-30,33)),(6,3,3),(1,2,2),(1,0,2),(2,0,4)⟩
/-- Checked rotation data `a883` for the moves case. -/
def a883 : Move := ⟨((20,37,16),(-5,20,-40),(40,-16,-13)),(1,5,8),(2,4,4),(0,1,3),(2,0,4)⟩
/-- Checked rotation data `a884` for the moves case. -/
def a884 : Move := ⟨((35,28,4),(-20,29,-28),(20,-20,-35)),(1,8,5),(8,7,2),(0,1,3),(3,4,0)⟩
/-- Checked rotation data `a885` for the moves case. -/
def a885 : Move := ⟨((40,5,20),(13,-40,-16),(-16,-20,37)),(1,8,5),(4,4,2),(1,0,3),(0,3,4)⟩
/-- Checked rotation data `a886` for the moves case. -/
def a886 : Move := ⟨((27,0,-36),(0,-45,0),(36,0,27)),(0,0,0),(0,0,0),(1,0,2),(2,0,1)⟩
/-- Checked rotation data `a887` for the moves case. -/
def a887 : Move := ⟨((37,-20,16),(-16,-40,-13),(-20,-5,40)),(1,7,7),(1,2,7),(1,0,3),(2,4,0)⟩
/-- Checked rotation data `a888` for the moves case. -/
def a888 : Move := ⟨((45,0,0),(0,0,45),(0,45,0)),(0,0,0),(0,0,0),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a889` for the moves case. -/
def a889 : Move := ⟨((36,27,0),(0,0,-45),(27,-36,0)),(0,0,0),(0,0,0),(1,2,0),(1,0,2)⟩
/-- Checked rotation data `a890` for the moves case. -/
def a890 : Move := ⟨((0,-27,36),(-45,0,0),(0,36,27)),(0,0,0),(0,0,0),(0,1,2),(3,0,1)⟩
/-- Checked rotation data `a891` for the moves case. -/
def a891 : Move := ⟨((35,-28,-4),(20,29,-28),(20,20,35)),(1,1,4),(8,2,2),(0,1,3),(2,4,0)⟩
/-- Checked rotation data `a892` for the moves case. -/
def a892 : Move := ⟨((35,20,20),(20,5,-40),(20,-40,5)),(1,7,7),(8,2,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a893` for the moves case. -/
def a893 : Move := ⟨((-6,15,42),(-30,30,-15),(33,30,-6)),(3,6,6),(1,2,2),(1,0,3),(4,0,3)⟩
/-- Checked rotation data `a894` for the moves case. -/
def a894 : Move := ⟨((33,-30,6),(-6,-15,-42),(-30,-30,15)),(6,6,6),(1,2,1),(1,0,2),(3,4,0)⟩
/-- Checked rotation data `a895` for the moves case. -/
def a895 : Move := ⟨((5,-40,20),(-20,-20,-35),(40,-5,-20)),(1,1,4),(5,7,4),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a896` for the moves case. -/
def a896 : Move := ⟨((6,-42,-15),(-30,-15,30),(33,-6,30)),(6,3,3),(1,1,1),(1,3,0),(1,0,3)⟩
/-- Checked rotation data `a897` for the moves case. -/
def a897 : Move := ⟨((20,35,20),(-29,28,-20),(28,4,-35)),(1,4,1),(2,7,1),(1,3,0),(0,1,3)⟩
/-- Checked rotation data `a898` for the moves case. -/
def a898 : Move := ⟨((20,-37,-16),(5,20,-40),(-40,-16,-13)),(1,4,1),(2,5,5),(0,1,3),(3,0,4)⟩
/-- Checked rotation data `a899` for the moves case. -/
def a899 : Move := ⟨((15,-30,30),(30,30,15),(30,-15,-30)),(6,6,3),(1,2,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a900` for the moves case. -/
def a900 : Move := ⟨((5,-20,40),(40,20,5),(20,-35,-20)),(1,5,8),(5,4,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a901` for the moves case. -/
def a901 : Move := ⟨((20,-20,-35),(-40,-5,-20),(-5,-40,20)),(1,8,5),(2,5,4),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a902` for the moves case. -/
def a902 : Move := ⟨((0,0,45),(45,0,0),(0,-45,0)),(0,0,0),(0,0,0),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a903` for the moves case. -/
def a903 : Move := ⟨((-33,-6,30),(30,-15,30),(-6,-42,-15)),(3,3,3),(1,1,1),(1,2,0),(2,0,4)⟩
/-- Checked rotation data `a904` for the moves case. -/
def a904 : Move := ⟨((-28,35,-4),(29,20,-28),(20,20,35)),(1,1,4),(8,2,2),(1,0,3),(2,4,0)⟩
/-- Checked rotation data `a905` for the moves case. -/
def a905 : Move := ⟨((-29,28,-20),(20,35,20),(-28,-4,35)),(1,4,1),(7,2,8),(1,3,0),(1,0,2)⟩
/-- Checked rotation data `a906` for the moves case. -/
def a906 : Move := ⟨((-8,40,19),(-5,-20,40),(-44,-5,-8)),(1,4,1),(1,4,1),(1,0,2),(2,0,1)⟩
/-- Checked rotation data `a907` for the moves case. -/
def a907 : Move := ⟨((-13,-16,40),(-16,-37,-20),(-40,20,-5)),(1,4,8),(5,2,5),(1,2,0),(2,4,0)⟩
/-- Checked rotation data `a908` for the moves case. -/
def a908 : Move := ⟨((-29,28,20),(20,35,-20),(28,4,35)),(1,4,8),(7,2,1),(1,3,0),(1,0,3)⟩
/-- Checked rotation data `a909` for the moves case. -/
def a909 : Move := ⟨((-30,-15,-30),(15,30,-30),(-30,30,15)),(6,3,6),(1,1,1),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a910` for the moves case. -/
def a910 : Move := ⟨((-40,-5,-20),(20,-20,-35),(5,40,-20)),(1,8,5),(5,2,5),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a911` for the moves case. -/
def a911 : Move := ⟨((-36,27,0),(27,36,0),(0,0,45)),(0,0,0),(0,0,0),(1,3,0),(4,2,0)⟩
/-- Checked rotation data `a912` for the moves case. -/
def a912 : Move := ⟨((-45,0,0),(0,-27,36),(0,-36,-27)),(0,0,0),(0,0,0),(0,1,2),(0,3,4)⟩
/-- Checked rotation data `a913` for the moves case. -/
def a913 : Move := ⟨((-30,15,30),(30,30,15),(-15,30,-30)),(6,6,3),(1,2,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a914` for the moves case. -/
def a914 : Move := ⟨((-15,42,6),(30,15,-30),(30,6,33)),(3,6,6),(1,1,1),(0,1,3),(2,0,1)⟩
/-- Checked rotation data `a915` for the moves case. -/
def a915 : Move := ⟨((-40,20,5),(-20,-35,-20),(5,20,-40)),(1,4,1),(5,7,5),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a916` for the moves case. -/
def a916 : Move := ⟨((-40,5,20),(-20,-20,-35),(-5,40,-20)),(1,1,4),(5,7,4),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a917` for the moves case. -/
def a917 : Move := ⟨((0,-45,0),(27,0,-36),(-36,0,-27)),(0,0,0),(0,0,0),(1,0,2),(0,2,4)⟩
/-- Checked rotation data `a918` for the moves case. -/
def a918 : Move := ⟨((-15,-6,-42),(30,30,-15),(-30,33,6)),(3,3,3),(1,1,2),(0,1,2),(4,0,3)⟩
/-- Checked rotation data `a919` for the moves case. -/
def a919 : Move := ⟨((-19,-40,8),(40,-20,-5),(-8,-5,-44)),(1,4,1),(8,4,1),(1,0,3),(1,0,2)⟩
/-- Checked rotation data `a920` for the moves case. -/
def a920 : Move := ⟨((-42,15,-6),(6,30,33),(-15,-30,30)),(3,6,3),(1,2,1),(1,0,3),(3,1,0)⟩
/-- Checked rotation data `a921` for the moves case. -/
def a921 : Move := ⟨((-40,-5,20),(20,-20,35),(-5,-40,-20)),(1,8,4),(5,2,4),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a922` for the moves case. -/
def a922 : Move := ⟨((-30,30,-15),(-6,15,42),(-33,-30,6)),(6,3,3),(1,2,2),(1,0,3),(0,4,2)⟩
/-- Checked rotation data `a923` for the moves case. -/
def a923 : Move := ⟨((-40,13,16),(-5,-40,20),(-20,-16,-37)),(1,8,5),(5,4,7),(0,1,2),(3,0,4)⟩
/-- Checked rotation data `a924` for the moves case. -/
def a924 : Move := ⟨((-20,-5,-40),(-20,40,5),(-35,-20,20)),(1,7,2),(7,7,1),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a925` for the moves case. -/
def a925 : Move := ⟨((0,0,-45),(36,27,0),(-27,36,0)),(0,0,0),(0,0,0),(1,2,0),(0,1,3)⟩
/-- Checked rotation data `a926` for the moves case. -/
def a926 : Move := ⟨((16,-20,-37),(40,-5,20),(-13,-40,16)),(1,1,5),(7,4,5),(1,0,3),(1,0,2)⟩
/-- Checked rotation data `a927` for the moves case. -/
def a927 : Move := ⟨((4,-35,-28),(35,20,-20),(-28,20,-29)),(1,7,2),(4,8,8),(1,0,3),(4,0,2)⟩
/-- Checked rotation data `a928` for the moves case. -/
def a928 : Move := ⟨((-30,-33,6),(30,-30,-15),(-15,6,-42)),(6,3,6),(1,2,2),(0,1,3),(2,0,1)⟩
/-- Checked rotation data `a929` for the moves case. -/
def a929 : Move := ⟨((-8,-44,5),(40,-5,20),(19,-8,-40)),(1,1,5),(1,4,1),(1,3,0),(2,0,4)⟩
/-- Checked rotation data `a930` for the moves case. -/
def a930 : Move := ⟨((-36,0,27),(0,45,0),(27,0,36)),(0,0,0),(0,0,0),(1,0,3),(4,0,2)⟩
/-- Checked rotation data `a931` for the moves case. -/
def a931 : Move := ⟨((0,-36,27),(0,-27,-36),(-45,0,0)),(0,0,0),(0,0,0),(0,1,3),(4,3,0)⟩
/-- Checked rotation data `a932` for the moves case. -/
def a932 : Move := ⟨((-15,30,-30),(6,33,30),(-42,-6,15)),(3,3,6),(1,2,1),(1,3,0),(0,1,3)⟩
/-- Checked rotation data `a933` for the moves case. -/
def a933 : Move := ⟨((-5,20,-40),(20,-35,-20),(-40,-20,-5)),(1,5,8),(4,2,5),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a934` for the moves case. -/
def a934 : Move := ⟨((-6,-15,-42),(33,-30,6),(30,30,-15)),(3,3,3),(1,2,1),(1,0,2),(4,3,0)⟩
/-- Checked rotation data `a935` for the moves case. -/
def a935 : Move := ⟨((-20,29,-28),(35,28,4),(-20,20,35)),(1,8,5),(7,8,7),(0,1,3),(4,3,0)⟩
/-- Checked rotation data `a936` for the moves case. -/
def a936 : Move := ⟨((-30,15,-30),(-30,-30,15),(15,-30,-30)),(6,6,6),(1,1,1),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a937` for the moves case. -/
def a937 : Move := ⟨((-5,40,-20),(-40,-13,-16),(-20,16,37)),(1,1,4),(4,5,7),(0,1,2),(0,2,1)⟩
/-- Checked rotation data `a938` for the moves case. -/
def a938 : Move := ⟨((-6,30,33),(-42,-15,6),(-15,30,-30)),(3,3,6),(1,1,1),(1,0,2),(4,3,0)⟩
/-- Checked rotation data `a939` for the moves case. -/
def a939 : Move := ⟨((8,44,-5),(19,-8,-40),(-40,5,-20)),(1,1,5),(8,1,5),(1,3,0),(3,4,0)⟩
/-- Checked rotation data `a940` for the moves case. -/
def a940 : Move := ⟨((-20,40,5),(-20,-5,-40),(35,20,-20)),(1,7,2),(7,7,8),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a941` for the moves case. -/
def a941 : Move := ⟨((40,20,-5),(19,-40,-8),(8,-5,44)),(1,5,1),(4,1,8),(1,0,3),(0,4,3)⟩
/-- Checked rotation data `a942` for the moves case. -/
def a942 : Move := ⟨((-16,37,20),(-40,-20,5),(-13,16,-40)),(1,5,1),(2,5,5),(1,3,0),(4,0,2)⟩
/-- Checked rotation data `a943` for the moves case. -/
def a943 : Move := ⟨((15,30,30),(30,-30,15),(-30,-15,30)),(6,3,3),(1,2,1),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a944` for the moves case. -/
def a944 : Move := ⟨((0,45,0),(-36,0,27),(-27,0,-36)),(0,0,0),(0,0,0),(1,0,3),(0,4,3)⟩
/-- Checked rotation data `a945` for the moves case. -/
def a945 : Move := ⟨((30,30,15),(15,-30,30),(-30,15,30)),(3,3,6),(1,2,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a946` for the moves case. -/
def a946 : Move := ⟨((-20,35,-20),(5,-20,-40),(40,20,-5)),(1,5,1),(7,5,4),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a947` for the moves case. -/
def a947 : Move := ⟨((-35,20,-20),(20,-5,-40),(20,40,5)),(1,2,7),(1,2,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a948` for the moves case. -/
def a948 : Move := ⟨((20,-20,35),(-40,-5,20),(5,40,20)),(1,8,4),(2,5,5),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a949` for the moves case. -/
def a949 : Move := ⟨((35,20,20),(28,-29,-20),(4,28,-35)),(1,7,7),(8,1,4),(1,2,0),(0,3,4)⟩
/-- Checked rotation data `a950` for the moves case. -/
def a950 : Move := ⟨((-5,-20,40),(-8,40,19),(44,5,8)),(1,4,1),(4,1,8),(1,0,2),(0,2,4)⟩
/-- Checked rotation data `a951` for the moves case. -/
def a951 : Move := ⟨((40,-8,19),(-20,-5,40),(-5,-44,-8)),(1,7,7),(4,7,4),(0,1,2),(2,0,1)⟩
/-- Checked rotation data `a952` for the moves case. -/
def a952 : Move := ⟨((28,-29,-20),(35,20,20),(-4,-28,35)),(1,7,7),(1,8,5),(1,2,0),(3,0,1)⟩
/-- Checked rotation data `a953` for the moves case. -/
def a953 : Move := ⟨((-15,-42,6),(-30,15,30),(30,-6,33)),(3,3,6),(1,2,1),(0,1,2),(3,0,4)⟩
/-- Checked rotation data `a954` for the moves case. -/
def a954 : Move := ⟨((33,-30,-6),(6,15,-42),(-30,-30,-15)),(6,6,3),(1,1,1),(1,0,3),(3,1,0)⟩
/-- Checked rotation data `a955` for the moves case. -/
def a955 : Move := ⟨((5,-40,-20),(-40,5,-20),(-20,-20,35)),(1,1,5),(5,5,7),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a956` for the moves case. -/
def a956 : Move := ⟨((-20,-40,-5),(-37,16,20),(16,-13,40)),(1,2,7),(7,8,7),(1,2,0),(0,3,1)⟩
/-- Checked rotation data `a957` for the moves case. -/
def a957 : Move := ⟨((-16,-37,20),(13,16,40),(40,-20,-5)),(1,4,1),(2,4,4),(1,2,0),(4,3,0)⟩
/-- Checked rotation data `a958` for the moves case. -/
def a958 : Move := ⟨((20,-35,20),(-20,-28,-29),(-35,-4,28)),(1,5,1),(2,7,1),(0,1,3),(0,2,1)⟩
/-- Checked rotation data `a959` for the moves case. -/
def a959 : Move := ⟨((40,8,19),(-5,44,-8),(20,-5,-40)),(1,2,7),(4,4,2),(0,1,3),(3,4,0)⟩
/-- Checked rotation data `a960` for the moves case. -/
def a960 : Move := ⟨((-20,-20,-35),(-40,5,20),(5,-40,20)),(1,1,4),(7,5,5),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a961` for the moves case. -/
def a961 : Move := ⟨((-20,-35,-20),(-40,20,5),(-5,-20,40)),(1,4,1),(7,5,4),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a962` for the moves case. -/
def a962 : Move := ⟨((20,-40,5),(-35,-20,-20),(20,5,-40)),(1,7,7),(2,1,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a963` for the moves case. -/
def a963 : Move := ⟨((5,-20,-40),(-20,35,-20),(-40,-20,5)),(1,5,1),(5,7,5),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a964` for the moves case. -/
def a964 : Move := ⟨((20,-5,-40),(-35,20,-20),(-20,-40,-5)),(1,2,7),(2,1,7),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a965` for the moves case. -/
def a965 : Move := ⟨((30,-30,15),(15,30,30),(30,15,-30)),(3,6,6),(1,2,1),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a966` for the moves case. -/
def a966 : Move := ⟨((29,-20,-28),(28,35,4),(20,-20,35)),(1,8,4),(2,1,2),(1,0,3),(4,3,0)⟩
/-- Checked rotation data `a967` for the moves case. -/
def a967 : Move := ⟨((-8,-44,-5),(19,-8,40),(40,-5,-20)),(1,1,4),(1,1,4),(1,3,0),(2,4,0)⟩
/-- Checked rotation data `a968` for the moves case. -/
def a968 : Move := ⟨((6,-42,15),(33,-6,-30),(-30,-15,-30)),(6,3,6),(1,1,1),(1,3,0),(1,3,0)⟩
/-- Checked rotation data `a969` for the moves case. -/
def a969 : Move := ⟨((-20,5,-40),(-35,20,20),(-20,-40,5)),(1,2,2),(7,1,7),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a970` for the moves case. -/
def a970 : Move := ⟨((-42,-15,6),(-6,30,33),(15,-30,30)),(3,3,6),(1,1,2),(1,0,2),(3,4,0)⟩
/-- Checked rotation data `a971` for the moves case. -/
def a971 : Move := ⟨((-35,4,-28),(20,35,-20),(20,-28,-29)),(1,4,8),(1,2,2),(0,1,3),(4,0,2)⟩
/-- Checked rotation data `a972` for the moves case. -/
def a972 : Move := ⟨((-33,-30,6),(-30,30,-15),(6,-15,-42)),(3,6,6),(1,2,2),(1,0,3),(2,0,1)⟩
/-- Checked rotation data `a973` for the moves case. -/
def a973 : Move := ⟨((-20,16,-37),(-5,40,20),(-40,-13,16)),(1,1,5),(7,4,5),(0,1,3),(1,0,2)⟩
/-- Checked rotation data `a974` for the moves case. -/
def a974 : Move := ⟨((-30,-30,15),(-30,15,-30),(-15,30,30)),(6,6,6),(1,1,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a975` for the moves case. -/
def a975 : Move := ⟨((-15,30,30),(6,33,-30),(42,6,15)),(3,3,3),(1,2,2),(1,3,0),(0,1,2)⟩
/-- Checked rotation data `a976` for the moves case. -/
def a976 : Move := ⟨((6,33,30),(-15,30,-30),(42,6,-15)),(6,6,3),(1,2,1),(1,3,0),(1,0,2)⟩
/-- Checked rotation data `a977` for the moves case. -/
def a977 : Move := ⟨((20,5,40),(-20,40,5),(-35,-20,20)),(1,7,2),(2,7,1),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a978` for the moves case. -/
def a978 : Move := ⟨((5,20,40),(40,-20,5),(-20,-35,20)),(1,4,8),(5,4,7),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a979` for the moves case. -/
def a979 : Move := ⟨((44,5,-8),(-5,-20,-40),(8,-40,19)),(1,4,8),(8,4,8),(1,0,3),(4,0,3)⟩
/-- Checked rotation data `a980` for the moves case. -/
def a980 : Move := ⟨((20,40,5),(-20,5,40),(35,-20,20)),(1,2,7),(2,7,8),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a981` for the moves case. -/
def a981 : Move := ⟨((-15,-30,30),(-42,6,-15),(-6,33,30)),(3,6,3),(1,1,1),(1,2,0),(0,3,4)⟩
/-- Checked rotation data `a982` for the moves case. -/
def a982 : Move := ⟨((-30,-15,30),(6,-42,-15),(33,-6,30)),(6,3,3),(1,1,1),(1,3,0),(0,1,3)⟩
/-- Checked rotation data `a983` for the moves case. -/
def a983 : Move := ⟨((-5,20,40),(8,40,-19),(44,-5,8)),(1,5,1),(4,8,8),(1,0,2),(0,3,4)⟩
/-- Checked rotation data `a984` for the moves case. -/
def a984 : Move := ⟨((-20,5,40),(20,40,5),(-35,20,-20)),(1,2,7),(7,2,1),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a985` for the moves case. -/
def a985 : Move := ⟨((-35,-28,4),(-20,20,-35),(-20,29,28)),(1,8,4),(1,7,7),(0,1,2),(2,0,4)⟩
/-- Checked rotation data `a986` for the moves case. -/
def a986 : Move := ⟨((19,8,40),(40,5,-20),(8,-44,5)),(1,8,4),(1,4,8),(1,2,0),(4,0,3)⟩
/-- Checked rotation data `a987` for the moves case. -/
def a987 : Move := ⟨((-28,-35,4),(20,-20,-35),(29,-20,28)),(1,8,5),(8,2,2),(1,0,2),(2,0,4)⟩
/-- Checked rotation data `a988` for the moves case. -/
def a988 : Move := ⟨((8,19,40),(5,40,-20),(-44,8,5)),(1,8,5),(8,5,1),(1,3,0),(3,0,1)⟩
/-- Checked rotation data `a989` for the moves case. -/
def a989 : Move := ⟨((0,-27,-36),(0,-36,27),(45,0,0)),(0,0,0),(0,0,0),(0,1,3),(3,4,0)⟩
/-- Checked rotation data `a990` for the moves case. -/
def a990 : Move := ⟨((40,16,-13),(-20,37,-16),(-5,-20,-40)),(1,4,8),(4,7,4),(0,1,2),(1,2,0)⟩
/-- Checked rotation data `a991` for the moves case. -/
def a991 : Move := ⟨((19,-40,-8),(40,20,-5),(-8,5,-44)),(1,5,1),(1,4,1),(1,0,3),(4,0,2)⟩
/-- Checked rotation data `a992` for the moves case. -/
def a992 : Move := ⟨((-4,-35,-28),(-28,-20,29),(35,-20,20)),(1,2,7),(5,8,8),(1,0,2),(1,2,0)⟩
/-- Checked rotation data `a993` for the moves case. -/
def a993 : Move := ⟨((13,-40,-16),(40,5,20),(16,20,-37)),(1,8,5),(4,4,7),(1,0,3),(3,0,1)⟩
/-- Checked rotation data `a994` for the moves case. -/
def a994 : Move := ⟨((20,35,-20),(-29,28,20),(-28,-4,-35)),(1,4,8),(2,7,8),(1,3,0),(0,1,2)⟩
/-- Checked rotation data `a995` for the moves case. -/
def a995 : Move := ⟨((-5,-40,-20),(44,-8,5),(8,19,-40)),(1,8,4),(4,8,8),(1,3,0),(0,4,3)⟩
/-- Checked rotation data `a996` for the moves case. -/
def a996 : Move := ⟨((40,-20,5),(5,20,40),(20,35,-20)),(1,4,8),(4,5,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a997` for the moves case. -/
def a997 : Move := ⟨((15,30,-30),(-30,-15,-30),(30,-30,-15)),(6,3,6),(1,1,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a998` for the moves case. -/
def a998 : Move := ⟨((-42,6,-15),(-15,-30,30),(6,-33,-30)),(3,6,3),(1,1,2),(1,2,0),(3,0,1)⟩
/-- Checked rotation data `a999` for the moves case. -/
def a999 : Move := ⟨((-13,40,-16),(16,20,37),(-40,-5,20)),(1,8,4),(5,7,5),(1,0,2),(2,1,0)⟩
/-- Checked rotation data `a1000` for the moves case. -/
def a1000 : Move := ⟨((-15,-30,-30),(42,-15,-6),(6,30,-33)),(3,6,6),(1,2,2),(1,0,2),(0,2,1)⟩
/-- Checked rotation data `a1001` for the moves case. -/
def a1001 : Move := ⟨((16,-13,-40),(20,40,-5),(-37,16,-20)),(1,2,2),(7,2,8),(1,2,0),(1,0,3)⟩
/-- Checked rotation data `a1002` for the moves case. -/
def a1002 : Move := ⟨((-40,19,-8),(20,40,-5),(5,-8,-44)),(1,2,2),(5,2,5),(0,1,3),(4,0,2)⟩
/-- Checked rotation data `a1003` for the moves case. -/
def a1003 : Move := ⟨((-35,-4,-28),(-20,-28,29),(-20,35,20)),(1,5,8),(1,7,7),(0,1,2),(1,2,0)⟩
/-- Checked rotation data `a1004` for the moves case. -/
def a1004 : Move := ⟨((-40,5,-20),(5,-40,-20),(20,20,-35)),(1,1,5),(5,5,2),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a1005` for the moves case. -/
def a1005 : Move := ⟨((30,6,-33),(30,15,30),(-15,42,-6)),(3,6,3),(1,1,1),(0,1,2),(1,0,2)⟩
/-- Checked rotation data `a1006` for the moves case. -/
def a1006 : Move := ⟨((-20,40,5),(20,5,40),(35,20,-20)),(1,7,2),(7,2,8),(0,0,0),(0,0,0)⟩
/-- Checked rotation data `a1007` for the moves case. -/
def a1007 : Move := ⟨((20,-35,-20),(20,28,-29),(-35,-4,-28)),(1,5,8),(2,2,1),(0,1,2),(0,3,1)⟩
/-- Checked rotation data `a1008` for the moves case. -/
def a1008 : Move := ⟨((-29,20,-28),(-20,20,35),(-28,-35,4)),(1,8,5),(7,7,8),(1,0,2),(1,0,2)⟩
end Sun273568.Geo
