/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Panels

/-! # Panel Moves7 -/

@[expose] public section

namespace Sun273568.Panels


/-- The ds7 data for the panel moves7 construction. -/
def ds7 : List Vec := [(1,2,3),(1,3,5),(1,4,2),(1,5,4),(1,5,3),(1,3,2),(1,4,5),(1,2,4)]
/-- Rotation entry 0 in the panel certificates modulo 7. -/
noncomputable def e7x0 : Entry := ⟨((105,0,0),(0,0,-105),(0,105,0)),0,0,0⟩
/-- Rotation entry 1 in the panel certificates modulo 7. -/
noncomputable def e7x1 : Entry := ⟨((0,0,-105),(-105,0,0),(0,-105,0)),0,0,0⟩
/-- Rotation entry 2 in the panel certificates modulo 7. -/
noncomputable def e7x2 : Entry := ⟨((70,-35,70),(-35,70,70),(70,70,-35)),1,0,0⟩
/-- Rotation entry 3 in the panel certificates modulo 7. -/
noncomputable def e7x3 : Entry := ⟨((70,-70,-35),(35,70,-70),(70,35,70)),3,0,0⟩
/-- Rotation entry 4 in the panel certificates modulo 7. -/
noncomputable def e7x4 : Entry := ⟨((35,70,70),(-70,-35,70),(70,-70,35)),4,0,0⟩
/-- Rotation entry 5 in the panel certificates modulo 7. -/
noncomputable def e7x5 : Entry := ⟨((63,84,0),(-84,63,0),(0,0,105)),0,1,0⟩
/-- Rotation entry 6 in the panel certificates modulo 7. -/
noncomputable def e7x6 : Entry := ⟨((63,0,84),(0,-105,0),(84,0,-63)),0,2,0⟩
/-- Rotation entry 7 in the panel certificates modulo 7. -/
noncomputable def e7x7 : Entry := ⟨((84,63,0),(-63,84,0),(0,0,-105)),0,4,0⟩
/-- Rotation entry 8 in the panel certificates modulo 7. -/
noncomputable def e7x8 : Entry := ⟨((105,0,0),(0,-63,-84),(0,-84,63)),0,5,0⟩
/-- Rotation entry 9 in the panel certificates modulo 7. -/
noncomputable def e7x9 : Entry := ⟨((45,90,30),(-90,30,45),(30,-45,90)),0,0,1⟩
/-- Rotation entry 10 in the panel certificates modulo 7. -/
noncomputable def e7x10 : Entry := ⟨((30,90,45),(-90,45,-30),(45,30,-90)),0,0,2⟩
/-- Rotation entry 11 in the panel certificates modulo 7. -/
noncomputable def e7x11 : Entry := ⟨((30,-90,-45),(45,-30,90),(90,45,-30)),0,0,3⟩
/-- Rotation entry 12 in the panel certificates modulo 7. -/
noncomputable def e7x12 : Entry := ⟨((90,30,45),(-45,90,30),(30,45,-90)),0,0,4⟩
/-- Rotation entry 13 in the panel certificates modulo 7. -/
noncomputable def e7x13 : Entry := ⟨((45,30,90),(-30,-90,45),(90,-45,-30)),0,0,6⟩
/-- Rotation entry 14 in the panel certificates modulo 7. -/
noncomputable def e7x14 : Entry := ⟨((90,45,30),(30,-90,45),(45,-30,-90)),0,0,7⟩
/-- Rotation entry 15 in the panel certificates modulo 7. -/
noncomputable def e7x15 : Entry := ⟨((45,90,-30),(30,-45,-90),(90,-30,45)),0,0,8⟩
/-- Rotation entry 16 in the panel certificates modulo 7. -/
noncomputable def e7x16 : Entry := ⟨((70,-70,-35),(70,35,70),(35,70,-70)),3,0,0⟩
/-- Rotation entry 17 in the panel certificates modulo 7. -/
noncomputable def e7x17 : Entry := ⟨((0,-84,-63),(0,-63,84),(105,0,0)),0,6,0⟩
/-- Rotation entry 18 in the panel certificates modulo 7. -/
noncomputable def e7x18 : Entry := ⟨((90,45,-30),(-30,90,45),(45,-30,90)),0,0,3⟩
/-- Rotation entry 19 in the panel certificates modulo 7. -/
noncomputable def e7x19 : Entry := ⟨((-30,-45,-90),(45,-90,30),(90,30,-45)),0,0,5⟩
/-- Rotation entry 20 in the panel certificates modulo 7. -/
noncomputable def e7x20 : Entry := ⟨((-35,70,-70),(-70,-70,-35),(70,-35,-70)),2,0,0⟩
/-- Rotation entry 21 in the panel certificates modulo 7. -/
noncomputable def e7x21 : Entry := ⟨((-30,-45,-90),(-45,90,-30),(90,30,-45)),0,0,5⟩
/-- Rotation entry 22 in the panel certificates modulo 7. -/
noncomputable def e7x22 : Entry := ⟨((-105,0,0),(0,0,-105),(0,105,0)),0,0,0⟩
/-- Rotation entry 23 in the panel certificates modulo 7. -/
noncomputable def e7x23 : Entry := ⟨((0,0,-105),(105,0,0),(0,-105,0)),0,0,0⟩
/-- Rotation entry 24 in the panel certificates modulo 7. -/
noncomputable def e7x24 : Entry := ⟨((-35,70,70),(70,-35,70),(-70,-70,35)),1,0,0⟩
/-- Rotation entry 25 in the panel certificates modulo 7. -/
noncomputable def e7x25 : Entry := ⟨((-70,-70,-35),(-35,70,-70),(-70,35,70)),2,0,0⟩
/-- Rotation entry 26 in the panel certificates modulo 7. -/
noncomputable def e7x26 : Entry := ⟨((-70,-35,70),(35,70,70),(-70,70,-35)),4,0,0⟩
/-- Rotation entry 27 in the panel certificates modulo 7. -/
noncomputable def e7x27 : Entry := ⟨((-84,63,0),(63,84,0),(0,0,-105)),0,1,0⟩
/-- Rotation entry 28 in the panel certificates modulo 7. -/
noncomputable def e7x28 : Entry := ⟨((-63,0,84),(0,-105,0),(-84,0,-63)),0,3,0⟩
/-- Rotation entry 29 in the panel certificates modulo 7. -/
noncomputable def e7x29 : Entry := ⟨((-63,84,0),(84,63,0),(0,0,105)),0,4,0⟩
/-- Rotation entry 30 in the panel certificates modulo 7. -/
noncomputable def e7x30 : Entry := ⟨((-105,0,0),(0,-63,-84),(0,-84,63)),0,5,0⟩
/-- Rotation entry 31 in the panel certificates modulo 7. -/
noncomputable def e7x31 : Entry := ⟨((-90,30,45),(45,90,30),(-30,45,-90)),0,0,1⟩
/-- Rotation entry 32 in the panel certificates modulo 7. -/
noncomputable def e7x32 : Entry := ⟨((-30,-90,-45),(-45,-30,90),(-90,45,-30)),0,0,2⟩
/-- Rotation entry 33 in the panel certificates modulo 7. -/
noncomputable def e7x33 : Entry := ⟨((-30,90,45),(90,45,-30),(-45,30,-90)),0,0,3⟩
/-- Rotation entry 34 in the panel certificates modulo 7. -/
noncomputable def e7x34 : Entry := ⟨((-45,90,30),(90,30,45),(-30,-45,90)),0,0,4⟩
/-- Rotation entry 35 in the panel certificates modulo 7. -/
noncomputable def e7x35 : Entry := ⟨((-45,90,-30),(-30,-45,-90),(-90,-30,45)),0,0,5⟩
/-- Rotation entry 36 in the panel certificates modulo 7. -/
noncomputable def e7x36 : Entry := ⟨((-90,45,30),(-30,-90,45),(-45,-30,-90)),0,0,6⟩
/-- Rotation entry 37 in the panel certificates modulo 7. -/
noncomputable def e7x37 : Entry := ⟨((-45,30,90),(30,-90,45),(-90,-45,-30)),0,0,7⟩
/-- Rotation entry 38 in the panel certificates modulo 7. -/
noncomputable def e7x38 : Entry := ⟨((-70,-70,-35),(-70,35,70),(-35,70,-70)),2,0,0⟩
/-- Rotation entry 39 in the panel certificates modulo 7. -/
noncomputable def e7x39 : Entry := ⟨((0,-84,-63),(0,-63,84),(-105,0,0)),0,6,0⟩
/-- Rotation entry 40 in the panel certificates modulo 7. -/
noncomputable def e7x40 : Entry := ⟨((-90,45,-30),(30,90,45),(-45,-30,90)),0,0,2⟩
/-- Rotation entry 41 in the panel certificates modulo 7. -/
noncomputable def e7x41 : Entry := ⟨((30,-45,-90),(45,90,-30),(-90,30,-45)),0,0,8⟩
/-- Rotation entry 42 in the panel certificates modulo 7. -/
noncomputable def e7x42 : Entry := ⟨((35,70,-70),(70,-70,-35),(-70,-35,-70)),3,0,0⟩
/-- Rotation entry 43 in the panel certificates modulo 7. -/
noncomputable def e7x43 : Entry := ⟨((70,70,-35),(35,-70,-70),(-70,35,-70)),1,0,0⟩
/-- Rotation entry 44 in the panel certificates modulo 7. -/
noncomputable def e7x44 : Entry := ⟨((-70,70,-35),(-35,-70,-70),(70,35,-70)),4,0,0⟩
/-- Rotation entry 45 in the panel certificates modulo 7. -/
noncomputable def e7x45 : Entry := ⟨((35,-70,-70),(70,70,-35),(70,-35,70)),1,0,0⟩
/-- Rotation entry 46 in the panel certificates modulo 7. -/
noncomputable def e7x46 : Entry := ⟨((0,-105,0),(-63,0,84),(84,0,63)),0,3,0⟩
/-- Rotation entry 47 in the panel certificates modulo 7. -/
noncomputable def e7x47 : Entry := ⟨((90,-30,-45),(45,90,30),(-30,45,-90)),0,0,1⟩
/-- Rotation entry 48 in the panel certificates modulo 7. -/
noncomputable def e7x48 : Entry := ⟨((45,-90,30),(-30,-45,-90),(-90,-30,45)),0,0,5⟩
/-- Rotation entry 49 in the panel certificates modulo 7. -/
noncomputable def e7x49 : Entry := ⟨((-30,-90,45),(-90,45,30),(45,30,90)),0,0,6⟩
/-- Rotation entry 50 in the panel certificates modulo 7. -/
noncomputable def e7x50 : Entry := ⟨((30,-90,45),(-45,30,90),(90,45,30)),0,0,7⟩
/-- Rotation entry 51 in the panel certificates modulo 7. -/
noncomputable def e7x51 : Entry := ⟨((-45,-90,30),(30,-45,-90),(90,-30,45)),0,0,8⟩
/-- Rotation entry 52 in the panel certificates modulo 7. -/
noncomputable def e7x52 : Entry := ⟨((-77,-70,14),(-14,35,98),(70,-70,35)),4,2,0⟩
/-- Rotation entry 53 in the panel certificates modulo 7. -/
noncomputable def e7x53 : Entry := ⟨((55,-80,-40),(-80,-65,20),(40,-20,95)),2,0,2⟩
/-- Rotation entry 54 in the panel certificates modulo 7. -/
noncomputable def e7x54 : Entry := ⟨((25,-100,20),(-100,-20,25),(-20,-25,-100)),4,0,2⟩
/-- Rotation entry 55 in the panel certificates modulo 7. -/
noncomputable def e7x55 : Entry := ⟨((80,-20,-65),(-40,-95,-20),(55,-40,80)),4,0,4⟩
/-- Rotation entry 56 in the panel certificates modulo 7. -/
noncomputable def e7x56 : Entry := ⟨((45,-90,-30),(-54,3,-90),(78,54,-45)),0,1,4⟩
/-- Rotation entry 57 in the panel certificates modulo 7. -/
noncomputable def e7x57 : Entry := ⟨((90,30,45),(-54,45,78),(3,-90,54)),0,2,4⟩
/-- Rotation entry 58 in the panel certificates modulo 7. -/
noncomputable def e7x58 : Entry := ⟨((-18,-51,90),(-30,90,45),(99,18,30)),0,4,3⟩
/-- Rotation entry 59 in the panel certificates modulo 7. -/
noncomputable def e7x59 : Entry := ⟨((45,-30,90),(-90,18,51),(-30,-99,-18)),0,6,3⟩
/-- Rotation entry 60 in the panel certificates modulo 7. -/
noncomputable def e7x60 : Entry := ⟨((70,35,70),(70,-70,-35),(-35,-70,70)),3,0,0⟩
/-- Rotation entry 61 in the panel certificates modulo 7. -/
noncomputable def e7x61 : Entry := ⟨((0,0,105),(-84,63,0),(63,84,0)),0,1,0⟩
/-- Rotation entry 62 in the panel certificates modulo 7. -/
noncomputable def e7x62 : Entry := ⟨((-45,-30,90),(-30,-90,-45),(90,-45,30)),0,0,2⟩
/-- Rotation entry 63 in the panel certificates modulo 7. -/
noncomputable def e7x63 : Entry := ⟨((-30,-90,45),(45,30,90),(-90,45,30)),0,0,6⟩
/-- Rotation entry 64 in the panel certificates modulo 7. -/
noncomputable def e7x64 : Entry := ⟨((-14,-98,35),(70,-35,-70),(-77,-14,-70)),2,4,0⟩
/-- Rotation entry 65 in the panel certificates modulo 7. -/
noncomputable def e7x65 : Entry := ⟨((80,-55,40),(20,-40,-95),(65,80,-20)),2,0,4⟩
/-- Rotation entry 66 in the panel certificates modulo 7. -/
noncomputable def e7x66 : Entry := ⟨((-35,-70,-70),(-70,70,-35),(-70,-35,70)),4,0,0⟩
/-- Rotation entry 67 in the panel certificates modulo 7. -/
noncomputable def e7x67 : Entry := ⟨((-100,-25,-20),(-25,20,100),(20,-100,25)),2,0,1⟩
/-- Rotation entry 68 in the panel certificates modulo 7. -/
noncomputable def e7x68 : Entry := ⟨((18,-51,90),(30,90,45),(-99,18,30)),0,1,2⟩
/-- Rotation entry 69 in the panel certificates modulo 7. -/
noncomputable def e7x69 : Entry := ⟨((54,-3,-90),(78,54,45),(45,-90,30)),0,1,5⟩
/-- Rotation entry 70 in the panel certificates modulo 7. -/
noncomputable def e7x70 : Entry := ⟨((-78,-45,-54),(45,30,-90),(54,-90,-3)),0,2,2⟩
/-- Rotation entry 71 in the panel certificates modulo 7. -/
noncomputable def e7x71 : Entry := ⟨((-18,-30,-99),(-90,-45,30),(51,-90,18)),0,2,3⟩
/-- Rotation entry 72 in the panel certificates modulo 7. -/
noncomputable def e7x72 : Entry := ⟨((18,-99,30),(-51,18,90),(-90,-30,-45)),0,4,4⟩
/-- Rotation entry 73 in the panel certificates modulo 7. -/
noncomputable def e7x73 : Entry := ⟨((51,-18,90),(90,30,-45),(18,-99,-30)),0,4,5⟩
/-- Rotation entry 74 in the panel certificates modulo 7. -/
noncomputable def e7x74 : Entry := ⟨((-45,-30,90),(90,18,51),(30,-99,-18)),0,6,2⟩
/-- Rotation entry 75 in the panel certificates modulo 7. -/
noncomputable def e7x75 : Entry := ⟨((45,-90,-30),(90,51,-18),(-30,18,-99)),0,6,4⟩
/-- Rotation entry 76 in the panel certificates modulo 7. -/
noncomputable def e7x76 : Entry := ⟨((-70,35,70),(-70,-70,-35),(35,-70,70)),2,0,0⟩
/-- Rotation entry 77 in the panel certificates modulo 7. -/
noncomputable def e7x77 : Entry := ⟨((0,0,105),(84,63,0),(-63,84,0)),0,4,0⟩
/-- Rotation entry 78 in the panel certificates modulo 7. -/
noncomputable def e7x78 : Entry := ⟨((0,-63,84),(0,-84,-63),(-105,0,0)),0,6,0⟩
/-- Rotation entry 79 in the panel certificates modulo 7. -/
noncomputable def e7x79 : Entry := ⟨((95,-20,40),(40,80,-55),(20,-65,-80)),4,0,1⟩
/-- Rotation entry 80 in the panel certificates modulo 7. -/
noncomputable def e7x80 : Entry := ⟨((70,-70,35),(-70,-77,-14),(35,-14,-98)),4,6,0⟩
/-- Rotation entry 81 in the panel certificates modulo 7. -/
noncomputable def e7x81 : Entry := ⟨((-45,-90,-30),(-90,51,-18),(30,18,-99)),0,6,1⟩
/-- Rotation entry 82 in the panel certificates modulo 7. -/
noncomputable def e7x82 : Entry := ⟨((89,20,52),(-52,65,64),(20,80,-65)),2,2,3⟩
/-- Rotation entry 83 in the panel certificates modulo 7. -/
noncomputable def e7x83 : Entry := ⟨((78,-45,-54),(-45,30,-90),(-54,-90,-3)),0,3,3⟩
/-- Rotation entry 84 in the panel certificates modulo 7. -/
noncomputable def e7x84 : Entry := ⟨((30,-90,45),(90,45,30),(-45,30,90)),0,0,7⟩
/-- Rotation entry 85 in the panel certificates modulo 7. -/
noncomputable def e7x85 : Entry := ⟨((-4,40,97),(-103,-20,4),(20,-95,40)),4,3,3⟩
/-- Rotation entry 86 in the panel certificates modulo 7. -/
noncomputable def e7x86 : Entry := ⟨((45,-30,90),(30,-90,-45),(-90,-45,30)),0,0,3⟩
/-- Rotation entry 87 in the panel certificates modulo 7. -/
noncomputable def e7x87 : Entry := ⟨((77,-70,14),(14,35,98),(-70,-70,35)),1,3,0⟩
/-- Rotation entry 88 in the panel certificates modulo 7. -/
noncomputable def e7x88 : Entry := ⟨((-95,-20,40),(-40,80,-55),(-20,-65,-80)),1,0,4⟩
/-- Rotation entry 89 in the panel certificates modulo 7. -/
noncomputable def e7x89 : Entry := ⟨((-68,25,76),(1,100,-32),(80,20,65)),1,2,1⟩
/-- Rotation entry 90 in the panel certificates modulo 7. -/
noncomputable def e7x90 : Entry := ⟨((0,-105,0),(63,0,84),(-84,0,63)),0,2,0⟩
/-- Rotation entry 91 in the panel certificates modulo 7. -/
noncomputable def e7x91 : Entry := ⟨((14,-98,35),(-70,-35,-70),(77,-14,-70)),3,1,0⟩
/-- Rotation entry 92 in the panel certificates modulo 7. -/
noncomputable def e7x92 : Entry := ⟨((-80,-55,40),(-20,-40,-95),(-65,80,-20)),3,0,1⟩
/-- Rotation entry 93 in the panel certificates modulo 7. -/
noncomputable def e7x93 : Entry := ⟨((100,-25,-20),(25,20,100),(-20,-100,25)),3,0,4⟩
/-- Rotation entry 94 in the panel certificates modulo 7. -/
noncomputable def e7x94 : Entry := ⟨((-18,-99,30),(51,18,90),(90,-30,-45)),0,1,1⟩
/-- Rotation entry 95 in the panel certificates modulo 7. -/
noncomputable def e7x95 : Entry := ⟨((-70,-70,35),(70,-77,-14),(-35,-14,-98)),1,6,0⟩
/-- Rotation entry 96 in the panel certificates modulo 7. -/
noncomputable def e7x96 : Entry := ⟨((-80,-20,-65),(40,-95,-20),(-55,-40,80)),1,0,1⟩
/-- Rotation entry 97 in the panel certificates modulo 7. -/
noncomputable def e7x97 : Entry := ⟨((-89,20,52),(52,65,64),(-20,80,-65)),3,3,2⟩
/-- Rotation entry 98 in the panel certificates modulo 7. -/
noncomputable def e7x98 : Entry := ⟨((0,-63,84),(0,-84,-63),(105,0,0)),0,6,0⟩
/-- Rotation entry 99 in the panel certificates modulo 7. -/
noncomputable def e7x99 : Entry := ⟨((-90,-30,-45),(-45,90,30),(30,45,-90)),0,0,4⟩
/-- Rotation entry 100 in the panel certificates modulo 7. -/
noncomputable def e7x100 : Entry := ⟨((-51,-18,90),(-90,30,-45),(-18,-99,-30)),0,1,8⟩
/-- Rotation entry 101 in the panel certificates modulo 7. -/
noncomputable def e7x101 : Entry := ⟨((-90,30,45),(54,45,78),(-3,-90,54)),0,3,1⟩
/-- Rotation entry 102 in the panel certificates modulo 7. -/
noncomputable def e7x102 : Entry := ⟨((18,-30,-99),(90,-45,30),(-51,-90,18)),0,3,2⟩
/-- Rotation entry 103 in the panel certificates modulo 7. -/
noncomputable def e7x103 : Entry := ⟨((-45,-90,-30),(54,3,-90),(-78,54,-45)),0,4,1⟩
/-- Rotation entry 104 in the panel certificates modulo 7. -/
noncomputable def e7x104 : Entry := ⟨((-54,-3,-90),(-78,54,45),(-45,-90,30)),0,4,8⟩
/-- Rotation entry 105 in the panel certificates modulo 7. -/
noncomputable def e7x105 : Entry := ⟨((-25,-100,20),(100,-20,25),(20,-25,-100)),1,0,3⟩
/-- Rotation entry 106 in the panel certificates modulo 7. -/
noncomputable def e7x106 : Entry := ⟨((-55,-80,-40),(80,-65,20),(-40,-20,95)),3,0,3⟩
/-- Rotation entry 107 in the panel certificates modulo 7. -/
noncomputable def e7x107 : Entry := ⟨((45,90,30),(90,-30,-45),(30,-45,90)),0,0,1⟩
/-- Rotation entry 108 in the panel certificates modulo 7. -/
noncomputable def e7x108 : Entry := ⟨((-45,90,30),(-90,-30,-45),(-30,-45,90)),0,0,4⟩
/-- Rotation entry 109 in the panel certificates modulo 7. -/
noncomputable def e7x109 : Entry := ⟨((-70,14,77),(-70,35,-70),(35,98,14)),1,5,0⟩
/-- Rotation entry 110 in the panel certificates modulo 7. -/
noncomputable def e7x110 : Entry := ⟨((70,14,77),(70,35,-70),(-35,98,14)),4,5,0⟩
/-- Rotation entry 111 in the panel certificates modulo 7. -/
noncomputable def e7x111 : Entry := ⟨((20,-40,95),(80,-55,-40),(65,80,20)),1,0,5⟩
/-- Rotation entry 112 in the panel certificates modulo 7. -/
noncomputable def e7x112 : Entry := ⟨((-20,-40,95),(-80,-55,-40),(-65,80,20)),4,0,8⟩
/-- Rotation entry 113 in the panel certificates modulo 7. -/
noncomputable def e7x113 : Entry := ⟨((-65,20,80),(-20,95,-40),(80,40,55)),4,0,3⟩
/-- Rotation entry 114 in the panel certificates modulo 7. -/
noncomputable def e7x114 : Entry := ⟨((-18,-30,99),(-51,90,18),(-90,-45,-30)),0,3,7⟩
/-- Rotation entry 115 in the panel certificates modulo 7. -/
noncomputable def e7x115 : Entry := ⟨((65,20,80),(20,95,-40),(-80,40,55)),1,0,2⟩
/-- Rotation entry 116 in the panel certificates modulo 7. -/
noncomputable def e7x116 : Entry := ⟨((18,-30,99),(51,90,18),(90,-45,-30)),0,2,6⟩
/-- Rotation entry 117 in the panel certificates modulo 7. -/
noncomputable def e7x117 : Entry := ⟨((84,0,-63),(0,105,0),(-63,0,-84)),0,2,0⟩
/-- Rotation entry 118 in the panel certificates modulo 7. -/
noncomputable def e7x118 : Entry := ⟨((84,63,0),(0,0,105),(63,-84,0)),0,4,0⟩
/-- Rotation entry 119 in the panel certificates modulo 7. -/
noncomputable def e7x119 : Entry := ⟨((70,70,35),(-35,-14,98),(70,-77,14)),2,5,0⟩
/-- Rotation entry 120 in the panel certificates modulo 7. -/
noncomputable def e7x120 : Entry := ⟨((77,-14,-70),(-70,-35,-70),(14,-98,35)),3,1,0⟩
/-- Rotation entry 121 in the panel certificates modulo 7. -/
noncomputable def e7x121 : Entry := ⟨((70,35,-70),(70,14,77),(35,-98,-14)),4,5,0⟩
/-- Rotation entry 122 in the panel certificates modulo 7. -/
noncomputable def e7x122 : Entry := ⟨((35,98,-14),(-70,35,70),(-70,14,-77)),2,6,0⟩
/-- Rotation entry 123 in the panel certificates modulo 7. -/
noncomputable def e7x123 : Entry := ⟨((80,-65,20),(-55,-80,-40),(40,20,-95)),3,0,3⟩
/-- Rotation entry 124 in the panel certificates modulo 7. -/
noncomputable def e7x124 : Entry := ⟨((55,-40,-80),(-40,-95,20),(80,-20,65)),3,0,5⟩
/-- Rotation entry 125 in the panel certificates modulo 7. -/
noncomputable def e7x125 : Entry := ⟨((-84,63,0),(0,0,105),(-63,-84,0)),0,1,0⟩
/-- Rotation entry 126 in the panel certificates modulo 7. -/
noncomputable def e7x126 : Entry := ⟨((-84,0,-63),(0,105,0),(63,0,-84)),0,3,0⟩
/-- Rotation entry 127 in the panel certificates modulo 7. -/
noncomputable def e7x127 : Entry := ⟨((-70,35,-70),(-70,14,77),(-35,-98,-14)),1,5,0⟩
/-- Rotation entry 128 in the panel certificates modulo 7. -/
noncomputable def e7x128 : Entry := ⟨((-77,-14,-70),(70,-35,-70),(-14,-98,35)),2,4,0⟩
/-- Rotation entry 129 in the panel certificates modulo 7. -/
noncomputable def e7x129 : Entry := ⟨((-70,70,35),(35,-14,98),(-70,-77,14)),3,5,0⟩
/-- Rotation entry 130 in the panel certificates modulo 7. -/
noncomputable def e7x130 : Entry := ⟨((-35,98,-14),(70,35,70),(70,14,-77)),3,6,0⟩
/-- Rotation entry 131 in the panel certificates modulo 7. -/
noncomputable def e7x131 : Entry := ⟨((-80,-65,20),(55,-80,-40),(-40,20,-95)),2,0,2⟩
/-- Rotation entry 132 in the panel certificates modulo 7. -/
noncomputable def e7x132 : Entry := ⟨((-55,-40,-80),(40,-95,20),(-80,-20,65)),2,0,8⟩
/-- Rotation entry 133 in the panel certificates modulo 7. -/
noncomputable def e7x133 : Entry := ⟨((100,-20,-25),(-20,25,-100),(-25,-100,-20)),2,0,7⟩
/-- Rotation entry 134 in the panel certificates modulo 7. -/
noncomputable def e7x134 : Entry := ⟨((-70,-35,70),(-14,98,35),(77,-14,70)),4,1,0⟩
/-- Rotation entry 135 in the panel certificates modulo 7. -/
noncomputable def e7x135 : Entry := ⟨((-18,-99,30),(51,18,90),(-90,30,45)),0,1,1⟩
/-- Rotation entry 136 in the panel certificates modulo 7. -/
noncomputable def e7x136 : Entry := ⟨((-20,40,95),(65,80,-20),(80,-55,40)),2,0,4⟩
/-- Rotation entry 137 in the panel certificates modulo 7. -/
noncomputable def e7x137 : Entry := ⟨((80,-65,-20),(40,20,95),(-55,-80,40)),4,0,7⟩
/-- Rotation entry 138 in the panel certificates modulo 7. -/
noncomputable def e7x138 : Entry := ⟨((78,-45,54),(45,-30,-90),(-54,-90,3)),0,2,7⟩
/-- Rotation entry 139 in the panel certificates modulo 7. -/
noncomputable def e7x139 : Entry := ⟨((90,-30,-45),(54,45,78),(-3,-90,54)),0,3,1⟩
/-- Rotation entry 140 in the panel certificates modulo 7. -/
noncomputable def e7x140 : Entry := ⟨((-80,-65,-20),(-40,20,95),(55,-80,40)),1,0,6⟩
/-- Rotation entry 141 in the panel certificates modulo 7. -/
noncomputable def e7x141 : Entry := ⟨((20,40,95),(-65,80,-20),(-80,-55,40)),3,0,1⟩
/-- Rotation entry 142 in the panel certificates modulo 7. -/
noncomputable def e7x142 : Entry := ⟨((-90,-30,-45),(-54,45,78),(3,-90,54)),0,2,4⟩
/-- Rotation entry 143 in the panel certificates modulo 7. -/
noncomputable def e7x143 : Entry := ⟨((-78,-45,54),(-45,-30,-90),(54,-90,3)),0,3,6⟩
/-- Rotation entry 144 in the panel certificates modulo 7. -/
noncomputable def e7x144 : Entry := ⟨((70,-35,70),(14,98,35),(-77,-14,70)),1,4,0⟩
/-- Rotation entry 145 in the panel certificates modulo 7. -/
noncomputable def e7x145 : Entry := ⟨((18,-99,30),(-51,18,90),(90,30,45)),0,4,4⟩
/-- Rotation entry 146 in the panel certificates modulo 7. -/
noncomputable def e7x146 : Entry := ⟨((-100,-20,-25),(20,25,-100),(25,-100,-20)),3,0,6⟩
/-- Rotation entry 147 in the panel certificates modulo 7. -/
noncomputable def e7x147 : Entry := ⟨((0,105,0),(-84,0,-63),(-63,0,84)),0,3,0⟩
/-- Rotation entry 148 in the panel certificates modulo 7. -/
noncomputable def e7x148 : Entry := ⟨((35,70,70),(-14,77,-70),(98,-14,-35)),4,4,0⟩
/-- Rotation entry 149 in the panel certificates modulo 7. -/
noncomputable def e7x149 : Entry := ⟨((99,18,-30),(-30,90,-45),(18,51,90)),0,4,7⟩
/-- Rotation entry 150 in the panel certificates modulo 7. -/
noncomputable def e7x150 : Entry := ⟨((-40,20,95),(-80,-65,-20),(-55,80,-40)),1,0,6⟩
/-- Rotation entry 151 in the panel certificates modulo 7. -/
noncomputable def e7x151 : Entry := ⟨((99,30,18),(18,-90,51),(-30,45,90)),0,3,8⟩
/-- Rotation entry 152 in the panel certificates modulo 7. -/
noncomputable def e7x152 : Entry := ⟨((0,105,0),(84,0,-63),(63,0,84)),0,2,0⟩
/-- Rotation entry 153 in the panel certificates modulo 7. -/
noncomputable def e7x153 : Entry := ⟨((-35,70,70),(14,77,-70),(-98,-14,-35)),1,1,0⟩
/-- Rotation entry 154 in the panel certificates modulo 7. -/
noncomputable def e7x154 : Entry := ⟨((78,54,45),(54,-3,-90),(-45,90,-30)),0,1,5⟩
/-- Rotation entry 155 in the panel certificates modulo 7. -/
noncomputable def e7x155 : Entry := ⟨((40,20,95),(80,-65,-20),(55,80,-40)),4,0,7⟩
/-- Rotation entry 156 in the panel certificates modulo 7. -/
noncomputable def e7x156 : Entry := ⟨((-99,30,18),(-18,-90,51),(30,45,90)),0,2,5⟩
/-- Rotation entry 157 in the panel certificates modulo 7. -/
noncomputable def e7x157 : Entry := ⟨((0,105,0),(0,0,105),(105,0,0)),0,0,0⟩
/-- Rotation entry 158 in the panel certificates modulo 7. -/
noncomputable def e7x158 : Entry := ⟨((0,0,105),(0,105,0),(105,0,0)),0,0,0⟩
/-- Rotation entry 159 in the panel certificates modulo 7. -/
noncomputable def e7x159 : Entry := ⟨((35,-70,-70),(-70,35,-70),(-70,-70,35)),1,0,0⟩
/-- Rotation entry 160 in the panel certificates modulo 7. -/
noncomputable def e7x160 : Entry := ⟨((70,70,35),(-70,35,70),(35,-70,70)),2,0,0⟩
/-- Rotation entry 161 in the panel certificates modulo 7. -/
noncomputable def e7x161 : Entry := ⟨((70,35,70),(-70,70,35),(35,70,-70)),3,0,0⟩
/-- Rotation entry 162 in the panel certificates modulo 7. -/
noncomputable def e7x162 : Entry := ⟨((70,35,-70),(-35,-70,-70),(-70,70,-35)),4,0,0⟩
/-- Rotation entry 163 in the panel certificates modulo 7. -/
noncomputable def e7x163 : Entry := ⟨((0,0,-105),(63,84,0),(84,-63,0)),0,1,0⟩
/-- Rotation entry 164 in the panel certificates modulo 7. -/
noncomputable def e7x164 : Entry := ⟨((0,-105,0),(63,0,84),(84,0,-63)),0,2,0⟩
/-- Rotation entry 165 in the panel certificates modulo 7. -/
noncomputable def e7x165 : Entry := ⟨((105,0,0),(0,-84,63),(0,-63,-84)),0,5,0⟩
/-- Rotation entry 166 in the panel certificates modulo 7. -/
noncomputable def e7x166 : Entry := ⟨((105,0,0),(0,63,-84),(0,-84,-63)),0,6,0⟩
/-- Rotation entry 167 in the panel certificates modulo 7. -/
noncomputable def e7x167 : Entry := ⟨((90,-30,-45),(45,90,30),(30,-45,90)),0,0,1⟩
/-- Rotation entry 168 in the panel certificates modulo 7. -/
noncomputable def e7x168 : Entry := ⟨((90,-45,30),(-45,-30,90),(-30,-90,-45)),0,0,2⟩
/-- Rotation entry 169 in the panel certificates modulo 7. -/
noncomputable def e7x169 : Entry := ⟨((90,30,-45),(-45,90,-30),(-30,-45,-90)),0,0,5⟩
/-- Rotation entry 170 in the panel certificates modulo 7. -/
noncomputable def e7x170 : Entry := ⟨((90,-45,-30),(45,30,90),(30,90,-45)),0,0,6⟩
/-- Rotation entry 171 in the panel certificates modulo 7. -/
noncomputable def e7x171 : Entry := ⟨((35,-70,70),(-98,-35,14),(14,-70,-77)),2,3,0⟩
/-- Rotation entry 172 in the panel certificates modulo 7. -/
noncomputable def e7x172 : Entry := ⟨((35,70,-70),(-98,14,-35),(14,-77,-70)),3,4,0⟩
/-- Rotation entry 173 in the panel certificates modulo 7. -/
noncomputable def e7x173 : Entry := ⟨((14,70,-77),(35,70,70),(98,-35,-14)),4,3,0⟩
/-- Rotation entry 174 in the panel certificates modulo 7. -/
noncomputable def e7x174 : Entry := ⟨((14,-77,70),(35,70,70),(98,-14,-35)),4,4,0⟩
/-- Rotation entry 175 in the panel certificates modulo 7. -/
noncomputable def e7x175 : Entry := ⟨((20,80,-65),(-40,-55,-80),(95,-40,-20)),2,0,3⟩
/-- Rotation entry 176 in the panel certificates modulo 7. -/
noncomputable def e7x176 : Entry := ⟨((80,-55,40),(65,80,-20),(20,-40,-95)),2,0,4⟩
/-- Rotation entry 177 in the panel certificates modulo 7. -/
noncomputable def e7x177 : Entry := ⟨((100,-20,-25),(-20,25,-100),(25,100,20)),2,0,7⟩
/-- Rotation entry 178 in the panel certificates modulo 7. -/
noncomputable def e7x178 : Entry := ⟨((100,-25,-20),(-20,-100,25),(25,20,100)),3,0,4⟩
/-- Rotation entry 179 in the panel certificates modulo 7. -/
noncomputable def e7x179 : Entry := ⟨((20,-95,-40),(-80,-40,55),(65,-20,80)),3,0,7⟩
/-- Rotation entry 180 in the panel certificates modulo 7. -/
noncomputable def e7x180 : Entry := ⟨((20,-65,80),(-40,-80,-55),(95,-20,-40)),3,0,8⟩
/-- Rotation entry 181 in the panel certificates modulo 7. -/
noncomputable def e7x181 : Entry := ⟨((70,-70,35),(-35,-70,-70),(-70,-35,70)),4,0,0⟩
/-- Rotation entry 182 in the panel certificates modulo 7. -/
noncomputable def e7x182 : Entry := ⟨((0,-105,0),(-63,0,84),(-84,0,-63)),0,3,0⟩
/-- Rotation entry 183 in the panel certificates modulo 7. -/
noncomputable def e7x183 : Entry := ⟨((0,0,-105),(-63,84,0),(-84,-63,0)),0,4,0⟩
/-- Rotation entry 184 in the panel certificates modulo 7. -/
noncomputable def e7x184 : Entry := ⟨((-35,-70,-70),(70,-70,35),(70,35,-70)),4,0,0⟩
/-- Rotation entry 185 in the panel certificates modulo 7. -/
noncomputable def e7x185 : Entry := ⟨((30,45,-90),(-90,-30,-45),(-45,90,30)),0,0,4⟩
/-- Rotation entry 186 in the panel certificates modulo 7. -/
noncomputable def e7x186 : Entry := ⟨((70,-14,77),(-35,-98,14),(70,-35,-70)),2,6,0⟩
/-- Rotation entry 187 in the panel certificates modulo 7. -/
noncomputable def e7x187 : Entry := ⟨((40,20,-95),(55,80,40),(-80,65,-20)),3,0,3⟩
/-- Rotation entry 188 in the panel certificates modulo 7. -/
noncomputable def e7x188 : Entry := ⟨((90,45,30),(-18,-30,99),(51,-90,-18)),0,3,7⟩
/-- Rotation entry 189 in the panel certificates modulo 7. -/
noncomputable def e7x189 : Entry := ⟨((-35,-70,-70),(70,35,-70),(70,-70,35)),4,0,0⟩
/-- Rotation entry 190 in the panel certificates modulo 7. -/
noncomputable def e7x190 : Entry := ⟨((30,-90,45),(-90,-45,-30),(-45,30,90)),0,0,7⟩
/-- Rotation entry 191 in the panel certificates modulo 7. -/
noncomputable def e7x191 : Entry := ⟨((70,77,-14),(-35,14,-98),(70,-70,-35)),3,5,0⟩
/-- Rotation entry 192 in the panel certificates modulo 7. -/
noncomputable def e7x192 : Entry := ⟨((40,-95,20),(55,40,80),(-80,-20,65)),2,0,8⟩
/-- Rotation entry 193 in the panel certificates modulo 7. -/
noncomputable def e7x193 : Entry := ⟨((90,30,45),(-18,99,-30),(51,-18,-90)),0,4,4⟩
/-- Rotation entry 194 in the panel certificates modulo 7. -/
noncomputable def e7x194 : Entry := ⟨((0,105,0),(0,0,105),(-105,0,0)),0,0,0⟩
/-- Rotation entry 195 in the panel certificates modulo 7. -/
noncomputable def e7x195 : Entry := ⟨((0,0,105),(0,105,0),(-105,0,0)),0,0,0⟩
/-- Rotation entry 196 in the panel certificates modulo 7. -/
noncomputable def e7x196 : Entry := ⟨((-70,35,-70),(35,-70,-70),(70,70,-35)),1,0,0⟩
/-- Rotation entry 197 in the panel certificates modulo 7. -/
noncomputable def e7x197 : Entry := ⟨((-70,35,70),(70,70,35),(35,-70,70)),2,0,0⟩
/-- Rotation entry 198 in the panel certificates modulo 7. -/
noncomputable def e7x198 : Entry := ⟨((-70,70,35),(70,35,70),(35,70,-70)),3,0,0⟩
/-- Rotation entry 199 in the panel certificates modulo 7. -/
noncomputable def e7x199 : Entry := ⟨((-105,0,0),(0,-84,63),(0,-63,-84)),0,5,0⟩
/-- Rotation entry 200 in the panel certificates modulo 7. -/
noncomputable def e7x200 : Entry := ⟨((-105,0,0),(0,63,-84),(0,-84,-63)),0,6,0⟩
/-- Rotation entry 201 in the panel certificates modulo 7. -/
noncomputable def e7x201 : Entry := ⟨((-90,-45,30),(45,-30,90),(30,-90,-45)),0,0,3⟩
/-- Rotation entry 202 in the panel certificates modulo 7. -/
noncomputable def e7x202 : Entry := ⟨((-90,-30,-45),(-45,90,30),(-30,-45,90)),0,0,4⟩
/-- Rotation entry 203 in the panel certificates modulo 7. -/
noncomputable def e7x203 : Entry := ⟨((-90,-45,-30),(-45,30,90),(-30,90,-45)),0,0,7⟩
/-- Rotation entry 204 in the panel certificates modulo 7. -/
noncomputable def e7x204 : Entry := ⟨((-90,30,-45),(45,90,-30),(30,-45,-90)),0,0,8⟩
/-- Rotation entry 205 in the panel certificates modulo 7. -/
noncomputable def e7x205 : Entry := ⟨((-14,-77,70),(-35,70,70),(-98,-14,-35)),1,1,0⟩
/-- Rotation entry 206 in the panel certificates modulo 7. -/
noncomputable def e7x206 : Entry := ⟨((-14,70,-77),(-35,70,70),(-98,-35,-14)),1,2,0⟩
/-- Rotation entry 207 in the panel certificates modulo 7. -/
noncomputable def e7x207 : Entry := ⟨((-35,70,-70),(98,14,-35),(-14,-77,-70)),2,1,0⟩
/-- Rotation entry 208 in the panel certificates modulo 7. -/
noncomputable def e7x208 : Entry := ⟨((-35,-70,70),(98,-35,14),(-14,-70,-77)),3,2,0⟩
/-- Rotation entry 209 in the panel certificates modulo 7. -/
noncomputable def e7x209 : Entry := ⟨((-100,-25,-20),(20,-100,25),(-25,20,100)),2,0,1⟩
/-- Rotation entry 210 in the panel certificates modulo 7. -/
noncomputable def e7x210 : Entry := ⟨((-20,-65,80),(40,-80,-55),(-95,-20,-40)),2,0,5⟩
/-- Rotation entry 211 in the panel certificates modulo 7. -/
noncomputable def e7x211 : Entry := ⟨((-20,-95,-40),(80,-40,55),(-65,-20,80)),2,0,6⟩
/-- Rotation entry 212 in the panel certificates modulo 7. -/
noncomputable def e7x212 : Entry := ⟨((-80,-55,40),(-65,80,-20),(-20,-40,-95)),3,0,1⟩
/-- Rotation entry 213 in the panel certificates modulo 7. -/
noncomputable def e7x213 : Entry := ⟨((-20,80,-65),(40,-55,-80),(-95,-40,-20)),3,0,2⟩
/-- Rotation entry 214 in the panel certificates modulo 7. -/
noncomputable def e7x214 : Entry := ⟨((-100,-20,-25),(20,25,-100),(-25,100,20)),3,0,6⟩
/-- Rotation entry 215 in the panel certificates modulo 7. -/
noncomputable def e7x215 : Entry := ⟨((-70,35,70),(70,70,35),(-35,70,-70)),2,0,0⟩
/-- Rotation entry 216 in the panel certificates modulo 7. -/
noncomputable def e7x216 : Entry := ⟨((-70,-70,35),(35,-70,-70),(70,-35,70)),1,0,0⟩
/-- Rotation entry 217 in the panel certificates modulo 7. -/
noncomputable def e7x217 : Entry := ⟨((-70,70,35),(70,35,70),(-35,-70,70)),3,0,0⟩
/-- Rotation entry 218 in the panel certificates modulo 7. -/
noncomputable def e7x218 : Entry := ⟨((35,-70,-70),(-70,-70,35),(-70,35,-70)),1,0,0⟩
/-- Rotation entry 219 in the panel certificates modulo 7. -/
noncomputable def e7x219 : Entry := ⟨((-30,45,-90),(90,-30,-45),(45,90,30)),0,0,1⟩
/-- Rotation entry 220 in the panel certificates modulo 7. -/
noncomputable def e7x220 : Entry := ⟨((-70,-14,77),(35,-98,14),(-70,-35,-70)),3,6,0⟩
/-- Rotation entry 221 in the panel certificates modulo 7. -/
noncomputable def e7x221 : Entry := ⟨((-40,20,-95),(-55,80,40),(80,65,-20)),2,0,2⟩
/-- Rotation entry 222 in the panel certificates modulo 7. -/
noncomputable def e7x222 : Entry := ⟨((-90,45,30),(18,-30,99),(-51,-90,-18)),0,2,6⟩
/-- Rotation entry 223 in the panel certificates modulo 7. -/
noncomputable def e7x223 : Entry := ⟨((-30,-90,45),(90,-45,-30),(45,30,90)),0,0,6⟩
/-- Rotation entry 224 in the panel certificates modulo 7. -/
noncomputable def e7x224 : Entry := ⟨((-70,77,-14),(35,14,-98),(-70,-70,-35)),2,5,0⟩
/-- Rotation entry 225 in the panel certificates modulo 7. -/
noncomputable def e7x225 : Entry := ⟨((-40,-95,20),(-55,40,80),(80,-20,65)),3,0,5⟩
/-- Rotation entry 226 in the panel certificates modulo 7. -/
noncomputable def e7x226 : Entry := ⟨((-90,30,45),(18,99,-30),(-51,-18,-90)),0,1,1⟩
/-- Rotation entry 227 in the panel certificates modulo 7. -/
noncomputable def e7x227 : Entry := ⟨((63,84,0),(0,0,-105),(-84,63,0)),0,1,0⟩
/-- Rotation entry 228 in the panel certificates modulo 7. -/
noncomputable def e7x228 : Entry := ⟨((63,0,84),(0,-105,0),(-84,0,63)),0,2,0⟩
/-- Rotation entry 229 in the panel certificates modulo 7. -/
noncomputable def e7x229 : Entry := ⟨((-63,84,0),(0,0,-105),(84,63,0)),0,4,0⟩
/-- Rotation entry 230 in the panel certificates modulo 7. -/
noncomputable def e7x230 : Entry := ⟨((45,90,30),(90,-30,-45),(-30,45,-90)),0,0,1⟩
/-- Rotation entry 231 in the panel certificates modulo 7. -/
noncomputable def e7x231 : Entry := ⟨((45,-30,90),(-90,-45,30),(-30,90,45)),0,0,3⟩
/-- Rotation entry 232 in the panel certificates modulo 7. -/
noncomputable def e7x232 : Entry := ⟨((-45,90,30),(-90,-30,-45),(30,45,-90)),0,0,4⟩
/-- Rotation entry 233 in the panel certificates modulo 7. -/
noncomputable def e7x233 : Entry := ⟨((-45,90,-30),(90,30,-45),(30,45,90)),0,0,5⟩
/-- Rotation entry 234 in the panel certificates modulo 7. -/
noncomputable def e7x234 : Entry := ⟨((45,30,90),(90,-45,-30),(-30,-90,45)),0,0,6⟩
/-- Rotation entry 235 in the panel certificates modulo 7. -/
noncomputable def e7x235 : Entry := ⟨((45,90,-30),(-90,30,-45),(-30,45,90)),0,0,8⟩
/-- Rotation entry 236 in the panel certificates modulo 7. -/
noncomputable def e7x236 : Entry := ⟨((70,70,-35),(77,-70,14),(14,35,98)),1,3,0⟩
/-- Rotation entry 237 in the panel certificates modulo 7. -/
noncomputable def e7x237 : Entry := ⟨((35,98,-14),(70,-35,-70),(70,-14,77)),2,6,0⟩
/-- Rotation entry 238 in the panel certificates modulo 7. -/
noncomputable def e7x238 : Entry := ⟨((77,70,14),(70,-70,-35),(14,-35,98)),3,3,0⟩
/-- Rotation entry 239 in the panel certificates modulo 7. -/
noncomputable def e7x239 : Entry := ⟨((35,-14,98),(70,-70,-35),(70,77,-14)),3,5,0⟩
/-- Rotation entry 240 in the panel certificates modulo 7. -/
noncomputable def e7x240 : Entry := ⟨((-35,98,-14),(-70,-35,-70),(-70,-14,77)),3,6,0⟩
/-- Rotation entry 241 in the panel certificates modulo 7. -/
noncomputable def e7x241 : Entry := ⟨((70,14,77),(35,-98,-14),(70,35,-70)),4,5,0⟩
/-- Rotation entry 242 in the panel certificates modulo 7. -/
noncomputable def e7x242 : Entry := ⟨((70,77,14),(35,-14,-98),(70,-70,35)),4,6,0⟩
/-- Rotation entry 243 in the panel certificates modulo 7. -/
noncomputable def e7x243 : Entry := ⟨((65,20,80),(-20,-95,40),(80,-40,-55)),1,0,2⟩
/-- Rotation entry 244 in the panel certificates modulo 7. -/
noncomputable def e7x244 : Entry := ⟨((25,100,20),(-20,25,-100),(100,-20,-25)),2,0,7⟩
/-- Rotation entry 245 in the panel certificates modulo 7. -/
noncomputable def e7x245 : Entry := ⟨((20,25,100),(25,-100,20),(100,20,-25)),4,0,2⟩
/-- Rotation entry 246 in the panel certificates modulo 7. -/
noncomputable def e7x246 : Entry := ⟨((0,63,-84),(105,0,0),(0,84,63)),0,6,0⟩
/-- Rotation entry 247 in the panel certificates modulo 7. -/
noncomputable def e7x247 : Entry := ⟨((-45,-30,90),(90,-45,30),(30,90,45)),0,0,2⟩
/-- Rotation entry 248 in the panel certificates modulo 7. -/
noncomputable def e7x248 : Entry := ⟨((-45,30,90),(-90,-45,-30),(30,-90,45)),0,0,7⟩
/-- Rotation entry 249 in the panel certificates modulo 7. -/
noncomputable def e7x249 : Entry := ⟨((-63,0,84),(0,-105,0),(84,0,63)),0,3,0⟩
/-- Rotation entry 250 in the panel certificates modulo 7. -/
noncomputable def e7x250 : Entry := ⟨((-70,14,77),(-35,-98,-14),(-70,35,-70)),1,5,0⟩
/-- Rotation entry 251 in the panel certificates modulo 7. -/
noncomputable def e7x251 : Entry := ⟨((-70,77,14),(-35,-14,-98),(-70,-70,35)),1,6,0⟩
/-- Rotation entry 252 in the panel certificates modulo 7. -/
noncomputable def e7x252 : Entry := ⟨((-77,70,14),(-70,-70,-35),(-14,-35,98)),2,2,0⟩
/-- Rotation entry 253 in the panel certificates modulo 7. -/
noncomputable def e7x253 : Entry := ⟨((-35,-14,98),(-70,-70,-35),(-70,77,-14)),2,5,0⟩
/-- Rotation entry 254 in the panel certificates modulo 7. -/
noncomputable def e7x254 : Entry := ⟨((-70,70,-35),(-77,-70,14),(-14,35,98)),4,2,0⟩
/-- Rotation entry 255 in the panel certificates modulo 7. -/
noncomputable def e7x255 : Entry := ⟨((-20,25,100),(-25,-100,20),(-100,20,-25)),1,0,3⟩
/-- Rotation entry 256 in the panel certificates modulo 7. -/
noncomputable def e7x256 : Entry := ⟨((-25,100,20),(20,25,-100),(-100,-20,-25)),3,0,6⟩
/-- Rotation entry 257 in the panel certificates modulo 7. -/
noncomputable def e7x257 : Entry := ⟨((-65,20,80),(20,-95,40),(-80,-40,-55)),4,0,3⟩
/-- Rotation entry 258 in the panel certificates modulo 7. -/
noncomputable def e7x258 : Entry := ⟨((63,-84,0),(84,63,0),(0,0,105)),0,4,0⟩
/-- Rotation entry 259 in the panel certificates modulo 7. -/
noncomputable def e7x259 : Entry := ⟨((0,-84,63),(-105,0,0),(0,63,84)),0,5,0⟩
/-- Rotation entry 260 in the panel certificates modulo 7. -/
noncomputable def e7x260 : Entry := ⟨((30,-90,-45),(90,45,-30),(45,-30,90)),0,0,3⟩
/-- Rotation entry 261 in the panel certificates modulo 7. -/
noncomputable def e7x261 : Entry := ⟨((98,14,-35),(-35,70,-70),(14,77,70)),2,1,0⟩
/-- Rotation entry 262 in the panel certificates modulo 7. -/
noncomputable def e7x262 : Entry := ⟨((77,-14,-70),(-14,98,-35),(70,35,70)),3,1,0⟩
/-- Rotation entry 263 in the panel certificates modulo 7. -/
noncomputable def e7x263 : Entry := ⟨((98,-35,14),(35,70,-70),(14,70,77)),3,2,0⟩
/-- Rotation entry 264 in the panel certificates modulo 7. -/
noncomputable def e7x264 : Entry := ⟨((-63,-84,0),(-84,63,0),(0,0,105)),0,1,0⟩
/-- Rotation entry 265 in the panel certificates modulo 7. -/
noncomputable def e7x265 : Entry := ⟨((-90,-30,45),(-30,-45,-90),(45,-90,30)),0,0,5⟩
/-- Rotation entry 266 in the panel certificates modulo 7. -/
noncomputable def e7x266 : Entry := ⟨((90,-30,45),(30,-45,-90),(-45,-90,30)),0,0,8⟩
/-- Rotation entry 267 in the panel certificates modulo 7. -/
noncomputable def e7x267 : Entry := ⟨((-84,0,63),(-63,0,-84),(0,-105,0)),0,2,0⟩
/-- Rotation entry 268 in the panel certificates modulo 7. -/
noncomputable def e7x268 : Entry := ⟨((0,-84,63),(105,0,0),(0,63,84)),0,5,0⟩
/-- Rotation entry 269 in the panel certificates modulo 7. -/
noncomputable def e7x269 : Entry := ⟨((-90,-30,-45),(30,45,-90),(45,-90,-30)),0,0,4⟩
/-- Rotation entry 270 in the panel certificates modulo 7. -/
noncomputable def e7x270 : Entry := ⟨((35,-98,14),(-70,-14,77),(70,35,70)),3,6,0⟩
/-- Rotation entry 271 in the panel certificates modulo 7. -/
noncomputable def e7x271 : Entry := ⟨((45,-54,-78),(30,90,-45),(90,-3,54)),0,6,6⟩
/-- Rotation entry 272 in the panel certificates modulo 7. -/
noncomputable def e7x272 : Entry := ⟨((-70,-70,-35),(-77,70,14),(14,35,-98)),2,2,0⟩
/-- Rotation entry 273 in the panel certificates modulo 7. -/
noncomputable def e7x273 : Entry := ⟨((-70,-70,-35),(-35,-14,98),(70,-77,14)),2,5,0⟩
/-- Rotation entry 274 in the panel certificates modulo 7. -/
noncomputable def e7x274 : Entry := ⟨((70,-70,-35),(35,-14,98),(-70,-77,14)),3,5,0⟩
/-- Rotation entry 275 in the panel certificates modulo 7. -/
noncomputable def e7x275 : Entry := ⟨((90,-30,-45),(-30,45,-90),(-45,-90,-30)),0,0,1⟩
/-- Rotation entry 276 in the panel certificates modulo 7. -/
noncomputable def e7x276 : Entry := ⟨((70,-70,-35),(77,70,14),(-14,35,-98)),3,3,0⟩
/-- Rotation entry 277 in the panel certificates modulo 7. -/
noncomputable def e7x277 : Entry := ⟨((84,0,63),(63,0,-84),(0,-105,0)),0,3,0⟩
/-- Rotation entry 278 in the panel certificates modulo 7. -/
noncomputable def e7x278 : Entry := ⟨((-35,-98,14),(70,-14,77),(-70,35,70)),2,6,0⟩
/-- Rotation entry 279 in the panel certificates modulo 7. -/
noncomputable def e7x279 : Entry := ⟨((-45,-54,-78),(-30,90,-45),(-90,-3,54)),0,6,7⟩
/-- Rotation entry 280 in the panel certificates modulo 7. -/
noncomputable def e7x280 : Entry := ⟨((-30,-90,-45),(-90,45,-30),(-45,-30,90)),0,0,2⟩
/-- Rotation entry 281 in the panel certificates modulo 7. -/
noncomputable def e7x281 : Entry := ⟨((-98,-35,14),(-35,70,-70),(-14,70,77)),2,3,0⟩
/-- Rotation entry 282 in the panel certificates modulo 7. -/
noncomputable def e7x282 : Entry := ⟨((-77,-14,-70),(14,98,-35),(-70,35,70)),2,4,0⟩
/-- Rotation entry 283 in the panel certificates modulo 7. -/
noncomputable def e7x283 : Entry := ⟨((-98,14,-35),(35,70,-70),(-14,77,70)),3,4,0⟩
/-- Rotation entry 284 in the panel certificates modulo 7. -/
noncomputable def e7x284 : Entry := ⟨((70,-35,70),(77,14,-70),(14,98,35)),1,4,0⟩
/-- Rotation entry 285 in the panel certificates modulo 7. -/
noncomputable def e7x285 : Entry := ⟨((77,14,70),(70,-35,-70),(14,98,-35)),2,4,0⟩
/-- Rotation entry 286 in the panel certificates modulo 7. -/
noncomputable def e7x286 : Entry := ⟨((65,80,20),(-20,40,-95),(80,-55,-40)),1,0,5⟩
/-- Rotation entry 287 in the panel certificates modulo 7. -/
noncomputable def e7x287 : Entry := ⟨((25,20,100),(-20,-100,25),(100,-25,-20)),3,0,4⟩
/-- Rotation entry 288 in the panel certificates modulo 7. -/
noncomputable def e7x288 : Entry := ⟨((20,100,25),(25,20,-100),(100,-25,20)),4,0,5⟩
/-- Rotation entry 289 in the panel certificates modulo 7. -/
noncomputable def e7x289 : Entry := ⟨((-77,14,70),(-70,-35,-70),(-14,98,-35)),3,1,0⟩
/-- Rotation entry 290 in the panel certificates modulo 7. -/
noncomputable def e7x290 : Entry := ⟨((-70,-35,70),(-77,14,-70),(-14,98,35)),4,1,0⟩
/-- Rotation entry 291 in the panel certificates modulo 7. -/
noncomputable def e7x291 : Entry := ⟨((-20,100,25),(-25,20,-100),(-100,-25,20)),1,0,8⟩
/-- Rotation entry 292 in the panel certificates modulo 7. -/
noncomputable def e7x292 : Entry := ⟨((-25,20,100),(20,-100,25),(-100,-25,-20)),2,0,1⟩
/-- Rotation entry 293 in the panel certificates modulo 7. -/
noncomputable def e7x293 : Entry := ⟨((-65,80,20),(20,40,-95),(-80,-55,-40)),4,0,8⟩
/-- Rotation entry 294 in the panel certificates modulo 7. -/
noncomputable def e7x294 : Entry := ⟨((63,0,-84),(84,0,63),(0,105,0)),0,3,0⟩
/-- Rotation entry 295 in the panel certificates modulo 7. -/
noncomputable def e7x295 : Entry := ⟨((84,63,0),(63,-84,0),(0,0,-105)),0,4,0⟩
/-- Rotation entry 296 in the panel certificates modulo 7. -/
noncomputable def e7x296 : Entry := ⟨((0,63,-84),(-105,0,0),(0,84,63)),0,6,0⟩
/-- Rotation entry 297 in the panel certificates modulo 7. -/
noncomputable def e7x297 : Entry := ⟨((-30,-45,-90),(-90,-30,45),(-45,90,-30)),0,0,5⟩
/-- Rotation entry 298 in the panel certificates modulo 7. -/
noncomputable def e7x298 : Entry := ⟨((30,-45,-90),(90,-30,45),(45,90,-30)),0,0,8⟩
/-- Rotation entry 299 in the panel certificates modulo 7. -/
noncomputable def e7x299 : Entry := ⟨((98,14,-35),(35,-70,70),(14,77,70)),2,1,0⟩
/-- Rotation entry 300 in the panel certificates modulo 7. -/
noncomputable def e7x300 : Entry := ⟨((77,-70,-14),(-14,-35,98),(70,70,35)),2,2,0⟩
/-- Rotation entry 301 in the panel certificates modulo 7. -/
noncomputable def e7x301 : Entry := ⟨((98,-35,14),(-35,-70,70),(14,70,77)),3,2,0⟩
/-- Rotation entry 302 in the panel certificates modulo 7. -/
noncomputable def e7x302 : Entry := ⟨((80,40,-55),(65,-20,80),(20,-95,-40)),3,0,7⟩
/-- Rotation entry 303 in the panel certificates modulo 7. -/
noncomputable def e7x303 : Entry := ⟨((-63,0,-84),(-84,0,63),(0,105,0)),0,2,0⟩
/-- Rotation entry 304 in the panel certificates modulo 7. -/
noncomputable def e7x304 : Entry := ⟨((-90,45,-30),(-30,-90,-45),(45,30,-90)),0,0,2⟩
/-- Rotation entry 305 in the panel certificates modulo 7. -/
noncomputable def e7x305 : Entry := ⟨((90,45,-30),(30,-90,-45),(-45,30,-90)),0,0,3⟩
/-- Rotation entry 306 in the panel certificates modulo 7. -/
noncomputable def e7x306 : Entry := ⟨((-84,63,0),(-63,-84,0),(0,0,-105)),0,1,0⟩
/-- Rotation entry 307 in the panel certificates modulo 7. -/
noncomputable def e7x307 : Entry := ⟨((-90,-45,-30),(30,-90,45),(45,-30,-90)),0,0,7⟩
/-- Rotation entry 308 in the panel certificates modulo 7. -/
noncomputable def e7x308 : Entry := ⟨((35,14,-98),(-70,77,-14),(70,70,35)),2,5,0⟩
/-- Rotation entry 309 in the panel certificates modulo 7. -/
noncomputable def e7x309 : Entry := ⟨((45,-78,-54),(30,-45,90),(90,54,-3)),0,5,1⟩
/-- Rotation entry 310 in the panel certificates modulo 7. -/
noncomputable def e7x310 : Entry := ⟨((70,-35,-70),(35,98,-14),(-70,14,-77)),2,6,0⟩
/-- Rotation entry 311 in the panel certificates modulo 7. -/
noncomputable def e7x311 : Entry := ⟨((-70,-35,-70),(-77,14,70),(14,-98,35)),3,1,0⟩
/-- Rotation entry 312 in the panel certificates modulo 7. -/
noncomputable def e7x312 : Entry := ⟨((-70,-35,-70),(-35,98,-14),(70,14,-77)),3,6,0⟩
/-- Rotation entry 313 in the panel certificates modulo 7. -/
noncomputable def e7x313 : Entry := ⟨((90,-45,-30),(-30,-90,45),(-45,-30,-90)),0,0,6⟩
/-- Rotation entry 314 in the panel certificates modulo 7. -/
noncomputable def e7x314 : Entry := ⟨((-35,14,-98),(70,77,-14),(-70,70,35)),3,5,0⟩
/-- Rotation entry 315 in the panel certificates modulo 7. -/
noncomputable def e7x315 : Entry := ⟨((-45,-78,-54),(-30,-45,90),(-90,54,-3)),0,5,4⟩
/-- Rotation entry 316 in the panel certificates modulo 7. -/
noncomputable def e7x316 : Entry := ⟨((-98,14,-35),(-35,-70,70),(-14,77,70)),3,4,0⟩
/-- Rotation entry 317 in the panel certificates modulo 7. -/
noncomputable def e7x317 : Entry := ⟨((-80,40,-55),(-65,-20,80),(-20,-95,-40)),2,0,6⟩
/-- Rotation entry 318 in the panel certificates modulo 7. -/
noncomputable def e7x318 : Entry := ⟨((-98,-35,14),(35,-70,70),(-14,70,77)),2,3,0⟩
/-- Rotation entry 319 in the panel certificates modulo 7. -/
noncomputable def e7x319 : Entry := ⟨((-77,-70,-14),(14,-35,98),(-70,70,35)),3,3,0⟩
/-- Rotation entry 320 in the panel certificates modulo 7. -/
noncomputable def e7x320 : Entry := ⟨((70,-35,-70),(77,14,70),(-14,-98,35)),2,4,0⟩
/-- Rotation entry 321 in the panel certificates modulo 7. -/
noncomputable def e7x321 : Entry := ⟨((70,70,-35),(-14,-35,-98),(-77,70,-14)),1,3,0⟩
/-- Rotation entry 322 in the panel certificates modulo 7. -/
noncomputable def e7x322 : Entry := ⟨((70,-35,70),(-14,-98,-35),(-77,-14,70)),1,4,0⟩
/-- Rotation entry 323 in the panel certificates modulo 7. -/
noncomputable def e7x323 : Entry := ⟨((40,80,-55),(20,-65,-80),(95,-20,40)),4,0,1⟩
/-- Rotation entry 324 in the panel certificates modulo 7. -/
noncomputable def e7x324 : Entry := ⟨((40,-55,80),(20,-80,-65),(95,40,-20)),4,0,6⟩
/-- Rotation entry 325 in the panel certificates modulo 7. -/
noncomputable def e7x325 : Entry := ⟨((51,18,90),(18,99,-30),(90,-30,-45)),0,1,1⟩
/-- Rotation entry 326 in the panel certificates modulo 7. -/
noncomputable def e7x326 : Entry := ⟨((54,-3,90),(-78,-54,45),(-45,90,30)),0,1,4⟩
/-- Rotation entry 327 in the panel certificates modulo 7. -/
noncomputable def e7x327 : Entry := ⟨((90,45,30),(-3,-54,90),(-54,78,45)),0,1,7⟩
/-- Rotation entry 328 in the panel certificates modulo 7. -/
noncomputable def e7x328 : Entry := ⟨((90,30,45),(-3,90,-54),(-54,45,78)),0,2,4⟩
/-- Rotation entry 329 in the panel certificates modulo 7. -/
noncomputable def e7x329 : Entry := ⟨((99,-30,18),(-18,-90,-51),(30,45,-90)),0,3,4⟩
/-- Rotation entry 330 in the panel certificates modulo 7. -/
noncomputable def e7x330 : Entry := ⟨((-45,30,-90),(-54,-90,-3),(78,-45,-54)),0,3,3⟩
/-- Rotation entry 331 in the panel certificates modulo 7. -/
noncomputable def e7x331 : Entry := ⟨((-45,-90,30),(-54,-3,-90),(78,-54,-45)),0,4,8⟩
/-- Rotation entry 332 in the panel certificates modulo 7. -/
noncomputable def e7x332 : Entry := ⟨((-70,-35,70),(14,-98,-35),(77,-14,70)),4,1,0⟩
/-- Rotation entry 333 in the panel certificates modulo 7. -/
noncomputable def e7x333 : Entry := ⟨((-70,70,-35),(14,-35,-98),(77,70,-14)),4,2,0⟩
/-- Rotation entry 334 in the panel certificates modulo 7. -/
noncomputable def e7x334 : Entry := ⟨((-40,80,-55),(-20,-65,-80),(-95,-20,40)),1,0,4⟩
/-- Rotation entry 335 in the panel certificates modulo 7. -/
noncomputable def e7x335 : Entry := ⟨((-40,-55,80),(-20,-80,-65),(-95,40,-20)),1,0,7⟩
/-- Rotation entry 336 in the panel certificates modulo 7. -/
noncomputable def e7x336 : Entry := ⟨((-99,18,-30),(18,-51,-90),(-30,-90,45)),0,1,6⟩
/-- Rotation entry 337 in the panel certificates modulo 7. -/
noncomputable def e7x337 : Entry := ⟨((-99,-30,18),(18,-90,-51),(-30,45,-90)),0,2,1⟩
/-- Rotation entry 338 in the panel certificates modulo 7. -/
noncomputable def e7x338 : Entry := ⟨((-90,30,45),(3,90,-54),(54,45,78)),0,3,1⟩
/-- Rotation entry 339 in the panel certificates modulo 7. -/
noncomputable def e7x339 : Entry := ⟨((-54,90,-3),(78,45,-54),(45,30,90)),0,3,6⟩
/-- Rotation entry 340 in the panel certificates modulo 7. -/
noncomputable def e7x340 : Entry := ⟨((-51,90,18),(-18,-30,99),(-90,-45,-30)),0,3,7⟩
/-- Rotation entry 341 in the panel certificates modulo 7. -/
noncomputable def e7x341 : Entry := ⟨((45,30,-90),(54,-90,-3),(-78,-45,-54)),0,2,2⟩
/-- Rotation entry 342 in the panel certificates modulo 7. -/
noncomputable def e7x342 : Entry := ⟨((45,-90,30),(54,-3,-90),(-78,-54,-45)),0,1,5⟩
/-- Rotation entry 343 in the panel certificates modulo 7. -/
noncomputable def e7x343 : Entry := ⟨((-35,70,70),(-14,-77,70),(98,14,35)),1,1,0⟩
/-- Rotation entry 344 in the panel certificates modulo 7. -/
noncomputable def e7x344 : Entry := ⟨((-55,80,-40),(-40,20,95),(80,65,20)),1,0,6⟩
/-- Rotation entry 345 in the panel certificates modulo 7. -/
noncomputable def e7x345 : Entry := ⟨((95,40,20),(20,-80,65),(-40,55,80)),3,0,2⟩
/-- Rotation entry 346 in the panel certificates modulo 7. -/
noncomputable def e7x346 : Entry := ⟨((-20,95,-40),(-65,20,80),(80,40,55)),4,0,3⟩
/-- Rotation entry 347 in the panel certificates modulo 7. -/
noncomputable def e7x347 : Entry := ⟨((95,40,-20),(40,-55,80),(-20,80,65)),4,0,6⟩
/-- Rotation entry 348 in the panel certificates modulo 7. -/
noncomputable def e7x348 : Entry := ⟨((3,54,90),(54,-78,45),(90,45,-30)),0,1,3⟩
/-- Rotation entry 349 in the panel certificates modulo 7. -/
noncomputable def e7x349 : Entry := ⟨((51,90,18),(18,-30,99),(90,-45,-30)),0,2,6⟩
/-- Rotation entry 350 in the panel certificates modulo 7. -/
noncomputable def e7x350 : Entry := ⟨((-45,30,90),(-78,45,-54),(54,90,-3)),0,2,7⟩
/-- Rotation entry 351 in the panel certificates modulo 7. -/
noncomputable def e7x351 : Entry := ⟨((45,30,90),(78,45,-54),(-54,90,-3)),0,3,6⟩
/-- Rotation entry 352 in the panel certificates modulo 7. -/
noncomputable def e7x352 : Entry := ⟨((-30,90,45),(-90,-3,-54),(45,54,-78)),0,5,3⟩
/-- Rotation entry 353 in the panel certificates modulo 7. -/
noncomputable def e7x353 : Entry := ⟨((31,40,92),(-100,20,25),(8,95,-44)),2,3,7⟩
/-- Rotation entry 354 in the panel certificates modulo 7. -/
noncomputable def e7x354 : Entry := ⟨((35,70,70),(14,-77,70),(-98,14,35)),4,4,0⟩
/-- Rotation entry 355 in the panel certificates modulo 7. -/
noncomputable def e7x355 : Entry := ⟨((20,95,-40),(65,20,80),(-80,40,55)),1,0,2⟩
/-- Rotation entry 356 in the panel certificates modulo 7. -/
noncomputable def e7x356 : Entry := ⟨((80,65,20),(55,-80,40),(-40,20,95)),1,0,6⟩
/-- Rotation entry 357 in the panel certificates modulo 7. -/
noncomputable def e7x357 : Entry := ⟨((-95,40,20),(-20,-80,65),(40,55,80)),2,0,3⟩
/-- Rotation entry 358 in the panel certificates modulo 7. -/
noncomputable def e7x358 : Entry := ⟨((55,80,-40),(40,20,95),(-80,65,20)),4,0,7⟩
/-- Rotation entry 359 in the panel certificates modulo 7. -/
noncomputable def e7x359 : Entry := ⟨((30,90,45),(90,-3,-54),(-45,54,-78)),0,5,2⟩
/-- Rotation entry 360 in the panel certificates modulo 7. -/
noncomputable def e7x360 : Entry := ⟨((-31,40,92),(100,20,25),(-8,95,-44)),3,2,6⟩
/-- Rotation entry 361 in the panel certificates modulo 7. -/
noncomputable def e7x361 : Entry := ⟨((-35,-70,70),(-98,14,-35),(14,-77,-70)),3,4,0⟩
/-- Rotation entry 362 in the panel certificates modulo 7. -/
noncomputable def e7x362 : Entry := ⟨((90,-30,45),(18,99,30),(-51,-18,90)),0,1,8⟩
/-- Rotation entry 363 in the panel certificates modulo 7. -/
noncomputable def e7x363 : Entry := ⟨((18,-30,99),(-90,45,30),(51,90,18)),0,2,6⟩
/-- Rotation entry 364 in the panel certificates modulo 7. -/
noncomputable def e7x364 : Entry := ⟨((35,-70,70),(98,14,-35),(-14,-77,-70)),2,1,0⟩
/-- Rotation entry 365 in the panel certificates modulo 7. -/
noncomputable def e7x365 : Entry := ⟨((-18,-30,99),(90,45,30),(-51,90,18)),0,3,7⟩
/-- Rotation entry 366 in the panel certificates modulo 7. -/
noncomputable def e7x366 : Entry := ⟨((-90,-30,45),(-18,99,30),(51,-18,90)),0,4,5⟩
/-- Rotation entry 367 in the panel certificates modulo 7. -/
noncomputable def e7x367 : Entry := ⟨((-35,70,70),(-14,70,-77),(98,35,14)),1,2,0⟩
/-- Rotation entry 368 in the panel certificates modulo 7. -/
noncomputable def e7x368 : Entry := ⟨((-55,-40,80),(-40,95,20),(80,20,65)),1,0,1⟩
/-- Rotation entry 369 in the panel certificates modulo 7. -/
noncomputable def e7x369 : Entry := ⟨((95,20,40),(20,65,-80),(-40,80,55)),2,0,5⟩
/-- Rotation entry 370 in the panel certificates modulo 7. -/
noncomputable def e7x370 : Entry := ⟨((95,-20,40),(40,80,-55),(-20,65,80)),4,0,1⟩
/-- Rotation entry 371 in the panel certificates modulo 7. -/
noncomputable def e7x371 : Entry := ⟨((-80,20,65),(-55,40,-80),(40,95,20)),4,0,4⟩
/-- Rotation entry 372 in the panel certificates modulo 7. -/
noncomputable def e7x372 : Entry := ⟨((-45,90,30),(-78,-54,45),(54,-3,90)),0,1,4⟩
/-- Rotation entry 373 in the panel certificates modulo 7. -/
noncomputable def e7x373 : Entry := ⟨((45,90,30),(78,-54,45),(-54,-3,90)),0,4,1⟩
/-- Rotation entry 374 in the panel certificates modulo 7. -/
noncomputable def e7x374 : Entry := ⟨((-30,45,90),(-90,-54,-3),(45,-78,54)),0,6,8⟩
/-- Rotation entry 375 in the panel certificates modulo 7. -/
noncomputable def e7x375 : Entry := ⟨((31,92,40),(-100,25,20),(8,-44,95)),3,4,4⟩
/-- Rotation entry 376 in the panel certificates modulo 7. -/
noncomputable def e7x376 : Entry := ⟨((35,70,70),(14,70,-77),(-98,35,14)),4,3,0⟩
/-- Rotation entry 377 in the panel certificates modulo 7. -/
noncomputable def e7x377 : Entry := ⟨((80,20,65),(55,40,-80),(-40,95,20)),1,0,1⟩
/-- Rotation entry 378 in the panel certificates modulo 7. -/
noncomputable def e7x378 : Entry := ⟨((-95,-20,40),(-40,80,-55),(20,65,80)),1,0,4⟩
/-- Rotation entry 379 in the panel certificates modulo 7. -/
noncomputable def e7x379 : Entry := ⟨((20,-40,95),(65,80,20),(-80,55,40)),1,0,5⟩
/-- Rotation entry 380 in the panel certificates modulo 7. -/
noncomputable def e7x380 : Entry := ⟨((-95,20,40),(-20,65,-80),(40,80,55)),3,0,8⟩
/-- Rotation entry 381 in the panel certificates modulo 7. -/
noncomputable def e7x381 : Entry := ⟨((55,-40,80),(40,95,20),(-80,20,65)),4,0,4⟩
/-- Rotation entry 382 in the panel certificates modulo 7. -/
noncomputable def e7x382 : Entry := ⟨((-51,18,90),(-18,99,-30),(-90,-30,-45)),0,4,4⟩
/-- Rotation entry 383 in the panel certificates modulo 7. -/
noncomputable def e7x383 : Entry := ⟨((30,45,90),(90,-54,-3),(-45,-78,54)),0,6,5⟩
/-- Rotation entry 384 in the panel certificates modulo 7. -/
noncomputable def e7x384 : Entry := ⟨((-31,92,40),(100,25,20),(-8,-44,95)),2,1,1⟩
/-- Rotation entry 385 in the panel certificates modulo 7. -/
noncomputable def e7x385 : Entry := ⟨((-35,70,-70),(-98,-35,14),(14,-70,-77)),2,3,0⟩
/-- Rotation entry 386 in the panel certificates modulo 7. -/
noncomputable def e7x386 : Entry := ⟨((18,99,-30),(-90,30,45),(51,18,90)),0,1,1⟩
/-- Rotation entry 387 in the panel certificates modulo 7. -/
noncomputable def e7x387 : Entry := ⟨((90,45,-30),(18,30,99),(-51,90,-18)),0,2,3⟩
/-- Rotation entry 388 in the panel certificates modulo 7. -/
noncomputable def e7x388 : Entry := ⟨((35,70,-70),(98,-35,14),(-14,-70,-77)),3,2,0⟩
/-- Rotation entry 389 in the panel certificates modulo 7. -/
noncomputable def e7x389 : Entry := ⟨((-90,45,-30),(-18,30,99),(51,90,-18)),0,3,2⟩
/-- Rotation entry 390 in the panel certificates modulo 7. -/
noncomputable def e7x390 : Entry := ⟨((-18,99,-30),(90,30,45),(-51,18,90)),0,4,4⟩
/-- Rotation entry 391 in the panel certificates modulo 7. -/
noncomputable def e7x391 : Entry := ⟨((105,0,0),(0,0,-105),(0,-105,0)),0,0,0⟩
/-- Rotation entry 392 in the panel certificates modulo 7. -/
noncomputable def e7x392 : Entry := ⟨((70,70,-35),(-35,70,70),(70,-35,70)),1,0,0⟩
/-- Rotation entry 393 in the panel certificates modulo 7. -/
noncomputable def e7x393 : Entry := ⟨((84,-63,0),(0,0,105),(-63,-84,0)),0,1,0⟩
/-- Rotation entry 394 in the panel certificates modulo 7. -/
noncomputable def e7x394 : Entry := ⟨((63,0,84),(0,105,0),(84,0,-63)),0,2,0⟩
/-- Rotation entry 395 in the panel certificates modulo 7. -/
noncomputable def e7x395 : Entry := ⟨((84,0,63),(-63,0,84),(0,-105,0)),0,3,0⟩
/-- Rotation entry 396 in the panel certificates modulo 7. -/
noncomputable def e7x396 : Entry := ⟨((63,-84,0),(-84,-63,0),(0,0,105)),0,4,0⟩
/-- Rotation entry 397 in the panel certificates modulo 7. -/
noncomputable def e7x397 : Entry := ⟨((0,-63,-84),(0,84,-63),(105,0,0)),0,5,0⟩
/-- Rotation entry 398 in the panel certificates modulo 7. -/
noncomputable def e7x398 : Entry := ⟨((90,-45,30),(30,90,45),(45,30,-90)),0,0,2⟩
/-- Rotation entry 399 in the panel certificates modulo 7. -/
noncomputable def e7x399 : Entry := ⟨((45,-30,90),(-30,90,45),(90,45,-30)),0,0,3⟩
/-- Rotation entry 400 in the panel certificates modulo 7. -/
noncomputable def e7x400 : Entry := ⟨((30,45,-90),(-45,90,30),(90,30,45)),0,0,4⟩
/-- Rotation entry 401 in the panel certificates modulo 7. -/
noncomputable def e7x401 : Entry := ⟨((90,45,30),(-45,30,90),(30,-90,45)),0,0,7⟩
/-- Rotation entry 402 in the panel certificates modulo 7. -/
noncomputable def e7x402 : Entry := ⟨((30,-45,-90),(45,90,-30),(90,-30,45)),0,0,8⟩
/-- Rotation entry 403 in the panel certificates modulo 7. -/
noncomputable def e7x403 : Entry := ⟨((70,-70,35),(-35,14,98),(70,77,14)),4,6,0⟩
/-- Rotation entry 404 in the panel certificates modulo 7. -/
noncomputable def e7x404 : Entry := ⟨((25,-20,-100),(-100,-25,-20),(20,-100,25)),2,0,1⟩
/-- Rotation entry 405 in the panel certificates modulo 7. -/
noncomputable def e7x405 : Entry := ⟨((95,20,40),(20,65,-80),(40,-80,-55)),2,0,5⟩
/-- Rotation entry 406 in the panel certificates modulo 7. -/
noncomputable def e7x406 : Entry := ⟨((55,-40,-80),(-80,20,-65),(40,95,-20)),3,0,5⟩
/-- Rotation entry 407 in the panel certificates modulo 7. -/
noncomputable def e7x407 : Entry := ⟨((90,-3,54),(-45,54,78),(30,90,-45)),0,6,6⟩
/-- Rotation entry 408 in the panel certificates modulo 7. -/
noncomputable def e7x408 : Entry := ⟨((0,-105,0),(-105,0,0),(0,0,-105)),0,0,0⟩
/-- Rotation entry 409 in the panel certificates modulo 7. -/
noncomputable def e7x409 : Entry := ⟨((0,63,-84),(-105,0,0),(0,-84,-63)),0,6,0⟩
/-- Rotation entry 410 in the panel certificates modulo 7. -/
noncomputable def e7x410 : Entry := ⟨((105,0,0),(0,-84,-63),(0,63,-84)),0,6,0⟩
/-- Rotation entry 411 in the panel certificates modulo 7. -/
noncomputable def e7x411 : Entry := ⟨((-30,45,-90),(-45,-90,-30),(90,-30,-45)),0,0,1⟩
/-- Rotation entry 412 in the panel certificates modulo 7. -/
noncomputable def e7x412 : Entry := ⟨((45,30,-90),(-30,-90,-45),(-90,45,-30)),0,0,2⟩
/-- Rotation entry 413 in the panel certificates modulo 7. -/
noncomputable def e7x413 : Entry := ⟨((90,-45,-30),(45,30,90),(-30,-90,45)),0,0,6⟩
/-- Rotation entry 414 in the panel certificates modulo 7. -/
noncomputable def e7x414 : Entry := ⟨((14,-70,-77),(-98,-35,14),(35,-70,70)),2,3,0⟩
/-- Rotation entry 415 in the panel certificates modulo 7. -/
noncomputable def e7x415 : Entry := ⟨((77,70,14),(14,-35,98),(-70,70,35)),3,3,0⟩
/-- Rotation entry 416 in the panel certificates modulo 7. -/
noncomputable def e7x416 : Entry := ⟨((80,55,40),(20,40,-95),(65,-80,-20)),4,0,8⟩
/-- Rotation entry 417 in the panel certificates modulo 7. -/
noncomputable def e7x417 : Entry := ⟨((54,-45,78),(3,-90,-54),(90,30,-45)),0,3,5⟩
/-- Rotation entry 418 in the panel certificates modulo 7. -/
noncomputable def e7x418 : Entry := ⟨((70,-35,-70),(70,70,35),(35,-70,70)),2,0,0⟩
/-- Rotation entry 419 in the panel certificates modulo 7. -/
noncomputable def e7x419 : Entry := ⟨((-84,0,-63),(0,-105,0),(63,0,-84)),0,3,0⟩
/-- Rotation entry 420 in the panel certificates modulo 7. -/
noncomputable def e7x420 : Entry := ⟨((0,0,-105),(-63,84,0),(84,63,0)),0,4,0⟩
/-- Rotation entry 421 in the panel certificates modulo 7. -/
noncomputable def e7x421 : Entry := ⟨((95,-40,-20),(-40,-55,-80),(-20,-80,65)),2,0,3⟩
/-- Rotation entry 422 in the panel certificates modulo 7. -/
noncomputable def e7x422 : Entry := ⟨((90,30,-45),(54,-45,78),(-3,90,54)),0,3,5⟩
/-- Rotation entry 423 in the panel certificates modulo 7. -/
noncomputable def e7x423 : Entry := ⟨((-18,90,-51),(-30,45,90),(99,30,18)),0,3,8⟩
/-- Rotation entry 424 in the panel certificates modulo 7. -/
noncomputable def e7x424 : Entry := ⟨((84,-63,0),(0,0,105),(63,84,0)),0,1,0⟩
/-- Rotation entry 425 in the panel certificates modulo 7. -/
noncomputable def e7x425 : Entry := ⟨((0,105,0),(-84,0,63),(63,0,84)),0,2,0⟩
/-- Rotation entry 426 in the panel certificates modulo 7. -/
noncomputable def e7x426 : Entry := ⟨((90,-45,-30),(-30,-90,45),(45,30,90)),0,0,6⟩
/-- Rotation entry 427 in the panel certificates modulo 7. -/
noncomputable def e7x427 : Entry := ⟨((70,70,35),(-70,77,-14),(35,14,-98)),2,5,0⟩
/-- Rotation entry 428 in the panel certificates modulo 7. -/
noncomputable def e7x428 : Entry := ⟨((70,77,-14),(-70,70,35),(-35,14,-98)),3,5,0⟩
/-- Rotation entry 429 in the panel certificates modulo 7. -/
noncomputable def e7x429 : Entry := ⟨((70,35,-70),(-70,-14,-77),(-35,98,14)),4,5,0⟩
/-- Rotation entry 430 in the panel certificates modulo 7. -/
noncomputable def e7x430 : Entry := ⟨((95,-40,-20),(-20,-80,65),(-40,-55,-80)),2,0,3⟩
/-- Rotation entry 431 in the panel certificates modulo 7. -/
noncomputable def e7x431 : Entry := ⟨((80,40,55),(-65,20,80),(-20,95,-40)),4,0,3⟩
/-- Rotation entry 432 in the panel certificates modulo 7. -/
noncomputable def e7x432 : Entry := ⟨((35,98,-14),(-70,35,70),(70,-14,77)),2,6,0⟩
/-- Rotation entry 433 in the panel certificates modulo 7. -/
noncomputable def e7x433 : Entry := ⟨((45,90,30),(-30,-18,99),(90,-51,18)),0,6,1⟩
/-- Rotation entry 434 in the panel certificates modulo 7. -/
noncomputable def e7x434 : Entry := ⟨((-105,0,0),(0,-105,0),(0,0,105)),0,0,0⟩
/-- Rotation entry 435 in the panel certificates modulo 7. -/
noncomputable def e7x435 : Entry := ⟨((35,-70,-70),(70,70,-35),(-70,35,-70)),1,0,0⟩
/-- Rotation entry 436 in the panel certificates modulo 7. -/
noncomputable def e7x436 : Entry := ⟨((-70,35,70),(35,-70,70),(-70,-70,-35)),2,0,0⟩
/-- Rotation entry 437 in the panel certificates modulo 7. -/
noncomputable def e7x437 : Entry := ⟨((-70,70,-35),(-70,-35,70),(-35,-70,-70)),4,0,0⟩
/-- Rotation entry 438 in the panel certificates modulo 7. -/
noncomputable def e7x438 : Entry := ⟨((-84,0,63),(0,105,0),(-63,0,-84)),0,2,0⟩
/-- Rotation entry 439 in the panel certificates modulo 7. -/
noncomputable def e7x439 : Entry := ⟨((-63,84,0),(0,0,-105),(-84,-63,0)),0,4,0⟩
/-- Rotation entry 440 in the panel certificates modulo 7. -/
noncomputable def e7x440 : Entry := ⟨((-105,0,0),(0,63,-84),(0,84,63)),0,6,0⟩
/-- Rotation entry 441 in the panel certificates modulo 7. -/
noncomputable def e7x441 : Entry := ⟨((-45,-90,-30),(-30,45,-90),(-90,30,45)),0,0,1⟩
/-- Rotation entry 442 in the panel certificates modulo 7. -/
noncomputable def e7x442 : Entry := ⟨((-30,-90,-45),(45,30,-90),(90,-45,30)),0,0,2⟩
/-- Rotation entry 443 in the panel certificates modulo 7. -/
noncomputable def e7x443 : Entry := ⟨((30,-90,-45),(45,-30,90),(-90,-45,30)),0,0,3⟩
/-- Rotation entry 444 in the panel certificates modulo 7. -/
noncomputable def e7x444 : Entry := ⟨((-45,90,30),(30,45,-90),(-90,-30,-45)),0,0,4⟩
/-- Rotation entry 445 in the panel certificates modulo 7. -/
noncomputable def e7x445 : Entry := ⟨((-90,-30,45),(45,-90,30),(-30,-45,-90)),0,0,5⟩
/-- Rotation entry 446 in the panel certificates modulo 7. -/
noncomputable def e7x446 : Entry := ⟨((-30,-90,45),(90,-45,-30),(-45,-30,-90)),0,0,6⟩
/-- Rotation entry 447 in the panel certificates modulo 7. -/
noncomputable def e7x447 : Entry := ⟨((-30,90,-45),(-45,30,90),(-90,-45,-30)),0,0,7⟩
/-- Rotation entry 448 in the panel certificates modulo 7. -/
noncomputable def e7x448 : Entry := ⟨((-63,0,84),(84,0,63),(0,105,0)),0,3,0⟩
/-- Rotation entry 449 in the panel certificates modulo 7. -/
noncomputable def e7x449 : Entry := ⟨((0,0,-105),(105,0,0),(0,105,0)),0,0,0⟩
/-- Rotation entry 450 in the panel certificates modulo 7. -/
noncomputable def e7x450 : Entry := ⟨((-70,-35,70),(-70,70,-35),(35,70,70)),4,0,0⟩
/-- Rotation entry 451 in the panel certificates modulo 7. -/
noncomputable def e7x451 : Entry := ⟨((0,0,105),(84,-63,0),(-63,-84,0)),0,1,0⟩
/-- Rotation entry 452 in the panel certificates modulo 7. -/
noncomputable def e7x452 : Entry := ⟨((14,-98,35),(70,35,70),(-77,14,70)),3,1,0⟩
/-- Rotation entry 453 in the panel certificates modulo 7. -/
noncomputable def e7x453 : Entry := ⟨((-14,35,-98),(70,-70,-35),(-77,-70,-14)),3,3,0⟩
/-- Rotation entry 454 in the panel certificates modulo 7. -/
noncomputable def e7x454 : Entry := ⟨((-20,-100,25),(25,20,100),(100,-25,-20)),3,0,4⟩
/-- Rotation entry 455 in the panel certificates modulo 7. -/
noncomputable def e7x455 : Entry := ⟨((-35,-98,-14),(70,-35,70),(70,-14,-77)),1,5,0⟩
/-- Rotation entry 456 in the panel certificates modulo 7. -/
noncomputable def e7x456 : Entry := ⟨((-25,76,68),(20,-65,80),(-100,-32,-1)),3,5,8⟩
/-- Rotation entry 457 in the panel certificates modulo 7. -/
noncomputable def e7x457 : Entry := ⟨((35,-14,98),(-70,70,35),(-70,-77,14)),3,5,0⟩
/-- Rotation entry 458 in the panel certificates modulo 7. -/
noncomputable def e7x458 : Entry := ⟨((70,-70,-35),(35,70,-70),(-70,-35,-70)),3,0,0⟩
/-- Rotation entry 459 in the panel certificates modulo 7. -/
noncomputable def e7x459 : Entry := ⟨((-90,30,45),(-30,45,-90),(-45,-90,-30)),0,0,1⟩
/-- Rotation entry 460 in the panel certificates modulo 7. -/
noncomputable def e7x460 : Entry := ⟨((-14,-77,70),(98,14,35),(-35,70,70)),1,1,0⟩
/-- Rotation entry 461 in the panel certificates modulo 7. -/
noncomputable def e7x461 : Entry := ⟨((-77,70,-14),(-14,-35,-98),(-70,-70,35)),1,3,0⟩
/-- Rotation entry 462 in the panel certificates modulo 7. -/
noncomputable def e7x462 : Entry := ⟨((14,-98,35),(70,35,70),(77,-14,-70)),3,1,0⟩
/-- Rotation entry 463 in the panel certificates modulo 7. -/
noncomputable def e7x463 : Entry := ⟨((-77,14,-70),(70,35,-70),(-14,98,35)),4,1,0⟩
/-- Rotation entry 464 in the panel certificates modulo 7. -/
noncomputable def e7x464 : Entry := ⟨((-14,-70,77),(35,70,70),(-98,35,14)),4,3,0⟩
/-- Rotation entry 465 in the panel certificates modulo 7. -/
noncomputable def e7x465 : Entry := ⟨((-30,90,45),(45,-30,90),(-90,-45,30)),0,0,3⟩
/-- Rotation entry 466 in the panel certificates modulo 7. -/
noncomputable def e7x466 : Entry := ⟨((-90,-30,45),(30,45,90),(-45,90,-30)),0,0,5⟩
/-- Rotation entry 467 in the panel certificates modulo 7. -/
noncomputable def e7x467 : Entry := ⟨((-45,30,90),(90,45,30),(-30,90,-45)),0,0,7⟩
/-- Rotation entry 468 in the panel certificates modulo 7. -/
noncomputable def e7x468 : Entry := ⟨((-35,70,70),(70,70,-35),(-70,35,-70)),1,0,0⟩
/-- Rotation entry 469 in the panel certificates modulo 7. -/
noncomputable def e7x469 : Entry := ⟨((-70,-35,-70),(-35,-70,70),(-70,70,35)),3,0,0⟩
/-- Rotation entry 470 in the panel certificates modulo 7. -/
noncomputable def e7x470 : Entry := ⟨((-70,-35,70),(-35,-70,-70),(70,-70,35)),4,0,0⟩
/-- Rotation entry 471 in the panel certificates modulo 7. -/
noncomputable def e7x471 : Entry := ⟨((-70,70,35),(70,77,-14),(35,-14,98)),3,5,0⟩
/-- Rotation entry 472 in the panel certificates modulo 7. -/
noncomputable def e7x472 : Entry := ⟨((-70,-14,-77),(70,35,-70),(35,-98,-14)),4,5,0⟩
/-- Rotation entry 473 in the panel certificates modulo 7. -/
noncomputable def e7x473 : Entry := ⟨((-70,35,-70),(70,-14,-77),(-35,-98,-14)),1,5,0⟩
/-- Rotation entry 474 in the panel certificates modulo 7. -/
noncomputable def e7x474 : Entry := ⟨((-84,-63,0),(63,-84,0),(0,0,-105)),0,4,0⟩
/-- Rotation entry 475 in the panel certificates modulo 7. -/
noncomputable def e7x475 : Entry := ⟨((-25,-100,20),(100,-20,25),(-20,25,100)),1,0,3⟩
/-- Rotation entry 476 in the panel certificates modulo 7. -/
noncomputable def e7x476 : Entry := ⟨((40,-80,55),(-20,-65,-80),(-95,-20,40)),1,0,4⟩
/-- Rotation entry 477 in the panel certificates modulo 7. -/
noncomputable def e7x477 : Entry := ⟨((25,-20,100),(100,25,-20),(20,-100,-25)),1,0,8⟩
/-- Rotation entry 478 in the panel certificates modulo 7. -/
noncomputable def e7x478 : Entry := ⟨((70,70,-35),(35,-70,-70),(70,-35,70)),1,0,0⟩
/-- Rotation entry 479 in the panel certificates modulo 7. -/
noncomputable def e7x479 : Entry := ⟨((70,70,35),(70,-35,-70),(-35,70,-70)),2,0,0⟩
/-- Rotation entry 480 in the panel certificates modulo 7. -/
noncomputable def e7x480 : Entry := ⟨((35,70,-70),(70,-70,-35),(70,35,70)),3,0,0⟩
/-- Rotation entry 481 in the panel certificates modulo 7. -/
noncomputable def e7x481 : Entry := ⟨((0,0,105),(84,-63,0),(63,84,0)),0,1,0⟩
/-- Rotation entry 482 in the panel certificates modulo 7. -/
noncomputable def e7x482 : Entry := ⟨((0,63,84),(0,84,-63),(105,0,0)),0,5,0⟩
/-- Rotation entry 483 in the panel certificates modulo 7. -/
noncomputable def e7x483 : Entry := ⟨((45,-30,90),(30,-90,-45),(90,45,-30)),0,0,3⟩
/-- Rotation entry 484 in the panel certificates modulo 7. -/
noncomputable def e7x484 : Entry := ⟨((-45,90,30),(30,45,-90),(90,30,45)),0,0,4⟩
/-- Rotation entry 485 in the panel certificates modulo 7. -/
noncomputable def e7x485 : Entry := ⟨((30,45,90),(-90,-30,45),(45,-90,30)),0,0,5⟩
/-- Rotation entry 486 in the panel certificates modulo 7. -/
noncomputable def e7x486 : Entry := ⟨((45,30,90),(90,-45,-30),(30,90,-45)),0,0,6⟩
/-- Rotation entry 487 in the panel certificates modulo 7. -/
noncomputable def e7x487 : Entry := ⟨((-45,30,90),(-30,90,-45),(90,45,30)),0,0,7⟩
/-- Rotation entry 488 in the panel certificates modulo 7. -/
noncomputable def e7x488 : Entry := ⟨((45,90,-30),(30,-45,-90),(-90,30,-45)),0,0,8⟩
/-- Rotation entry 489 in the panel certificates modulo 7. -/
noncomputable def e7x489 : Entry := ⟨((35,70,70),(-14,-70,77),(98,-35,-14)),4,3,0⟩
/-- Rotation entry 490 in the panel certificates modulo 7. -/
noncomputable def e7x490 : Entry := ⟨((-3,54,90),(-90,45,-30),(54,78,-45)),0,4,2⟩
/-- Rotation entry 491 in the panel certificates modulo 7. -/
noncomputable def e7x491 : Entry := ⟨((0,84,-63),(0,-63,-84),(-105,0,0)),0,5,0⟩
/-- Rotation entry 492 in the panel certificates modulo 7. -/
noncomputable def e7x492 : Entry := ⟨((-14,70,77),(35,-70,70),(98,35,-14)),2,3,0⟩
/-- Rotation entry 493 in the panel certificates modulo 7. -/
noncomputable def e7x493 : Entry := ⟨((14,98,-35),(-77,-14,-70),(-70,35,70)),2,4,0⟩
/-- Rotation entry 494 in the panel certificates modulo 7. -/
noncomputable def e7x494 : Entry := ⟨((-20,95,-40),(-80,-40,-55),(-65,20,80)),4,0,3⟩
/-- Rotation entry 495 in the panel certificates modulo 7. -/
noncomputable def e7x495 : Entry := ⟨((54,3,-90),(78,-54,45),(45,90,30)),0,4,1⟩
/-- Rotation entry 496 in the panel certificates modulo 7. -/
noncomputable def e7x496 : Entry := ⟨((-30,45,-90),(-90,30,45),(45,90,30)),0,0,1⟩
/-- Rotation entry 497 in the panel certificates modulo 7. -/
noncomputable def e7x497 : Entry := ⟨((30,90,45),(90,-45,30),(-45,-30,90)),0,0,2⟩
/-- Rotation entry 498 in the panel certificates modulo 7. -/
noncomputable def e7x498 : Entry := ⟨((-70,70,-35),(-14,35,98),(77,70,-14)),4,2,0⟩
/-- Rotation entry 499 in the panel certificates modulo 7. -/
noncomputable def e7x499 : Entry := ⟨((-18,99,30),(51,-18,90),(-90,-30,45)),0,4,5⟩
/-- Rotation entry 500 in the panel certificates modulo 7. -/
noncomputable def e7x500 : Entry := ⟨((18,51,90),(30,-90,45),(-99,-18,30)),0,4,7⟩
/-- Rotation entry 501 in the panel certificates modulo 7. -/
noncomputable def e7x501 : Entry := ⟨((30,45,90),(-90,54,3),(45,78,-54)),0,6,5⟩
/-- Rotation entry 502 in the panel certificates modulo 7. -/
noncomputable def e7x502 : Entry := ⟨((55,80,-40),(80,-23,64),(-40,64,73)),4,6,7⟩
/-- Rotation entry 503 in the panel certificates modulo 7. -/
noncomputable def e7x503 : Entry := ⟨((30,-45,90),(-90,-54,3),(-45,78,54)),0,5,1⟩
/-- Rotation entry 504 in the panel certificates modulo 7. -/
noncomputable def e7x504 : Entry := ⟨((45,90,30),(30,18,-99),(90,-51,18)),0,6,1⟩
/-- Rotation entry 505 in the panel certificates modulo 7. -/
noncomputable def e7x505 : Entry := ⟨((0,105,0),(63,0,84),(-84,0,63)),0,2,0⟩
/-- Rotation entry 506 in the panel certificates modulo 7. -/
noncomputable def e7x506 : Entry := ⟨((70,35,-70),(-77,14,-70),(14,-98,-35)),4,1,0⟩
/-- Rotation entry 507 in the panel certificates modulo 7. -/
noncomputable def e7x507 : Entry := ⟨((-40,80,55),(-20,-65,80),(95,20,40)),2,0,5⟩
/-- Rotation entry 508 in the panel certificates modulo 7. -/
noncomputable def e7x508 : Entry := ⟨((-40,95,20),(-80,-20,-65),(-55,-40,80)),1,0,1⟩
/-- Rotation entry 509 in the panel certificates modulo 7. -/
noncomputable def e7x509 : Entry := ⟨((20,40,95),(80,55,-40),(65,-80,20)),3,0,1⟩
/-- Rotation entry 510 in the panel certificates modulo 7. -/
noncomputable def e7x510 : Entry := ⟨((-18,90,51),(-99,-30,18),(-30,45,-90)),0,2,1⟩
/-- Rotation entry 511 in the panel certificates modulo 7. -/
noncomputable def e7x511 : Entry := ⟨((-45,-90,30),(-90,30,-45),(-30,45,90)),0,0,8⟩
/-- Rotation entry 512 in the panel certificates modulo 7. -/
noncomputable def e7x512 : Entry := ⟨((35,-70,70),(-14,70,77),(-98,-35,14)),2,3,0⟩
/-- Rotation entry 513 in the panel certificates modulo 7. -/
noncomputable def e7x513 : Entry := ⟨((-20,-65,80),(-40,80,55),(-95,-20,-40)),2,0,5⟩
/-- Rotation entry 514 in the panel certificates modulo 7. -/
noncomputable def e7x514 : Entry := ⟨((80,-65,-20),(-40,-20,-95),(-55,-80,40)),4,0,7⟩
/-- Rotation entry 515 in the panel certificates modulo 7. -/
noncomputable def e7x515 : Entry := ⟨((54,-90,-3),(78,45,54),(-45,-30,90)),0,2,2⟩
/-- Rotation entry 516 in the panel certificates modulo 7. -/
noncomputable def e7x516 : Entry := ⟨((-90,-30,-45),(54,-45,-78),(3,-90,54)),0,2,4⟩
/-- Rotation entry 517 in the panel certificates modulo 7. -/
noncomputable def e7x517 : Entry := ⟨((-51,-90,18),(-18,30,99),(90,-45,30)),0,3,2⟩
/-- Rotation entry 518 in the panel certificates modulo 7. -/
noncomputable def e7x518 : Entry := ⟨((-18,-90,-51),(-99,30,-18),(30,45,-90)),0,3,4⟩
/-- Rotation entry 519 in the panel certificates modulo 7. -/
noncomputable def e7x519 : Entry := ⟨((-54,-78,45),(-90,45,-30),(3,-54,-90)),0,4,2⟩
/-- Rotation entry 520 in the panel certificates modulo 7. -/
noncomputable def e7x520 : Entry := ⟨((-90,-30,-45),(-51,18,90),(18,-99,30)),0,4,4⟩
/-- Rotation entry 521 in the panel certificates modulo 7. -/
noncomputable def e7x521 : Entry := ⟨((30,-99,-18),(-45,-30,90),(90,18,51)),0,6,2⟩
/-- Rotation entry 522 in the panel certificates modulo 7. -/
noncomputable def e7x522 : Entry := ⟨((45,-90,-30),(-30,18,-99),(-90,-51,18)),0,6,4⟩
/-- Rotation entry 523 in the panel certificates modulo 7. -/
noncomputable def e7x523 : Entry := ⟨((0,-84,-63),(105,0,0),(0,-63,84)),0,6,0⟩
/-- Rotation entry 524 in the panel certificates modulo 7. -/
noncomputable def e7x524 : Entry := ⟨((-77,-14,-70),(14,98,-35),(70,-35,-70)),2,4,0⟩
/-- Rotation entry 525 in the panel certificates modulo 7. -/
noncomputable def e7x525 : Entry := ⟨((-40,-20,-95),(80,-65,-20),(-55,-80,40)),4,0,7⟩
/-- Rotation entry 526 in the panel certificates modulo 7. -/
noncomputable def e7x526 : Entry := ⟨((-20,-40,95),(-65,80,20),(-80,-55,-40)),4,0,8⟩
/-- Rotation entry 527 in the panel certificates modulo 7. -/
noncomputable def e7x527 : Entry := ⟨((35,-70,-70),(98,35,14),(14,-70,77)),1,2,0⟩
/-- Rotation entry 528 in the panel certificates modulo 7. -/
noncomputable def e7x528 : Entry := ⟨((70,-35,70),(-77,-14,70),(-14,-98,-35)),1,4,0⟩
/-- Rotation entry 529 in the panel certificates modulo 7. -/
noncomputable def e7x529 : Entry := ⟨((70,-77,14),(-35,-14,98),(-70,-70,-35)),2,5,0⟩
/-- Rotation entry 530 in the panel certificates modulo 7. -/
noncomputable def e7x530 : Entry := ⟨((-14,-70,-77),(-98,35,-14),(-35,-70,70)),3,2,0⟩
/-- Rotation entry 531 in the panel certificates modulo 7. -/
noncomputable def e7x531 : Entry := ⟨((14,-35,98),(77,70,14),(70,-70,-35)),3,3,0⟩
/-- Rotation entry 532 in the panel certificates modulo 7. -/
noncomputable def e7x532 : Entry := ⟨((20,-40,95),(-80,55,40),(-65,-80,-20)),1,0,5⟩
/-- Rotation entry 533 in the panel certificates modulo 7. -/
noncomputable def e7x533 : Entry := ⟨((-30,-45,90),(18,90,51),(99,-30,18)),0,3,4⟩
/-- Rotation entry 534 in the panel certificates modulo 7. -/
noncomputable def e7x534 : Entry := ⟨((30,-90,45),(18,51,90),(99,18,-30)),0,4,7⟩
/-- Rotation entry 535 in the panel certificates modulo 7. -/
noncomputable def e7x535 : Entry := ⟨((-30,-45,90),(-90,54,-3),(-45,-78,-54)),0,5,4⟩
/-- Rotation entry 536 in the panel certificates modulo 7. -/
noncomputable def e7x536 : Entry := ⟨((0,-105,0),(-84,0,-63),(-63,0,84)),0,3,0⟩
/-- Rotation entry 537 in the panel certificates modulo 7. -/
noncomputable def e7x537 : Entry := ⟨((-98,14,-35),(35,70,-70),(14,-77,-70)),3,4,0⟩
/-- Rotation entry 538 in the panel certificates modulo 7. -/
noncomputable def e7x538 : Entry := ⟨((-77,-14,70),(70,-35,70),(14,98,35)),1,4,0⟩
/-- Rotation entry 539 in the panel certificates modulo 7. -/
noncomputable def e7x539 : Entry := ⟨((-95,40,-20),(20,80,65),(-40,-55,80)),1,0,7⟩
/-- Rotation entry 540 in the panel certificates modulo 7. -/
noncomputable def e7x540 : Entry := ⟨((20,-25,100),(25,100,20),(-100,20,25)),2,0,7⟩
/-- Rotation entry 541 in the panel certificates modulo 7. -/
noncomputable def e7x541 : Entry := ⟨((-80,-20,65),(-55,-40,-80),(-40,95,-20)),2,0,8⟩
/-- Rotation entry 542 in the panel certificates modulo 7. -/
noncomputable def e7x542 : Entry := ⟨((-20,-100,25),(100,-25,-20),(25,20,100)),3,0,4⟩
/-- Rotation entry 543 in the panel certificates modulo 7. -/
noncomputable def e7x543 : Entry := ⟨((65,-20,80),(-20,95,40),(-80,-40,55)),3,0,7⟩
/-- Rotation entry 544 in the panel certificates modulo 7. -/
noncomputable def e7x544 : Entry := ⟨((35,-70,70),(-70,35,70),(70,70,35)),2,0,0⟩
/-- Rotation entry 545 in the panel certificates modulo 7. -/
noncomputable def e7x545 : Entry := ⟨((45,-90,30),(-90,-30,45),(30,45,90)),0,0,5⟩
/-- Rotation entry 546 in the panel certificates modulo 7. -/
noncomputable def e7x546 : Entry := ⟨((65,-80,20),(80,55,-40),(20,40,95)),3,0,1⟩
/-- Rotation entry 547 in the panel certificates modulo 7. -/
noncomputable def e7x547 : Entry := ⟨((-40,55,80),(20,-80,65),(95,40,20)),3,0,2⟩
/-- Rotation entry 548 in the panel certificates modulo 7. -/
noncomputable def e7x548 : Entry := ⟨((14,98,35),(-70,35,-70),(77,14,-70)),1,4,0⟩
/-- Rotation entry 549 in the panel certificates modulo 7. -/
noncomputable def e7x549 : Entry := ⟨((-70,77,14),(-70,-70,35),(35,14,98)),1,6,0⟩
/-- Rotation entry 550 in the panel certificates modulo 7. -/
noncomputable def e7x550 : Entry := ⟨((14,70,77),(-98,35,-14),(-35,-70,70)),3,2,0⟩
/-- Rotation entry 551 in the panel certificates modulo 7. -/
noncomputable def e7x551 : Entry := ⟨((-35,-70,70),(-70,-35,-70),(70,-70,-35)),3,0,0⟩
/-- Rotation entry 552 in the panel certificates modulo 7. -/
noncomputable def e7x552 : Entry := ⟨((-98,-14,35),(-35,70,-70),(14,77,70)),2,1,0⟩
/-- Rotation entry 553 in the panel certificates modulo 7. -/
noncomputable def e7x553 : Entry := ⟨((70,-14,77),(70,-35,-70),(-35,-98,14)),2,6,0⟩
/-- Rotation entry 554 in the panel certificates modulo 7. -/
noncomputable def e7x554 : Entry := ⟨((-3,-90,54),(90,-30,-45),(-54,-45,-78)),0,3,1⟩
/-- Rotation entry 555 in the panel certificates modulo 7. -/
noncomputable def e7x555 : Entry := ⟨((40,-20,95),(80,65,-20),(55,-80,-40)),2,0,2⟩
/-- Rotation entry 556 in the panel certificates modulo 7. -/
noncomputable def e7x556 : Entry := ⟨((51,18,90),(18,99,-30),(-90,30,45)),0,1,1⟩
/-- Rotation entry 557 in the panel certificates modulo 7. -/
noncomputable def e7x557 : Entry := ⟨((-30,-18,99),(45,90,30),(-90,51,-18)),0,6,1⟩
/-- Rotation entry 558 in the panel certificates modulo 7. -/
noncomputable def e7x558 : Entry := ⟨((55,-80,40),(80,65,20),(-40,20,95)),1,0,6⟩
/-- Rotation entry 559 in the panel certificates modulo 7. -/
noncomputable def e7x559 : Entry := ⟨((80,-40,55),(-20,-95,-40),(-65,-20,80)),2,0,6⟩
/-- Rotation entry 560 in the panel certificates modulo 7. -/
noncomputable def e7x560 : Entry := ⟨((-90,-54,3),(45,-78,-54),(30,-45,90)),0,5,1⟩
/-- Rotation entry 561 in the panel certificates modulo 7. -/
noncomputable def e7x561 : Entry := ⟨((-70,-70,35),(-70,77,14),(-35,-14,-98)),1,6,0⟩
/-- Rotation entry 562 in the panel certificates modulo 7. -/
noncomputable def e7x562 : Entry := ⟨((-90,3,54),(-45,54,-78),(-30,-90,-45)),0,5,2⟩
/-- Rotation entry 563 in the panel certificates modulo 7. -/
noncomputable def e7x563 : Entry := ⟨((14,70,-77),(35,70,70),(-98,35,14)),4,3,0⟩
/-- Rotation entry 564 in the panel certificates modulo 7. -/
noncomputable def e7x564 : Entry := ⟨((-77,14,-70),(-14,98,35),(70,35,-70)),4,1,0⟩
/-- Rotation entry 565 in the panel certificates modulo 7. -/
noncomputable def e7x565 : Entry := ⟨((-80,65,-20),(55,80,40),(40,20,-95)),3,0,3⟩
/-- Rotation entry 566 in the panel certificates modulo 7. -/
noncomputable def e7x566 : Entry := ⟨((-25,100,20),(-100,-20,-25),(20,25,-100)),3,0,6⟩
/-- Rotation entry 567 in the panel certificates modulo 7. -/
noncomputable def e7x567 : Entry := ⟨((77,-70,-14),(-70,-70,-35),(14,35,-98)),2,2,0⟩
/-- Rotation entry 568 in the panel certificates modulo 7. -/
noncomputable def e7x568 : Entry := ⟨((77,70,-14),(-14,35,98),(-70,70,-35)),4,2,0⟩
/-- Rotation entry 569 in the panel certificates modulo 7. -/
noncomputable def e7x569 : Entry := ⟨((3,90,54),(90,-30,45),(54,45,-78)),0,2,8⟩
/-- Rotation entry 570 in the panel certificates modulo 7. -/
noncomputable def e7x570 : Entry := ⟨((0,84,-63),(0,63,84),(-105,0,0)),0,5,0⟩
/-- Rotation entry 571 in the panel certificates modulo 7. -/
noncomputable def e7x571 : Entry := ⟨((20,-95,-40),(65,-20,80),(80,40,-55)),3,0,7⟩
/-- Rotation entry 572 in the panel certificates modulo 7. -/
noncomputable def e7x572 : Entry := ⟨((-44,-25,-92),(-8,-100,31),(-95,20,40)),3,2,8⟩
/-- Rotation entry 573 in the panel certificates modulo 7. -/
noncomputable def e7x573 : Entry := ⟨((-90,30,-45),(-45,-90,30),(30,-45,-90)),0,0,8⟩
/-- Rotation entry 574 in the panel certificates modulo 7. -/
noncomputable def e7x574 : Entry := ⟨((-35,70,-70),(-98,-14,35),(-14,-77,-70)),2,1,0⟩
/-- Rotation entry 575 in the panel certificates modulo 7. -/
noncomputable def e7x575 : Entry := ⟨((-35,-70,-70),(-70,-35,70),(-70,70,-35)),4,0,0⟩
/-- Rotation entry 576 in the panel certificates modulo 7. -/
noncomputable def e7x576 : Entry := ⟨((40,95,-20),(-80,20,-65),(55,-40,-80)),3,0,5⟩
/-- Rotation entry 577 in the panel certificates modulo 7. -/
noncomputable def e7x577 : Entry := ⟨((14,98,-35),(77,14,70),(-70,35,70)),2,4,0⟩
/-- Rotation entry 578 in the panel certificates modulo 7. -/
noncomputable def e7x578 : Entry := ⟨((-30,-90,-45),(99,-18,-30),(-18,51,-90)),0,1,2⟩
/-- Rotation entry 579 in the panel certificates modulo 7. -/
noncomputable def e7x579 : Entry := ⟨((-90,-45,-30),(-3,-54,90),(54,-78,-45)),0,1,7⟩
/-- Rotation entry 580 in the panel certificates modulo 7. -/
noncomputable def e7x580 : Entry := ⟨((-70,35,-70),(14,98,35),(-77,-14,70)),1,4,0⟩
/-- Rotation entry 581 in the panel certificates modulo 7. -/
noncomputable def e7x581 : Entry := ⟨((-35,-70,70),(14,-77,-70),(-98,14,-35)),3,4,0⟩
/-- Rotation entry 582 in the panel certificates modulo 7. -/
noncomputable def e7x582 : Entry := ⟨((-90,-45,-30),(-54,78,45),(3,54,-90)),0,1,7⟩
/-- Rotation entry 583 in the panel certificates modulo 7. -/
noncomputable def e7x583 : Entry := ⟨((-64,23,80),(-40,80,-55),(-73,-64,-40)),1,1,4⟩
/-- Rotation entry 584 in the panel certificates modulo 7. -/
noncomputable def e7x584 : Entry := ⟨((-65,-20,-80),(80,-40,-55),(-20,-95,40)),1,0,2⟩
/-- Rotation entry 585 in the panel certificates modulo 7. -/
noncomputable def e7x585 : Entry := ⟨((-95,-40,-20),(40,-55,-80),(-20,80,-65)),3,0,2⟩
/-- Rotation entry 586 in the panel certificates modulo 7. -/
noncomputable def e7x586 : Entry := ⟨((-90,30,-45),(-18,-99,-30),(-51,-18,90)),0,1,8⟩
/-- Rotation entry 587 in the panel certificates modulo 7. -/
noncomputable def e7x587 : Entry := ⟨((-54,-90,3),(78,-45,54),(-45,30,90)),0,2,7⟩
/-- Rotation entry 588 in the panel certificates modulo 7. -/
noncomputable def e7x588 : Entry := ⟨((-54,-45,78),(90,-30,45),(-3,-90,-54)),0,2,8⟩
/-- Rotation entry 589 in the panel certificates modulo 7. -/
noncomputable def e7x589 : Entry := ⟨((78,54,-45),(45,-90,-30),(-54,3,-90)),0,1,4⟩
/-- Rotation entry 590 in the panel certificates modulo 7. -/
noncomputable def e7x590 : Entry := ⟨((-30,18,-99),(45,-90,-30),(90,51,-18)),0,6,4⟩
/-- Rotation entry 591 in the panel certificates modulo 7. -/
noncomputable def e7x591 : Entry := ⟨((20,100,25),(-80,-1,68),(-65,32,-76)),4,6,5⟩
/-- Rotation entry 592 in the panel certificates modulo 7. -/
noncomputable def e7x592 : Entry := ⟨((-40,-55,80),(64,-80,-23),(73,40,64)),1,2,7⟩
/-- Rotation entry 593 in the panel certificates modulo 7. -/
noncomputable def e7x593 : Entry := ⟨((16,-55,88),(-55,-80,-40),(-88,40,41)),3,2,3⟩
/-- Rotation entry 594 in the panel certificates modulo 7. -/
noncomputable def e7x594 : Entry := ⟨((-14,-77,-70),(-35,70,-70),(98,14,-35)),2,1,0⟩
/-- Rotation entry 595 in the panel certificates modulo 7. -/
noncomputable def e7x595 : Entry := ⟨((-100,-25,-20),(-20,100,-25),(25,-20,-100)),2,0,1⟩
/-- Rotation entry 596 in the panel certificates modulo 7. -/
noncomputable def e7x596 : Entry := ⟨((-99,-30,18),(-18,90,51),(30,-45,90)),0,2,1⟩
/-- Rotation entry 597 in the panel certificates modulo 7. -/
noncomputable def e7x597 : Entry := ⟨((45,-30,-90),(-78,45,-54),(-54,-90,3)),0,2,7⟩
/-- Rotation entry 598 in the panel certificates modulo 7. -/
noncomputable def e7x598 : Entry := ⟨((-70,-70,-35),(77,-70,-14),(-14,-35,98)),2,2,0⟩
/-- Rotation entry 599 in the panel certificates modulo 7. -/
noncomputable def e7x599 : Entry := ⟨((-20,-80,65),(95,-40,-20),(40,55,80)),2,0,3⟩
/-- Rotation entry 600 in the panel certificates modulo 7. -/
noncomputable def e7x600 : Entry := ⟨((-100,20,25),(25,100,20),(20,-25,100)),2,0,7⟩
/-- Rotation entry 601 in the panel certificates modulo 7. -/
noncomputable def e7x601 : Entry := ⟨((-45,-90,30),(78,-54,-45),(54,3,90)),0,4,8⟩
/-- Rotation entry 602 in the panel certificates modulo 7. -/
noncomputable def e7x602 : Entry := ⟨((70,-35,70),(-35,-98,-14),(-70,14,77)),1,5,0⟩
/-- Rotation entry 603 in the panel certificates modulo 7. -/
noncomputable def e7x603 : Entry := ⟨((-30,45,90),(-18,90,-51),(-99,-30,-18)),0,3,8⟩
/-- Rotation entry 604 in the panel certificates modulo 7. -/
noncomputable def e7x604 : Entry := ⟨((20,-40,95),(-65,-80,-20),(-80,55,40)),1,0,5⟩
/-- Rotation entry 605 in the panel certificates modulo 7. -/
noncomputable def e7x605 : Entry := ⟨((90,-45,30),(51,90,-18),(-18,30,99)),0,3,2⟩
/-- Rotation entry 606 in the panel certificates modulo 7. -/
noncomputable def e7x606 : Entry := ⟨((-35,70,70),(98,35,14),(14,-70,77)),1,2,0⟩
/-- Rotation entry 607 in the panel certificates modulo 7. -/
noncomputable def e7x607 : Entry := ⟨((-70,35,70),(35,98,-14),(-70,14,-77)),2,6,0⟩
/-- Rotation entry 608 in the panel certificates modulo 7. -/
noncomputable def e7x608 : Entry := ⟨((-99,30,18),(-30,-45,-90),(-18,-90,51)),0,2,5⟩
/-- Rotation entry 609 in the panel certificates modulo 7. -/
noncomputable def e7x609 : Entry := ⟨((51,-18,90),(90,30,-45),(-18,99,30)),0,4,5⟩
/-- Rotation entry 610 in the panel certificates modulo 7. -/
noncomputable def e7x610 : Entry := ⟨((-45,-90,-30),(54,3,-90),(78,-54,45)),0,4,1⟩
/-- Rotation entry 611 in the panel certificates modulo 7. -/
noncomputable def e7x611 : Entry := ⟨((30,45,-90),(-45,90,30),(-90,-30,-45)),0,0,4⟩
/-- Rotation entry 612 in the panel certificates modulo 7. -/
noncomputable def e7x612 : Entry := ⟨((105,0,0),(0,-105,0),(0,0,-105)),0,0,0⟩
/-- Rotation entry 613 in the panel certificates modulo 7. -/
noncomputable def e7x613 : Entry := ⟨((70,-35,70),(35,-70,-70),(70,70,-35)),1,0,0⟩
/-- Rotation entry 614 in the panel certificates modulo 7. -/
noncomputable def e7x614 : Entry := ⟨((35,70,-70),(-70,70,35),(70,35,70)),3,0,0⟩
/-- Rotation entry 615 in the panel certificates modulo 7. -/
noncomputable def e7x615 : Entry := ⟨((63,84,0),(0,0,105),(84,-63,0)),0,1,0⟩
/-- Rotation entry 616 in the panel certificates modulo 7. -/
noncomputable def e7x616 : Entry := ⟨((63,0,-84),(-84,0,-63),(0,105,0)),0,3,0⟩
/-- Rotation entry 617 in the panel certificates modulo 7. -/
noncomputable def e7x617 : Entry := ⟨((90,-30,-45),(-30,45,-90),(45,90,30)),0,0,1⟩
/-- Rotation entry 618 in the panel certificates modulo 7. -/
noncomputable def e7x618 : Entry := ⟨((45,30,-90),(-90,45,-30),(30,90,45)),0,0,2⟩
/-- Rotation entry 619 in the panel certificates modulo 7. -/
noncomputable def e7x619 : Entry := ⟨((45,90,-30),(-30,45,90),(90,-30,45)),0,0,8⟩
/-- Rotation entry 620 in the panel certificates modulo 7. -/
noncomputable def e7x620 : Entry := ⟨((35,-98,-14),(-70,-14,-77),(-70,-35,70)),4,5,0⟩
/-- Rotation entry 621 in the panel certificates modulo 7. -/
noncomputable def e7x621 : Entry := ⟨((35,-14,-98),(-70,-77,-14),(-70,70,-35)),4,6,0⟩
/-- Rotation entry 622 in the panel certificates modulo 7. -/
noncomputable def e7x622 : Entry := ⟨((70,-14,77),(-70,35,70),(-35,-98,14)),2,6,0⟩
/-- Rotation entry 623 in the panel certificates modulo 7. -/
noncomputable def e7x623 : Entry := ⟨((70,35,70),(-70,-14,77),(35,-98,14)),3,6,0⟩
/-- Rotation entry 624 in the panel certificates modulo 7. -/
noncomputable def e7x624 : Entry := ⟨((-20,-65,-80),(40,-80,55),(95,20,-40)),1,0,4⟩
/-- Rotation entry 625 in the panel certificates modulo 7. -/
noncomputable def e7x625 : Entry := ⟨((70,-35,-70),(35,-70,70),(-70,-70,-35)),2,0,0⟩
/-- Rotation entry 626 in the panel certificates modulo 7. -/
noncomputable def e7x626 : Entry := ⟨((90,30,-45),(30,45,90),(45,-90,30)),0,0,5⟩
/-- Rotation entry 627 in the panel certificates modulo 7. -/
noncomputable def e7x627 : Entry := ⟨((-30,-90,45),(-45,-30,-90),(90,-45,-30)),0,0,6⟩
/-- Rotation entry 628 in the panel certificates modulo 7. -/
noncomputable def e7x628 : Entry := ⟨((30,-90,45),(-45,30,90),(-90,-45,-30)),0,0,7⟩
/-- Rotation entry 629 in the panel certificates modulo 7. -/
noncomputable def e7x629 : Entry := ⟨((0,-84,63),(-105,0,0),(0,-63,-84)),0,5,0⟩
/-- Rotation entry 630 in the panel certificates modulo 7. -/
noncomputable def e7x630 : Entry := ⟨((-70,70,35),(35,70,-70),(-70,-35,-70)),3,0,0⟩
/-- Rotation entry 631 in the panel certificates modulo 7. -/
noncomputable def e7x631 : Entry := ⟨((0,0,105),(63,84,0),(-84,63,0)),0,1,0⟩
/-- Rotation entry 632 in the panel certificates modulo 7. -/
noncomputable def e7x632 : Entry := ⟨((-105,0,0),(0,-84,63),(0,63,84)),0,5,0⟩
/-- Rotation entry 633 in the panel certificates modulo 7. -/
noncomputable def e7x633 : Entry := ⟨((-90,45,-30),(45,30,-90),(-30,-90,-45)),0,0,2⟩
/-- Rotation entry 634 in the panel certificates modulo 7. -/
noncomputable def e7x634 : Entry := ⟨((30,45,90),(90,30,-45),(-45,90,-30)),0,0,5⟩
/-- Rotation entry 635 in the panel certificates modulo 7. -/
noncomputable def e7x635 : Entry := ⟨((-45,30,90),(30,-90,45),(90,45,30)),0,0,7⟩
/-- Rotation entry 636 in the panel certificates modulo 7. -/
noncomputable def e7x636 : Entry := ⟨((-30,45,90),(45,90,-30),(-90,30,-45)),0,0,8⟩
/-- Rotation entry 637 in the panel certificates modulo 7. -/
noncomputable def e7x637 : Entry := ⟨((-70,-70,35),(14,35,98),(-77,70,-14)),1,3,0⟩
/-- Rotation entry 638 in the panel certificates modulo 7. -/
noncomputable def e7x638 : Entry := ⟨((-95,20,-40),(20,-65,-80),(40,80,-55)),4,0,1⟩
/-- Rotation entry 639 in the panel certificates modulo 7. -/
noncomputable def e7x639 : Entry := ⟨((-84,0,-63),(63,0,-84),(0,-105,0)),0,3,0⟩
/-- Rotation entry 640 in the panel certificates modulo 7. -/
noncomputable def e7x640 : Entry := ⟨((-45,30,-90),(-90,-45,30),(-30,90,45)),0,0,3⟩
/-- Rotation entry 641 in the panel certificates modulo 7. -/
noncomputable def e7x641 : Entry := ⟨((-45,-30,-90),(-30,-90,45),(-90,45,30)),0,0,6⟩
/-- Rotation entry 642 in the panel certificates modulo 7. -/
noncomputable def e7x642 : Entry := ⟨((-90,-45,30),(-45,30,-90),(30,-90,-45)),0,0,3⟩
/-- Rotation entry 643 in the panel certificates modulo 7. -/
noncomputable def e7x643 : Entry := ⟨((-70,35,-70),(-14,-98,-35),(-77,-14,70)),1,4,0⟩
/-- Rotation entry 644 in the panel certificates modulo 7. -/
noncomputable def e7x644 : Entry := ⟨((-98,14,-35),(14,-77,-70),(-35,-70,70)),3,4,0⟩
/-- Rotation entry 645 in the panel certificates modulo 7. -/
noncomputable def e7x645 : Entry := ⟨((-70,-70,35),(-14,-35,-98),(-77,70,-14)),1,3,0⟩
/-- Rotation entry 646 in the panel certificates modulo 7. -/
noncomputable def e7x646 : Entry := ⟨((-98,-35,14),(14,-70,-77),(-35,70,-70)),2,3,0⟩
/-- Rotation entry 647 in the panel certificates modulo 7. -/
noncomputable def e7x647 : Entry := ⟨((-30,-45,90),(-45,90,30),(-90,-30,-45)),0,0,4⟩
/-- Rotation entry 648 in the panel certificates modulo 7. -/
noncomputable def e7x648 : Entry := ⟨((-77,-70,14),(70,-70,35),(-14,35,98)),4,2,0⟩
/-- Rotation entry 649 in the panel certificates modulo 7. -/
noncomputable def e7x649 : Entry := ⟨((-100,20,-25),(20,-25,-100),(25,100,-20)),1,0,3⟩
/-- Rotation entry 650 in the panel certificates modulo 7. -/
noncomputable def e7x650 : Entry := ⟨((0,-105,0),(105,0,0),(0,0,105)),0,0,0⟩
/-- Rotation entry 651 in the panel certificates modulo 7. -/
noncomputable def e7x651 : Entry := ⟨((0,0,-105),(-84,-63,0),(-63,84,0)),0,4,0⟩
/-- Rotation entry 652 in the panel certificates modulo 7. -/
noncomputable def e7x652 : Entry := ⟨((-30,45,-90),(90,-30,-45),(-45,-90,-30)),0,0,1⟩
/-- Rotation entry 653 in the panel certificates modulo 7. -/
noncomputable def e7x653 : Entry := ⟨((-45,90,30),(-30,-45,90),(90,30,45)),0,0,4⟩
/-- Rotation entry 654 in the panel certificates modulo 7. -/
noncomputable def e7x654 : Entry := ⟨((-70,70,-35),(-70,-35,70),(35,70,70)),4,0,0⟩
/-- Rotation entry 655 in the panel certificates modulo 7. -/
noncomputable def e7x655 : Entry := ⟨((0,105,0),(84,0,-63),(-63,0,-84)),0,2,0⟩
/-- Rotation entry 656 in the panel certificates modulo 7. -/
noncomputable def e7x656 : Entry := ⟨((0,84,63),(0,-63,84),(105,0,0)),0,6,0⟩
/-- Rotation entry 657 in the panel certificates modulo 7. -/
noncomputable def e7x657 : Entry := ⟨((18,99,-30),(-90,30,45),(-51,-18,-90)),0,1,1⟩
/-- Rotation entry 658 in the panel certificates modulo 7. -/
noncomputable def e7x658 : Entry := ⟨((-18,51,90),(-99,18,-30),(-30,-90,45)),0,1,6⟩
/-- Rotation entry 659 in the panel certificates modulo 7. -/
noncomputable def e7x659 : Entry := ⟨((99,30,18),(18,-90,51),(30,-45,-90)),0,3,8⟩
/-- Rotation entry 660 in the panel certificates modulo 7. -/
noncomputable def e7x660 : Entry := ⟨((45,90,-30),(-54,-3,-90),(78,-54,-45)),0,4,8⟩
/-- Rotation entry 661 in the panel certificates modulo 7. -/
noncomputable def e7x661 : Entry := ⟨((45,30,90),(30,-99,18),(90,18,-51)),0,5,6⟩
/-- Rotation entry 662 in the panel certificates modulo 7. -/
noncomputable def e7x662 : Entry := ⟨((68,80,1),(-76,65,-32),(25,-20,-100)),2,3,1⟩
/-- Rotation entry 663 in the panel certificates modulo 7. -/
noncomputable def e7x663 : Entry := ⟨((100,25,20),(32,-76,-65),(1,-68,80)),2,4,1⟩
/-- Rotation entry 664 in the panel certificates modulo 7. -/
noncomputable def e7x664 : Entry := ⟨((65,-52,64),(80,20,-65),(20,89,52)),2,5,8⟩
/-- Rotation entry 665 in the panel certificates modulo 7. -/
noncomputable def e7x665 : Entry := ⟨((20,95,40),(80,-40,55),(65,20,-80)),2,0,6⟩
/-- Rotation entry 666 in the panel certificates modulo 7. -/
noncomputable def e7x666 : Entry := ⟨((-25,20,100),(-100,-25,-20),(20,-100,25)),2,0,1⟩
/-- Rotation entry 667 in the panel certificates modulo 7. -/
noncomputable def e7x667 : Entry := ⟨((-35,70,-70),(14,-70,-77),(-98,-35,14)),2,3,0⟩
/-- Rotation entry 668 in the panel certificates modulo 7. -/
noncomputable def e7x668 : Entry := ⟨((-70,35,70),(70,-14,77),(35,98,-14)),2,6,0⟩
/-- Rotation entry 669 in the panel certificates modulo 7. -/
noncomputable def e7x669 : Entry := ⟨((80,65,-20),(40,-20,95),(-55,80,40)),2,0,2⟩
/-- Rotation entry 670 in the panel certificates modulo 7. -/
noncomputable def e7x670 : Entry := ⟨((90,45,-30),(-54,78,-45),(3,54,90)),0,1,3⟩
/-- Rotation entry 671 in the panel certificates modulo 7. -/
noncomputable def e7x671 : Entry := ⟨((-54,3,90),(45,-90,30),(78,54,45)),0,1,5⟩
/-- Rotation entry 672 in the panel certificates modulo 7. -/
noncomputable def e7x672 : Entry := ⟨((-78,45,54),(-45,30,-90),(54,90,3)),0,3,3⟩
/-- Rotation entry 673 in the panel certificates modulo 7. -/
noncomputable def e7x673 : Entry := ⟨((-3,90,54),(-90,-30,45),(54,-45,78)),0,3,5⟩
/-- Rotation entry 674 in the panel certificates modulo 7. -/
noncomputable def e7x674 : Entry := ⟨((-18,99,30),(-51,18,-90),(-90,-30,45)),0,4,5⟩
/-- Rotation entry 675 in the panel certificates modulo 7. -/
noncomputable def e7x675 : Entry := ⟨((-4,-40,97),(-103,20,4),(20,95,40)),2,3,6⟩
/-- Rotation entry 676 in the panel certificates modulo 7. -/
noncomputable def e7x676 : Entry := ⟨((40,55,80),(-88,-16,55),(41,-88,40)),2,4,3⟩
/-- Rotation entry 677 in the panel certificates modulo 7. -/
noncomputable def e7x677 : Entry := ⟨((-95,40,20),(-20,4,-103),(40,97,-4)),2,5,3⟩
/-- Rotation entry 678 in the panel certificates modulo 7. -/
noncomputable def e7x678 : Entry := ⟨((14,35,98),(-70,-70,35),(77,-70,14)),1,3,0⟩
/-- Rotation entry 679 in the panel certificates modulo 7. -/
noncomputable def e7x679 : Entry := ⟨((-35,70,70),(98,14,35),(14,77,-70)),1,1,0⟩
/-- Rotation entry 680 in the panel certificates modulo 7. -/
noncomputable def e7x680 : Entry := ⟨((-55,-40,80),(80,20,65),(-40,95,20)),1,0,1⟩
/-- Rotation entry 681 in the panel certificates modulo 7. -/
noncomputable def e7x681 : Entry := ⟨((-55,80,-40),(80,65,20),(-40,20,95)),1,0,6⟩
/-- Rotation entry 682 in the panel certificates modulo 7. -/
noncomputable def e7x682 : Entry := ⟨((80,55,-40),(-20,-40,-95),(-65,80,-20)),3,0,1⟩
/-- Rotation entry 683 in the panel certificates modulo 7. -/
noncomputable def e7x683 : Entry := ⟨((14,70,-77),(-35,-70,-70),(-98,35,14)),4,3,0⟩
/-- Rotation entry 684 in the panel certificates modulo 7. -/
noncomputable def e7x684 : Entry := ⟨((35,-70,70),(70,-35,-70),(70,70,35)),2,0,0⟩
/-- Rotation entry 685 in the panel certificates modulo 7. -/
noncomputable def e7x685 : Entry := ⟨((80,-20,65),(40,95,-20),(-55,40,80)),3,0,5⟩
/-- Rotation entry 686 in the panel certificates modulo 7. -/
noncomputable def e7x686 : Entry := ⟨((30,-45,90),(99,30,-18),(-18,90,51)),0,2,1⟩
/-- Rotation entry 687 in the panel certificates modulo 7. -/
noncomputable def e7x687 : Entry := ⟨((-54,90,3),(45,30,-90),(78,45,54)),0,2,2⟩
/-- Rotation entry 688 in the panel certificates modulo 7. -/
noncomputable def e7x688 : Entry := ⟨((-54,-45,78),(90,-30,45),(3,90,54)),0,2,8⟩
/-- Rotation entry 689 in the panel certificates modulo 7. -/
noncomputable def e7x689 : Entry := ⟨((-18,30,99),(-51,-90,18),(-90,45,-30)),0,3,2⟩
/-- Rotation entry 690 in the panel certificates modulo 7. -/
noncomputable def e7x690 : Entry := ⟨((45,-30,90),(-54,-90,-3),(78,-45,-54)),0,3,3⟩
/-- Rotation entry 691 in the panel certificates modulo 7. -/
noncomputable def e7x691 : Entry := ⟨((-78,54,45),(-45,-90,30),(54,3,90)),0,4,8⟩
/-- Rotation entry 692 in the panel certificates modulo 7. -/
noncomputable def e7x692 : Entry := ⟨((45,90,30),(-90,51,-18),(-30,-18,99)),0,6,1⟩
/-- Rotation entry 693 in the panel certificates modulo 7. -/
noncomputable def e7x693 : Entry := ⟨((40,80,55),(-88,55,-16),(41,40,-88)),3,3,8⟩
/-- Rotation entry 694 in the panel certificates modulo 7. -/
noncomputable def e7x694 : Entry := ⟨((-4,97,-40),(-103,4,20),(20,40,95)),3,4,1⟩
/-- Rotation entry 695 in the panel certificates modulo 7. -/
noncomputable def e7x695 : Entry := ⟨((65,64,-52),(80,-65,20),(20,52,89)),3,6,3⟩
/-- Rotation entry 696 in the panel certificates modulo 7. -/
noncomputable def e7x696 : Entry := ⟨((-95,20,40),(-20,-103,4),(40,-4,97)),3,6,8⟩
/-- Rotation entry 697 in the panel certificates modulo 7. -/
noncomputable def e7x697 : Entry := ⟨((51,-90,18),(-90,-45,30),(18,30,99)),0,2,3⟩
/-- Rotation entry 698 in the panel certificates modulo 7. -/
noncomputable def e7x698 : Entry := ⟨((99,18,30),(18,51,-90),(30,-90,-45)),0,4,3⟩
/-- Rotation entry 699 in the panel certificates modulo 7. -/
noncomputable def e7x699 : Entry := ⟨((64,-40,73),(23,-80,-64),(-80,-55,40)),3,3,1⟩
/-- Rotation entry 700 in the panel certificates modulo 7. -/
noncomputable def e7x700 : Entry := ⟨((77,14,70),(14,98,-35),(-70,35,70)),2,4,0⟩
/-- Rotation entry 701 in the panel certificates modulo 7. -/
noncomputable def e7x701 : Entry := ⟨((-95,40,20),(-40,-55,-80),(-20,-80,65)),2,0,3⟩
/-- Rotation entry 702 in the panel certificates modulo 7. -/
noncomputable def e7x702 : Entry := ⟨((14,-77,70),(-35,-70,-70),(-98,14,35)),4,4,0⟩
/-- Rotation entry 703 in the panel certificates modulo 7. -/
noncomputable def e7x703 : Entry := ⟨((-55,-40,80),(80,20,65),(40,-95,-20)),1,0,1⟩
/-- Rotation entry 704 in the panel certificates modulo 7. -/
noncomputable def e7x704 : Entry := ⟨((-95,-40,20),(20,-80,-65),(40,-55,80)),4,0,6⟩
/-- Rotation entry 705 in the panel certificates modulo 7. -/
noncomputable def e7x705 : Entry := ⟨((70,35,-70),(-35,98,14),(70,14,77)),4,5,0⟩
/-- Rotation entry 706 in the panel certificates modulo 7. -/
noncomputable def e7x706 : Entry := ⟨((-95,-20,40),(20,65,80),(-40,80,-55)),1,0,4⟩
/-- Rotation entry 707 in the panel certificates modulo 7. -/
noncomputable def e7x707 : Entry := ⟨((70,77,-14),(70,-70,-35),(-35,14,-98)),3,5,0⟩
/-- Rotation entry 708 in the panel certificates modulo 7. -/
noncomputable def e7x708 : Entry := ⟨((80,20,65),(-55,-40,80),(-40,95,20)),1,0,1⟩
/-- Rotation entry 709 in the panel certificates modulo 7. -/
noncomputable def e7x709 : Entry := ⟨((-95,20,40),(-40,-80,-55),(-20,65,-80)),3,0,8⟩
/-- Rotation entry 710 in the panel certificates modulo 7. -/
noncomputable def e7x710 : Entry := ⟨((45,30,90),(-90,-18,51),(-30,99,-18)),0,5,6⟩
/-- Rotation entry 711 in the panel certificates modulo 7. -/
noncomputable def e7x711 : Entry := ⟨((70,-70,35),(-77,-70,14),(14,-35,-98)),4,2,0⟩
/-- Rotation entry 712 in the panel certificates modulo 7. -/
noncomputable def e7x712 : Entry := ⟨((-35,-70,-70),(14,70,-77),(98,-35,-14)),4,3,0⟩
/-- Rotation entry 713 in the panel certificates modulo 7. -/
noncomputable def e7x713 : Entry := ⟨((20,-65,-80),(-95,20,-40),(-40,-80,55)),4,0,1⟩
/-- Rotation entry 714 in the panel certificates modulo 7. -/
noncomputable def e7x714 : Entry := ⟨((-20,-25,-100),(-25,100,-20),(100,20,-25)),4,0,2⟩
/-- Rotation entry 715 in the panel certificates modulo 7. -/
noncomputable def e7x715 : Entry := ⟨((-20,-100,-25),(-25,-20,100),(100,-25,20)),4,0,5⟩
/-- Rotation entry 716 in the panel certificates modulo 7. -/
noncomputable def e7x716 : Entry := ⟨((20,-80,-65),(-95,-40,20),(-40,55,-80)),4,0,6⟩
/-- Rotation entry 717 in the panel certificates modulo 7. -/
noncomputable def e7x717 : Entry := ⟨((-45,-90,30),(-78,54,45),(-54,-3,-90)),0,4,8⟩
/-- Rotation entry 718 in the panel certificates modulo 7. -/
noncomputable def e7x718 : Entry := ⟨((-84,-63,0),(0,0,-105),(63,-84,0)),0,4,0⟩
/-- Rotation entry 719 in the panel certificates modulo 7. -/
noncomputable def e7x719 : Entry := ⟨((-14,-77,-70),(-98,-14,35),(-35,70,-70)),2,1,0⟩
/-- Rotation entry 720 in the panel certificates modulo 7. -/
noncomputable def e7x720 : Entry := ⟨((-70,-77,-14),(35,-14,-98),(70,-70,35)),4,6,0⟩
/-- Rotation entry 721 in the panel certificates modulo 7. -/
noncomputable def e7x721 : Entry := ⟨((20,-40,-95),(65,80,-20),(80,-55,40)),2,0,4⟩
/-- Rotation entry 722 in the panel certificates modulo 7. -/
noncomputable def e7x722 : Entry := ⟨((-55,-40,-80),(-80,-20,65),(40,-95,20)),2,0,8⟩
/-- Rotation entry 723 in the panel certificates modulo 7. -/
noncomputable def e7x723 : Entry := ⟨((45,-90,30),(-54,3,90),(-78,-54,-45)),0,1,5⟩
/-- Rotation entry 724 in the panel certificates modulo 7. -/
noncomputable def e7x724 : Entry := ⟨((90,-30,45),(-54,-45,78),(-3,-90,-54)),0,2,8⟩
/-- Rotation entry 725 in the panel certificates modulo 7. -/
noncomputable def e7x725 : Entry := ⟨((54,-90,3),(78,45,-54),(45,30,90)),0,3,6⟩
/-- Rotation entry 726 in the panel certificates modulo 7. -/
noncomputable def e7x726 : Entry := ⟨((14,-35,98),(77,70,14),(-70,70,35)),3,3,0⟩
/-- Rotation entry 727 in the panel certificates modulo 7. -/
noncomputable def e7x727 : Entry := ⟨((-18,30,99),(51,90,-18),(-90,45,-30)),0,3,2⟩
/-- Rotation entry 728 in the panel certificates modulo 7. -/
noncomputable def e7x728 : Entry := ⟨((80,65,20),(-55,80,-40),(-40,20,95)),1,0,6⟩
/-- Rotation entry 729 in the panel certificates modulo 7. -/
noncomputable def e7x729 : Entry := ⟨((35,-70,-70),(70,-35,70),(-70,-70,35)),1,0,0⟩
/-- Rotation entry 730 in the panel certificates modulo 7. -/
noncomputable def e7x730 : Entry := ⟨((-55,-80,-40),(-80,65,-20),(40,20,-95)),3,0,3⟩
/-- Rotation entry 731 in the panel certificates modulo 7. -/
noncomputable def e7x731 : Entry := ⟨((90,45,-30),(-54,78,-45),(-3,-54,-90)),0,1,3⟩
/-- Rotation entry 732 in the panel certificates modulo 7. -/
noncomputable def e7x732 : Entry := ⟨((45,30,-90),(-54,90,3),(-78,-45,-54)),0,2,2⟩
/-- Rotation entry 733 in the panel certificates modulo 7. -/
noncomputable def e7x733 : Entry := ⟨((84,0,-63),(0,105,0),(63,0,84)),0,2,0⟩
/-- Rotation entry 734 in the panel certificates modulo 7. -/
noncomputable def e7x734 : Entry := ⟨((-35,-70,-70),(14,-77,70),(98,-14,-35)),4,4,0⟩
/-- Rotation entry 735 in the panel certificates modulo 7. -/
noncomputable def e7x735 : Entry := ⟨((-45,30,-90),(-78,45,54),(-54,-90,-3)),0,3,3⟩
/-- Rotation entry 736 in the panel certificates modulo 7. -/
noncomputable def e7x736 : Entry := ⟨((-90,-45,-30),(-51,90,18),(18,30,-99)),0,3,7⟩
/-- Rotation entry 737 in the panel certificates modulo 7. -/
noncomputable def e7x737 : Entry := ⟨((105,0,0),(0,0,105),(0,105,0)),0,0,0⟩
/-- Rotation entry 738 in the panel certificates modulo 7. -/
noncomputable def e7x738 : Entry := ⟨((70,35,70),(-70,70,35),(-35,-70,70)),3,0,0⟩
/-- Rotation entry 739 in the panel certificates modulo 7. -/
noncomputable def e7x739 : Entry := ⟨((63,84,0),(-84,63,0),(0,0,-105)),0,1,0⟩
/-- Rotation entry 740 in the panel certificates modulo 7. -/
noncomputable def e7x740 : Entry := ⟨((63,0,-84),(0,-105,0),(84,0,63)),0,3,0⟩
/-- Rotation entry 741 in the panel certificates modulo 7. -/
noncomputable def e7x741 : Entry := ⟨((84,63,0),(0,0,-105),(63,-84,0)),0,4,0⟩
/-- Rotation entry 742 in the panel certificates modulo 7. -/
noncomputable def e7x742 : Entry := ⟨((0,-63,84),(-105,0,0),(0,84,63)),0,6,0⟩
/-- Rotation entry 743 in the panel certificates modulo 7. -/
noncomputable def e7x743 : Entry := ⟨((30,-45,90),(-45,-90,-30),(-90,30,45)),0,0,1⟩
/-- Rotation entry 744 in the panel certificates modulo 7. -/
noncomputable def e7x744 : Entry := ⟨((90,45,-30),(30,-90,-45),(45,-30,90)),0,0,3⟩
/-- Rotation entry 745 in the panel certificates modulo 7. -/
noncomputable def e7x745 : Entry := ⟨((-30,-45,90),(-45,90,30),(90,30,45)),0,0,4⟩
/-- Rotation entry 746 in the panel certificates modulo 7. -/
noncomputable def e7x746 : Entry := ⟨((90,45,30),(-30,90,-45),(45,-30,-90)),0,0,7⟩
/-- Rotation entry 747 in the panel certificates modulo 7. -/
noncomputable def e7x747 : Entry := ⟨((-14,35,98),(-70,70,-35),(77,70,-14)),4,2,0⟩
/-- Rotation entry 748 in the panel certificates modulo 7. -/
noncomputable def e7x748 : Entry := ⟨((80,-55,-40),(20,-40,95),(65,80,20)),1,0,5⟩
/-- Rotation entry 749 in the panel certificates modulo 7. -/
noncomputable def e7x749 : Entry := ⟨((3,90,54),(-54,-45,78),(90,-30,45)),0,2,8⟩
/-- Rotation entry 750 in the panel certificates modulo 7. -/
noncomputable def e7x750 : Entry := ⟨((45,30,-90),(-30,-90,-45),(90,-45,30)),0,0,2⟩
/-- Rotation entry 751 in the panel certificates modulo 7. -/
noncomputable def e7x751 : Entry := ⟨((14,-98,-35),(-70,-35,70),(77,-14,70)),4,1,0⟩
/-- Rotation entry 752 in the panel certificates modulo 7. -/
noncomputable def e7x752 : Entry := ⟨((65,80,20),(20,-40,95),(80,-55,-40)),1,0,5⟩
/-- Rotation entry 753 in the panel certificates modulo 7. -/
noncomputable def e7x753 : Entry := ⟨((100,-25,20),(25,20,-100),(-20,-100,-25)),4,0,5⟩
/-- Rotation entry 754 in the panel certificates modulo 7. -/
noncomputable def e7x754 : Entry := ⟨((-35,70,70),(14,77,-70),(98,14,35)),1,1,0⟩
/-- Rotation entry 755 in the panel certificates modulo 7. -/
noncomputable def e7x755 : Entry := ⟨((99,-30,-18),(-18,-90,51),(-30,-45,-90)),0,2,5⟩
/-- Rotation entry 756 in the panel certificates modulo 7. -/
noncomputable def e7x756 : Entry := ⟨((90,51,18),(-30,18,99),(-45,90,-30)),0,5,5⟩
/-- Rotation entry 757 in the panel certificates modulo 7. -/
noncomputable def e7x757 : Entry := ⟨((90,-51,-18),(-30,-18,-99),(45,90,-30)),0,5,8⟩
/-- Rotation entry 758 in the panel certificates modulo 7. -/
noncomputable def e7x758 : Entry := ⟨((35,-70,-70),(14,-70,77),(98,35,14)),1,2,0⟩
/-- Rotation entry 759 in the panel certificates modulo 7. -/
noncomputable def e7x759 : Entry := ⟨((70,70,-35),(-35,-14,-98),(70,-77,-14)),1,6,0⟩
/-- Rotation entry 760 in the panel certificates modulo 7. -/
noncomputable def e7x760 : Entry := ⟨((0,0,105),(105,0,0),(0,-105,0)),0,0,0⟩
/-- Rotation entry 761 in the panel certificates modulo 7. -/
noncomputable def e7x761 : Entry := ⟨((-70,35,-70),(-70,-70,35),(35,-70,-70)),1,0,0⟩
/-- Rotation entry 762 in the panel certificates modulo 7. -/
noncomputable def e7x762 : Entry := ⟨((-70,-35,-70),(35,70,-70),(-70,70,35)),3,0,0⟩
/-- Rotation entry 763 in the panel certificates modulo 7. -/
noncomputable def e7x763 : Entry := ⟨((0,0,-105),(84,63,0),(-63,84,0)),0,4,0⟩
/-- Rotation entry 764 in the panel certificates modulo 7. -/
noncomputable def e7x764 : Entry := ⟨((-105,0,0),(0,-63,84),(0,-84,-63)),0,6,0⟩
/-- Rotation entry 765 in the panel certificates modulo 7. -/
noncomputable def e7x765 : Entry := ⟨((-45,90,30),(-30,-45,90),(-90,-30,-45)),0,0,4⟩
/-- Rotation entry 766 in the panel certificates modulo 7. -/
noncomputable def e7x766 : Entry := ⟨((-35,98,14),(70,35,-70),(70,14,77)),4,5,0⟩
/-- Rotation entry 767 in the panel certificates modulo 7. -/
noncomputable def e7x767 : Entry := ⟨((-77,-14,70),(70,-35,70),(-14,-98,-35)),1,4,0⟩
/-- Rotation entry 768 in the panel certificates modulo 7. -/
noncomputable def e7x768 : Entry := ⟨((35,98,14),(-70,14,77),(-70,35,-70)),1,5,0⟩
/-- Rotation entry 769 in the panel certificates modulo 7. -/
noncomputable def e7x769 : Entry := ⟨((-14,77,-70),(98,-14,-35),(35,70,70)),4,4,0⟩
/-- Rotation entry 770 in the panel certificates modulo 7. -/
noncomputable def e7x770 : Entry := ⟨((-84,63,0),(63,84,0),(0,0,105)),0,1,0⟩
/-- Rotation entry 771 in the panel certificates modulo 7. -/
noncomputable def e7x771 : Entry := ⟨((-84,0,63),(0,105,0),(63,0,84)),0,2,0⟩
/-- Rotation entry 772 in the panel certificates modulo 7. -/
noncomputable def e7x772 : Entry := ⟨((0,-84,63),(0,-63,-84),(-105,0,0)),0,5,0⟩
/-- Rotation entry 773 in the panel certificates modulo 7. -/
noncomputable def e7x773 : Entry := ⟨((-45,-90,-30),(30,-45,90),(90,-30,-45)),0,0,1⟩
/-- Rotation entry 774 in the panel certificates modulo 7. -/
noncomputable def e7x774 : Entry := ⟨((-30,-90,-45),(45,30,-90),(-90,45,-30)),0,0,2⟩
/-- Rotation entry 775 in the panel certificates modulo 7. -/
noncomputable def e7x775 : Entry := ⟨((30,-90,-45),(90,45,-30),(-45,30,-90)),0,0,3⟩
/-- Rotation entry 776 in the panel certificates modulo 7. -/
noncomputable def e7x776 : Entry := ⟨((-45,90,-30),(-90,-30,45),(-30,-45,-90)),0,0,5⟩
/-- Rotation entry 777 in the panel certificates modulo 7. -/
noncomputable def e7x777 : Entry := ⟨((-45,-30,-90),(-30,-90,45),(90,-45,-30)),0,0,6⟩
/-- Rotation entry 778 in the panel certificates modulo 7. -/
noncomputable def e7x778 : Entry := ⟨((-95,40,-20),(-40,-55,80),(20,80,65)),1,0,7⟩
/-- Rotation entry 779 in the panel certificates modulo 7. -/
noncomputable def e7x779 : Entry := ⟨((-90,-45,30),(51,-90,18),(18,30,99)),0,2,3⟩
/-- Rotation entry 780 in the panel certificates modulo 7. -/
noncomputable def e7x780 : Entry := ⟨((-30,90,45),(45,54,-78),(-90,-3,-54)),0,5,3⟩
/-- Rotation entry 781 in the panel certificates modulo 7. -/
noncomputable def e7x781 : Entry := ⟨((0,-63,-84),(0,-84,63),(105,0,0)),0,5,0⟩
/-- Rotation entry 782 in the panel certificates modulo 7. -/
noncomputable def e7x782 : Entry := ⟨((-98,35,-14),(14,70,77),(-35,-70,70)),3,2,0⟩
/-- Rotation entry 783 in the panel certificates modulo 7. -/
noncomputable def e7x783 : Entry := ⟨((-70,-77,14),(70,-70,-35),(-35,14,-98)),3,5,0⟩
/-- Rotation entry 784 in the panel certificates modulo 7. -/
noncomputable def e7x784 : Entry := ⟨((-95,40,20),(40,55,80),(-20,-80,65)),2,0,3⟩
/-- Rotation entry 785 in the panel certificates modulo 7. -/
noncomputable def e7x785 : Entry := ⟨((-95,-20,-40),(-40,80,55),(-20,-65,80)),2,0,5⟩
/-- Rotation entry 786 in the panel certificates modulo 7. -/
noncomputable def e7x786 : Entry := ⟨((-90,-30,45),(-45,90,-30),(30,45,90)),0,0,5⟩
/-- Rotation entry 787 in the panel certificates modulo 7. -/
noncomputable def e7x787 : Entry := ⟨((0,105,0),(-84,0,63),(-63,0,-84)),0,2,0⟩
/-- Rotation entry 788 in the panel certificates modulo 7. -/
noncomputable def e7x788 : Entry := ⟨((40,80,-55),(-20,65,80),(-95,20,-40)),4,0,1⟩
/-- Rotation entry 789 in the panel certificates modulo 7. -/
noncomputable def e7x789 : Entry := ⟨((-65,20,80),(-80,-40,-55),(-20,95,-40)),4,0,3⟩
/-- Rotation entry 790 in the panel certificates modulo 7. -/
noncomputable def e7x790 : Entry := ⟨((-100,-20,25),(20,25,100),(25,-100,20)),4,0,2⟩
/-- Rotation entry 791 in the panel certificates modulo 7. -/
noncomputable def e7x791 : Entry := ⟨((-100,25,-20),(-20,-100,-25),(-25,-20,100)),4,0,5⟩
/-- Rotation entry 792 in the panel certificates modulo 7. -/
noncomputable def e7x792 : Entry := ⟨((-90,30,-45),(45,90,-30),(-30,45,90)),0,0,8⟩
/-- Rotation entry 793 in the panel certificates modulo 7. -/
noncomputable def e7x793 : Entry := ⟨((-14,-35,-98),(77,-70,14),(70,70,-35)),1,3,0⟩
/-- Rotation entry 794 in the panel certificates modulo 7. -/
noncomputable def e7x794 : Entry := ⟨((-35,-70,-70),(98,-35,-14),(14,70,-77)),4,3,0⟩
/-- Rotation entry 795 in the panel certificates modulo 7. -/
noncomputable def e7x795 : Entry := ⟨((-45,30,-90),(-54,-90,-3),(-78,45,54)),0,3,3⟩
/-- Rotation entry 796 in the panel certificates modulo 7. -/
noncomputable def e7x796 : Entry := ⟨((-90,51,18),(-45,-90,30),(-30,-18,-99)),0,5,8⟩
/-- Rotation entry 797 in the panel certificates modulo 7. -/
noncomputable def e7x797 : Entry := ⟨((-55,-40,80),(40,-95,-20),(-80,-20,-65)),1,0,1⟩
/-- Rotation entry 798 in the panel certificates modulo 7. -/
noncomputable def e7x798 : Entry := ⟨((-65,20,80),(-20,95,-40),(-80,-40,-55)),4,0,3⟩
/-- Rotation entry 799 in the panel certificates modulo 7. -/
noncomputable def e7x799 : Entry := ⟨((-70,70,-35),(-14,35,98),(-77,-70,14)),4,2,0⟩
/-- Rotation entry 800 in the panel certificates modulo 7. -/
noncomputable def e7x800 : Entry := ⟨((70,70,35),(35,-70,70),(-70,35,70)),2,0,0⟩
/-- Rotation entry 801 in the panel certificates modulo 7. -/
noncomputable def e7x801 : Entry := ⟨((35,70,70),(70,-70,35),(-70,-35,70)),4,0,0⟩
/-- Rotation entry 802 in the panel certificates modulo 7. -/
noncomputable def e7x802 : Entry := ⟨((20,65,80),(-95,-20,40),(-40,80,-55)),1,0,4⟩
/-- Rotation entry 803 in the panel certificates modulo 7. -/
noncomputable def e7x803 : Entry := ⟨((90,3,54),(-45,-54,78),(-30,90,45)),0,5,3⟩
/-- Rotation entry 804 in the panel certificates modulo 7. -/
noncomputable def e7x804 : Entry := ⟨((-55,40,80),(-80,20,-65),(40,95,-20)),3,0,5⟩
/-- Rotation entry 805 in the panel certificates modulo 7. -/
noncomputable def e7x805 : Entry := ⟨((-51,90,-18),(-18,-30,-99),(90,45,-30)),0,2,3⟩
/-- Rotation entry 806 in the panel certificates modulo 7. -/
noncomputable def e7x806 : Entry := ⟨((-35,-70,70),(-98,14,-35),(-14,77,70)),3,4,0⟩
/-- Rotation entry 807 in the panel certificates modulo 7. -/
noncomputable def e7x807 : Entry := ⟨((80,65,20),(-40,20,95),(-55,80,-40)),1,0,6⟩
/-- Rotation entry 808 in the panel certificates modulo 7. -/
noncomputable def e7x808 : Entry := ⟨((-70,35,-70),(-70,14,77),(35,98,14)),1,5,0⟩
/-- Rotation entry 809 in the panel certificates modulo 7. -/
noncomputable def e7x809 : Entry := ⟨((35,-70,70),(70,70,35),(70,-35,-70)),2,0,0⟩
/-- Rotation entry 810 in the panel certificates modulo 7. -/
noncomputable def e7x810 : Entry := ⟨((98,35,14),(14,-70,77),(35,-70,-70)),1,2,0⟩
/-- Rotation entry 811 in the panel certificates modulo 7. -/
noncomputable def e7x811 : Entry := ⟨((-40,-95,20),(-80,20,-65),(55,-40,-80)),3,0,5⟩
/-- Rotation entry 812 in the panel certificates modulo 7. -/
noncomputable def e7x812 : Entry := ⟨((-20,-100,25),(25,20,100),(-100,25,20)),3,0,4⟩
/-- Rotation entry 813 in the panel certificates modulo 7. -/
noncomputable def e7x813 : Entry := ⟨((25,-100,-20),(-100,-20,-25),(-20,-25,100)),3,0,6⟩
/-- Rotation entry 814 in the panel certificates modulo 7. -/
noncomputable def e7x814 : Entry := ⟨((51,-90,18),(-90,-45,30),(-18,-30,-99)),0,2,3⟩
/-- Rotation entry 815 in the panel certificates modulo 7. -/
noncomputable def e7x815 : Entry := ⟨((90,-30,45),(54,45,-78),(-3,-90,-54)),0,2,8⟩
/-- Rotation entry 816 in the panel certificates modulo 7. -/
noncomputable def e7x816 : Entry := ⟨((45,-90,-30),(30,-18,99),(90,51,-18)),0,6,4⟩
/-- Rotation entry 817 in the panel certificates modulo 7. -/
noncomputable def e7x817 : Entry := ⟨((30,-45,-90),(-90,-54,-3),(45,-78,54)),0,6,8⟩
/-- Rotation entry 818 in the panel certificates modulo 7. -/
noncomputable def e7x818 : Entry := ⟨((70,-70,35),(35,70,70),(70,35,-70)),4,0,0⟩
/-- Rotation entry 819 in the panel certificates modulo 7. -/
noncomputable def e7x819 : Entry := ⟨((-35,-14,-98),(-70,77,14),(70,70,-35)),1,6,0⟩
/-- Rotation entry 820 in the panel certificates modulo 7. -/
noncomputable def e7x820 : Entry := ⟨((-40,-55,80),(-95,40,-20),(-20,-80,-65)),1,0,7⟩
/-- Rotation entry 821 in the panel certificates modulo 7. -/
noncomputable def e7x821 : Entry := ⟨((-45,-90,30),(-90,51,18),(30,18,99)),0,5,8⟩
/-- Rotation entry 822 in the panel certificates modulo 7. -/
noncomputable def e7x822 : Entry := ⟨((-70,-70,35),(-70,35,-70),(-35,70,70)),1,0,0⟩
/-- Rotation entry 823 in the panel certificates modulo 7. -/
noncomputable def e7x823 : Entry := ⟨((40,-95,-20),(-55,-40,80),(80,20,65)),1,0,1⟩
/-- Rotation entry 824 in the panel certificates modulo 7. -/
noncomputable def e7x824 : Entry := ⟨((77,-70,-14),(14,35,-98),(-70,-70,-35)),2,2,0⟩
/-- Rotation entry 825 in the panel certificates modulo 7. -/
noncomputable def e7x825 : Entry := ⟨((-77,-70,14),(-70,70,-35),(14,-35,-98)),4,2,0⟩
/-- Rotation entry 826 in the panel certificates modulo 7. -/
noncomputable def e7x826 : Entry := ⟨((35,-98,-14),(70,14,77),(-70,-35,70)),4,5,0⟩
/-- Rotation entry 827 in the panel certificates modulo 7. -/
noncomputable def e7x827 : Entry := ⟨((14,77,70),(-35,70,-70),(98,14,-35)),2,1,0⟩
/-- Rotation entry 828 in the panel certificates modulo 7. -/
noncomputable def e7x828 : Entry := ⟨((45,90,-30),(-90,30,-45),(30,-45,-90)),0,0,8⟩
/-- Rotation entry 829 in the panel certificates modulo 7. -/
noncomputable def e7x829 : Entry := ⟨((77,-14,-70),(14,-98,35),(70,35,70)),3,1,0⟩
/-- Rotation entry 830 in the panel certificates modulo 7. -/
noncomputable def e7x830 : Entry := ⟨((51,90,-18),(-90,45,-30),(18,-30,-99)),0,3,2⟩
/-- Rotation entry 831 in the panel certificates modulo 7. -/
noncomputable def e7x831 : Entry := ⟨((30,-99,-18),(-90,-18,-51),(45,30,-90)),0,6,2⟩
/-- Rotation entry 832 in the panel certificates modulo 7. -/
noncomputable def e7x832 : Entry := ⟨((-52,20,-89),(-65,-80,20),(64,-65,-52)),2,3,4⟩
/-- Rotation entry 833 in the panel certificates modulo 7. -/
noncomputable def e7x833 : Entry := ⟨((35,70,-70),(-70,-35,-70),(70,-70,-35)),3,0,0⟩
/-- Rotation entry 834 in the panel certificates modulo 7. -/
noncomputable def e7x834 : Entry := ⟨((-70,-77,-14),(-35,14,98),(70,-70,35)),4,6,0⟩
/-- Rotation entry 835 in the panel certificates modulo 7. -/
noncomputable def e7x835 : Entry := ⟨((70,-35,-70),(14,98,-35),(-77,-14,-70)),2,4,0⟩
/-- Rotation entry 836 in the panel certificates modulo 7. -/
noncomputable def e7x836 : Entry := ⟨((70,14,-77),(70,35,70),(-35,98,-14)),3,6,0⟩
/-- Rotation entry 837 in the panel certificates modulo 7. -/
noncomputable def e7x837 : Entry := ⟨((-14,77,-70),(-98,14,35),(35,70,70)),4,4,0⟩
/-- Rotation entry 838 in the panel certificates modulo 7. -/
noncomputable def e7x838 : Entry := ⟨((20,-40,-95),(80,-55,40),(65,80,-20)),2,0,4⟩
/-- Rotation entry 839 in the panel certificates modulo 7. -/
noncomputable def e7x839 : Entry := ⟨((40,80,-55),(95,-20,40),(20,-65,-80)),4,0,1⟩
/-- Rotation entry 840 in the panel certificates modulo 7. -/
noncomputable def e7x840 : Entry := ⟨((-99,30,-18),(-18,-90,-51),(30,45,-90)),0,3,4⟩
/-- Rotation entry 841 in the panel certificates modulo 7. -/
noncomputable def e7x841 : Entry := ⟨((90,51,-18),(45,-90,-30),(-30,18,-99)),0,6,4⟩
/-- Rotation entry 842 in the panel certificates modulo 7. -/
noncomputable def e7x842 : Entry := ⟨((-40,-31,-92),(20,-100,25),(95,8,-44)),2,6,1⟩
/-- Rotation entry 843 in the panel certificates modulo 7. -/
noncomputable def e7x843 : Entry := ⟨((25,-20,-100),(-20,100,-25),(-100,-25,-20)),2,0,1⟩
/-- Rotation entry 844 in the panel certificates modulo 7. -/
noncomputable def e7x844 : Entry := ⟨((89,-20,-52),(20,-80,65),(-52,-65,-64)),3,3,2⟩
/-- Rotation entry 845 in the panel certificates modulo 7. -/
noncomputable def e7x845 : Entry := ⟨((-20,89,-52),(-80,20,65),(-65,-52,-64)),4,6,4⟩
/-- Rotation entry 846 in the panel certificates modulo 7. -/
noncomputable def e7x846 : Entry := ⟨((70,-35,70),(-77,-14,70),(14,98,35)),1,4,0⟩
/-- Rotation entry 847 in the panel certificates modulo 7. -/
noncomputable def e7x847 : Entry := ⟨((80,-65,-20),(-55,-80,40),(40,20,95)),4,0,7⟩
/-- Rotation entry 848 in the panel certificates modulo 7. -/
noncomputable def e7x848 : Entry := ⟨((90,-51,18),(-45,-90,-30),(30,18,-99)),0,6,1⟩
/-- Rotation entry 849 in the panel certificates modulo 7. -/
noncomputable def e7x849 : Entry := ⟨((90,-45,-30),(18,-30,99),(51,90,18)),0,2,6⟩
/-- Rotation entry 850 in the panel certificates modulo 7. -/
noncomputable def e7x850 : Entry := ⟨((45,-90,30),(-54,3,90),(78,54,45)),0,1,5⟩
/-- Rotation entry 851 in the panel certificates modulo 7. -/
noncomputable def e7x851 : Entry := ⟨((51,18,-90),(-18,-99,-30),(90,-30,45)),0,1,8⟩
/-- Rotation entry 852 in the panel certificates modulo 7. -/
noncomputable def e7x852 : Entry := ⟨((65,-64,-52),(20,-52,89),(80,65,20)),1,5,6⟩
/-- Rotation entry 853 in the panel certificates modulo 7. -/
noncomputable def e7x853 : Entry := ⟨((77,-70,14),(-14,-35,-98),(-70,-70,35)),1,3,0⟩
/-- Rotation entry 854 in the panel certificates modulo 7. -/
noncomputable def e7x854 : Entry := ⟨((80,-55,-40),(-40,-88,41),(-55,-16,-88)),1,5,5⟩
/-- Rotation entry 855 in the panel certificates modulo 7. -/
noncomputable def e7x855 : Entry := ⟨((80,-20,-65),(-55,40,-80),(-40,-95,-20)),4,0,4⟩
/-- Rotation entry 856 in the panel certificates modulo 7. -/
noncomputable def e7x856 : Entry := ⟨((-30,90,-45),(90,45,30),(-45,30,90)),0,0,7⟩
/-- Rotation entry 857 in the panel certificates modulo 7. -/
noncomputable def e7x857 : Entry := ⟨((-30,-45,-90),(-18,-90,51),(99,-30,-18)),0,2,5⟩
/-- Rotation entry 858 in the panel certificates modulo 7. -/
noncomputable def e7x858 : Entry := ⟨((20,-25,-100),(100,-20,25),(-25,-100,20)),1,0,3⟩
/-- Rotation entry 859 in the panel certificates modulo 7. -/
noncomputable def e7x859 : Entry := ⟨((-95,-20,40),(20,65,80),(40,-80,55)),1,0,4⟩
/-- Rotation entry 860 in the panel certificates modulo 7. -/
noncomputable def e7x860 : Entry := ⟨((-30,45,-90),(18,-90,-51),(-99,-30,18)),0,2,1⟩
/-- Rotation entry 861 in the panel certificates modulo 7. -/
noncomputable def e7x861 : Entry := ⟨((0,-105,0),(63,0,-84),(-84,0,-63)),0,3,0⟩
/-- Rotation entry 862 in the panel certificates modulo 7. -/
noncomputable def e7x862 : Entry := ⟨((-65,80,-20),(-80,-55,40),(20,40,95)),3,0,1⟩
/-- Rotation entry 863 in the panel certificates modulo 7. -/
noncomputable def e7x863 : Entry := ⟨((-51,90,18),(-90,-45,-30),(18,30,-99)),0,3,7⟩
/-- Rotation entry 864 in the panel certificates modulo 7. -/
noncomputable def e7x864 : Entry := ⟨((30,90,45),(90,-3,-54),(45,-54,78)),0,5,2⟩
/-- Rotation entry 865 in the panel certificates modulo 7. -/
noncomputable def e7x865 : Entry := ⟨((-45,90,-30),(-30,18,99),(90,51,18)),0,5,5⟩
/-- Rotation entry 866 in the panel certificates modulo 7. -/
noncomputable def e7x866 : Entry := ⟨((18,51,-90),(-99,-18,-30),(-30,90,45)),0,4,3⟩
/-- Rotation entry 867 in the panel certificates modulo 7. -/
noncomputable def e7x867 : Entry := ⟨((-90,45,30),(-3,54,-90),(54,78,45)),0,4,6⟩
/-- Rotation entry 868 in the panel certificates modulo 7. -/
noncomputable def e7x868 : Entry := ⟨((-64,65,-52),(-52,20,89),(65,80,20)),1,2,5⟩
/-- Rotation entry 869 in the panel certificates modulo 7. -/
noncomputable def e7x869 : Entry := ⟨((45,30,90),(-78,-45,54),(-54,90,-3)),0,3,6⟩
/-- Rotation entry 870 in the panel certificates modulo 7. -/
noncomputable def e7x870 : Entry := ⟨((-30,99,-18),(-90,-18,51),(-45,-30,-90)),0,5,6⟩
/-- Rotation entry 871 in the panel certificates modulo 7. -/
noncomputable def e7x871 : Entry := ⟨((-55,80,-40),(-88,-40,41),(-16,-55,-88)),1,2,6⟩
/-- Rotation entry 872 in the panel certificates modulo 7. -/
noncomputable def e7x872 : Entry := ⟨((-45,-30,-90),(-90,-18,51),(-30,99,-18)),0,5,6⟩
/-- Rotation entry 873 in the panel certificates modulo 7. -/
noncomputable def e7x873 : Entry := ⟨((-20,-95,40),(65,20,80),(-80,40,55)),1,0,2⟩
/-- Rotation entry 874 in the panel certificates modulo 7. -/
noncomputable def e7x874 : Entry := ⟨((-25,20,-100),(-20,100,25),(-100,-25,20)),1,0,8⟩
/-- Rotation entry 875 in the panel certificates modulo 7. -/
noncomputable def e7x875 : Entry := ⟨((65,80,20),(-52,20,89),(-64,65,-52)),1,2,5⟩
/-- Rotation entry 876 in the panel certificates modulo 7. -/
noncomputable def e7x876 : Entry := ⟨((80,65,20),(20,-52,89),(65,-64,-52)),1,5,6⟩
/-- Rotation entry 877 in the panel certificates modulo 7. -/
noncomputable def e7x877 : Entry := ⟨((-30,-90,-45),(-99,18,30),(-18,51,-90)),0,1,2⟩
/-- Rotation entry 878 in the panel certificates modulo 7. -/
noncomputable def e7x878 : Entry := ⟨((30,-45,-90),(99,30,18),(18,-90,51)),0,3,8⟩
/-- Rotation entry 879 in the panel certificates modulo 7. -/
noncomputable def e7x879 : Entry := ⟨((-90,-30,-45),(18,-99,30),(51,-18,-90)),0,4,4⟩
/-- Rotation entry 880 in the panel certificates modulo 7. -/
noncomputable def e7x880 : Entry := ⟨((-45,30,-90),(30,99,18),(-90,18,51)),0,6,3⟩
/-- Rotation entry 881 in the panel certificates modulo 7. -/
noncomputable def e7x881 : Entry := ⟨((-80,20,-65),(-55,40,80),(-40,-95,20)),3,0,5⟩
/-- Rotation entry 882 in the panel certificates modulo 7. -/
noncomputable def e7x882 : Entry := ⟨((20,-80,-65),(40,-55,80),(-95,-40,20)),4,0,6⟩
/-- Rotation entry 883 in the panel certificates modulo 7. -/
noncomputable def e7x883 : Entry := ⟨((-54,45,-78),(-3,90,54),(90,30,-45)),0,3,5⟩
/-- Rotation entry 884 in the panel certificates modulo 7. -/
noncomputable def e7x884 : Entry := ⟨((45,-54,-78),(90,-3,54),(30,90,-45)),0,6,6⟩
/-- Rotation entry 885 in the panel certificates modulo 7. -/
noncomputable def e7x885 : Entry := ⟨((41,-40,-88),(40,-80,55),(-88,-55,-16)),1,3,4⟩
/-- Rotation entry 886 in the panel certificates modulo 7. -/
noncomputable def e7x886 : Entry := ⟨((-20,80,-65),(-100,1,32),(-25,-68,-76)),3,6,2⟩
/-- Rotation entry 887 in the panel certificates modulo 7. -/
noncomputable def e7x887 : Entry := ⟨((-31,40,-92),(-8,95,44),(-100,-20,25)),4,3,2⟩
end Sun273568.Panels
