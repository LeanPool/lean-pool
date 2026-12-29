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
def e7_0 : Entry := ⟨((105,0,0),(0,0,-105),(0,105,0)),0,0,0⟩
/-- Rotation entry 1 in the panel certificates modulo 7. -/
def e7_1 : Entry := ⟨((0,0,-105),(-105,0,0),(0,-105,0)),0,0,0⟩
/-- Rotation entry 2 in the panel certificates modulo 7. -/
def e7_2 : Entry := ⟨((70,-35,70),(-35,70,70),(70,70,-35)),1,0,0⟩
/-- Rotation entry 3 in the panel certificates modulo 7. -/
def e7_3 : Entry := ⟨((70,-70,-35),(35,70,-70),(70,35,70)),3,0,0⟩
/-- Rotation entry 4 in the panel certificates modulo 7. -/
def e7_4 : Entry := ⟨((35,70,70),(-70,-35,70),(70,-70,35)),4,0,0⟩
/-- Rotation entry 5 in the panel certificates modulo 7. -/
def e7_5 : Entry := ⟨((63,84,0),(-84,63,0),(0,0,105)),0,1,0⟩
/-- Rotation entry 6 in the panel certificates modulo 7. -/
def e7_6 : Entry := ⟨((63,0,84),(0,-105,0),(84,0,-63)),0,2,0⟩
/-- Rotation entry 7 in the panel certificates modulo 7. -/
def e7_7 : Entry := ⟨((84,63,0),(-63,84,0),(0,0,-105)),0,4,0⟩
/-- Rotation entry 8 in the panel certificates modulo 7. -/
def e7_8 : Entry := ⟨((105,0,0),(0,-63,-84),(0,-84,63)),0,5,0⟩
/-- Rotation entry 9 in the panel certificates modulo 7. -/
def e7_9 : Entry := ⟨((45,90,30),(-90,30,45),(30,-45,90)),0,0,1⟩
/-- Rotation entry 10 in the panel certificates modulo 7. -/
def e7_10 : Entry := ⟨((30,90,45),(-90,45,-30),(45,30,-90)),0,0,2⟩
/-- Rotation entry 11 in the panel certificates modulo 7. -/
def e7_11 : Entry := ⟨((30,-90,-45),(45,-30,90),(90,45,-30)),0,0,3⟩
/-- Rotation entry 12 in the panel certificates modulo 7. -/
def e7_12 : Entry := ⟨((90,30,45),(-45,90,30),(30,45,-90)),0,0,4⟩
/-- Rotation entry 13 in the panel certificates modulo 7. -/
def e7_13 : Entry := ⟨((45,30,90),(-30,-90,45),(90,-45,-30)),0,0,6⟩
/-- Rotation entry 14 in the panel certificates modulo 7. -/
def e7_14 : Entry := ⟨((90,45,30),(30,-90,45),(45,-30,-90)),0,0,7⟩
/-- Rotation entry 15 in the panel certificates modulo 7. -/
def e7_15 : Entry := ⟨((45,90,-30),(30,-45,-90),(90,-30,45)),0,0,8⟩
/-- Rotation entry 16 in the panel certificates modulo 7. -/
def e7_16 : Entry := ⟨((70,-70,-35),(70,35,70),(35,70,-70)),3,0,0⟩
/-- Rotation entry 17 in the panel certificates modulo 7. -/
def e7_17 : Entry := ⟨((0,-84,-63),(0,-63,84),(105,0,0)),0,6,0⟩
/-- Rotation entry 18 in the panel certificates modulo 7. -/
def e7_18 : Entry := ⟨((90,45,-30),(-30,90,45),(45,-30,90)),0,0,3⟩
/-- Rotation entry 19 in the panel certificates modulo 7. -/
def e7_19 : Entry := ⟨((-30,-45,-90),(45,-90,30),(90,30,-45)),0,0,5⟩
/-- Rotation entry 20 in the panel certificates modulo 7. -/
def e7_20 : Entry := ⟨((-35,70,-70),(-70,-70,-35),(70,-35,-70)),2,0,0⟩
/-- Rotation entry 21 in the panel certificates modulo 7. -/
def e7_21 : Entry := ⟨((-30,-45,-90),(-45,90,-30),(90,30,-45)),0,0,5⟩
/-- Rotation entry 22 in the panel certificates modulo 7. -/
def e7_22 : Entry := ⟨((-105,0,0),(0,0,-105),(0,105,0)),0,0,0⟩
/-- Rotation entry 23 in the panel certificates modulo 7. -/
def e7_23 : Entry := ⟨((0,0,-105),(105,0,0),(0,-105,0)),0,0,0⟩
/-- Rotation entry 24 in the panel certificates modulo 7. -/
def e7_24 : Entry := ⟨((-35,70,70),(70,-35,70),(-70,-70,35)),1,0,0⟩
/-- Rotation entry 25 in the panel certificates modulo 7. -/
def e7_25 : Entry := ⟨((-70,-70,-35),(-35,70,-70),(-70,35,70)),2,0,0⟩
/-- Rotation entry 26 in the panel certificates modulo 7. -/
def e7_26 : Entry := ⟨((-70,-35,70),(35,70,70),(-70,70,-35)),4,0,0⟩
/-- Rotation entry 27 in the panel certificates modulo 7. -/
def e7_27 : Entry := ⟨((-84,63,0),(63,84,0),(0,0,-105)),0,1,0⟩
/-- Rotation entry 28 in the panel certificates modulo 7. -/
def e7_28 : Entry := ⟨((-63,0,84),(0,-105,0),(-84,0,-63)),0,3,0⟩
/-- Rotation entry 29 in the panel certificates modulo 7. -/
def e7_29 : Entry := ⟨((-63,84,0),(84,63,0),(0,0,105)),0,4,0⟩
/-- Rotation entry 30 in the panel certificates modulo 7. -/
def e7_30 : Entry := ⟨((-105,0,0),(0,-63,-84),(0,-84,63)),0,5,0⟩
/-- Rotation entry 31 in the panel certificates modulo 7. -/
def e7_31 : Entry := ⟨((-90,30,45),(45,90,30),(-30,45,-90)),0,0,1⟩
/-- Rotation entry 32 in the panel certificates modulo 7. -/
def e7_32 : Entry := ⟨((-30,-90,-45),(-45,-30,90),(-90,45,-30)),0,0,2⟩
/-- Rotation entry 33 in the panel certificates modulo 7. -/
def e7_33 : Entry := ⟨((-30,90,45),(90,45,-30),(-45,30,-90)),0,0,3⟩
/-- Rotation entry 34 in the panel certificates modulo 7. -/
def e7_34 : Entry := ⟨((-45,90,30),(90,30,45),(-30,-45,90)),0,0,4⟩
/-- Rotation entry 35 in the panel certificates modulo 7. -/
def e7_35 : Entry := ⟨((-45,90,-30),(-30,-45,-90),(-90,-30,45)),0,0,5⟩
/-- Rotation entry 36 in the panel certificates modulo 7. -/
def e7_36 : Entry := ⟨((-90,45,30),(-30,-90,45),(-45,-30,-90)),0,0,6⟩
/-- Rotation entry 37 in the panel certificates modulo 7. -/
def e7_37 : Entry := ⟨((-45,30,90),(30,-90,45),(-90,-45,-30)),0,0,7⟩
/-- Rotation entry 38 in the panel certificates modulo 7. -/
def e7_38 : Entry := ⟨((-70,-70,-35),(-70,35,70),(-35,70,-70)),2,0,0⟩
/-- Rotation entry 39 in the panel certificates modulo 7. -/
def e7_39 : Entry := ⟨((0,-84,-63),(0,-63,84),(-105,0,0)),0,6,0⟩
/-- Rotation entry 40 in the panel certificates modulo 7. -/
def e7_40 : Entry := ⟨((-90,45,-30),(30,90,45),(-45,-30,90)),0,0,2⟩
/-- Rotation entry 41 in the panel certificates modulo 7. -/
def e7_41 : Entry := ⟨((30,-45,-90),(45,90,-30),(-90,30,-45)),0,0,8⟩
/-- Rotation entry 42 in the panel certificates modulo 7. -/
def e7_42 : Entry := ⟨((35,70,-70),(70,-70,-35),(-70,-35,-70)),3,0,0⟩
/-- Rotation entry 43 in the panel certificates modulo 7. -/
def e7_43 : Entry := ⟨((70,70,-35),(35,-70,-70),(-70,35,-70)),1,0,0⟩
/-- Rotation entry 44 in the panel certificates modulo 7. -/
def e7_44 : Entry := ⟨((-70,70,-35),(-35,-70,-70),(70,35,-70)),4,0,0⟩
/-- Rotation entry 45 in the panel certificates modulo 7. -/
def e7_45 : Entry := ⟨((35,-70,-70),(70,70,-35),(70,-35,70)),1,0,0⟩
/-- Rotation entry 46 in the panel certificates modulo 7. -/
def e7_46 : Entry := ⟨((0,-105,0),(-63,0,84),(84,0,63)),0,3,0⟩
/-- Rotation entry 47 in the panel certificates modulo 7. -/
def e7_47 : Entry := ⟨((90,-30,-45),(45,90,30),(-30,45,-90)),0,0,1⟩
/-- Rotation entry 48 in the panel certificates modulo 7. -/
def e7_48 : Entry := ⟨((45,-90,30),(-30,-45,-90),(-90,-30,45)),0,0,5⟩
/-- Rotation entry 49 in the panel certificates modulo 7. -/
def e7_49 : Entry := ⟨((-30,-90,45),(-90,45,30),(45,30,90)),0,0,6⟩
/-- Rotation entry 50 in the panel certificates modulo 7. -/
def e7_50 : Entry := ⟨((30,-90,45),(-45,30,90),(90,45,30)),0,0,7⟩
/-- Rotation entry 51 in the panel certificates modulo 7. -/
def e7_51 : Entry := ⟨((-45,-90,30),(30,-45,-90),(90,-30,45)),0,0,8⟩
/-- Rotation entry 52 in the panel certificates modulo 7. -/
def e7_52 : Entry := ⟨((-77,-70,14),(-14,35,98),(70,-70,35)),4,2,0⟩
/-- Rotation entry 53 in the panel certificates modulo 7. -/
def e7_53 : Entry := ⟨((55,-80,-40),(-80,-65,20),(40,-20,95)),2,0,2⟩
/-- Rotation entry 54 in the panel certificates modulo 7. -/
def e7_54 : Entry := ⟨((25,-100,20),(-100,-20,25),(-20,-25,-100)),4,0,2⟩
/-- Rotation entry 55 in the panel certificates modulo 7. -/
def e7_55 : Entry := ⟨((80,-20,-65),(-40,-95,-20),(55,-40,80)),4,0,4⟩
/-- Rotation entry 56 in the panel certificates modulo 7. -/
def e7_56 : Entry := ⟨((45,-90,-30),(-54,3,-90),(78,54,-45)),0,1,4⟩
/-- Rotation entry 57 in the panel certificates modulo 7. -/
def e7_57 : Entry := ⟨((90,30,45),(-54,45,78),(3,-90,54)),0,2,4⟩
/-- Rotation entry 58 in the panel certificates modulo 7. -/
def e7_58 : Entry := ⟨((-18,-51,90),(-30,90,45),(99,18,30)),0,4,3⟩
/-- Rotation entry 59 in the panel certificates modulo 7. -/
def e7_59 : Entry := ⟨((45,-30,90),(-90,18,51),(-30,-99,-18)),0,6,3⟩
/-- Rotation entry 60 in the panel certificates modulo 7. -/
def e7_60 : Entry := ⟨((70,35,70),(70,-70,-35),(-35,-70,70)),3,0,0⟩
/-- Rotation entry 61 in the panel certificates modulo 7. -/
def e7_61 : Entry := ⟨((0,0,105),(-84,63,0),(63,84,0)),0,1,0⟩
/-- Rotation entry 62 in the panel certificates modulo 7. -/
def e7_62 : Entry := ⟨((-45,-30,90),(-30,-90,-45),(90,-45,30)),0,0,2⟩
/-- Rotation entry 63 in the panel certificates modulo 7. -/
def e7_63 : Entry := ⟨((-30,-90,45),(45,30,90),(-90,45,30)),0,0,6⟩
/-- Rotation entry 64 in the panel certificates modulo 7. -/
def e7_64 : Entry := ⟨((-14,-98,35),(70,-35,-70),(-77,-14,-70)),2,4,0⟩
/-- Rotation entry 65 in the panel certificates modulo 7. -/
def e7_65 : Entry := ⟨((80,-55,40),(20,-40,-95),(65,80,-20)),2,0,4⟩
/-- Rotation entry 66 in the panel certificates modulo 7. -/
def e7_66 : Entry := ⟨((-35,-70,-70),(-70,70,-35),(-70,-35,70)),4,0,0⟩
/-- Rotation entry 67 in the panel certificates modulo 7. -/
def e7_67 : Entry := ⟨((-100,-25,-20),(-25,20,100),(20,-100,25)),2,0,1⟩
/-- Rotation entry 68 in the panel certificates modulo 7. -/
def e7_68 : Entry := ⟨((18,-51,90),(30,90,45),(-99,18,30)),0,1,2⟩
/-- Rotation entry 69 in the panel certificates modulo 7. -/
def e7_69 : Entry := ⟨((54,-3,-90),(78,54,45),(45,-90,30)),0,1,5⟩
/-- Rotation entry 70 in the panel certificates modulo 7. -/
def e7_70 : Entry := ⟨((-78,-45,-54),(45,30,-90),(54,-90,-3)),0,2,2⟩
/-- Rotation entry 71 in the panel certificates modulo 7. -/
def e7_71 : Entry := ⟨((-18,-30,-99),(-90,-45,30),(51,-90,18)),0,2,3⟩
/-- Rotation entry 72 in the panel certificates modulo 7. -/
def e7_72 : Entry := ⟨((18,-99,30),(-51,18,90),(-90,-30,-45)),0,4,4⟩
/-- Rotation entry 73 in the panel certificates modulo 7. -/
def e7_73 : Entry := ⟨((51,-18,90),(90,30,-45),(18,-99,-30)),0,4,5⟩
/-- Rotation entry 74 in the panel certificates modulo 7. -/
def e7_74 : Entry := ⟨((-45,-30,90),(90,18,51),(30,-99,-18)),0,6,2⟩
/-- Rotation entry 75 in the panel certificates modulo 7. -/
def e7_75 : Entry := ⟨((45,-90,-30),(90,51,-18),(-30,18,-99)),0,6,4⟩
/-- Rotation entry 76 in the panel certificates modulo 7. -/
def e7_76 : Entry := ⟨((-70,35,70),(-70,-70,-35),(35,-70,70)),2,0,0⟩
/-- Rotation entry 77 in the panel certificates modulo 7. -/
def e7_77 : Entry := ⟨((0,0,105),(84,63,0),(-63,84,0)),0,4,0⟩
/-- Rotation entry 78 in the panel certificates modulo 7. -/
def e7_78 : Entry := ⟨((0,-63,84),(0,-84,-63),(-105,0,0)),0,6,0⟩
/-- Rotation entry 79 in the panel certificates modulo 7. -/
def e7_79 : Entry := ⟨((95,-20,40),(40,80,-55),(20,-65,-80)),4,0,1⟩
/-- Rotation entry 80 in the panel certificates modulo 7. -/
def e7_80 : Entry := ⟨((70,-70,35),(-70,-77,-14),(35,-14,-98)),4,6,0⟩
/-- Rotation entry 81 in the panel certificates modulo 7. -/
def e7_81 : Entry := ⟨((-45,-90,-30),(-90,51,-18),(30,18,-99)),0,6,1⟩
/-- Rotation entry 82 in the panel certificates modulo 7. -/
def e7_82 : Entry := ⟨((89,20,52),(-52,65,64),(20,80,-65)),2,2,3⟩
/-- Rotation entry 83 in the panel certificates modulo 7. -/
def e7_83 : Entry := ⟨((78,-45,-54),(-45,30,-90),(-54,-90,-3)),0,3,3⟩
/-- Rotation entry 84 in the panel certificates modulo 7. -/
def e7_84 : Entry := ⟨((30,-90,45),(90,45,30),(-45,30,90)),0,0,7⟩
/-- Rotation entry 85 in the panel certificates modulo 7. -/
def e7_85 : Entry := ⟨((-4,40,97),(-103,-20,4),(20,-95,40)),4,3,3⟩
/-- Rotation entry 86 in the panel certificates modulo 7. -/
def e7_86 : Entry := ⟨((45,-30,90),(30,-90,-45),(-90,-45,30)),0,0,3⟩
/-- Rotation entry 87 in the panel certificates modulo 7. -/
def e7_87 : Entry := ⟨((77,-70,14),(14,35,98),(-70,-70,35)),1,3,0⟩
/-- Rotation entry 88 in the panel certificates modulo 7. -/
def e7_88 : Entry := ⟨((-95,-20,40),(-40,80,-55),(-20,-65,-80)),1,0,4⟩
/-- Rotation entry 89 in the panel certificates modulo 7. -/
def e7_89 : Entry := ⟨((-68,25,76),(1,100,-32),(80,20,65)),1,2,1⟩
/-- Rotation entry 90 in the panel certificates modulo 7. -/
def e7_90 : Entry := ⟨((0,-105,0),(63,0,84),(-84,0,63)),0,2,0⟩
/-- Rotation entry 91 in the panel certificates modulo 7. -/
def e7_91 : Entry := ⟨((14,-98,35),(-70,-35,-70),(77,-14,-70)),3,1,0⟩
/-- Rotation entry 92 in the panel certificates modulo 7. -/
def e7_92 : Entry := ⟨((-80,-55,40),(-20,-40,-95),(-65,80,-20)),3,0,1⟩
/-- Rotation entry 93 in the panel certificates modulo 7. -/
def e7_93 : Entry := ⟨((100,-25,-20),(25,20,100),(-20,-100,25)),3,0,4⟩
/-- Rotation entry 94 in the panel certificates modulo 7. -/
def e7_94 : Entry := ⟨((-18,-99,30),(51,18,90),(90,-30,-45)),0,1,1⟩
/-- Rotation entry 95 in the panel certificates modulo 7. -/
def e7_95 : Entry := ⟨((-70,-70,35),(70,-77,-14),(-35,-14,-98)),1,6,0⟩
/-- Rotation entry 96 in the panel certificates modulo 7. -/
def e7_96 : Entry := ⟨((-80,-20,-65),(40,-95,-20),(-55,-40,80)),1,0,1⟩
/-- Rotation entry 97 in the panel certificates modulo 7. -/
def e7_97 : Entry := ⟨((-89,20,52),(52,65,64),(-20,80,-65)),3,3,2⟩
/-- Rotation entry 98 in the panel certificates modulo 7. -/
def e7_98 : Entry := ⟨((0,-63,84),(0,-84,-63),(105,0,0)),0,6,0⟩
/-- Rotation entry 99 in the panel certificates modulo 7. -/
def e7_99 : Entry := ⟨((-90,-30,-45),(-45,90,30),(30,45,-90)),0,0,4⟩
/-- Rotation entry 100 in the panel certificates modulo 7. -/
def e7_100 : Entry := ⟨((-51,-18,90),(-90,30,-45),(-18,-99,-30)),0,1,8⟩
/-- Rotation entry 101 in the panel certificates modulo 7. -/
def e7_101 : Entry := ⟨((-90,30,45),(54,45,78),(-3,-90,54)),0,3,1⟩
/-- Rotation entry 102 in the panel certificates modulo 7. -/
def e7_102 : Entry := ⟨((18,-30,-99),(90,-45,30),(-51,-90,18)),0,3,2⟩
/-- Rotation entry 103 in the panel certificates modulo 7. -/
def e7_103 : Entry := ⟨((-45,-90,-30),(54,3,-90),(-78,54,-45)),0,4,1⟩
/-- Rotation entry 104 in the panel certificates modulo 7. -/
def e7_104 : Entry := ⟨((-54,-3,-90),(-78,54,45),(-45,-90,30)),0,4,8⟩
/-- Rotation entry 105 in the panel certificates modulo 7. -/
def e7_105 : Entry := ⟨((-25,-100,20),(100,-20,25),(20,-25,-100)),1,0,3⟩
/-- Rotation entry 106 in the panel certificates modulo 7. -/
def e7_106 : Entry := ⟨((-55,-80,-40),(80,-65,20),(-40,-20,95)),3,0,3⟩
/-- Rotation entry 107 in the panel certificates modulo 7. -/
def e7_107 : Entry := ⟨((45,90,30),(90,-30,-45),(30,-45,90)),0,0,1⟩
/-- Rotation entry 108 in the panel certificates modulo 7. -/
def e7_108 : Entry := ⟨((-45,90,30),(-90,-30,-45),(-30,-45,90)),0,0,4⟩
/-- Rotation entry 109 in the panel certificates modulo 7. -/
def e7_109 : Entry := ⟨((-70,14,77),(-70,35,-70),(35,98,14)),1,5,0⟩
/-- Rotation entry 110 in the panel certificates modulo 7. -/
def e7_110 : Entry := ⟨((70,14,77),(70,35,-70),(-35,98,14)),4,5,0⟩
/-- Rotation entry 111 in the panel certificates modulo 7. -/
def e7_111 : Entry := ⟨((20,-40,95),(80,-55,-40),(65,80,20)),1,0,5⟩
/-- Rotation entry 112 in the panel certificates modulo 7. -/
def e7_112 : Entry := ⟨((-20,-40,95),(-80,-55,-40),(-65,80,20)),4,0,8⟩
/-- Rotation entry 113 in the panel certificates modulo 7. -/
def e7_113 : Entry := ⟨((-65,20,80),(-20,95,-40),(80,40,55)),4,0,3⟩
/-- Rotation entry 114 in the panel certificates modulo 7. -/
def e7_114 : Entry := ⟨((-18,-30,99),(-51,90,18),(-90,-45,-30)),0,3,7⟩
/-- Rotation entry 115 in the panel certificates modulo 7. -/
def e7_115 : Entry := ⟨((65,20,80),(20,95,-40),(-80,40,55)),1,0,2⟩
/-- Rotation entry 116 in the panel certificates modulo 7. -/
def e7_116 : Entry := ⟨((18,-30,99),(51,90,18),(90,-45,-30)),0,2,6⟩
/-- Rotation entry 117 in the panel certificates modulo 7. -/
def e7_117 : Entry := ⟨((84,0,-63),(0,105,0),(-63,0,-84)),0,2,0⟩
/-- Rotation entry 118 in the panel certificates modulo 7. -/
def e7_118 : Entry := ⟨((84,63,0),(0,0,105),(63,-84,0)),0,4,0⟩
/-- Rotation entry 119 in the panel certificates modulo 7. -/
def e7_119 : Entry := ⟨((70,70,35),(-35,-14,98),(70,-77,14)),2,5,0⟩
/-- Rotation entry 120 in the panel certificates modulo 7. -/
def e7_120 : Entry := ⟨((77,-14,-70),(-70,-35,-70),(14,-98,35)),3,1,0⟩
/-- Rotation entry 121 in the panel certificates modulo 7. -/
def e7_121 : Entry := ⟨((70,35,-70),(70,14,77),(35,-98,-14)),4,5,0⟩
/-- Rotation entry 122 in the panel certificates modulo 7. -/
def e7_122 : Entry := ⟨((35,98,-14),(-70,35,70),(-70,14,-77)),2,6,0⟩
/-- Rotation entry 123 in the panel certificates modulo 7. -/
def e7_123 : Entry := ⟨((80,-65,20),(-55,-80,-40),(40,20,-95)),3,0,3⟩
/-- Rotation entry 124 in the panel certificates modulo 7. -/
def e7_124 : Entry := ⟨((55,-40,-80),(-40,-95,20),(80,-20,65)),3,0,5⟩
/-- Rotation entry 125 in the panel certificates modulo 7. -/
def e7_125 : Entry := ⟨((-84,63,0),(0,0,105),(-63,-84,0)),0,1,0⟩
/-- Rotation entry 126 in the panel certificates modulo 7. -/
def e7_126 : Entry := ⟨((-84,0,-63),(0,105,0),(63,0,-84)),0,3,0⟩
/-- Rotation entry 127 in the panel certificates modulo 7. -/
def e7_127 : Entry := ⟨((-70,35,-70),(-70,14,77),(-35,-98,-14)),1,5,0⟩
/-- Rotation entry 128 in the panel certificates modulo 7. -/
def e7_128 : Entry := ⟨((-77,-14,-70),(70,-35,-70),(-14,-98,35)),2,4,0⟩
/-- Rotation entry 129 in the panel certificates modulo 7. -/
def e7_129 : Entry := ⟨((-70,70,35),(35,-14,98),(-70,-77,14)),3,5,0⟩
/-- Rotation entry 130 in the panel certificates modulo 7. -/
def e7_130 : Entry := ⟨((-35,98,-14),(70,35,70),(70,14,-77)),3,6,0⟩
/-- Rotation entry 131 in the panel certificates modulo 7. -/
def e7_131 : Entry := ⟨((-80,-65,20),(55,-80,-40),(-40,20,-95)),2,0,2⟩
/-- Rotation entry 132 in the panel certificates modulo 7. -/
def e7_132 : Entry := ⟨((-55,-40,-80),(40,-95,20),(-80,-20,65)),2,0,8⟩
/-- Rotation entry 133 in the panel certificates modulo 7. -/
def e7_133 : Entry := ⟨((100,-20,-25),(-20,25,-100),(-25,-100,-20)),2,0,7⟩
/-- Rotation entry 134 in the panel certificates modulo 7. -/
def e7_134 : Entry := ⟨((-70,-35,70),(-14,98,35),(77,-14,70)),4,1,0⟩
/-- Rotation entry 135 in the panel certificates modulo 7. -/
def e7_135 : Entry := ⟨((-18,-99,30),(51,18,90),(-90,30,45)),0,1,1⟩
/-- Rotation entry 136 in the panel certificates modulo 7. -/
def e7_136 : Entry := ⟨((-20,40,95),(65,80,-20),(80,-55,40)),2,0,4⟩
/-- Rotation entry 137 in the panel certificates modulo 7. -/
def e7_137 : Entry := ⟨((80,-65,-20),(40,20,95),(-55,-80,40)),4,0,7⟩
/-- Rotation entry 138 in the panel certificates modulo 7. -/
def e7_138 : Entry := ⟨((78,-45,54),(45,-30,-90),(-54,-90,3)),0,2,7⟩
/-- Rotation entry 139 in the panel certificates modulo 7. -/
def e7_139 : Entry := ⟨((90,-30,-45),(54,45,78),(-3,-90,54)),0,3,1⟩
/-- Rotation entry 140 in the panel certificates modulo 7. -/
def e7_140 : Entry := ⟨((-80,-65,-20),(-40,20,95),(55,-80,40)),1,0,6⟩
/-- Rotation entry 141 in the panel certificates modulo 7. -/
def e7_141 : Entry := ⟨((20,40,95),(-65,80,-20),(-80,-55,40)),3,0,1⟩
/-- Rotation entry 142 in the panel certificates modulo 7. -/
def e7_142 : Entry := ⟨((-90,-30,-45),(-54,45,78),(3,-90,54)),0,2,4⟩
/-- Rotation entry 143 in the panel certificates modulo 7. -/
def e7_143 : Entry := ⟨((-78,-45,54),(-45,-30,-90),(54,-90,3)),0,3,6⟩
/-- Rotation entry 144 in the panel certificates modulo 7. -/
def e7_144 : Entry := ⟨((70,-35,70),(14,98,35),(-77,-14,70)),1,4,0⟩
/-- Rotation entry 145 in the panel certificates modulo 7. -/
def e7_145 : Entry := ⟨((18,-99,30),(-51,18,90),(90,30,45)),0,4,4⟩
/-- Rotation entry 146 in the panel certificates modulo 7. -/
def e7_146 : Entry := ⟨((-100,-20,-25),(20,25,-100),(25,-100,-20)),3,0,6⟩
/-- Rotation entry 147 in the panel certificates modulo 7. -/
def e7_147 : Entry := ⟨((0,105,0),(-84,0,-63),(-63,0,84)),0,3,0⟩
/-- Rotation entry 148 in the panel certificates modulo 7. -/
def e7_148 : Entry := ⟨((35,70,70),(-14,77,-70),(98,-14,-35)),4,4,0⟩
/-- Rotation entry 149 in the panel certificates modulo 7. -/
def e7_149 : Entry := ⟨((99,18,-30),(-30,90,-45),(18,51,90)),0,4,7⟩
/-- Rotation entry 150 in the panel certificates modulo 7. -/
def e7_150 : Entry := ⟨((-40,20,95),(-80,-65,-20),(-55,80,-40)),1,0,6⟩
/-- Rotation entry 151 in the panel certificates modulo 7. -/
def e7_151 : Entry := ⟨((99,30,18),(18,-90,51),(-30,45,90)),0,3,8⟩
/-- Rotation entry 152 in the panel certificates modulo 7. -/
def e7_152 : Entry := ⟨((0,105,0),(84,0,-63),(63,0,84)),0,2,0⟩
/-- Rotation entry 153 in the panel certificates modulo 7. -/
def e7_153 : Entry := ⟨((-35,70,70),(14,77,-70),(-98,-14,-35)),1,1,0⟩
/-- Rotation entry 154 in the panel certificates modulo 7. -/
def e7_154 : Entry := ⟨((78,54,45),(54,-3,-90),(-45,90,-30)),0,1,5⟩
/-- Rotation entry 155 in the panel certificates modulo 7. -/
def e7_155 : Entry := ⟨((40,20,95),(80,-65,-20),(55,80,-40)),4,0,7⟩
/-- Rotation entry 156 in the panel certificates modulo 7. -/
def e7_156 : Entry := ⟨((-99,30,18),(-18,-90,51),(30,45,90)),0,2,5⟩
/-- Rotation entry 157 in the panel certificates modulo 7. -/
def e7_157 : Entry := ⟨((0,105,0),(0,0,105),(105,0,0)),0,0,0⟩
/-- Rotation entry 158 in the panel certificates modulo 7. -/
def e7_158 : Entry := ⟨((0,0,105),(0,105,0),(105,0,0)),0,0,0⟩
/-- Rotation entry 159 in the panel certificates modulo 7. -/
def e7_159 : Entry := ⟨((35,-70,-70),(-70,35,-70),(-70,-70,35)),1,0,0⟩
/-- Rotation entry 160 in the panel certificates modulo 7. -/
def e7_160 : Entry := ⟨((70,70,35),(-70,35,70),(35,-70,70)),2,0,0⟩
/-- Rotation entry 161 in the panel certificates modulo 7. -/
def e7_161 : Entry := ⟨((70,35,70),(-70,70,35),(35,70,-70)),3,0,0⟩
/-- Rotation entry 162 in the panel certificates modulo 7. -/
def e7_162 : Entry := ⟨((70,35,-70),(-35,-70,-70),(-70,70,-35)),4,0,0⟩
/-- Rotation entry 163 in the panel certificates modulo 7. -/
def e7_163 : Entry := ⟨((0,0,-105),(63,84,0),(84,-63,0)),0,1,0⟩
/-- Rotation entry 164 in the panel certificates modulo 7. -/
def e7_164 : Entry := ⟨((0,-105,0),(63,0,84),(84,0,-63)),0,2,0⟩
/-- Rotation entry 165 in the panel certificates modulo 7. -/
def e7_165 : Entry := ⟨((105,0,0),(0,-84,63),(0,-63,-84)),0,5,0⟩
/-- Rotation entry 166 in the panel certificates modulo 7. -/
def e7_166 : Entry := ⟨((105,0,0),(0,63,-84),(0,-84,-63)),0,6,0⟩
/-- Rotation entry 167 in the panel certificates modulo 7. -/
def e7_167 : Entry := ⟨((90,-30,-45),(45,90,30),(30,-45,90)),0,0,1⟩
/-- Rotation entry 168 in the panel certificates modulo 7. -/
def e7_168 : Entry := ⟨((90,-45,30),(-45,-30,90),(-30,-90,-45)),0,0,2⟩
/-- Rotation entry 169 in the panel certificates modulo 7. -/
def e7_169 : Entry := ⟨((90,30,-45),(-45,90,-30),(-30,-45,-90)),0,0,5⟩
/-- Rotation entry 170 in the panel certificates modulo 7. -/
def e7_170 : Entry := ⟨((90,-45,-30),(45,30,90),(30,90,-45)),0,0,6⟩
/-- Rotation entry 171 in the panel certificates modulo 7. -/
def e7_171 : Entry := ⟨((35,-70,70),(-98,-35,14),(14,-70,-77)),2,3,0⟩
/-- Rotation entry 172 in the panel certificates modulo 7. -/
def e7_172 : Entry := ⟨((35,70,-70),(-98,14,-35),(14,-77,-70)),3,4,0⟩
/-- Rotation entry 173 in the panel certificates modulo 7. -/
def e7_173 : Entry := ⟨((14,70,-77),(35,70,70),(98,-35,-14)),4,3,0⟩
/-- Rotation entry 174 in the panel certificates modulo 7. -/
def e7_174 : Entry := ⟨((14,-77,70),(35,70,70),(98,-14,-35)),4,4,0⟩
/-- Rotation entry 175 in the panel certificates modulo 7. -/
def e7_175 : Entry := ⟨((20,80,-65),(-40,-55,-80),(95,-40,-20)),2,0,3⟩
/-- Rotation entry 176 in the panel certificates modulo 7. -/
def e7_176 : Entry := ⟨((80,-55,40),(65,80,-20),(20,-40,-95)),2,0,4⟩
/-- Rotation entry 177 in the panel certificates modulo 7. -/
def e7_177 : Entry := ⟨((100,-20,-25),(-20,25,-100),(25,100,20)),2,0,7⟩
/-- Rotation entry 178 in the panel certificates modulo 7. -/
def e7_178 : Entry := ⟨((100,-25,-20),(-20,-100,25),(25,20,100)),3,0,4⟩
/-- Rotation entry 179 in the panel certificates modulo 7. -/
def e7_179 : Entry := ⟨((20,-95,-40),(-80,-40,55),(65,-20,80)),3,0,7⟩
/-- Rotation entry 180 in the panel certificates modulo 7. -/
def e7_180 : Entry := ⟨((20,-65,80),(-40,-80,-55),(95,-20,-40)),3,0,8⟩
/-- Rotation entry 181 in the panel certificates modulo 7. -/
def e7_181 : Entry := ⟨((70,-70,35),(-35,-70,-70),(-70,-35,70)),4,0,0⟩
/-- Rotation entry 182 in the panel certificates modulo 7. -/
def e7_182 : Entry := ⟨((0,-105,0),(-63,0,84),(-84,0,-63)),0,3,0⟩
/-- Rotation entry 183 in the panel certificates modulo 7. -/
def e7_183 : Entry := ⟨((0,0,-105),(-63,84,0),(-84,-63,0)),0,4,0⟩
/-- Rotation entry 184 in the panel certificates modulo 7. -/
def e7_184 : Entry := ⟨((-35,-70,-70),(70,-70,35),(70,35,-70)),4,0,0⟩
/-- Rotation entry 185 in the panel certificates modulo 7. -/
def e7_185 : Entry := ⟨((30,45,-90),(-90,-30,-45),(-45,90,30)),0,0,4⟩
/-- Rotation entry 186 in the panel certificates modulo 7. -/
def e7_186 : Entry := ⟨((70,-14,77),(-35,-98,14),(70,-35,-70)),2,6,0⟩
/-- Rotation entry 187 in the panel certificates modulo 7. -/
def e7_187 : Entry := ⟨((40,20,-95),(55,80,40),(-80,65,-20)),3,0,3⟩
/-- Rotation entry 188 in the panel certificates modulo 7. -/
def e7_188 : Entry := ⟨((90,45,30),(-18,-30,99),(51,-90,-18)),0,3,7⟩
/-- Rotation entry 189 in the panel certificates modulo 7. -/
def e7_189 : Entry := ⟨((-35,-70,-70),(70,35,-70),(70,-70,35)),4,0,0⟩
/-- Rotation entry 190 in the panel certificates modulo 7. -/
def e7_190 : Entry := ⟨((30,-90,45),(-90,-45,-30),(-45,30,90)),0,0,7⟩
/-- Rotation entry 191 in the panel certificates modulo 7. -/
def e7_191 : Entry := ⟨((70,77,-14),(-35,14,-98),(70,-70,-35)),3,5,0⟩
/-- Rotation entry 192 in the panel certificates modulo 7. -/
def e7_192 : Entry := ⟨((40,-95,20),(55,40,80),(-80,-20,65)),2,0,8⟩
/-- Rotation entry 193 in the panel certificates modulo 7. -/
def e7_193 : Entry := ⟨((90,30,45),(-18,99,-30),(51,-18,-90)),0,4,4⟩
/-- Rotation entry 194 in the panel certificates modulo 7. -/
def e7_194 : Entry := ⟨((0,105,0),(0,0,105),(-105,0,0)),0,0,0⟩
/-- Rotation entry 195 in the panel certificates modulo 7. -/
def e7_195 : Entry := ⟨((0,0,105),(0,105,0),(-105,0,0)),0,0,0⟩
/-- Rotation entry 196 in the panel certificates modulo 7. -/
def e7_196 : Entry := ⟨((-70,35,-70),(35,-70,-70),(70,70,-35)),1,0,0⟩
/-- Rotation entry 197 in the panel certificates modulo 7. -/
def e7_197 : Entry := ⟨((-70,35,70),(70,70,35),(35,-70,70)),2,0,0⟩
/-- Rotation entry 198 in the panel certificates modulo 7. -/
def e7_198 : Entry := ⟨((-70,70,35),(70,35,70),(35,70,-70)),3,0,0⟩
/-- Rotation entry 199 in the panel certificates modulo 7. -/
def e7_199 : Entry := ⟨((-105,0,0),(0,-84,63),(0,-63,-84)),0,5,0⟩
/-- Rotation entry 200 in the panel certificates modulo 7. -/
def e7_200 : Entry := ⟨((-105,0,0),(0,63,-84),(0,-84,-63)),0,6,0⟩
/-- Rotation entry 201 in the panel certificates modulo 7. -/
def e7_201 : Entry := ⟨((-90,-45,30),(45,-30,90),(30,-90,-45)),0,0,3⟩
/-- Rotation entry 202 in the panel certificates modulo 7. -/
def e7_202 : Entry := ⟨((-90,-30,-45),(-45,90,30),(-30,-45,90)),0,0,4⟩
/-- Rotation entry 203 in the panel certificates modulo 7. -/
def e7_203 : Entry := ⟨((-90,-45,-30),(-45,30,90),(-30,90,-45)),0,0,7⟩
/-- Rotation entry 204 in the panel certificates modulo 7. -/
def e7_204 : Entry := ⟨((-90,30,-45),(45,90,-30),(30,-45,-90)),0,0,8⟩
/-- Rotation entry 205 in the panel certificates modulo 7. -/
def e7_205 : Entry := ⟨((-14,-77,70),(-35,70,70),(-98,-14,-35)),1,1,0⟩
/-- Rotation entry 206 in the panel certificates modulo 7. -/
def e7_206 : Entry := ⟨((-14,70,-77),(-35,70,70),(-98,-35,-14)),1,2,0⟩
/-- Rotation entry 207 in the panel certificates modulo 7. -/
def e7_207 : Entry := ⟨((-35,70,-70),(98,14,-35),(-14,-77,-70)),2,1,0⟩
/-- Rotation entry 208 in the panel certificates modulo 7. -/
def e7_208 : Entry := ⟨((-35,-70,70),(98,-35,14),(-14,-70,-77)),3,2,0⟩
/-- Rotation entry 209 in the panel certificates modulo 7. -/
def e7_209 : Entry := ⟨((-100,-25,-20),(20,-100,25),(-25,20,100)),2,0,1⟩
/-- Rotation entry 210 in the panel certificates modulo 7. -/
def e7_210 : Entry := ⟨((-20,-65,80),(40,-80,-55),(-95,-20,-40)),2,0,5⟩
/-- Rotation entry 211 in the panel certificates modulo 7. -/
def e7_211 : Entry := ⟨((-20,-95,-40),(80,-40,55),(-65,-20,80)),2,0,6⟩
/-- Rotation entry 212 in the panel certificates modulo 7. -/
def e7_212 : Entry := ⟨((-80,-55,40),(-65,80,-20),(-20,-40,-95)),3,0,1⟩
/-- Rotation entry 213 in the panel certificates modulo 7. -/
def e7_213 : Entry := ⟨((-20,80,-65),(40,-55,-80),(-95,-40,-20)),3,0,2⟩
/-- Rotation entry 214 in the panel certificates modulo 7. -/
def e7_214 : Entry := ⟨((-100,-20,-25),(20,25,-100),(-25,100,20)),3,0,6⟩
/-- Rotation entry 215 in the panel certificates modulo 7. -/
def e7_215 : Entry := ⟨((-70,35,70),(70,70,35),(-35,70,-70)),2,0,0⟩
/-- Rotation entry 216 in the panel certificates modulo 7. -/
def e7_216 : Entry := ⟨((-70,-70,35),(35,-70,-70),(70,-35,70)),1,0,0⟩
/-- Rotation entry 217 in the panel certificates modulo 7. -/
def e7_217 : Entry := ⟨((-70,70,35),(70,35,70),(-35,-70,70)),3,0,0⟩
/-- Rotation entry 218 in the panel certificates modulo 7. -/
def e7_218 : Entry := ⟨((35,-70,-70),(-70,-70,35),(-70,35,-70)),1,0,0⟩
/-- Rotation entry 219 in the panel certificates modulo 7. -/
def e7_219 : Entry := ⟨((-30,45,-90),(90,-30,-45),(45,90,30)),0,0,1⟩
/-- Rotation entry 220 in the panel certificates modulo 7. -/
def e7_220 : Entry := ⟨((-70,-14,77),(35,-98,14),(-70,-35,-70)),3,6,0⟩
/-- Rotation entry 221 in the panel certificates modulo 7. -/
def e7_221 : Entry := ⟨((-40,20,-95),(-55,80,40),(80,65,-20)),2,0,2⟩
/-- Rotation entry 222 in the panel certificates modulo 7. -/
def e7_222 : Entry := ⟨((-90,45,30),(18,-30,99),(-51,-90,-18)),0,2,6⟩
/-- Rotation entry 223 in the panel certificates modulo 7. -/
def e7_223 : Entry := ⟨((-30,-90,45),(90,-45,-30),(45,30,90)),0,0,6⟩
/-- Rotation entry 224 in the panel certificates modulo 7. -/
def e7_224 : Entry := ⟨((-70,77,-14),(35,14,-98),(-70,-70,-35)),2,5,0⟩
/-- Rotation entry 225 in the panel certificates modulo 7. -/
def e7_225 : Entry := ⟨((-40,-95,20),(-55,40,80),(80,-20,65)),3,0,5⟩
/-- Rotation entry 226 in the panel certificates modulo 7. -/
def e7_226 : Entry := ⟨((-90,30,45),(18,99,-30),(-51,-18,-90)),0,1,1⟩
/-- Rotation entry 227 in the panel certificates modulo 7. -/
def e7_227 : Entry := ⟨((63,84,0),(0,0,-105),(-84,63,0)),0,1,0⟩
/-- Rotation entry 228 in the panel certificates modulo 7. -/
def e7_228 : Entry := ⟨((63,0,84),(0,-105,0),(-84,0,63)),0,2,0⟩
/-- Rotation entry 229 in the panel certificates modulo 7. -/
def e7_229 : Entry := ⟨((-63,84,0),(0,0,-105),(84,63,0)),0,4,0⟩
/-- Rotation entry 230 in the panel certificates modulo 7. -/
def e7_230 : Entry := ⟨((45,90,30),(90,-30,-45),(-30,45,-90)),0,0,1⟩
/-- Rotation entry 231 in the panel certificates modulo 7. -/
def e7_231 : Entry := ⟨((45,-30,90),(-90,-45,30),(-30,90,45)),0,0,3⟩
/-- Rotation entry 232 in the panel certificates modulo 7. -/
def e7_232 : Entry := ⟨((-45,90,30),(-90,-30,-45),(30,45,-90)),0,0,4⟩
/-- Rotation entry 233 in the panel certificates modulo 7. -/
def e7_233 : Entry := ⟨((-45,90,-30),(90,30,-45),(30,45,90)),0,0,5⟩
/-- Rotation entry 234 in the panel certificates modulo 7. -/
def e7_234 : Entry := ⟨((45,30,90),(90,-45,-30),(-30,-90,45)),0,0,6⟩
/-- Rotation entry 235 in the panel certificates modulo 7. -/
def e7_235 : Entry := ⟨((45,90,-30),(-90,30,-45),(-30,45,90)),0,0,8⟩
/-- Rotation entry 236 in the panel certificates modulo 7. -/
def e7_236 : Entry := ⟨((70,70,-35),(77,-70,14),(14,35,98)),1,3,0⟩
/-- Rotation entry 237 in the panel certificates modulo 7. -/
def e7_237 : Entry := ⟨((35,98,-14),(70,-35,-70),(70,-14,77)),2,6,0⟩
/-- Rotation entry 238 in the panel certificates modulo 7. -/
def e7_238 : Entry := ⟨((77,70,14),(70,-70,-35),(14,-35,98)),3,3,0⟩
/-- Rotation entry 239 in the panel certificates modulo 7. -/
def e7_239 : Entry := ⟨((35,-14,98),(70,-70,-35),(70,77,-14)),3,5,0⟩
/-- Rotation entry 240 in the panel certificates modulo 7. -/
def e7_240 : Entry := ⟨((-35,98,-14),(-70,-35,-70),(-70,-14,77)),3,6,0⟩
/-- Rotation entry 241 in the panel certificates modulo 7. -/
def e7_241 : Entry := ⟨((70,14,77),(35,-98,-14),(70,35,-70)),4,5,0⟩
/-- Rotation entry 242 in the panel certificates modulo 7. -/
def e7_242 : Entry := ⟨((70,77,14),(35,-14,-98),(70,-70,35)),4,6,0⟩
/-- Rotation entry 243 in the panel certificates modulo 7. -/
def e7_243 : Entry := ⟨((65,20,80),(-20,-95,40),(80,-40,-55)),1,0,2⟩
/-- Rotation entry 244 in the panel certificates modulo 7. -/
def e7_244 : Entry := ⟨((25,100,20),(-20,25,-100),(100,-20,-25)),2,0,7⟩
/-- Rotation entry 245 in the panel certificates modulo 7. -/
def e7_245 : Entry := ⟨((20,25,100),(25,-100,20),(100,20,-25)),4,0,2⟩
/-- Rotation entry 246 in the panel certificates modulo 7. -/
def e7_246 : Entry := ⟨((0,63,-84),(105,0,0),(0,84,63)),0,6,0⟩
/-- Rotation entry 247 in the panel certificates modulo 7. -/
def e7_247 : Entry := ⟨((-45,-30,90),(90,-45,30),(30,90,45)),0,0,2⟩
/-- Rotation entry 248 in the panel certificates modulo 7. -/
def e7_248 : Entry := ⟨((-45,30,90),(-90,-45,-30),(30,-90,45)),0,0,7⟩
/-- Rotation entry 249 in the panel certificates modulo 7. -/
def e7_249 : Entry := ⟨((-63,0,84),(0,-105,0),(84,0,63)),0,3,0⟩
/-- Rotation entry 250 in the panel certificates modulo 7. -/
def e7_250 : Entry := ⟨((-70,14,77),(-35,-98,-14),(-70,35,-70)),1,5,0⟩
/-- Rotation entry 251 in the panel certificates modulo 7. -/
def e7_251 : Entry := ⟨((-70,77,14),(-35,-14,-98),(-70,-70,35)),1,6,0⟩
/-- Rotation entry 252 in the panel certificates modulo 7. -/
def e7_252 : Entry := ⟨((-77,70,14),(-70,-70,-35),(-14,-35,98)),2,2,0⟩
/-- Rotation entry 253 in the panel certificates modulo 7. -/
def e7_253 : Entry := ⟨((-35,-14,98),(-70,-70,-35),(-70,77,-14)),2,5,0⟩
/-- Rotation entry 254 in the panel certificates modulo 7. -/
def e7_254 : Entry := ⟨((-70,70,-35),(-77,-70,14),(-14,35,98)),4,2,0⟩
/-- Rotation entry 255 in the panel certificates modulo 7. -/
def e7_255 : Entry := ⟨((-20,25,100),(-25,-100,20),(-100,20,-25)),1,0,3⟩
/-- Rotation entry 256 in the panel certificates modulo 7. -/
def e7_256 : Entry := ⟨((-25,100,20),(20,25,-100),(-100,-20,-25)),3,0,6⟩
/-- Rotation entry 257 in the panel certificates modulo 7. -/
def e7_257 : Entry := ⟨((-65,20,80),(20,-95,40),(-80,-40,-55)),4,0,3⟩
/-- Rotation entry 258 in the panel certificates modulo 7. -/
def e7_258 : Entry := ⟨((63,-84,0),(84,63,0),(0,0,105)),0,4,0⟩
/-- Rotation entry 259 in the panel certificates modulo 7. -/
def e7_259 : Entry := ⟨((0,-84,63),(-105,0,0),(0,63,84)),0,5,0⟩
/-- Rotation entry 260 in the panel certificates modulo 7. -/
def e7_260 : Entry := ⟨((30,-90,-45),(90,45,-30),(45,-30,90)),0,0,3⟩
/-- Rotation entry 261 in the panel certificates modulo 7. -/
def e7_261 : Entry := ⟨((98,14,-35),(-35,70,-70),(14,77,70)),2,1,0⟩
/-- Rotation entry 262 in the panel certificates modulo 7. -/
def e7_262 : Entry := ⟨((77,-14,-70),(-14,98,-35),(70,35,70)),3,1,0⟩
/-- Rotation entry 263 in the panel certificates modulo 7. -/
def e7_263 : Entry := ⟨((98,-35,14),(35,70,-70),(14,70,77)),3,2,0⟩
/-- Rotation entry 264 in the panel certificates modulo 7. -/
def e7_264 : Entry := ⟨((-63,-84,0),(-84,63,0),(0,0,105)),0,1,0⟩
/-- Rotation entry 265 in the panel certificates modulo 7. -/
def e7_265 : Entry := ⟨((-90,-30,45),(-30,-45,-90),(45,-90,30)),0,0,5⟩
/-- Rotation entry 266 in the panel certificates modulo 7. -/
def e7_266 : Entry := ⟨((90,-30,45),(30,-45,-90),(-45,-90,30)),0,0,8⟩
/-- Rotation entry 267 in the panel certificates modulo 7. -/
def e7_267 : Entry := ⟨((-84,0,63),(-63,0,-84),(0,-105,0)),0,2,0⟩
/-- Rotation entry 268 in the panel certificates modulo 7. -/
def e7_268 : Entry := ⟨((0,-84,63),(105,0,0),(0,63,84)),0,5,0⟩
/-- Rotation entry 269 in the panel certificates modulo 7. -/
def e7_269 : Entry := ⟨((-90,-30,-45),(30,45,-90),(45,-90,-30)),0,0,4⟩
/-- Rotation entry 270 in the panel certificates modulo 7. -/
def e7_270 : Entry := ⟨((35,-98,14),(-70,-14,77),(70,35,70)),3,6,0⟩
/-- Rotation entry 271 in the panel certificates modulo 7. -/
def e7_271 : Entry := ⟨((45,-54,-78),(30,90,-45),(90,-3,54)),0,6,6⟩
/-- Rotation entry 272 in the panel certificates modulo 7. -/
def e7_272 : Entry := ⟨((-70,-70,-35),(-77,70,14),(14,35,-98)),2,2,0⟩
/-- Rotation entry 273 in the panel certificates modulo 7. -/
def e7_273 : Entry := ⟨((-70,-70,-35),(-35,-14,98),(70,-77,14)),2,5,0⟩
/-- Rotation entry 274 in the panel certificates modulo 7. -/
def e7_274 : Entry := ⟨((70,-70,-35),(35,-14,98),(-70,-77,14)),3,5,0⟩
/-- Rotation entry 275 in the panel certificates modulo 7. -/
def e7_275 : Entry := ⟨((90,-30,-45),(-30,45,-90),(-45,-90,-30)),0,0,1⟩
/-- Rotation entry 276 in the panel certificates modulo 7. -/
def e7_276 : Entry := ⟨((70,-70,-35),(77,70,14),(-14,35,-98)),3,3,0⟩
/-- Rotation entry 277 in the panel certificates modulo 7. -/
def e7_277 : Entry := ⟨((84,0,63),(63,0,-84),(0,-105,0)),0,3,0⟩
/-- Rotation entry 278 in the panel certificates modulo 7. -/
def e7_278 : Entry := ⟨((-35,-98,14),(70,-14,77),(-70,35,70)),2,6,0⟩
/-- Rotation entry 279 in the panel certificates modulo 7. -/
def e7_279 : Entry := ⟨((-45,-54,-78),(-30,90,-45),(-90,-3,54)),0,6,7⟩
/-- Rotation entry 280 in the panel certificates modulo 7. -/
def e7_280 : Entry := ⟨((-30,-90,-45),(-90,45,-30),(-45,-30,90)),0,0,2⟩
/-- Rotation entry 281 in the panel certificates modulo 7. -/
def e7_281 : Entry := ⟨((-98,-35,14),(-35,70,-70),(-14,70,77)),2,3,0⟩
/-- Rotation entry 282 in the panel certificates modulo 7. -/
def e7_282 : Entry := ⟨((-77,-14,-70),(14,98,-35),(-70,35,70)),2,4,0⟩
/-- Rotation entry 283 in the panel certificates modulo 7. -/
def e7_283 : Entry := ⟨((-98,14,-35),(35,70,-70),(-14,77,70)),3,4,0⟩
/-- Rotation entry 284 in the panel certificates modulo 7. -/
def e7_284 : Entry := ⟨((70,-35,70),(77,14,-70),(14,98,35)),1,4,0⟩
/-- Rotation entry 285 in the panel certificates modulo 7. -/
def e7_285 : Entry := ⟨((77,14,70),(70,-35,-70),(14,98,-35)),2,4,0⟩
/-- Rotation entry 286 in the panel certificates modulo 7. -/
def e7_286 : Entry := ⟨((65,80,20),(-20,40,-95),(80,-55,-40)),1,0,5⟩
/-- Rotation entry 287 in the panel certificates modulo 7. -/
def e7_287 : Entry := ⟨((25,20,100),(-20,-100,25),(100,-25,-20)),3,0,4⟩
/-- Rotation entry 288 in the panel certificates modulo 7. -/
def e7_288 : Entry := ⟨((20,100,25),(25,20,-100),(100,-25,20)),4,0,5⟩
/-- Rotation entry 289 in the panel certificates modulo 7. -/
def e7_289 : Entry := ⟨((-77,14,70),(-70,-35,-70),(-14,98,-35)),3,1,0⟩
/-- Rotation entry 290 in the panel certificates modulo 7. -/
def e7_290 : Entry := ⟨((-70,-35,70),(-77,14,-70),(-14,98,35)),4,1,0⟩
/-- Rotation entry 291 in the panel certificates modulo 7. -/
def e7_291 : Entry := ⟨((-20,100,25),(-25,20,-100),(-100,-25,20)),1,0,8⟩
/-- Rotation entry 292 in the panel certificates modulo 7. -/
def e7_292 : Entry := ⟨((-25,20,100),(20,-100,25),(-100,-25,-20)),2,0,1⟩
/-- Rotation entry 293 in the panel certificates modulo 7. -/
def e7_293 : Entry := ⟨((-65,80,20),(20,40,-95),(-80,-55,-40)),4,0,8⟩
/-- Rotation entry 294 in the panel certificates modulo 7. -/
def e7_294 : Entry := ⟨((63,0,-84),(84,0,63),(0,105,0)),0,3,0⟩
/-- Rotation entry 295 in the panel certificates modulo 7. -/
def e7_295 : Entry := ⟨((84,63,0),(63,-84,0),(0,0,-105)),0,4,0⟩
/-- Rotation entry 296 in the panel certificates modulo 7. -/
def e7_296 : Entry := ⟨((0,63,-84),(-105,0,0),(0,84,63)),0,6,0⟩
/-- Rotation entry 297 in the panel certificates modulo 7. -/
def e7_297 : Entry := ⟨((-30,-45,-90),(-90,-30,45),(-45,90,-30)),0,0,5⟩
/-- Rotation entry 298 in the panel certificates modulo 7. -/
def e7_298 : Entry := ⟨((30,-45,-90),(90,-30,45),(45,90,-30)),0,0,8⟩
/-- Rotation entry 299 in the panel certificates modulo 7. -/
def e7_299 : Entry := ⟨((98,14,-35),(35,-70,70),(14,77,70)),2,1,0⟩
/-- Rotation entry 300 in the panel certificates modulo 7. -/
def e7_300 : Entry := ⟨((77,-70,-14),(-14,-35,98),(70,70,35)),2,2,0⟩
/-- Rotation entry 301 in the panel certificates modulo 7. -/
def e7_301 : Entry := ⟨((98,-35,14),(-35,-70,70),(14,70,77)),3,2,0⟩
/-- Rotation entry 302 in the panel certificates modulo 7. -/
def e7_302 : Entry := ⟨((80,40,-55),(65,-20,80),(20,-95,-40)),3,0,7⟩
/-- Rotation entry 303 in the panel certificates modulo 7. -/
def e7_303 : Entry := ⟨((-63,0,-84),(-84,0,63),(0,105,0)),0,2,0⟩
/-- Rotation entry 304 in the panel certificates modulo 7. -/
def e7_304 : Entry := ⟨((-90,45,-30),(-30,-90,-45),(45,30,-90)),0,0,2⟩
/-- Rotation entry 305 in the panel certificates modulo 7. -/
def e7_305 : Entry := ⟨((90,45,-30),(30,-90,-45),(-45,30,-90)),0,0,3⟩
/-- Rotation entry 306 in the panel certificates modulo 7. -/
def e7_306 : Entry := ⟨((-84,63,0),(-63,-84,0),(0,0,-105)),0,1,0⟩
/-- Rotation entry 307 in the panel certificates modulo 7. -/
def e7_307 : Entry := ⟨((-90,-45,-30),(30,-90,45),(45,-30,-90)),0,0,7⟩
/-- Rotation entry 308 in the panel certificates modulo 7. -/
def e7_308 : Entry := ⟨((35,14,-98),(-70,77,-14),(70,70,35)),2,5,0⟩
/-- Rotation entry 309 in the panel certificates modulo 7. -/
def e7_309 : Entry := ⟨((45,-78,-54),(30,-45,90),(90,54,-3)),0,5,1⟩
/-- Rotation entry 310 in the panel certificates modulo 7. -/
def e7_310 : Entry := ⟨((70,-35,-70),(35,98,-14),(-70,14,-77)),2,6,0⟩
/-- Rotation entry 311 in the panel certificates modulo 7. -/
def e7_311 : Entry := ⟨((-70,-35,-70),(-77,14,70),(14,-98,35)),3,1,0⟩
/-- Rotation entry 312 in the panel certificates modulo 7. -/
def e7_312 : Entry := ⟨((-70,-35,-70),(-35,98,-14),(70,14,-77)),3,6,0⟩
/-- Rotation entry 313 in the panel certificates modulo 7. -/
def e7_313 : Entry := ⟨((90,-45,-30),(-30,-90,45),(-45,-30,-90)),0,0,6⟩
/-- Rotation entry 314 in the panel certificates modulo 7. -/
def e7_314 : Entry := ⟨((-35,14,-98),(70,77,-14),(-70,70,35)),3,5,0⟩
/-- Rotation entry 315 in the panel certificates modulo 7. -/
def e7_315 : Entry := ⟨((-45,-78,-54),(-30,-45,90),(-90,54,-3)),0,5,4⟩
/-- Rotation entry 316 in the panel certificates modulo 7. -/
def e7_316 : Entry := ⟨((-98,14,-35),(-35,-70,70),(-14,77,70)),3,4,0⟩
/-- Rotation entry 317 in the panel certificates modulo 7. -/
def e7_317 : Entry := ⟨((-80,40,-55),(-65,-20,80),(-20,-95,-40)),2,0,6⟩
/-- Rotation entry 318 in the panel certificates modulo 7. -/
def e7_318 : Entry := ⟨((-98,-35,14),(35,-70,70),(-14,70,77)),2,3,0⟩
/-- Rotation entry 319 in the panel certificates modulo 7. -/
def e7_319 : Entry := ⟨((-77,-70,-14),(14,-35,98),(-70,70,35)),3,3,0⟩
/-- Rotation entry 320 in the panel certificates modulo 7. -/
def e7_320 : Entry := ⟨((70,-35,-70),(77,14,70),(-14,-98,35)),2,4,0⟩
/-- Rotation entry 321 in the panel certificates modulo 7. -/
def e7_321 : Entry := ⟨((70,70,-35),(-14,-35,-98),(-77,70,-14)),1,3,0⟩
/-- Rotation entry 322 in the panel certificates modulo 7. -/
def e7_322 : Entry := ⟨((70,-35,70),(-14,-98,-35),(-77,-14,70)),1,4,0⟩
/-- Rotation entry 323 in the panel certificates modulo 7. -/
def e7_323 : Entry := ⟨((40,80,-55),(20,-65,-80),(95,-20,40)),4,0,1⟩
/-- Rotation entry 324 in the panel certificates modulo 7. -/
def e7_324 : Entry := ⟨((40,-55,80),(20,-80,-65),(95,40,-20)),4,0,6⟩
/-- Rotation entry 325 in the panel certificates modulo 7. -/
def e7_325 : Entry := ⟨((51,18,90),(18,99,-30),(90,-30,-45)),0,1,1⟩
/-- Rotation entry 326 in the panel certificates modulo 7. -/
def e7_326 : Entry := ⟨((54,-3,90),(-78,-54,45),(-45,90,30)),0,1,4⟩
/-- Rotation entry 327 in the panel certificates modulo 7. -/
def e7_327 : Entry := ⟨((90,45,30),(-3,-54,90),(-54,78,45)),0,1,7⟩
/-- Rotation entry 328 in the panel certificates modulo 7. -/
def e7_328 : Entry := ⟨((90,30,45),(-3,90,-54),(-54,45,78)),0,2,4⟩
/-- Rotation entry 329 in the panel certificates modulo 7. -/
def e7_329 : Entry := ⟨((99,-30,18),(-18,-90,-51),(30,45,-90)),0,3,4⟩
/-- Rotation entry 330 in the panel certificates modulo 7. -/
def e7_330 : Entry := ⟨((-45,30,-90),(-54,-90,-3),(78,-45,-54)),0,3,3⟩
/-- Rotation entry 331 in the panel certificates modulo 7. -/
def e7_331 : Entry := ⟨((-45,-90,30),(-54,-3,-90),(78,-54,-45)),0,4,8⟩
/-- Rotation entry 332 in the panel certificates modulo 7. -/
def e7_332 : Entry := ⟨((-70,-35,70),(14,-98,-35),(77,-14,70)),4,1,0⟩
/-- Rotation entry 333 in the panel certificates modulo 7. -/
def e7_333 : Entry := ⟨((-70,70,-35),(14,-35,-98),(77,70,-14)),4,2,0⟩
/-- Rotation entry 334 in the panel certificates modulo 7. -/
def e7_334 : Entry := ⟨((-40,80,-55),(-20,-65,-80),(-95,-20,40)),1,0,4⟩
/-- Rotation entry 335 in the panel certificates modulo 7. -/
def e7_335 : Entry := ⟨((-40,-55,80),(-20,-80,-65),(-95,40,-20)),1,0,7⟩
/-- Rotation entry 336 in the panel certificates modulo 7. -/
def e7_336 : Entry := ⟨((-99,18,-30),(18,-51,-90),(-30,-90,45)),0,1,6⟩
/-- Rotation entry 337 in the panel certificates modulo 7. -/
def e7_337 : Entry := ⟨((-99,-30,18),(18,-90,-51),(-30,45,-90)),0,2,1⟩
/-- Rotation entry 338 in the panel certificates modulo 7. -/
def e7_338 : Entry := ⟨((-90,30,45),(3,90,-54),(54,45,78)),0,3,1⟩
/-- Rotation entry 339 in the panel certificates modulo 7. -/
def e7_339 : Entry := ⟨((-54,90,-3),(78,45,-54),(45,30,90)),0,3,6⟩
/-- Rotation entry 340 in the panel certificates modulo 7. -/
def e7_340 : Entry := ⟨((-51,90,18),(-18,-30,99),(-90,-45,-30)),0,3,7⟩
/-- Rotation entry 341 in the panel certificates modulo 7. -/
def e7_341 : Entry := ⟨((45,30,-90),(54,-90,-3),(-78,-45,-54)),0,2,2⟩
/-- Rotation entry 342 in the panel certificates modulo 7. -/
def e7_342 : Entry := ⟨((45,-90,30),(54,-3,-90),(-78,-54,-45)),0,1,5⟩
/-- Rotation entry 343 in the panel certificates modulo 7. -/
def e7_343 : Entry := ⟨((-35,70,70),(-14,-77,70),(98,14,35)),1,1,0⟩
/-- Rotation entry 344 in the panel certificates modulo 7. -/
def e7_344 : Entry := ⟨((-55,80,-40),(-40,20,95),(80,65,20)),1,0,6⟩
/-- Rotation entry 345 in the panel certificates modulo 7. -/
def e7_345 : Entry := ⟨((95,40,20),(20,-80,65),(-40,55,80)),3,0,2⟩
/-- Rotation entry 346 in the panel certificates modulo 7. -/
def e7_346 : Entry := ⟨((-20,95,-40),(-65,20,80),(80,40,55)),4,0,3⟩
/-- Rotation entry 347 in the panel certificates modulo 7. -/
def e7_347 : Entry := ⟨((95,40,-20),(40,-55,80),(-20,80,65)),4,0,6⟩
/-- Rotation entry 348 in the panel certificates modulo 7. -/
def e7_348 : Entry := ⟨((3,54,90),(54,-78,45),(90,45,-30)),0,1,3⟩
/-- Rotation entry 349 in the panel certificates modulo 7. -/
def e7_349 : Entry := ⟨((51,90,18),(18,-30,99),(90,-45,-30)),0,2,6⟩
/-- Rotation entry 350 in the panel certificates modulo 7. -/
def e7_350 : Entry := ⟨((-45,30,90),(-78,45,-54),(54,90,-3)),0,2,7⟩
/-- Rotation entry 351 in the panel certificates modulo 7. -/
def e7_351 : Entry := ⟨((45,30,90),(78,45,-54),(-54,90,-3)),0,3,6⟩
/-- Rotation entry 352 in the panel certificates modulo 7. -/
def e7_352 : Entry := ⟨((-30,90,45),(-90,-3,-54),(45,54,-78)),0,5,3⟩
/-- Rotation entry 353 in the panel certificates modulo 7. -/
def e7_353 : Entry := ⟨((31,40,92),(-100,20,25),(8,95,-44)),2,3,7⟩
/-- Rotation entry 354 in the panel certificates modulo 7. -/
def e7_354 : Entry := ⟨((35,70,70),(14,-77,70),(-98,14,35)),4,4,0⟩
/-- Rotation entry 355 in the panel certificates modulo 7. -/
def e7_355 : Entry := ⟨((20,95,-40),(65,20,80),(-80,40,55)),1,0,2⟩
/-- Rotation entry 356 in the panel certificates modulo 7. -/
def e7_356 : Entry := ⟨((80,65,20),(55,-80,40),(-40,20,95)),1,0,6⟩
/-- Rotation entry 357 in the panel certificates modulo 7. -/
def e7_357 : Entry := ⟨((-95,40,20),(-20,-80,65),(40,55,80)),2,0,3⟩
/-- Rotation entry 358 in the panel certificates modulo 7. -/
def e7_358 : Entry := ⟨((55,80,-40),(40,20,95),(-80,65,20)),4,0,7⟩
/-- Rotation entry 359 in the panel certificates modulo 7. -/
def e7_359 : Entry := ⟨((30,90,45),(90,-3,-54),(-45,54,-78)),0,5,2⟩
/-- Rotation entry 360 in the panel certificates modulo 7. -/
def e7_360 : Entry := ⟨((-31,40,92),(100,20,25),(-8,95,-44)),3,2,6⟩
/-- Rotation entry 361 in the panel certificates modulo 7. -/
def e7_361 : Entry := ⟨((-35,-70,70),(-98,14,-35),(14,-77,-70)),3,4,0⟩
/-- Rotation entry 362 in the panel certificates modulo 7. -/
def e7_362 : Entry := ⟨((90,-30,45),(18,99,30),(-51,-18,90)),0,1,8⟩
/-- Rotation entry 363 in the panel certificates modulo 7. -/
def e7_363 : Entry := ⟨((18,-30,99),(-90,45,30),(51,90,18)),0,2,6⟩
/-- Rotation entry 364 in the panel certificates modulo 7. -/
def e7_364 : Entry := ⟨((35,-70,70),(98,14,-35),(-14,-77,-70)),2,1,0⟩
/-- Rotation entry 365 in the panel certificates modulo 7. -/
def e7_365 : Entry := ⟨((-18,-30,99),(90,45,30),(-51,90,18)),0,3,7⟩
/-- Rotation entry 366 in the panel certificates modulo 7. -/
def e7_366 : Entry := ⟨((-90,-30,45),(-18,99,30),(51,-18,90)),0,4,5⟩
/-- Rotation entry 367 in the panel certificates modulo 7. -/
def e7_367 : Entry := ⟨((-35,70,70),(-14,70,-77),(98,35,14)),1,2,0⟩
/-- Rotation entry 368 in the panel certificates modulo 7. -/
def e7_368 : Entry := ⟨((-55,-40,80),(-40,95,20),(80,20,65)),1,0,1⟩
/-- Rotation entry 369 in the panel certificates modulo 7. -/
def e7_369 : Entry := ⟨((95,20,40),(20,65,-80),(-40,80,55)),2,0,5⟩
/-- Rotation entry 370 in the panel certificates modulo 7. -/
def e7_370 : Entry := ⟨((95,-20,40),(40,80,-55),(-20,65,80)),4,0,1⟩
/-- Rotation entry 371 in the panel certificates modulo 7. -/
def e7_371 : Entry := ⟨((-80,20,65),(-55,40,-80),(40,95,20)),4,0,4⟩
/-- Rotation entry 372 in the panel certificates modulo 7. -/
def e7_372 : Entry := ⟨((-45,90,30),(-78,-54,45),(54,-3,90)),0,1,4⟩
/-- Rotation entry 373 in the panel certificates modulo 7. -/
def e7_373 : Entry := ⟨((45,90,30),(78,-54,45),(-54,-3,90)),0,4,1⟩
/-- Rotation entry 374 in the panel certificates modulo 7. -/
def e7_374 : Entry := ⟨((-30,45,90),(-90,-54,-3),(45,-78,54)),0,6,8⟩
/-- Rotation entry 375 in the panel certificates modulo 7. -/
def e7_375 : Entry := ⟨((31,92,40),(-100,25,20),(8,-44,95)),3,4,4⟩
/-- Rotation entry 376 in the panel certificates modulo 7. -/
def e7_376 : Entry := ⟨((35,70,70),(14,70,-77),(-98,35,14)),4,3,0⟩
/-- Rotation entry 377 in the panel certificates modulo 7. -/
def e7_377 : Entry := ⟨((80,20,65),(55,40,-80),(-40,95,20)),1,0,1⟩
/-- Rotation entry 378 in the panel certificates modulo 7. -/
def e7_378 : Entry := ⟨((-95,-20,40),(-40,80,-55),(20,65,80)),1,0,4⟩
/-- Rotation entry 379 in the panel certificates modulo 7. -/
def e7_379 : Entry := ⟨((20,-40,95),(65,80,20),(-80,55,40)),1,0,5⟩
/-- Rotation entry 380 in the panel certificates modulo 7. -/
def e7_380 : Entry := ⟨((-95,20,40),(-20,65,-80),(40,80,55)),3,0,8⟩
/-- Rotation entry 381 in the panel certificates modulo 7. -/
def e7_381 : Entry := ⟨((55,-40,80),(40,95,20),(-80,20,65)),4,0,4⟩
/-- Rotation entry 382 in the panel certificates modulo 7. -/
def e7_382 : Entry := ⟨((-51,18,90),(-18,99,-30),(-90,-30,-45)),0,4,4⟩
/-- Rotation entry 383 in the panel certificates modulo 7. -/
def e7_383 : Entry := ⟨((30,45,90),(90,-54,-3),(-45,-78,54)),0,6,5⟩
/-- Rotation entry 384 in the panel certificates modulo 7. -/
def e7_384 : Entry := ⟨((-31,92,40),(100,25,20),(-8,-44,95)),2,1,1⟩
/-- Rotation entry 385 in the panel certificates modulo 7. -/
def e7_385 : Entry := ⟨((-35,70,-70),(-98,-35,14),(14,-70,-77)),2,3,0⟩
/-- Rotation entry 386 in the panel certificates modulo 7. -/
def e7_386 : Entry := ⟨((18,99,-30),(-90,30,45),(51,18,90)),0,1,1⟩
/-- Rotation entry 387 in the panel certificates modulo 7. -/
def e7_387 : Entry := ⟨((90,45,-30),(18,30,99),(-51,90,-18)),0,2,3⟩
/-- Rotation entry 388 in the panel certificates modulo 7. -/
def e7_388 : Entry := ⟨((35,70,-70),(98,-35,14),(-14,-70,-77)),3,2,0⟩
/-- Rotation entry 389 in the panel certificates modulo 7. -/
def e7_389 : Entry := ⟨((-90,45,-30),(-18,30,99),(51,90,-18)),0,3,2⟩
/-- Rotation entry 390 in the panel certificates modulo 7. -/
def e7_390 : Entry := ⟨((-18,99,-30),(90,30,45),(-51,18,90)),0,4,4⟩
/-- Rotation entry 391 in the panel certificates modulo 7. -/
def e7_391 : Entry := ⟨((105,0,0),(0,0,-105),(0,-105,0)),0,0,0⟩
/-- Rotation entry 392 in the panel certificates modulo 7. -/
def e7_392 : Entry := ⟨((70,70,-35),(-35,70,70),(70,-35,70)),1,0,0⟩
/-- Rotation entry 393 in the panel certificates modulo 7. -/
def e7_393 : Entry := ⟨((84,-63,0),(0,0,105),(-63,-84,0)),0,1,0⟩
/-- Rotation entry 394 in the panel certificates modulo 7. -/
def e7_394 : Entry := ⟨((63,0,84),(0,105,0),(84,0,-63)),0,2,0⟩
/-- Rotation entry 395 in the panel certificates modulo 7. -/
def e7_395 : Entry := ⟨((84,0,63),(-63,0,84),(0,-105,0)),0,3,0⟩
/-- Rotation entry 396 in the panel certificates modulo 7. -/
def e7_396 : Entry := ⟨((63,-84,0),(-84,-63,0),(0,0,105)),0,4,0⟩
/-- Rotation entry 397 in the panel certificates modulo 7. -/
def e7_397 : Entry := ⟨((0,-63,-84),(0,84,-63),(105,0,0)),0,5,0⟩
/-- Rotation entry 398 in the panel certificates modulo 7. -/
def e7_398 : Entry := ⟨((90,-45,30),(30,90,45),(45,30,-90)),0,0,2⟩
/-- Rotation entry 399 in the panel certificates modulo 7. -/
def e7_399 : Entry := ⟨((45,-30,90),(-30,90,45),(90,45,-30)),0,0,3⟩
/-- Rotation entry 400 in the panel certificates modulo 7. -/
def e7_400 : Entry := ⟨((30,45,-90),(-45,90,30),(90,30,45)),0,0,4⟩
/-- Rotation entry 401 in the panel certificates modulo 7. -/
def e7_401 : Entry := ⟨((90,45,30),(-45,30,90),(30,-90,45)),0,0,7⟩
/-- Rotation entry 402 in the panel certificates modulo 7. -/
def e7_402 : Entry := ⟨((30,-45,-90),(45,90,-30),(90,-30,45)),0,0,8⟩
/-- Rotation entry 403 in the panel certificates modulo 7. -/
def e7_403 : Entry := ⟨((70,-70,35),(-35,14,98),(70,77,14)),4,6,0⟩
/-- Rotation entry 404 in the panel certificates modulo 7. -/
def e7_404 : Entry := ⟨((25,-20,-100),(-100,-25,-20),(20,-100,25)),2,0,1⟩
/-- Rotation entry 405 in the panel certificates modulo 7. -/
def e7_405 : Entry := ⟨((95,20,40),(20,65,-80),(40,-80,-55)),2,0,5⟩
/-- Rotation entry 406 in the panel certificates modulo 7. -/
def e7_406 : Entry := ⟨((55,-40,-80),(-80,20,-65),(40,95,-20)),3,0,5⟩
/-- Rotation entry 407 in the panel certificates modulo 7. -/
def e7_407 : Entry := ⟨((90,-3,54),(-45,54,78),(30,90,-45)),0,6,6⟩
/-- Rotation entry 408 in the panel certificates modulo 7. -/
def e7_408 : Entry := ⟨((0,-105,0),(-105,0,0),(0,0,-105)),0,0,0⟩
/-- Rotation entry 409 in the panel certificates modulo 7. -/
def e7_409 : Entry := ⟨((0,63,-84),(-105,0,0),(0,-84,-63)),0,6,0⟩
/-- Rotation entry 410 in the panel certificates modulo 7. -/
def e7_410 : Entry := ⟨((105,0,0),(0,-84,-63),(0,63,-84)),0,6,0⟩
/-- Rotation entry 411 in the panel certificates modulo 7. -/
def e7_411 : Entry := ⟨((-30,45,-90),(-45,-90,-30),(90,-30,-45)),0,0,1⟩
/-- Rotation entry 412 in the panel certificates modulo 7. -/
def e7_412 : Entry := ⟨((45,30,-90),(-30,-90,-45),(-90,45,-30)),0,0,2⟩
/-- Rotation entry 413 in the panel certificates modulo 7. -/
def e7_413 : Entry := ⟨((90,-45,-30),(45,30,90),(-30,-90,45)),0,0,6⟩
/-- Rotation entry 414 in the panel certificates modulo 7. -/
def e7_414 : Entry := ⟨((14,-70,-77),(-98,-35,14),(35,-70,70)),2,3,0⟩
/-- Rotation entry 415 in the panel certificates modulo 7. -/
def e7_415 : Entry := ⟨((77,70,14),(14,-35,98),(-70,70,35)),3,3,0⟩
/-- Rotation entry 416 in the panel certificates modulo 7. -/
def e7_416 : Entry := ⟨((80,55,40),(20,40,-95),(65,-80,-20)),4,0,8⟩
/-- Rotation entry 417 in the panel certificates modulo 7. -/
def e7_417 : Entry := ⟨((54,-45,78),(3,-90,-54),(90,30,-45)),0,3,5⟩
/-- Rotation entry 418 in the panel certificates modulo 7. -/
def e7_418 : Entry := ⟨((70,-35,-70),(70,70,35),(35,-70,70)),2,0,0⟩
/-- Rotation entry 419 in the panel certificates modulo 7. -/
def e7_419 : Entry := ⟨((-84,0,-63),(0,-105,0),(63,0,-84)),0,3,0⟩
/-- Rotation entry 420 in the panel certificates modulo 7. -/
def e7_420 : Entry := ⟨((0,0,-105),(-63,84,0),(84,63,0)),0,4,0⟩
/-- Rotation entry 421 in the panel certificates modulo 7. -/
def e7_421 : Entry := ⟨((95,-40,-20),(-40,-55,-80),(-20,-80,65)),2,0,3⟩
/-- Rotation entry 422 in the panel certificates modulo 7. -/
def e7_422 : Entry := ⟨((90,30,-45),(54,-45,78),(-3,90,54)),0,3,5⟩
/-- Rotation entry 423 in the panel certificates modulo 7. -/
def e7_423 : Entry := ⟨((-18,90,-51),(-30,45,90),(99,30,18)),0,3,8⟩
/-- Rotation entry 424 in the panel certificates modulo 7. -/
def e7_424 : Entry := ⟨((84,-63,0),(0,0,105),(63,84,0)),0,1,0⟩
/-- Rotation entry 425 in the panel certificates modulo 7. -/
def e7_425 : Entry := ⟨((0,105,0),(-84,0,63),(63,0,84)),0,2,0⟩
/-- Rotation entry 426 in the panel certificates modulo 7. -/
def e7_426 : Entry := ⟨((90,-45,-30),(-30,-90,45),(45,30,90)),0,0,6⟩
/-- Rotation entry 427 in the panel certificates modulo 7. -/
def e7_427 : Entry := ⟨((70,70,35),(-70,77,-14),(35,14,-98)),2,5,0⟩
/-- Rotation entry 428 in the panel certificates modulo 7. -/
def e7_428 : Entry := ⟨((70,77,-14),(-70,70,35),(-35,14,-98)),3,5,0⟩
/-- Rotation entry 429 in the panel certificates modulo 7. -/
def e7_429 : Entry := ⟨((70,35,-70),(-70,-14,-77),(-35,98,14)),4,5,0⟩
/-- Rotation entry 430 in the panel certificates modulo 7. -/
def e7_430 : Entry := ⟨((95,-40,-20),(-20,-80,65),(-40,-55,-80)),2,0,3⟩
/-- Rotation entry 431 in the panel certificates modulo 7. -/
def e7_431 : Entry := ⟨((80,40,55),(-65,20,80),(-20,95,-40)),4,0,3⟩
/-- Rotation entry 432 in the panel certificates modulo 7. -/
def e7_432 : Entry := ⟨((35,98,-14),(-70,35,70),(70,-14,77)),2,6,0⟩
/-- Rotation entry 433 in the panel certificates modulo 7. -/
def e7_433 : Entry := ⟨((45,90,30),(-30,-18,99),(90,-51,18)),0,6,1⟩
/-- Rotation entry 434 in the panel certificates modulo 7. -/
def e7_434 : Entry := ⟨((-105,0,0),(0,-105,0),(0,0,105)),0,0,0⟩
/-- Rotation entry 435 in the panel certificates modulo 7. -/
def e7_435 : Entry := ⟨((35,-70,-70),(70,70,-35),(-70,35,-70)),1,0,0⟩
/-- Rotation entry 436 in the panel certificates modulo 7. -/
def e7_436 : Entry := ⟨((-70,35,70),(35,-70,70),(-70,-70,-35)),2,0,0⟩
/-- Rotation entry 437 in the panel certificates modulo 7. -/
def e7_437 : Entry := ⟨((-70,70,-35),(-70,-35,70),(-35,-70,-70)),4,0,0⟩
/-- Rotation entry 438 in the panel certificates modulo 7. -/
def e7_438 : Entry := ⟨((-84,0,63),(0,105,0),(-63,0,-84)),0,2,0⟩
/-- Rotation entry 439 in the panel certificates modulo 7. -/
def e7_439 : Entry := ⟨((-63,84,0),(0,0,-105),(-84,-63,0)),0,4,0⟩
/-- Rotation entry 440 in the panel certificates modulo 7. -/
def e7_440 : Entry := ⟨((-105,0,0),(0,63,-84),(0,84,63)),0,6,0⟩
/-- Rotation entry 441 in the panel certificates modulo 7. -/
def e7_441 : Entry := ⟨((-45,-90,-30),(-30,45,-90),(-90,30,45)),0,0,1⟩
/-- Rotation entry 442 in the panel certificates modulo 7. -/
def e7_442 : Entry := ⟨((-30,-90,-45),(45,30,-90),(90,-45,30)),0,0,2⟩
/-- Rotation entry 443 in the panel certificates modulo 7. -/
def e7_443 : Entry := ⟨((30,-90,-45),(45,-30,90),(-90,-45,30)),0,0,3⟩
/-- Rotation entry 444 in the panel certificates modulo 7. -/
def e7_444 : Entry := ⟨((-45,90,30),(30,45,-90),(-90,-30,-45)),0,0,4⟩
/-- Rotation entry 445 in the panel certificates modulo 7. -/
def e7_445 : Entry := ⟨((-90,-30,45),(45,-90,30),(-30,-45,-90)),0,0,5⟩
/-- Rotation entry 446 in the panel certificates modulo 7. -/
def e7_446 : Entry := ⟨((-30,-90,45),(90,-45,-30),(-45,-30,-90)),0,0,6⟩
/-- Rotation entry 447 in the panel certificates modulo 7. -/
def e7_447 : Entry := ⟨((-30,90,-45),(-45,30,90),(-90,-45,-30)),0,0,7⟩
/-- Rotation entry 448 in the panel certificates modulo 7. -/
def e7_448 : Entry := ⟨((-63,0,84),(84,0,63),(0,105,0)),0,3,0⟩
/-- Rotation entry 449 in the panel certificates modulo 7. -/
def e7_449 : Entry := ⟨((0,0,-105),(105,0,0),(0,105,0)),0,0,0⟩
/-- Rotation entry 450 in the panel certificates modulo 7. -/
def e7_450 : Entry := ⟨((-70,-35,70),(-70,70,-35),(35,70,70)),4,0,0⟩
/-- Rotation entry 451 in the panel certificates modulo 7. -/
def e7_451 : Entry := ⟨((0,0,105),(84,-63,0),(-63,-84,0)),0,1,0⟩
/-- Rotation entry 452 in the panel certificates modulo 7. -/
def e7_452 : Entry := ⟨((14,-98,35),(70,35,70),(-77,14,70)),3,1,0⟩
/-- Rotation entry 453 in the panel certificates modulo 7. -/
def e7_453 : Entry := ⟨((-14,35,-98),(70,-70,-35),(-77,-70,-14)),3,3,0⟩
/-- Rotation entry 454 in the panel certificates modulo 7. -/
def e7_454 : Entry := ⟨((-20,-100,25),(25,20,100),(100,-25,-20)),3,0,4⟩
/-- Rotation entry 455 in the panel certificates modulo 7. -/
def e7_455 : Entry := ⟨((-35,-98,-14),(70,-35,70),(70,-14,-77)),1,5,0⟩
/-- Rotation entry 456 in the panel certificates modulo 7. -/
def e7_456 : Entry := ⟨((-25,76,68),(20,-65,80),(-100,-32,-1)),3,5,8⟩
/-- Rotation entry 457 in the panel certificates modulo 7. -/
def e7_457 : Entry := ⟨((35,-14,98),(-70,70,35),(-70,-77,14)),3,5,0⟩
/-- Rotation entry 458 in the panel certificates modulo 7. -/
def e7_458 : Entry := ⟨((70,-70,-35),(35,70,-70),(-70,-35,-70)),3,0,0⟩
/-- Rotation entry 459 in the panel certificates modulo 7. -/
def e7_459 : Entry := ⟨((-90,30,45),(-30,45,-90),(-45,-90,-30)),0,0,1⟩
/-- Rotation entry 460 in the panel certificates modulo 7. -/
def e7_460 : Entry := ⟨((-14,-77,70),(98,14,35),(-35,70,70)),1,1,0⟩
/-- Rotation entry 461 in the panel certificates modulo 7. -/
def e7_461 : Entry := ⟨((-77,70,-14),(-14,-35,-98),(-70,-70,35)),1,3,0⟩
/-- Rotation entry 462 in the panel certificates modulo 7. -/
def e7_462 : Entry := ⟨((14,-98,35),(70,35,70),(77,-14,-70)),3,1,0⟩
/-- Rotation entry 463 in the panel certificates modulo 7. -/
def e7_463 : Entry := ⟨((-77,14,-70),(70,35,-70),(-14,98,35)),4,1,0⟩
/-- Rotation entry 464 in the panel certificates modulo 7. -/
def e7_464 : Entry := ⟨((-14,-70,77),(35,70,70),(-98,35,14)),4,3,0⟩
/-- Rotation entry 465 in the panel certificates modulo 7. -/
def e7_465 : Entry := ⟨((-30,90,45),(45,-30,90),(-90,-45,30)),0,0,3⟩
/-- Rotation entry 466 in the panel certificates modulo 7. -/
def e7_466 : Entry := ⟨((-90,-30,45),(30,45,90),(-45,90,-30)),0,0,5⟩
/-- Rotation entry 467 in the panel certificates modulo 7. -/
def e7_467 : Entry := ⟨((-45,30,90),(90,45,30),(-30,90,-45)),0,0,7⟩
/-- Rotation entry 468 in the panel certificates modulo 7. -/
def e7_468 : Entry := ⟨((-35,70,70),(70,70,-35),(-70,35,-70)),1,0,0⟩
/-- Rotation entry 469 in the panel certificates modulo 7. -/
def e7_469 : Entry := ⟨((-70,-35,-70),(-35,-70,70),(-70,70,35)),3,0,0⟩
/-- Rotation entry 470 in the panel certificates modulo 7. -/
def e7_470 : Entry := ⟨((-70,-35,70),(-35,-70,-70),(70,-70,35)),4,0,0⟩
/-- Rotation entry 471 in the panel certificates modulo 7. -/
def e7_471 : Entry := ⟨((-70,70,35),(70,77,-14),(35,-14,98)),3,5,0⟩
/-- Rotation entry 472 in the panel certificates modulo 7. -/
def e7_472 : Entry := ⟨((-70,-14,-77),(70,35,-70),(35,-98,-14)),4,5,0⟩
/-- Rotation entry 473 in the panel certificates modulo 7. -/
def e7_473 : Entry := ⟨((-70,35,-70),(70,-14,-77),(-35,-98,-14)),1,5,0⟩
/-- Rotation entry 474 in the panel certificates modulo 7. -/
def e7_474 : Entry := ⟨((-84,-63,0),(63,-84,0),(0,0,-105)),0,4,0⟩
/-- Rotation entry 475 in the panel certificates modulo 7. -/
def e7_475 : Entry := ⟨((-25,-100,20),(100,-20,25),(-20,25,100)),1,0,3⟩
/-- Rotation entry 476 in the panel certificates modulo 7. -/
def e7_476 : Entry := ⟨((40,-80,55),(-20,-65,-80),(-95,-20,40)),1,0,4⟩
/-- Rotation entry 477 in the panel certificates modulo 7. -/
def e7_477 : Entry := ⟨((25,-20,100),(100,25,-20),(20,-100,-25)),1,0,8⟩
/-- Rotation entry 478 in the panel certificates modulo 7. -/
def e7_478 : Entry := ⟨((70,70,-35),(35,-70,-70),(70,-35,70)),1,0,0⟩
/-- Rotation entry 479 in the panel certificates modulo 7. -/
def e7_479 : Entry := ⟨((70,70,35),(70,-35,-70),(-35,70,-70)),2,0,0⟩
/-- Rotation entry 480 in the panel certificates modulo 7. -/
def e7_480 : Entry := ⟨((35,70,-70),(70,-70,-35),(70,35,70)),3,0,0⟩
/-- Rotation entry 481 in the panel certificates modulo 7. -/
def e7_481 : Entry := ⟨((0,0,105),(84,-63,0),(63,84,0)),0,1,0⟩
/-- Rotation entry 482 in the panel certificates modulo 7. -/
def e7_482 : Entry := ⟨((0,63,84),(0,84,-63),(105,0,0)),0,5,0⟩
/-- Rotation entry 483 in the panel certificates modulo 7. -/
def e7_483 : Entry := ⟨((45,-30,90),(30,-90,-45),(90,45,-30)),0,0,3⟩
/-- Rotation entry 484 in the panel certificates modulo 7. -/
def e7_484 : Entry := ⟨((-45,90,30),(30,45,-90),(90,30,45)),0,0,4⟩
/-- Rotation entry 485 in the panel certificates modulo 7. -/
def e7_485 : Entry := ⟨((30,45,90),(-90,-30,45),(45,-90,30)),0,0,5⟩
/-- Rotation entry 486 in the panel certificates modulo 7. -/
def e7_486 : Entry := ⟨((45,30,90),(90,-45,-30),(30,90,-45)),0,0,6⟩
/-- Rotation entry 487 in the panel certificates modulo 7. -/
def e7_487 : Entry := ⟨((-45,30,90),(-30,90,-45),(90,45,30)),0,0,7⟩
/-- Rotation entry 488 in the panel certificates modulo 7. -/
def e7_488 : Entry := ⟨((45,90,-30),(30,-45,-90),(-90,30,-45)),0,0,8⟩
/-- Rotation entry 489 in the panel certificates modulo 7. -/
def e7_489 : Entry := ⟨((35,70,70),(-14,-70,77),(98,-35,-14)),4,3,0⟩
/-- Rotation entry 490 in the panel certificates modulo 7. -/
def e7_490 : Entry := ⟨((-3,54,90),(-90,45,-30),(54,78,-45)),0,4,2⟩
/-- Rotation entry 491 in the panel certificates modulo 7. -/
def e7_491 : Entry := ⟨((0,84,-63),(0,-63,-84),(-105,0,0)),0,5,0⟩
/-- Rotation entry 492 in the panel certificates modulo 7. -/
def e7_492 : Entry := ⟨((-14,70,77),(35,-70,70),(98,35,-14)),2,3,0⟩
/-- Rotation entry 493 in the panel certificates modulo 7. -/
def e7_493 : Entry := ⟨((14,98,-35),(-77,-14,-70),(-70,35,70)),2,4,0⟩
/-- Rotation entry 494 in the panel certificates modulo 7. -/
def e7_494 : Entry := ⟨((-20,95,-40),(-80,-40,-55),(-65,20,80)),4,0,3⟩
/-- Rotation entry 495 in the panel certificates modulo 7. -/
def e7_495 : Entry := ⟨((54,3,-90),(78,-54,45),(45,90,30)),0,4,1⟩
/-- Rotation entry 496 in the panel certificates modulo 7. -/
def e7_496 : Entry := ⟨((-30,45,-90),(-90,30,45),(45,90,30)),0,0,1⟩
/-- Rotation entry 497 in the panel certificates modulo 7. -/
def e7_497 : Entry := ⟨((30,90,45),(90,-45,30),(-45,-30,90)),0,0,2⟩
/-- Rotation entry 498 in the panel certificates modulo 7. -/
def e7_498 : Entry := ⟨((-70,70,-35),(-14,35,98),(77,70,-14)),4,2,0⟩
/-- Rotation entry 499 in the panel certificates modulo 7. -/
def e7_499 : Entry := ⟨((-18,99,30),(51,-18,90),(-90,-30,45)),0,4,5⟩
/-- Rotation entry 500 in the panel certificates modulo 7. -/
def e7_500 : Entry := ⟨((18,51,90),(30,-90,45),(-99,-18,30)),0,4,7⟩
/-- Rotation entry 501 in the panel certificates modulo 7. -/
def e7_501 : Entry := ⟨((30,45,90),(-90,54,3),(45,78,-54)),0,6,5⟩
/-- Rotation entry 502 in the panel certificates modulo 7. -/
def e7_502 : Entry := ⟨((55,80,-40),(80,-23,64),(-40,64,73)),4,6,7⟩
/-- Rotation entry 503 in the panel certificates modulo 7. -/
def e7_503 : Entry := ⟨((30,-45,90),(-90,-54,3),(-45,78,54)),0,5,1⟩
/-- Rotation entry 504 in the panel certificates modulo 7. -/
def e7_504 : Entry := ⟨((45,90,30),(30,18,-99),(90,-51,18)),0,6,1⟩
/-- Rotation entry 505 in the panel certificates modulo 7. -/
def e7_505 : Entry := ⟨((0,105,0),(63,0,84),(-84,0,63)),0,2,0⟩
/-- Rotation entry 506 in the panel certificates modulo 7. -/
def e7_506 : Entry := ⟨((70,35,-70),(-77,14,-70),(14,-98,-35)),4,1,0⟩
/-- Rotation entry 507 in the panel certificates modulo 7. -/
def e7_507 : Entry := ⟨((-40,80,55),(-20,-65,80),(95,20,40)),2,0,5⟩
/-- Rotation entry 508 in the panel certificates modulo 7. -/
def e7_508 : Entry := ⟨((-40,95,20),(-80,-20,-65),(-55,-40,80)),1,0,1⟩
/-- Rotation entry 509 in the panel certificates modulo 7. -/
def e7_509 : Entry := ⟨((20,40,95),(80,55,-40),(65,-80,20)),3,0,1⟩
/-- Rotation entry 510 in the panel certificates modulo 7. -/
def e7_510 : Entry := ⟨((-18,90,51),(-99,-30,18),(-30,45,-90)),0,2,1⟩
/-- Rotation entry 511 in the panel certificates modulo 7. -/
def e7_511 : Entry := ⟨((-45,-90,30),(-90,30,-45),(-30,45,90)),0,0,8⟩
/-- Rotation entry 512 in the panel certificates modulo 7. -/
def e7_512 : Entry := ⟨((35,-70,70),(-14,70,77),(-98,-35,14)),2,3,0⟩
/-- Rotation entry 513 in the panel certificates modulo 7. -/
def e7_513 : Entry := ⟨((-20,-65,80),(-40,80,55),(-95,-20,-40)),2,0,5⟩
/-- Rotation entry 514 in the panel certificates modulo 7. -/
def e7_514 : Entry := ⟨((80,-65,-20),(-40,-20,-95),(-55,-80,40)),4,0,7⟩
/-- Rotation entry 515 in the panel certificates modulo 7. -/
def e7_515 : Entry := ⟨((54,-90,-3),(78,45,54),(-45,-30,90)),0,2,2⟩
/-- Rotation entry 516 in the panel certificates modulo 7. -/
def e7_516 : Entry := ⟨((-90,-30,-45),(54,-45,-78),(3,-90,54)),0,2,4⟩
/-- Rotation entry 517 in the panel certificates modulo 7. -/
def e7_517 : Entry := ⟨((-51,-90,18),(-18,30,99),(90,-45,30)),0,3,2⟩
/-- Rotation entry 518 in the panel certificates modulo 7. -/
def e7_518 : Entry := ⟨((-18,-90,-51),(-99,30,-18),(30,45,-90)),0,3,4⟩
/-- Rotation entry 519 in the panel certificates modulo 7. -/
def e7_519 : Entry := ⟨((-54,-78,45),(-90,45,-30),(3,-54,-90)),0,4,2⟩
/-- Rotation entry 520 in the panel certificates modulo 7. -/
def e7_520 : Entry := ⟨((-90,-30,-45),(-51,18,90),(18,-99,30)),0,4,4⟩
/-- Rotation entry 521 in the panel certificates modulo 7. -/
def e7_521 : Entry := ⟨((30,-99,-18),(-45,-30,90),(90,18,51)),0,6,2⟩
/-- Rotation entry 522 in the panel certificates modulo 7. -/
def e7_522 : Entry := ⟨((45,-90,-30),(-30,18,-99),(-90,-51,18)),0,6,4⟩
/-- Rotation entry 523 in the panel certificates modulo 7. -/
def e7_523 : Entry := ⟨((0,-84,-63),(105,0,0),(0,-63,84)),0,6,0⟩
/-- Rotation entry 524 in the panel certificates modulo 7. -/
def e7_524 : Entry := ⟨((-77,-14,-70),(14,98,-35),(70,-35,-70)),2,4,0⟩
/-- Rotation entry 525 in the panel certificates modulo 7. -/
def e7_525 : Entry := ⟨((-40,-20,-95),(80,-65,-20),(-55,-80,40)),4,0,7⟩
/-- Rotation entry 526 in the panel certificates modulo 7. -/
def e7_526 : Entry := ⟨((-20,-40,95),(-65,80,20),(-80,-55,-40)),4,0,8⟩
/-- Rotation entry 527 in the panel certificates modulo 7. -/
def e7_527 : Entry := ⟨((35,-70,-70),(98,35,14),(14,-70,77)),1,2,0⟩
/-- Rotation entry 528 in the panel certificates modulo 7. -/
def e7_528 : Entry := ⟨((70,-35,70),(-77,-14,70),(-14,-98,-35)),1,4,0⟩
/-- Rotation entry 529 in the panel certificates modulo 7. -/
def e7_529 : Entry := ⟨((70,-77,14),(-35,-14,98),(-70,-70,-35)),2,5,0⟩
/-- Rotation entry 530 in the panel certificates modulo 7. -/
def e7_530 : Entry := ⟨((-14,-70,-77),(-98,35,-14),(-35,-70,70)),3,2,0⟩
/-- Rotation entry 531 in the panel certificates modulo 7. -/
def e7_531 : Entry := ⟨((14,-35,98),(77,70,14),(70,-70,-35)),3,3,0⟩
/-- Rotation entry 532 in the panel certificates modulo 7. -/
def e7_532 : Entry := ⟨((20,-40,95),(-80,55,40),(-65,-80,-20)),1,0,5⟩
/-- Rotation entry 533 in the panel certificates modulo 7. -/
def e7_533 : Entry := ⟨((-30,-45,90),(18,90,51),(99,-30,18)),0,3,4⟩
/-- Rotation entry 534 in the panel certificates modulo 7. -/
def e7_534 : Entry := ⟨((30,-90,45),(18,51,90),(99,18,-30)),0,4,7⟩
/-- Rotation entry 535 in the panel certificates modulo 7. -/
def e7_535 : Entry := ⟨((-30,-45,90),(-90,54,-3),(-45,-78,-54)),0,5,4⟩
/-- Rotation entry 536 in the panel certificates modulo 7. -/
def e7_536 : Entry := ⟨((0,-105,0),(-84,0,-63),(-63,0,84)),0,3,0⟩
/-- Rotation entry 537 in the panel certificates modulo 7. -/
def e7_537 : Entry := ⟨((-98,14,-35),(35,70,-70),(14,-77,-70)),3,4,0⟩
/-- Rotation entry 538 in the panel certificates modulo 7. -/
def e7_538 : Entry := ⟨((-77,-14,70),(70,-35,70),(14,98,35)),1,4,0⟩
/-- Rotation entry 539 in the panel certificates modulo 7. -/
def e7_539 : Entry := ⟨((-95,40,-20),(20,80,65),(-40,-55,80)),1,0,7⟩
/-- Rotation entry 540 in the panel certificates modulo 7. -/
def e7_540 : Entry := ⟨((20,-25,100),(25,100,20),(-100,20,25)),2,0,7⟩
/-- Rotation entry 541 in the panel certificates modulo 7. -/
def e7_541 : Entry := ⟨((-80,-20,65),(-55,-40,-80),(-40,95,-20)),2,0,8⟩
/-- Rotation entry 542 in the panel certificates modulo 7. -/
def e7_542 : Entry := ⟨((-20,-100,25),(100,-25,-20),(25,20,100)),3,0,4⟩
/-- Rotation entry 543 in the panel certificates modulo 7. -/
def e7_543 : Entry := ⟨((65,-20,80),(-20,95,40),(-80,-40,55)),3,0,7⟩
/-- Rotation entry 544 in the panel certificates modulo 7. -/
def e7_544 : Entry := ⟨((35,-70,70),(-70,35,70),(70,70,35)),2,0,0⟩
/-- Rotation entry 545 in the panel certificates modulo 7. -/
def e7_545 : Entry := ⟨((45,-90,30),(-90,-30,45),(30,45,90)),0,0,5⟩
/-- Rotation entry 546 in the panel certificates modulo 7. -/
def e7_546 : Entry := ⟨((65,-80,20),(80,55,-40),(20,40,95)),3,0,1⟩
/-- Rotation entry 547 in the panel certificates modulo 7. -/
def e7_547 : Entry := ⟨((-40,55,80),(20,-80,65),(95,40,20)),3,0,2⟩
/-- Rotation entry 548 in the panel certificates modulo 7. -/
def e7_548 : Entry := ⟨((14,98,35),(-70,35,-70),(77,14,-70)),1,4,0⟩
/-- Rotation entry 549 in the panel certificates modulo 7. -/
def e7_549 : Entry := ⟨((-70,77,14),(-70,-70,35),(35,14,98)),1,6,0⟩
/-- Rotation entry 550 in the panel certificates modulo 7. -/
def e7_550 : Entry := ⟨((14,70,77),(-98,35,-14),(-35,-70,70)),3,2,0⟩
/-- Rotation entry 551 in the panel certificates modulo 7. -/
def e7_551 : Entry := ⟨((-35,-70,70),(-70,-35,-70),(70,-70,-35)),3,0,0⟩
/-- Rotation entry 552 in the panel certificates modulo 7. -/
def e7_552 : Entry := ⟨((-98,-14,35),(-35,70,-70),(14,77,70)),2,1,0⟩
/-- Rotation entry 553 in the panel certificates modulo 7. -/
def e7_553 : Entry := ⟨((70,-14,77),(70,-35,-70),(-35,-98,14)),2,6,0⟩
/-- Rotation entry 554 in the panel certificates modulo 7. -/
def e7_554 : Entry := ⟨((-3,-90,54),(90,-30,-45),(-54,-45,-78)),0,3,1⟩
/-- Rotation entry 555 in the panel certificates modulo 7. -/
def e7_555 : Entry := ⟨((40,-20,95),(80,65,-20),(55,-80,-40)),2,0,2⟩
/-- Rotation entry 556 in the panel certificates modulo 7. -/
def e7_556 : Entry := ⟨((51,18,90),(18,99,-30),(-90,30,45)),0,1,1⟩
/-- Rotation entry 557 in the panel certificates modulo 7. -/
def e7_557 : Entry := ⟨((-30,-18,99),(45,90,30),(-90,51,-18)),0,6,1⟩
/-- Rotation entry 558 in the panel certificates modulo 7. -/
def e7_558 : Entry := ⟨((55,-80,40),(80,65,20),(-40,20,95)),1,0,6⟩
/-- Rotation entry 559 in the panel certificates modulo 7. -/
def e7_559 : Entry := ⟨((80,-40,55),(-20,-95,-40),(-65,-20,80)),2,0,6⟩
/-- Rotation entry 560 in the panel certificates modulo 7. -/
def e7_560 : Entry := ⟨((-90,-54,3),(45,-78,-54),(30,-45,90)),0,5,1⟩
/-- Rotation entry 561 in the panel certificates modulo 7. -/
def e7_561 : Entry := ⟨((-70,-70,35),(-70,77,14),(-35,-14,-98)),1,6,0⟩
/-- Rotation entry 562 in the panel certificates modulo 7. -/
def e7_562 : Entry := ⟨((-90,3,54),(-45,54,-78),(-30,-90,-45)),0,5,2⟩
/-- Rotation entry 563 in the panel certificates modulo 7. -/
def e7_563 : Entry := ⟨((14,70,-77),(35,70,70),(-98,35,14)),4,3,0⟩
/-- Rotation entry 564 in the panel certificates modulo 7. -/
def e7_564 : Entry := ⟨((-77,14,-70),(-14,98,35),(70,35,-70)),4,1,0⟩
/-- Rotation entry 565 in the panel certificates modulo 7. -/
def e7_565 : Entry := ⟨((-80,65,-20),(55,80,40),(40,20,-95)),3,0,3⟩
/-- Rotation entry 566 in the panel certificates modulo 7. -/
def e7_566 : Entry := ⟨((-25,100,20),(-100,-20,-25),(20,25,-100)),3,0,6⟩
/-- Rotation entry 567 in the panel certificates modulo 7. -/
def e7_567 : Entry := ⟨((77,-70,-14),(-70,-70,-35),(14,35,-98)),2,2,0⟩
/-- Rotation entry 568 in the panel certificates modulo 7. -/
def e7_568 : Entry := ⟨((77,70,-14),(-14,35,98),(-70,70,-35)),4,2,0⟩
/-- Rotation entry 569 in the panel certificates modulo 7. -/
def e7_569 : Entry := ⟨((3,90,54),(90,-30,45),(54,45,-78)),0,2,8⟩
/-- Rotation entry 570 in the panel certificates modulo 7. -/
def e7_570 : Entry := ⟨((0,84,-63),(0,63,84),(-105,0,0)),0,5,0⟩
/-- Rotation entry 571 in the panel certificates modulo 7. -/
def e7_571 : Entry := ⟨((20,-95,-40),(65,-20,80),(80,40,-55)),3,0,7⟩
/-- Rotation entry 572 in the panel certificates modulo 7. -/
def e7_572 : Entry := ⟨((-44,-25,-92),(-8,-100,31),(-95,20,40)),3,2,8⟩
/-- Rotation entry 573 in the panel certificates modulo 7. -/
def e7_573 : Entry := ⟨((-90,30,-45),(-45,-90,30),(30,-45,-90)),0,0,8⟩
/-- Rotation entry 574 in the panel certificates modulo 7. -/
def e7_574 : Entry := ⟨((-35,70,-70),(-98,-14,35),(-14,-77,-70)),2,1,0⟩
/-- Rotation entry 575 in the panel certificates modulo 7. -/
def e7_575 : Entry := ⟨((-35,-70,-70),(-70,-35,70),(-70,70,-35)),4,0,0⟩
/-- Rotation entry 576 in the panel certificates modulo 7. -/
def e7_576 : Entry := ⟨((40,95,-20),(-80,20,-65),(55,-40,-80)),3,0,5⟩
/-- Rotation entry 577 in the panel certificates modulo 7. -/
def e7_577 : Entry := ⟨((14,98,-35),(77,14,70),(-70,35,70)),2,4,0⟩
/-- Rotation entry 578 in the panel certificates modulo 7. -/
def e7_578 : Entry := ⟨((-30,-90,-45),(99,-18,-30),(-18,51,-90)),0,1,2⟩
/-- Rotation entry 579 in the panel certificates modulo 7. -/
def e7_579 : Entry := ⟨((-90,-45,-30),(-3,-54,90),(54,-78,-45)),0,1,7⟩
/-- Rotation entry 580 in the panel certificates modulo 7. -/
def e7_580 : Entry := ⟨((-70,35,-70),(14,98,35),(-77,-14,70)),1,4,0⟩
/-- Rotation entry 581 in the panel certificates modulo 7. -/
def e7_581 : Entry := ⟨((-35,-70,70),(14,-77,-70),(-98,14,-35)),3,4,0⟩
/-- Rotation entry 582 in the panel certificates modulo 7. -/
def e7_582 : Entry := ⟨((-90,-45,-30),(-54,78,45),(3,54,-90)),0,1,7⟩
/-- Rotation entry 583 in the panel certificates modulo 7. -/
def e7_583 : Entry := ⟨((-64,23,80),(-40,80,-55),(-73,-64,-40)),1,1,4⟩
/-- Rotation entry 584 in the panel certificates modulo 7. -/
def e7_584 : Entry := ⟨((-65,-20,-80),(80,-40,-55),(-20,-95,40)),1,0,2⟩
/-- Rotation entry 585 in the panel certificates modulo 7. -/
def e7_585 : Entry := ⟨((-95,-40,-20),(40,-55,-80),(-20,80,-65)),3,0,2⟩
/-- Rotation entry 586 in the panel certificates modulo 7. -/
def e7_586 : Entry := ⟨((-90,30,-45),(-18,-99,-30),(-51,-18,90)),0,1,8⟩
/-- Rotation entry 587 in the panel certificates modulo 7. -/
def e7_587 : Entry := ⟨((-54,-90,3),(78,-45,54),(-45,30,90)),0,2,7⟩
/-- Rotation entry 588 in the panel certificates modulo 7. -/
def e7_588 : Entry := ⟨((-54,-45,78),(90,-30,45),(-3,-90,-54)),0,2,8⟩
/-- Rotation entry 589 in the panel certificates modulo 7. -/
def e7_589 : Entry := ⟨((78,54,-45),(45,-90,-30),(-54,3,-90)),0,1,4⟩
/-- Rotation entry 590 in the panel certificates modulo 7. -/
def e7_590 : Entry := ⟨((-30,18,-99),(45,-90,-30),(90,51,-18)),0,6,4⟩
/-- Rotation entry 591 in the panel certificates modulo 7. -/
def e7_591 : Entry := ⟨((20,100,25),(-80,-1,68),(-65,32,-76)),4,6,5⟩
/-- Rotation entry 592 in the panel certificates modulo 7. -/
def e7_592 : Entry := ⟨((-40,-55,80),(64,-80,-23),(73,40,64)),1,2,7⟩
/-- Rotation entry 593 in the panel certificates modulo 7. -/
def e7_593 : Entry := ⟨((16,-55,88),(-55,-80,-40),(-88,40,41)),3,2,3⟩
/-- Rotation entry 594 in the panel certificates modulo 7. -/
def e7_594 : Entry := ⟨((-14,-77,-70),(-35,70,-70),(98,14,-35)),2,1,0⟩
/-- Rotation entry 595 in the panel certificates modulo 7. -/
def e7_595 : Entry := ⟨((-100,-25,-20),(-20,100,-25),(25,-20,-100)),2,0,1⟩
/-- Rotation entry 596 in the panel certificates modulo 7. -/
def e7_596 : Entry := ⟨((-99,-30,18),(-18,90,51),(30,-45,90)),0,2,1⟩
/-- Rotation entry 597 in the panel certificates modulo 7. -/
def e7_597 : Entry := ⟨((45,-30,-90),(-78,45,-54),(-54,-90,3)),0,2,7⟩
/-- Rotation entry 598 in the panel certificates modulo 7. -/
def e7_598 : Entry := ⟨((-70,-70,-35),(77,-70,-14),(-14,-35,98)),2,2,0⟩
/-- Rotation entry 599 in the panel certificates modulo 7. -/
def e7_599 : Entry := ⟨((-20,-80,65),(95,-40,-20),(40,55,80)),2,0,3⟩
/-- Rotation entry 600 in the panel certificates modulo 7. -/
def e7_600 : Entry := ⟨((-100,20,25),(25,100,20),(20,-25,100)),2,0,7⟩
/-- Rotation entry 601 in the panel certificates modulo 7. -/
def e7_601 : Entry := ⟨((-45,-90,30),(78,-54,-45),(54,3,90)),0,4,8⟩
/-- Rotation entry 602 in the panel certificates modulo 7. -/
def e7_602 : Entry := ⟨((70,-35,70),(-35,-98,-14),(-70,14,77)),1,5,0⟩
/-- Rotation entry 603 in the panel certificates modulo 7. -/
def e7_603 : Entry := ⟨((-30,45,90),(-18,90,-51),(-99,-30,-18)),0,3,8⟩
/-- Rotation entry 604 in the panel certificates modulo 7. -/
def e7_604 : Entry := ⟨((20,-40,95),(-65,-80,-20),(-80,55,40)),1,0,5⟩
/-- Rotation entry 605 in the panel certificates modulo 7. -/
def e7_605 : Entry := ⟨((90,-45,30),(51,90,-18),(-18,30,99)),0,3,2⟩
/-- Rotation entry 606 in the panel certificates modulo 7. -/
def e7_606 : Entry := ⟨((-35,70,70),(98,35,14),(14,-70,77)),1,2,0⟩
/-- Rotation entry 607 in the panel certificates modulo 7. -/
def e7_607 : Entry := ⟨((-70,35,70),(35,98,-14),(-70,14,-77)),2,6,0⟩
/-- Rotation entry 608 in the panel certificates modulo 7. -/
def e7_608 : Entry := ⟨((-99,30,18),(-30,-45,-90),(-18,-90,51)),0,2,5⟩
/-- Rotation entry 609 in the panel certificates modulo 7. -/
def e7_609 : Entry := ⟨((51,-18,90),(90,30,-45),(-18,99,30)),0,4,5⟩
/-- Rotation entry 610 in the panel certificates modulo 7. -/
def e7_610 : Entry := ⟨((-45,-90,-30),(54,3,-90),(78,-54,45)),0,4,1⟩
/-- Rotation entry 611 in the panel certificates modulo 7. -/
def e7_611 : Entry := ⟨((30,45,-90),(-45,90,30),(-90,-30,-45)),0,0,4⟩
/-- Rotation entry 612 in the panel certificates modulo 7. -/
def e7_612 : Entry := ⟨((105,0,0),(0,-105,0),(0,0,-105)),0,0,0⟩
/-- Rotation entry 613 in the panel certificates modulo 7. -/
def e7_613 : Entry := ⟨((70,-35,70),(35,-70,-70),(70,70,-35)),1,0,0⟩
/-- Rotation entry 614 in the panel certificates modulo 7. -/
def e7_614 : Entry := ⟨((35,70,-70),(-70,70,35),(70,35,70)),3,0,0⟩
/-- Rotation entry 615 in the panel certificates modulo 7. -/
def e7_615 : Entry := ⟨((63,84,0),(0,0,105),(84,-63,0)),0,1,0⟩
/-- Rotation entry 616 in the panel certificates modulo 7. -/
def e7_616 : Entry := ⟨((63,0,-84),(-84,0,-63),(0,105,0)),0,3,0⟩
/-- Rotation entry 617 in the panel certificates modulo 7. -/
def e7_617 : Entry := ⟨((90,-30,-45),(-30,45,-90),(45,90,30)),0,0,1⟩
/-- Rotation entry 618 in the panel certificates modulo 7. -/
def e7_618 : Entry := ⟨((45,30,-90),(-90,45,-30),(30,90,45)),0,0,2⟩
/-- Rotation entry 619 in the panel certificates modulo 7. -/
def e7_619 : Entry := ⟨((45,90,-30),(-30,45,90),(90,-30,45)),0,0,8⟩
/-- Rotation entry 620 in the panel certificates modulo 7. -/
def e7_620 : Entry := ⟨((35,-98,-14),(-70,-14,-77),(-70,-35,70)),4,5,0⟩
/-- Rotation entry 621 in the panel certificates modulo 7. -/
def e7_621 : Entry := ⟨((35,-14,-98),(-70,-77,-14),(-70,70,-35)),4,6,0⟩
/-- Rotation entry 622 in the panel certificates modulo 7. -/
def e7_622 : Entry := ⟨((70,-14,77),(-70,35,70),(-35,-98,14)),2,6,0⟩
/-- Rotation entry 623 in the panel certificates modulo 7. -/
def e7_623 : Entry := ⟨((70,35,70),(-70,-14,77),(35,-98,14)),3,6,0⟩
/-- Rotation entry 624 in the panel certificates modulo 7. -/
def e7_624 : Entry := ⟨((-20,-65,-80),(40,-80,55),(95,20,-40)),1,0,4⟩
/-- Rotation entry 625 in the panel certificates modulo 7. -/
def e7_625 : Entry := ⟨((70,-35,-70),(35,-70,70),(-70,-70,-35)),2,0,0⟩
/-- Rotation entry 626 in the panel certificates modulo 7. -/
def e7_626 : Entry := ⟨((90,30,-45),(30,45,90),(45,-90,30)),0,0,5⟩
/-- Rotation entry 627 in the panel certificates modulo 7. -/
def e7_627 : Entry := ⟨((-30,-90,45),(-45,-30,-90),(90,-45,-30)),0,0,6⟩
/-- Rotation entry 628 in the panel certificates modulo 7. -/
def e7_628 : Entry := ⟨((30,-90,45),(-45,30,90),(-90,-45,-30)),0,0,7⟩
/-- Rotation entry 629 in the panel certificates modulo 7. -/
def e7_629 : Entry := ⟨((0,-84,63),(-105,0,0),(0,-63,-84)),0,5,0⟩
/-- Rotation entry 630 in the panel certificates modulo 7. -/
def e7_630 : Entry := ⟨((-70,70,35),(35,70,-70),(-70,-35,-70)),3,0,0⟩
/-- Rotation entry 631 in the panel certificates modulo 7. -/
def e7_631 : Entry := ⟨((0,0,105),(63,84,0),(-84,63,0)),0,1,0⟩
/-- Rotation entry 632 in the panel certificates modulo 7. -/
def e7_632 : Entry := ⟨((-105,0,0),(0,-84,63),(0,63,84)),0,5,0⟩
/-- Rotation entry 633 in the panel certificates modulo 7. -/
def e7_633 : Entry := ⟨((-90,45,-30),(45,30,-90),(-30,-90,-45)),0,0,2⟩
/-- Rotation entry 634 in the panel certificates modulo 7. -/
def e7_634 : Entry := ⟨((30,45,90),(90,30,-45),(-45,90,-30)),0,0,5⟩
/-- Rotation entry 635 in the panel certificates modulo 7. -/
def e7_635 : Entry := ⟨((-45,30,90),(30,-90,45),(90,45,30)),0,0,7⟩
/-- Rotation entry 636 in the panel certificates modulo 7. -/
def e7_636 : Entry := ⟨((-30,45,90),(45,90,-30),(-90,30,-45)),0,0,8⟩
/-- Rotation entry 637 in the panel certificates modulo 7. -/
def e7_637 : Entry := ⟨((-70,-70,35),(14,35,98),(-77,70,-14)),1,3,0⟩
/-- Rotation entry 638 in the panel certificates modulo 7. -/
def e7_638 : Entry := ⟨((-95,20,-40),(20,-65,-80),(40,80,-55)),4,0,1⟩
/-- Rotation entry 639 in the panel certificates modulo 7. -/
def e7_639 : Entry := ⟨((-84,0,-63),(63,0,-84),(0,-105,0)),0,3,0⟩
/-- Rotation entry 640 in the panel certificates modulo 7. -/
def e7_640 : Entry := ⟨((-45,30,-90),(-90,-45,30),(-30,90,45)),0,0,3⟩
/-- Rotation entry 641 in the panel certificates modulo 7. -/
def e7_641 : Entry := ⟨((-45,-30,-90),(-30,-90,45),(-90,45,30)),0,0,6⟩
/-- Rotation entry 642 in the panel certificates modulo 7. -/
def e7_642 : Entry := ⟨((-90,-45,30),(-45,30,-90),(30,-90,-45)),0,0,3⟩
/-- Rotation entry 643 in the panel certificates modulo 7. -/
def e7_643 : Entry := ⟨((-70,35,-70),(-14,-98,-35),(-77,-14,70)),1,4,0⟩
/-- Rotation entry 644 in the panel certificates modulo 7. -/
def e7_644 : Entry := ⟨((-98,14,-35),(14,-77,-70),(-35,-70,70)),3,4,0⟩
/-- Rotation entry 645 in the panel certificates modulo 7. -/
def e7_645 : Entry := ⟨((-70,-70,35),(-14,-35,-98),(-77,70,-14)),1,3,0⟩
/-- Rotation entry 646 in the panel certificates modulo 7. -/
def e7_646 : Entry := ⟨((-98,-35,14),(14,-70,-77),(-35,70,-70)),2,3,0⟩
/-- Rotation entry 647 in the panel certificates modulo 7. -/
def e7_647 : Entry := ⟨((-30,-45,90),(-45,90,30),(-90,-30,-45)),0,0,4⟩
/-- Rotation entry 648 in the panel certificates modulo 7. -/
def e7_648 : Entry := ⟨((-77,-70,14),(70,-70,35),(-14,35,98)),4,2,0⟩
/-- Rotation entry 649 in the panel certificates modulo 7. -/
def e7_649 : Entry := ⟨((-100,20,-25),(20,-25,-100),(25,100,-20)),1,0,3⟩
/-- Rotation entry 650 in the panel certificates modulo 7. -/
def e7_650 : Entry := ⟨((0,-105,0),(105,0,0),(0,0,105)),0,0,0⟩
/-- Rotation entry 651 in the panel certificates modulo 7. -/
def e7_651 : Entry := ⟨((0,0,-105),(-84,-63,0),(-63,84,0)),0,4,0⟩
/-- Rotation entry 652 in the panel certificates modulo 7. -/
def e7_652 : Entry := ⟨((-30,45,-90),(90,-30,-45),(-45,-90,-30)),0,0,1⟩
/-- Rotation entry 653 in the panel certificates modulo 7. -/
def e7_653 : Entry := ⟨((-45,90,30),(-30,-45,90),(90,30,45)),0,0,4⟩
/-- Rotation entry 654 in the panel certificates modulo 7. -/
def e7_654 : Entry := ⟨((-70,70,-35),(-70,-35,70),(35,70,70)),4,0,0⟩
/-- Rotation entry 655 in the panel certificates modulo 7. -/
def e7_655 : Entry := ⟨((0,105,0),(84,0,-63),(-63,0,-84)),0,2,0⟩
/-- Rotation entry 656 in the panel certificates modulo 7. -/
def e7_656 : Entry := ⟨((0,84,63),(0,-63,84),(105,0,0)),0,6,0⟩
/-- Rotation entry 657 in the panel certificates modulo 7. -/
def e7_657 : Entry := ⟨((18,99,-30),(-90,30,45),(-51,-18,-90)),0,1,1⟩
/-- Rotation entry 658 in the panel certificates modulo 7. -/
def e7_658 : Entry := ⟨((-18,51,90),(-99,18,-30),(-30,-90,45)),0,1,6⟩
/-- Rotation entry 659 in the panel certificates modulo 7. -/
def e7_659 : Entry := ⟨((99,30,18),(18,-90,51),(30,-45,-90)),0,3,8⟩
/-- Rotation entry 660 in the panel certificates modulo 7. -/
def e7_660 : Entry := ⟨((45,90,-30),(-54,-3,-90),(78,-54,-45)),0,4,8⟩
/-- Rotation entry 661 in the panel certificates modulo 7. -/
def e7_661 : Entry := ⟨((45,30,90),(30,-99,18),(90,18,-51)),0,5,6⟩
/-- Rotation entry 662 in the panel certificates modulo 7. -/
def e7_662 : Entry := ⟨((68,80,1),(-76,65,-32),(25,-20,-100)),2,3,1⟩
/-- Rotation entry 663 in the panel certificates modulo 7. -/
def e7_663 : Entry := ⟨((100,25,20),(32,-76,-65),(1,-68,80)),2,4,1⟩
/-- Rotation entry 664 in the panel certificates modulo 7. -/
def e7_664 : Entry := ⟨((65,-52,64),(80,20,-65),(20,89,52)),2,5,8⟩
/-- Rotation entry 665 in the panel certificates modulo 7. -/
def e7_665 : Entry := ⟨((20,95,40),(80,-40,55),(65,20,-80)),2,0,6⟩
/-- Rotation entry 666 in the panel certificates modulo 7. -/
def e7_666 : Entry := ⟨((-25,20,100),(-100,-25,-20),(20,-100,25)),2,0,1⟩
/-- Rotation entry 667 in the panel certificates modulo 7. -/
def e7_667 : Entry := ⟨((-35,70,-70),(14,-70,-77),(-98,-35,14)),2,3,0⟩
/-- Rotation entry 668 in the panel certificates modulo 7. -/
def e7_668 : Entry := ⟨((-70,35,70),(70,-14,77),(35,98,-14)),2,6,0⟩
/-- Rotation entry 669 in the panel certificates modulo 7. -/
def e7_669 : Entry := ⟨((80,65,-20),(40,-20,95),(-55,80,40)),2,0,2⟩
/-- Rotation entry 670 in the panel certificates modulo 7. -/
def e7_670 : Entry := ⟨((90,45,-30),(-54,78,-45),(3,54,90)),0,1,3⟩
/-- Rotation entry 671 in the panel certificates modulo 7. -/
def e7_671 : Entry := ⟨((-54,3,90),(45,-90,30),(78,54,45)),0,1,5⟩
/-- Rotation entry 672 in the panel certificates modulo 7. -/
def e7_672 : Entry := ⟨((-78,45,54),(-45,30,-90),(54,90,3)),0,3,3⟩
/-- Rotation entry 673 in the panel certificates modulo 7. -/
def e7_673 : Entry := ⟨((-3,90,54),(-90,-30,45),(54,-45,78)),0,3,5⟩
/-- Rotation entry 674 in the panel certificates modulo 7. -/
def e7_674 : Entry := ⟨((-18,99,30),(-51,18,-90),(-90,-30,45)),0,4,5⟩
/-- Rotation entry 675 in the panel certificates modulo 7. -/
def e7_675 : Entry := ⟨((-4,-40,97),(-103,20,4),(20,95,40)),2,3,6⟩
/-- Rotation entry 676 in the panel certificates modulo 7. -/
def e7_676 : Entry := ⟨((40,55,80),(-88,-16,55),(41,-88,40)),2,4,3⟩
/-- Rotation entry 677 in the panel certificates modulo 7. -/
def e7_677 : Entry := ⟨((-95,40,20),(-20,4,-103),(40,97,-4)),2,5,3⟩
/-- Rotation entry 678 in the panel certificates modulo 7. -/
def e7_678 : Entry := ⟨((14,35,98),(-70,-70,35),(77,-70,14)),1,3,0⟩
/-- Rotation entry 679 in the panel certificates modulo 7. -/
def e7_679 : Entry := ⟨((-35,70,70),(98,14,35),(14,77,-70)),1,1,0⟩
/-- Rotation entry 680 in the panel certificates modulo 7. -/
def e7_680 : Entry := ⟨((-55,-40,80),(80,20,65),(-40,95,20)),1,0,1⟩
/-- Rotation entry 681 in the panel certificates modulo 7. -/
def e7_681 : Entry := ⟨((-55,80,-40),(80,65,20),(-40,20,95)),1,0,6⟩
/-- Rotation entry 682 in the panel certificates modulo 7. -/
def e7_682 : Entry := ⟨((80,55,-40),(-20,-40,-95),(-65,80,-20)),3,0,1⟩
/-- Rotation entry 683 in the panel certificates modulo 7. -/
def e7_683 : Entry := ⟨((14,70,-77),(-35,-70,-70),(-98,35,14)),4,3,0⟩
/-- Rotation entry 684 in the panel certificates modulo 7. -/
def e7_684 : Entry := ⟨((35,-70,70),(70,-35,-70),(70,70,35)),2,0,0⟩
/-- Rotation entry 685 in the panel certificates modulo 7. -/
def e7_685 : Entry := ⟨((80,-20,65),(40,95,-20),(-55,40,80)),3,0,5⟩
/-- Rotation entry 686 in the panel certificates modulo 7. -/
def e7_686 : Entry := ⟨((30,-45,90),(99,30,-18),(-18,90,51)),0,2,1⟩
/-- Rotation entry 687 in the panel certificates modulo 7. -/
def e7_687 : Entry := ⟨((-54,90,3),(45,30,-90),(78,45,54)),0,2,2⟩
/-- Rotation entry 688 in the panel certificates modulo 7. -/
def e7_688 : Entry := ⟨((-54,-45,78),(90,-30,45),(3,90,54)),0,2,8⟩
/-- Rotation entry 689 in the panel certificates modulo 7. -/
def e7_689 : Entry := ⟨((-18,30,99),(-51,-90,18),(-90,45,-30)),0,3,2⟩
/-- Rotation entry 690 in the panel certificates modulo 7. -/
def e7_690 : Entry := ⟨((45,-30,90),(-54,-90,-3),(78,-45,-54)),0,3,3⟩
/-- Rotation entry 691 in the panel certificates modulo 7. -/
def e7_691 : Entry := ⟨((-78,54,45),(-45,-90,30),(54,3,90)),0,4,8⟩
/-- Rotation entry 692 in the panel certificates modulo 7. -/
def e7_692 : Entry := ⟨((45,90,30),(-90,51,-18),(-30,-18,99)),0,6,1⟩
/-- Rotation entry 693 in the panel certificates modulo 7. -/
def e7_693 : Entry := ⟨((40,80,55),(-88,55,-16),(41,40,-88)),3,3,8⟩
/-- Rotation entry 694 in the panel certificates modulo 7. -/
def e7_694 : Entry := ⟨((-4,97,-40),(-103,4,20),(20,40,95)),3,4,1⟩
/-- Rotation entry 695 in the panel certificates modulo 7. -/
def e7_695 : Entry := ⟨((65,64,-52),(80,-65,20),(20,52,89)),3,6,3⟩
/-- Rotation entry 696 in the panel certificates modulo 7. -/
def e7_696 : Entry := ⟨((-95,20,40),(-20,-103,4),(40,-4,97)),3,6,8⟩
/-- Rotation entry 697 in the panel certificates modulo 7. -/
def e7_697 : Entry := ⟨((51,-90,18),(-90,-45,30),(18,30,99)),0,2,3⟩
/-- Rotation entry 698 in the panel certificates modulo 7. -/
def e7_698 : Entry := ⟨((99,18,30),(18,51,-90),(30,-90,-45)),0,4,3⟩
/-- Rotation entry 699 in the panel certificates modulo 7. -/
def e7_699 : Entry := ⟨((64,-40,73),(23,-80,-64),(-80,-55,40)),3,3,1⟩
/-- Rotation entry 700 in the panel certificates modulo 7. -/
def e7_700 : Entry := ⟨((77,14,70),(14,98,-35),(-70,35,70)),2,4,0⟩
/-- Rotation entry 701 in the panel certificates modulo 7. -/
def e7_701 : Entry := ⟨((-95,40,20),(-40,-55,-80),(-20,-80,65)),2,0,3⟩
/-- Rotation entry 702 in the panel certificates modulo 7. -/
def e7_702 : Entry := ⟨((14,-77,70),(-35,-70,-70),(-98,14,35)),4,4,0⟩
/-- Rotation entry 703 in the panel certificates modulo 7. -/
def e7_703 : Entry := ⟨((-55,-40,80),(80,20,65),(40,-95,-20)),1,0,1⟩
/-- Rotation entry 704 in the panel certificates modulo 7. -/
def e7_704 : Entry := ⟨((-95,-40,20),(20,-80,-65),(40,-55,80)),4,0,6⟩
/-- Rotation entry 705 in the panel certificates modulo 7. -/
def e7_705 : Entry := ⟨((70,35,-70),(-35,98,14),(70,14,77)),4,5,0⟩
/-- Rotation entry 706 in the panel certificates modulo 7. -/
def e7_706 : Entry := ⟨((-95,-20,40),(20,65,80),(-40,80,-55)),1,0,4⟩
/-- Rotation entry 707 in the panel certificates modulo 7. -/
def e7_707 : Entry := ⟨((70,77,-14),(70,-70,-35),(-35,14,-98)),3,5,0⟩
/-- Rotation entry 708 in the panel certificates modulo 7. -/
def e7_708 : Entry := ⟨((80,20,65),(-55,-40,80),(-40,95,20)),1,0,1⟩
/-- Rotation entry 709 in the panel certificates modulo 7. -/
def e7_709 : Entry := ⟨((-95,20,40),(-40,-80,-55),(-20,65,-80)),3,0,8⟩
/-- Rotation entry 710 in the panel certificates modulo 7. -/
def e7_710 : Entry := ⟨((45,30,90),(-90,-18,51),(-30,99,-18)),0,5,6⟩
/-- Rotation entry 711 in the panel certificates modulo 7. -/
def e7_711 : Entry := ⟨((70,-70,35),(-77,-70,14),(14,-35,-98)),4,2,0⟩
/-- Rotation entry 712 in the panel certificates modulo 7. -/
def e7_712 : Entry := ⟨((-35,-70,-70),(14,70,-77),(98,-35,-14)),4,3,0⟩
/-- Rotation entry 713 in the panel certificates modulo 7. -/
def e7_713 : Entry := ⟨((20,-65,-80),(-95,20,-40),(-40,-80,55)),4,0,1⟩
/-- Rotation entry 714 in the panel certificates modulo 7. -/
def e7_714 : Entry := ⟨((-20,-25,-100),(-25,100,-20),(100,20,-25)),4,0,2⟩
/-- Rotation entry 715 in the panel certificates modulo 7. -/
def e7_715 : Entry := ⟨((-20,-100,-25),(-25,-20,100),(100,-25,20)),4,0,5⟩
/-- Rotation entry 716 in the panel certificates modulo 7. -/
def e7_716 : Entry := ⟨((20,-80,-65),(-95,-40,20),(-40,55,-80)),4,0,6⟩
/-- Rotation entry 717 in the panel certificates modulo 7. -/
def e7_717 : Entry := ⟨((-45,-90,30),(-78,54,45),(-54,-3,-90)),0,4,8⟩
/-- Rotation entry 718 in the panel certificates modulo 7. -/
def e7_718 : Entry := ⟨((-84,-63,0),(0,0,-105),(63,-84,0)),0,4,0⟩
/-- Rotation entry 719 in the panel certificates modulo 7. -/
def e7_719 : Entry := ⟨((-14,-77,-70),(-98,-14,35),(-35,70,-70)),2,1,0⟩
/-- Rotation entry 720 in the panel certificates modulo 7. -/
def e7_720 : Entry := ⟨((-70,-77,-14),(35,-14,-98),(70,-70,35)),4,6,0⟩
/-- Rotation entry 721 in the panel certificates modulo 7. -/
def e7_721 : Entry := ⟨((20,-40,-95),(65,80,-20),(80,-55,40)),2,0,4⟩
/-- Rotation entry 722 in the panel certificates modulo 7. -/
def e7_722 : Entry := ⟨((-55,-40,-80),(-80,-20,65),(40,-95,20)),2,0,8⟩
/-- Rotation entry 723 in the panel certificates modulo 7. -/
def e7_723 : Entry := ⟨((45,-90,30),(-54,3,90),(-78,-54,-45)),0,1,5⟩
/-- Rotation entry 724 in the panel certificates modulo 7. -/
def e7_724 : Entry := ⟨((90,-30,45),(-54,-45,78),(-3,-90,-54)),0,2,8⟩
/-- Rotation entry 725 in the panel certificates modulo 7. -/
def e7_725 : Entry := ⟨((54,-90,3),(78,45,-54),(45,30,90)),0,3,6⟩
/-- Rotation entry 726 in the panel certificates modulo 7. -/
def e7_726 : Entry := ⟨((14,-35,98),(77,70,14),(-70,70,35)),3,3,0⟩
/-- Rotation entry 727 in the panel certificates modulo 7. -/
def e7_727 : Entry := ⟨((-18,30,99),(51,90,-18),(-90,45,-30)),0,3,2⟩
/-- Rotation entry 728 in the panel certificates modulo 7. -/
def e7_728 : Entry := ⟨((80,65,20),(-55,80,-40),(-40,20,95)),1,0,6⟩
/-- Rotation entry 729 in the panel certificates modulo 7. -/
def e7_729 : Entry := ⟨((35,-70,-70),(70,-35,70),(-70,-70,35)),1,0,0⟩
/-- Rotation entry 730 in the panel certificates modulo 7. -/
def e7_730 : Entry := ⟨((-55,-80,-40),(-80,65,-20),(40,20,-95)),3,0,3⟩
/-- Rotation entry 731 in the panel certificates modulo 7. -/
def e7_731 : Entry := ⟨((90,45,-30),(-54,78,-45),(-3,-54,-90)),0,1,3⟩
/-- Rotation entry 732 in the panel certificates modulo 7. -/
def e7_732 : Entry := ⟨((45,30,-90),(-54,90,3),(-78,-45,-54)),0,2,2⟩
/-- Rotation entry 733 in the panel certificates modulo 7. -/
def e7_733 : Entry := ⟨((84,0,-63),(0,105,0),(63,0,84)),0,2,0⟩
/-- Rotation entry 734 in the panel certificates modulo 7. -/
def e7_734 : Entry := ⟨((-35,-70,-70),(14,-77,70),(98,-14,-35)),4,4,0⟩
/-- Rotation entry 735 in the panel certificates modulo 7. -/
def e7_735 : Entry := ⟨((-45,30,-90),(-78,45,54),(-54,-90,-3)),0,3,3⟩
/-- Rotation entry 736 in the panel certificates modulo 7. -/
def e7_736 : Entry := ⟨((-90,-45,-30),(-51,90,18),(18,30,-99)),0,3,7⟩
/-- Rotation entry 737 in the panel certificates modulo 7. -/
def e7_737 : Entry := ⟨((105,0,0),(0,0,105),(0,105,0)),0,0,0⟩
/-- Rotation entry 738 in the panel certificates modulo 7. -/
def e7_738 : Entry := ⟨((70,35,70),(-70,70,35),(-35,-70,70)),3,0,0⟩
/-- Rotation entry 739 in the panel certificates modulo 7. -/
def e7_739 : Entry := ⟨((63,84,0),(-84,63,0),(0,0,-105)),0,1,0⟩
/-- Rotation entry 740 in the panel certificates modulo 7. -/
def e7_740 : Entry := ⟨((63,0,-84),(0,-105,0),(84,0,63)),0,3,0⟩
/-- Rotation entry 741 in the panel certificates modulo 7. -/
def e7_741 : Entry := ⟨((84,63,0),(0,0,-105),(63,-84,0)),0,4,0⟩
/-- Rotation entry 742 in the panel certificates modulo 7. -/
def e7_742 : Entry := ⟨((0,-63,84),(-105,0,0),(0,84,63)),0,6,0⟩
/-- Rotation entry 743 in the panel certificates modulo 7. -/
def e7_743 : Entry := ⟨((30,-45,90),(-45,-90,-30),(-90,30,45)),0,0,1⟩
/-- Rotation entry 744 in the panel certificates modulo 7. -/
def e7_744 : Entry := ⟨((90,45,-30),(30,-90,-45),(45,-30,90)),0,0,3⟩
/-- Rotation entry 745 in the panel certificates modulo 7. -/
def e7_745 : Entry := ⟨((-30,-45,90),(-45,90,30),(90,30,45)),0,0,4⟩
/-- Rotation entry 746 in the panel certificates modulo 7. -/
def e7_746 : Entry := ⟨((90,45,30),(-30,90,-45),(45,-30,-90)),0,0,7⟩
/-- Rotation entry 747 in the panel certificates modulo 7. -/
def e7_747 : Entry := ⟨((-14,35,98),(-70,70,-35),(77,70,-14)),4,2,0⟩
/-- Rotation entry 748 in the panel certificates modulo 7. -/
def e7_748 : Entry := ⟨((80,-55,-40),(20,-40,95),(65,80,20)),1,0,5⟩
/-- Rotation entry 749 in the panel certificates modulo 7. -/
def e7_749 : Entry := ⟨((3,90,54),(-54,-45,78),(90,-30,45)),0,2,8⟩
/-- Rotation entry 750 in the panel certificates modulo 7. -/
def e7_750 : Entry := ⟨((45,30,-90),(-30,-90,-45),(90,-45,30)),0,0,2⟩
/-- Rotation entry 751 in the panel certificates modulo 7. -/
def e7_751 : Entry := ⟨((14,-98,-35),(-70,-35,70),(77,-14,70)),4,1,0⟩
/-- Rotation entry 752 in the panel certificates modulo 7. -/
def e7_752 : Entry := ⟨((65,80,20),(20,-40,95),(80,-55,-40)),1,0,5⟩
/-- Rotation entry 753 in the panel certificates modulo 7. -/
def e7_753 : Entry := ⟨((100,-25,20),(25,20,-100),(-20,-100,-25)),4,0,5⟩
/-- Rotation entry 754 in the panel certificates modulo 7. -/
def e7_754 : Entry := ⟨((-35,70,70),(14,77,-70),(98,14,35)),1,1,0⟩
/-- Rotation entry 755 in the panel certificates modulo 7. -/
def e7_755 : Entry := ⟨((99,-30,-18),(-18,-90,51),(-30,-45,-90)),0,2,5⟩
/-- Rotation entry 756 in the panel certificates modulo 7. -/
def e7_756 : Entry := ⟨((90,51,18),(-30,18,99),(-45,90,-30)),0,5,5⟩
/-- Rotation entry 757 in the panel certificates modulo 7. -/
def e7_757 : Entry := ⟨((90,-51,-18),(-30,-18,-99),(45,90,-30)),0,5,8⟩
/-- Rotation entry 758 in the panel certificates modulo 7. -/
def e7_758 : Entry := ⟨((35,-70,-70),(14,-70,77),(98,35,14)),1,2,0⟩
/-- Rotation entry 759 in the panel certificates modulo 7. -/
def e7_759 : Entry := ⟨((70,70,-35),(-35,-14,-98),(70,-77,-14)),1,6,0⟩
/-- Rotation entry 760 in the panel certificates modulo 7. -/
def e7_760 : Entry := ⟨((0,0,105),(105,0,0),(0,-105,0)),0,0,0⟩
/-- Rotation entry 761 in the panel certificates modulo 7. -/
def e7_761 : Entry := ⟨((-70,35,-70),(-70,-70,35),(35,-70,-70)),1,0,0⟩
/-- Rotation entry 762 in the panel certificates modulo 7. -/
def e7_762 : Entry := ⟨((-70,-35,-70),(35,70,-70),(-70,70,35)),3,0,0⟩
/-- Rotation entry 763 in the panel certificates modulo 7. -/
def e7_763 : Entry := ⟨((0,0,-105),(84,63,0),(-63,84,0)),0,4,0⟩
/-- Rotation entry 764 in the panel certificates modulo 7. -/
def e7_764 : Entry := ⟨((-105,0,0),(0,-63,84),(0,-84,-63)),0,6,0⟩
/-- Rotation entry 765 in the panel certificates modulo 7. -/
def e7_765 : Entry := ⟨((-45,90,30),(-30,-45,90),(-90,-30,-45)),0,0,4⟩
/-- Rotation entry 766 in the panel certificates modulo 7. -/
def e7_766 : Entry := ⟨((-35,98,14),(70,35,-70),(70,14,77)),4,5,0⟩
/-- Rotation entry 767 in the panel certificates modulo 7. -/
def e7_767 : Entry := ⟨((-77,-14,70),(70,-35,70),(-14,-98,-35)),1,4,0⟩
/-- Rotation entry 768 in the panel certificates modulo 7. -/
def e7_768 : Entry := ⟨((35,98,14),(-70,14,77),(-70,35,-70)),1,5,0⟩
/-- Rotation entry 769 in the panel certificates modulo 7. -/
def e7_769 : Entry := ⟨((-14,77,-70),(98,-14,-35),(35,70,70)),4,4,0⟩
/-- Rotation entry 770 in the panel certificates modulo 7. -/
def e7_770 : Entry := ⟨((-84,63,0),(63,84,0),(0,0,105)),0,1,0⟩
/-- Rotation entry 771 in the panel certificates modulo 7. -/
def e7_771 : Entry := ⟨((-84,0,63),(0,105,0),(63,0,84)),0,2,0⟩
/-- Rotation entry 772 in the panel certificates modulo 7. -/
def e7_772 : Entry := ⟨((0,-84,63),(0,-63,-84),(-105,0,0)),0,5,0⟩
/-- Rotation entry 773 in the panel certificates modulo 7. -/
def e7_773 : Entry := ⟨((-45,-90,-30),(30,-45,90),(90,-30,-45)),0,0,1⟩
/-- Rotation entry 774 in the panel certificates modulo 7. -/
def e7_774 : Entry := ⟨((-30,-90,-45),(45,30,-90),(-90,45,-30)),0,0,2⟩
/-- Rotation entry 775 in the panel certificates modulo 7. -/
def e7_775 : Entry := ⟨((30,-90,-45),(90,45,-30),(-45,30,-90)),0,0,3⟩
/-- Rotation entry 776 in the panel certificates modulo 7. -/
def e7_776 : Entry := ⟨((-45,90,-30),(-90,-30,45),(-30,-45,-90)),0,0,5⟩
/-- Rotation entry 777 in the panel certificates modulo 7. -/
def e7_777 : Entry := ⟨((-45,-30,-90),(-30,-90,45),(90,-45,-30)),0,0,6⟩
/-- Rotation entry 778 in the panel certificates modulo 7. -/
def e7_778 : Entry := ⟨((-95,40,-20),(-40,-55,80),(20,80,65)),1,0,7⟩
/-- Rotation entry 779 in the panel certificates modulo 7. -/
def e7_779 : Entry := ⟨((-90,-45,30),(51,-90,18),(18,30,99)),0,2,3⟩
/-- Rotation entry 780 in the panel certificates modulo 7. -/
def e7_780 : Entry := ⟨((-30,90,45),(45,54,-78),(-90,-3,-54)),0,5,3⟩
/-- Rotation entry 781 in the panel certificates modulo 7. -/
def e7_781 : Entry := ⟨((0,-63,-84),(0,-84,63),(105,0,0)),0,5,0⟩
/-- Rotation entry 782 in the panel certificates modulo 7. -/
def e7_782 : Entry := ⟨((-98,35,-14),(14,70,77),(-35,-70,70)),3,2,0⟩
/-- Rotation entry 783 in the panel certificates modulo 7. -/
def e7_783 : Entry := ⟨((-70,-77,14),(70,-70,-35),(-35,14,-98)),3,5,0⟩
/-- Rotation entry 784 in the panel certificates modulo 7. -/
def e7_784 : Entry := ⟨((-95,40,20),(40,55,80),(-20,-80,65)),2,0,3⟩
/-- Rotation entry 785 in the panel certificates modulo 7. -/
def e7_785 : Entry := ⟨((-95,-20,-40),(-40,80,55),(-20,-65,80)),2,0,5⟩
/-- Rotation entry 786 in the panel certificates modulo 7. -/
def e7_786 : Entry := ⟨((-90,-30,45),(-45,90,-30),(30,45,90)),0,0,5⟩
/-- Rotation entry 787 in the panel certificates modulo 7. -/
def e7_787 : Entry := ⟨((0,105,0),(-84,0,63),(-63,0,-84)),0,2,0⟩
/-- Rotation entry 788 in the panel certificates modulo 7. -/
def e7_788 : Entry := ⟨((40,80,-55),(-20,65,80),(-95,20,-40)),4,0,1⟩
/-- Rotation entry 789 in the panel certificates modulo 7. -/
def e7_789 : Entry := ⟨((-65,20,80),(-80,-40,-55),(-20,95,-40)),4,0,3⟩
/-- Rotation entry 790 in the panel certificates modulo 7. -/
def e7_790 : Entry := ⟨((-100,-20,25),(20,25,100),(25,-100,20)),4,0,2⟩
/-- Rotation entry 791 in the panel certificates modulo 7. -/
def e7_791 : Entry := ⟨((-100,25,-20),(-20,-100,-25),(-25,-20,100)),4,0,5⟩
/-- Rotation entry 792 in the panel certificates modulo 7. -/
def e7_792 : Entry := ⟨((-90,30,-45),(45,90,-30),(-30,45,90)),0,0,8⟩
/-- Rotation entry 793 in the panel certificates modulo 7. -/
def e7_793 : Entry := ⟨((-14,-35,-98),(77,-70,14),(70,70,-35)),1,3,0⟩
/-- Rotation entry 794 in the panel certificates modulo 7. -/
def e7_794 : Entry := ⟨((-35,-70,-70),(98,-35,-14),(14,70,-77)),4,3,0⟩
/-- Rotation entry 795 in the panel certificates modulo 7. -/
def e7_795 : Entry := ⟨((-45,30,-90),(-54,-90,-3),(-78,45,54)),0,3,3⟩
/-- Rotation entry 796 in the panel certificates modulo 7. -/
def e7_796 : Entry := ⟨((-90,51,18),(-45,-90,30),(-30,-18,-99)),0,5,8⟩
/-- Rotation entry 797 in the panel certificates modulo 7. -/
def e7_797 : Entry := ⟨((-55,-40,80),(40,-95,-20),(-80,-20,-65)),1,0,1⟩
/-- Rotation entry 798 in the panel certificates modulo 7. -/
def e7_798 : Entry := ⟨((-65,20,80),(-20,95,-40),(-80,-40,-55)),4,0,3⟩
/-- Rotation entry 799 in the panel certificates modulo 7. -/
def e7_799 : Entry := ⟨((-70,70,-35),(-14,35,98),(-77,-70,14)),4,2,0⟩
/-- Rotation entry 800 in the panel certificates modulo 7. -/
def e7_800 : Entry := ⟨((70,70,35),(35,-70,70),(-70,35,70)),2,0,0⟩
/-- Rotation entry 801 in the panel certificates modulo 7. -/
def e7_801 : Entry := ⟨((35,70,70),(70,-70,35),(-70,-35,70)),4,0,0⟩
/-- Rotation entry 802 in the panel certificates modulo 7. -/
def e7_802 : Entry := ⟨((20,65,80),(-95,-20,40),(-40,80,-55)),1,0,4⟩
/-- Rotation entry 803 in the panel certificates modulo 7. -/
def e7_803 : Entry := ⟨((90,3,54),(-45,-54,78),(-30,90,45)),0,5,3⟩
/-- Rotation entry 804 in the panel certificates modulo 7. -/
def e7_804 : Entry := ⟨((-55,40,80),(-80,20,-65),(40,95,-20)),3,0,5⟩
/-- Rotation entry 805 in the panel certificates modulo 7. -/
def e7_805 : Entry := ⟨((-51,90,-18),(-18,-30,-99),(90,45,-30)),0,2,3⟩
/-- Rotation entry 806 in the panel certificates modulo 7. -/
def e7_806 : Entry := ⟨((-35,-70,70),(-98,14,-35),(-14,77,70)),3,4,0⟩
/-- Rotation entry 807 in the panel certificates modulo 7. -/
def e7_807 : Entry := ⟨((80,65,20),(-40,20,95),(-55,80,-40)),1,0,6⟩
/-- Rotation entry 808 in the panel certificates modulo 7. -/
def e7_808 : Entry := ⟨((-70,35,-70),(-70,14,77),(35,98,14)),1,5,0⟩
/-- Rotation entry 809 in the panel certificates modulo 7. -/
def e7_809 : Entry := ⟨((35,-70,70),(70,70,35),(70,-35,-70)),2,0,0⟩
/-- Rotation entry 810 in the panel certificates modulo 7. -/
def e7_810 : Entry := ⟨((98,35,14),(14,-70,77),(35,-70,-70)),1,2,0⟩
/-- Rotation entry 811 in the panel certificates modulo 7. -/
def e7_811 : Entry := ⟨((-40,-95,20),(-80,20,-65),(55,-40,-80)),3,0,5⟩
/-- Rotation entry 812 in the panel certificates modulo 7. -/
def e7_812 : Entry := ⟨((-20,-100,25),(25,20,100),(-100,25,20)),3,0,4⟩
/-- Rotation entry 813 in the panel certificates modulo 7. -/
def e7_813 : Entry := ⟨((25,-100,-20),(-100,-20,-25),(-20,-25,100)),3,0,6⟩
/-- Rotation entry 814 in the panel certificates modulo 7. -/
def e7_814 : Entry := ⟨((51,-90,18),(-90,-45,30),(-18,-30,-99)),0,2,3⟩
/-- Rotation entry 815 in the panel certificates modulo 7. -/
def e7_815 : Entry := ⟨((90,-30,45),(54,45,-78),(-3,-90,-54)),0,2,8⟩
/-- Rotation entry 816 in the panel certificates modulo 7. -/
def e7_816 : Entry := ⟨((45,-90,-30),(30,-18,99),(90,51,-18)),0,6,4⟩
/-- Rotation entry 817 in the panel certificates modulo 7. -/
def e7_817 : Entry := ⟨((30,-45,-90),(-90,-54,-3),(45,-78,54)),0,6,8⟩
/-- Rotation entry 818 in the panel certificates modulo 7. -/
def e7_818 : Entry := ⟨((70,-70,35),(35,70,70),(70,35,-70)),4,0,0⟩
/-- Rotation entry 819 in the panel certificates modulo 7. -/
def e7_819 : Entry := ⟨((-35,-14,-98),(-70,77,14),(70,70,-35)),1,6,0⟩
/-- Rotation entry 820 in the panel certificates modulo 7. -/
def e7_820 : Entry := ⟨((-40,-55,80),(-95,40,-20),(-20,-80,-65)),1,0,7⟩
/-- Rotation entry 821 in the panel certificates modulo 7. -/
def e7_821 : Entry := ⟨((-45,-90,30),(-90,51,18),(30,18,99)),0,5,8⟩
/-- Rotation entry 822 in the panel certificates modulo 7. -/
def e7_822 : Entry := ⟨((-70,-70,35),(-70,35,-70),(-35,70,70)),1,0,0⟩
/-- Rotation entry 823 in the panel certificates modulo 7. -/
def e7_823 : Entry := ⟨((40,-95,-20),(-55,-40,80),(80,20,65)),1,0,1⟩
/-- Rotation entry 824 in the panel certificates modulo 7. -/
def e7_824 : Entry := ⟨((77,-70,-14),(14,35,-98),(-70,-70,-35)),2,2,0⟩
/-- Rotation entry 825 in the panel certificates modulo 7. -/
def e7_825 : Entry := ⟨((-77,-70,14),(-70,70,-35),(14,-35,-98)),4,2,0⟩
/-- Rotation entry 826 in the panel certificates modulo 7. -/
def e7_826 : Entry := ⟨((35,-98,-14),(70,14,77),(-70,-35,70)),4,5,0⟩
/-- Rotation entry 827 in the panel certificates modulo 7. -/
def e7_827 : Entry := ⟨((14,77,70),(-35,70,-70),(98,14,-35)),2,1,0⟩
/-- Rotation entry 828 in the panel certificates modulo 7. -/
def e7_828 : Entry := ⟨((45,90,-30),(-90,30,-45),(30,-45,-90)),0,0,8⟩
/-- Rotation entry 829 in the panel certificates modulo 7. -/
def e7_829 : Entry := ⟨((77,-14,-70),(14,-98,35),(70,35,70)),3,1,0⟩
/-- Rotation entry 830 in the panel certificates modulo 7. -/
def e7_830 : Entry := ⟨((51,90,-18),(-90,45,-30),(18,-30,-99)),0,3,2⟩
/-- Rotation entry 831 in the panel certificates modulo 7. -/
def e7_831 : Entry := ⟨((30,-99,-18),(-90,-18,-51),(45,30,-90)),0,6,2⟩
/-- Rotation entry 832 in the panel certificates modulo 7. -/
def e7_832 : Entry := ⟨((-52,20,-89),(-65,-80,20),(64,-65,-52)),2,3,4⟩
/-- Rotation entry 833 in the panel certificates modulo 7. -/
def e7_833 : Entry := ⟨((35,70,-70),(-70,-35,-70),(70,-70,-35)),3,0,0⟩
/-- Rotation entry 834 in the panel certificates modulo 7. -/
def e7_834 : Entry := ⟨((-70,-77,-14),(-35,14,98),(70,-70,35)),4,6,0⟩
/-- Rotation entry 835 in the panel certificates modulo 7. -/
def e7_835 : Entry := ⟨((70,-35,-70),(14,98,-35),(-77,-14,-70)),2,4,0⟩
/-- Rotation entry 836 in the panel certificates modulo 7. -/
def e7_836 : Entry := ⟨((70,14,-77),(70,35,70),(-35,98,-14)),3,6,0⟩
/-- Rotation entry 837 in the panel certificates modulo 7. -/
def e7_837 : Entry := ⟨((-14,77,-70),(-98,14,35),(35,70,70)),4,4,0⟩
/-- Rotation entry 838 in the panel certificates modulo 7. -/
def e7_838 : Entry := ⟨((20,-40,-95),(80,-55,40),(65,80,-20)),2,0,4⟩
/-- Rotation entry 839 in the panel certificates modulo 7. -/
def e7_839 : Entry := ⟨((40,80,-55),(95,-20,40),(20,-65,-80)),4,0,1⟩
/-- Rotation entry 840 in the panel certificates modulo 7. -/
def e7_840 : Entry := ⟨((-99,30,-18),(-18,-90,-51),(30,45,-90)),0,3,4⟩
/-- Rotation entry 841 in the panel certificates modulo 7. -/
def e7_841 : Entry := ⟨((90,51,-18),(45,-90,-30),(-30,18,-99)),0,6,4⟩
/-- Rotation entry 842 in the panel certificates modulo 7. -/
def e7_842 : Entry := ⟨((-40,-31,-92),(20,-100,25),(95,8,-44)),2,6,1⟩
/-- Rotation entry 843 in the panel certificates modulo 7. -/
def e7_843 : Entry := ⟨((25,-20,-100),(-20,100,-25),(-100,-25,-20)),2,0,1⟩
/-- Rotation entry 844 in the panel certificates modulo 7. -/
def e7_844 : Entry := ⟨((89,-20,-52),(20,-80,65),(-52,-65,-64)),3,3,2⟩
/-- Rotation entry 845 in the panel certificates modulo 7. -/
def e7_845 : Entry := ⟨((-20,89,-52),(-80,20,65),(-65,-52,-64)),4,6,4⟩
/-- Rotation entry 846 in the panel certificates modulo 7. -/
def e7_846 : Entry := ⟨((70,-35,70),(-77,-14,70),(14,98,35)),1,4,0⟩
/-- Rotation entry 847 in the panel certificates modulo 7. -/
def e7_847 : Entry := ⟨((80,-65,-20),(-55,-80,40),(40,20,95)),4,0,7⟩
/-- Rotation entry 848 in the panel certificates modulo 7. -/
def e7_848 : Entry := ⟨((90,-51,18),(-45,-90,-30),(30,18,-99)),0,6,1⟩
/-- Rotation entry 849 in the panel certificates modulo 7. -/
def e7_849 : Entry := ⟨((90,-45,-30),(18,-30,99),(51,90,18)),0,2,6⟩
/-- Rotation entry 850 in the panel certificates modulo 7. -/
def e7_850 : Entry := ⟨((45,-90,30),(-54,3,90),(78,54,45)),0,1,5⟩
/-- Rotation entry 851 in the panel certificates modulo 7. -/
def e7_851 : Entry := ⟨((51,18,-90),(-18,-99,-30),(90,-30,45)),0,1,8⟩
/-- Rotation entry 852 in the panel certificates modulo 7. -/
def e7_852 : Entry := ⟨((65,-64,-52),(20,-52,89),(80,65,20)),1,5,6⟩
/-- Rotation entry 853 in the panel certificates modulo 7. -/
def e7_853 : Entry := ⟨((77,-70,14),(-14,-35,-98),(-70,-70,35)),1,3,0⟩
/-- Rotation entry 854 in the panel certificates modulo 7. -/
def e7_854 : Entry := ⟨((80,-55,-40),(-40,-88,41),(-55,-16,-88)),1,5,5⟩
/-- Rotation entry 855 in the panel certificates modulo 7. -/
def e7_855 : Entry := ⟨((80,-20,-65),(-55,40,-80),(-40,-95,-20)),4,0,4⟩
/-- Rotation entry 856 in the panel certificates modulo 7. -/
def e7_856 : Entry := ⟨((-30,90,-45),(90,45,30),(-45,30,90)),0,0,7⟩
/-- Rotation entry 857 in the panel certificates modulo 7. -/
def e7_857 : Entry := ⟨((-30,-45,-90),(-18,-90,51),(99,-30,-18)),0,2,5⟩
/-- Rotation entry 858 in the panel certificates modulo 7. -/
def e7_858 : Entry := ⟨((20,-25,-100),(100,-20,25),(-25,-100,20)),1,0,3⟩
/-- Rotation entry 859 in the panel certificates modulo 7. -/
def e7_859 : Entry := ⟨((-95,-20,40),(20,65,80),(40,-80,55)),1,0,4⟩
/-- Rotation entry 860 in the panel certificates modulo 7. -/
def e7_860 : Entry := ⟨((-30,45,-90),(18,-90,-51),(-99,-30,18)),0,2,1⟩
/-- Rotation entry 861 in the panel certificates modulo 7. -/
def e7_861 : Entry := ⟨((0,-105,0),(63,0,-84),(-84,0,-63)),0,3,0⟩
/-- Rotation entry 862 in the panel certificates modulo 7. -/
def e7_862 : Entry := ⟨((-65,80,-20),(-80,-55,40),(20,40,95)),3,0,1⟩
/-- Rotation entry 863 in the panel certificates modulo 7. -/
def e7_863 : Entry := ⟨((-51,90,18),(-90,-45,-30),(18,30,-99)),0,3,7⟩
/-- Rotation entry 864 in the panel certificates modulo 7. -/
def e7_864 : Entry := ⟨((30,90,45),(90,-3,-54),(45,-54,78)),0,5,2⟩
/-- Rotation entry 865 in the panel certificates modulo 7. -/
def e7_865 : Entry := ⟨((-45,90,-30),(-30,18,99),(90,51,18)),0,5,5⟩
/-- Rotation entry 866 in the panel certificates modulo 7. -/
def e7_866 : Entry := ⟨((18,51,-90),(-99,-18,-30),(-30,90,45)),0,4,3⟩
/-- Rotation entry 867 in the panel certificates modulo 7. -/
def e7_867 : Entry := ⟨((-90,45,30),(-3,54,-90),(54,78,45)),0,4,6⟩
/-- Rotation entry 868 in the panel certificates modulo 7. -/
def e7_868 : Entry := ⟨((-64,65,-52),(-52,20,89),(65,80,20)),1,2,5⟩
/-- Rotation entry 869 in the panel certificates modulo 7. -/
def e7_869 : Entry := ⟨((45,30,90),(-78,-45,54),(-54,90,-3)),0,3,6⟩
/-- Rotation entry 870 in the panel certificates modulo 7. -/
def e7_870 : Entry := ⟨((-30,99,-18),(-90,-18,51),(-45,-30,-90)),0,5,6⟩
/-- Rotation entry 871 in the panel certificates modulo 7. -/
def e7_871 : Entry := ⟨((-55,80,-40),(-88,-40,41),(-16,-55,-88)),1,2,6⟩
/-- Rotation entry 872 in the panel certificates modulo 7. -/
def e7_872 : Entry := ⟨((-45,-30,-90),(-90,-18,51),(-30,99,-18)),0,5,6⟩
/-- Rotation entry 873 in the panel certificates modulo 7. -/
def e7_873 : Entry := ⟨((-20,-95,40),(65,20,80),(-80,40,55)),1,0,2⟩
/-- Rotation entry 874 in the panel certificates modulo 7. -/
def e7_874 : Entry := ⟨((-25,20,-100),(-20,100,25),(-100,-25,20)),1,0,8⟩
/-- Rotation entry 875 in the panel certificates modulo 7. -/
def e7_875 : Entry := ⟨((65,80,20),(-52,20,89),(-64,65,-52)),1,2,5⟩
/-- Rotation entry 876 in the panel certificates modulo 7. -/
def e7_876 : Entry := ⟨((80,65,20),(20,-52,89),(65,-64,-52)),1,5,6⟩
/-- Rotation entry 877 in the panel certificates modulo 7. -/
def e7_877 : Entry := ⟨((-30,-90,-45),(-99,18,30),(-18,51,-90)),0,1,2⟩
/-- Rotation entry 878 in the panel certificates modulo 7. -/
def e7_878 : Entry := ⟨((30,-45,-90),(99,30,18),(18,-90,51)),0,3,8⟩
/-- Rotation entry 879 in the panel certificates modulo 7. -/
def e7_879 : Entry := ⟨((-90,-30,-45),(18,-99,30),(51,-18,-90)),0,4,4⟩
/-- Rotation entry 880 in the panel certificates modulo 7. -/
def e7_880 : Entry := ⟨((-45,30,-90),(30,99,18),(-90,18,51)),0,6,3⟩
/-- Rotation entry 881 in the panel certificates modulo 7. -/
def e7_881 : Entry := ⟨((-80,20,-65),(-55,40,80),(-40,-95,20)),3,0,5⟩
/-- Rotation entry 882 in the panel certificates modulo 7. -/
def e7_882 : Entry := ⟨((20,-80,-65),(40,-55,80),(-95,-40,20)),4,0,6⟩
/-- Rotation entry 883 in the panel certificates modulo 7. -/
def e7_883 : Entry := ⟨((-54,45,-78),(-3,90,54),(90,30,-45)),0,3,5⟩
/-- Rotation entry 884 in the panel certificates modulo 7. -/
def e7_884 : Entry := ⟨((45,-54,-78),(90,-3,54),(30,90,-45)),0,6,6⟩
/-- Rotation entry 885 in the panel certificates modulo 7. -/
def e7_885 : Entry := ⟨((41,-40,-88),(40,-80,55),(-88,-55,-16)),1,3,4⟩
/-- Rotation entry 886 in the panel certificates modulo 7. -/
def e7_886 : Entry := ⟨((-20,80,-65),(-100,1,32),(-25,-68,-76)),3,6,2⟩
/-- Rotation entry 887 in the panel certificates modulo 7. -/
def e7_887 : Entry := ⟨((-31,40,-92),(-8,95,44),(-100,-20,25)),4,3,2⟩
end Sun273568.Panels
